import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s22316 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 810742496564248620) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 6493884492663606050824) (lf 12013838499) (lf 12013838499)) (node (lf 125358017388676) (lf 936853183077679166) (lf 125358017388676) (lf 125358017388676)) (lf 69826908110942)) (node (node (lf 1138699) (lf 8412634130898297126964) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 8191120055436793167880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14966989007) (lf 3244337)) (node (node (lf 11879456905) (lf 864793391090106426) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 855785093665898508) (lf 1466419) (lf 1466419)) (lf 69825498701915) (lf 1080962875944468532)) (node (node (lf 120407060603027) (lf 8053850184) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482925) (lf 7231979448788838760480) (lf 1482925) (lf 1482925)) (lf 130857656139946) (lf 7527046286976412385308))) (node (node (node (lf 1204359) (lf 8412634126500250615852) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 6272568599774962565128) (lf 12148056227) (lf 12148056227)) (lf 57729259970569) (lf 3178761)) (node (node (lf 112709673787525) (lf 1080962874132398132) (lf 112709673787525) (lf 112709673787525)) (node (lf 11611234445) (lf 7231979435594699227144) (lf 11611234445) (lf 11611234445)) (lf 62128917192777) (lf 3178833)) (node (node (lf 12013756563) (lf 102262635233338) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 828747003898052630) (lf 1482805) (lf 1482805)) (lf 6510215200) (lf 1026922978950807610)) (node (node (lf 17594132414476) (lf 1026932873280389196) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115691372703) (lf 828755801064947750) (lf 106115691372703) (lf 106115691372703)) (lf 17114734831) (lf 819740899725983772))) (node (node (node (lf 2483134469) (lf 1080958476622889004) (lf 2483134469) (lf 2483134469)) (node (lf 12282290339) (lf 7305604282303086018568) (lf 12282290339) (lf 12282290339)) (lf 8634058124478226456714) (lf 3195157)) (node (node (lf 81605370723245044590002182) (lf 864791188845625398) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 999873891047030792) (lf 11879702699) (lf 11879702699)) (lf 5704933395) (lf 3187075)) (node (node (lf 10256632915856606773254) (lf 105559559405632) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642841255) (lf 7231979443291280621590) (lf 105015642841255) (lf 105015642841255)) (lf 57181383196708) (lf 131950724382792)) (node (node (lf 6375596055) (lf 1144042956669141076) (lf 6375596055) (lf 6375596055)) (node (lf 35738289045536) (lf 909828291207708714) (lf 35738289045536) (lf 35738289045536)) (lf 62129856716849) (lf 918820090991411228))) (node (node (node (lf 188423) (lf 837768494790950964) (lf 188423) (lf 188423)) (node (lf 96768164659336) (lf 7010501413119470108680) (lf 96768164659336) (lf 96768164659336)) (lf 114362968260748) (lf 3244321)) (node (node (lf 1187857) (lf 100063611879478) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 8781316788803793485836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 122059885166742) (lf 85771236081692)) (node (node (lf 1319061) (lf 1026932871938015304) (lf 1319061) (lf 1319061)) (node (lf 34088820293658) (lf 828755800259641370) (lf 34088820293658) (lf 34088820293658)) (lf 62129454227529) (lf 125353386082400)) (node (node (lf 10625612834976808796176) (lf 139646433427552) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 999903583229689918) (lf 14161633475) (lf 14161633475)) (lf 811059) (lf 981870487116922908)))) (node (node (node (node (lf 155659) (lf 819749695013699628) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 7305541231908302716936) (lf 15235080355) (lf 15235080355)) (node (lf 1468216364308684806) (lf 936856481612562500) (lf 1468216364308684806) (lf 1468216364308684806)) (lf 140203773386943)) (node (node (lf 614411) (lf 98962489638964) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 7305703361494888349704) (lf 1417261) (lf 1417261)) (lf 16040714443) (lf 3277119)) (node (node (lf 14027202705) (lf 102261024423994) (lf 14027202705) (lf 14027202705)) (node (lf 3557187603) (lf 7674737324360576057356) (lf 3557187603) (lf 3557187603)) (lf 12913153249393756454942) (lf 837769595577647158)) (node (node (lf 120409073868947) (lf 1144039658134208584) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 882793494874718240) (lf 1564735) (lf 1564735)) (lf 1957999) (lf 774704905868115996))) (node (node (node (lf 1335435) (lf 1053936877918912556) (lf 1335435) (lf 1335435)) (node (lf 11611185285) (lf 7305586267904576503816) (lf 11611185285) (lf 11611185285)) (lf 58829979639883) (lf 3293449)) (node (node (lf 7527046280383705464964) (lf 8855464075059188760628) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 7305793433487435923464) (lf 792728653582860428) (lf 792728653582860428)) (lf 101553901283135817486237712) (lf 3277151)) (node (node (lf 46732801122323) (lf 1053944575440011322) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557064724) (lf 720658410730946582) (lf 3557064724) (lf 3557064724)) (lf 15772459235) (lf 102263910498362)) (node (node (lf 10537361549) (lf 119853210615892) (lf 10537361549) (lf 10537361549)) (node (lf 140200551866551) (lf 7231979452087373643814) (lf 140200551866551) (lf 140200551866551)) (lf 140203907735727) (lf 837755297430192156))) (node (node (node (lf 9463472261) (lf 8043600170231632674868) (lf 9463472261) (lf 9463472261)) (node (lf 11879637157) (lf 6272613635771236352008) (lf 11879637157) (lf 11879637157)) (lf 44535388921869) (lf 3227927)) (node (node (lf 1433745) (lf 100061195862070) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 6051198665889813790732) (lf 11745452199) (lf 11745452199)) (lf 14698569923) (lf 9329115143)) (node (node (lf 12282159251) (lf 1144019866924777536) (lf 12282159251) (lf 12282159251)) (node (lf 828762948696850582) (lf 882787997316579350) (lf 828762948696850582) (lf 828762948696850582)) (lf 125909249589412) (lf 139647305891912)) (node (node (lf 12819112095) (lf 8634103167064992415834) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389105) (lf 7305766430581369323562) (lf 106115691389105) (lf 106115691389105)) (lf 62129789599792) (lf 1026906483658915868))) (node (node (node (lf 1237127) (lf 8412580087702768582708) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 828753600028393480) (lf 1400875) (lf 1400875)) (lf 5436465227) (lf 3309861)) (node (node (lf 5435957261) (lf 1026920777310273590) (lf 5435957261) (lf 5435957261)) (node (lf 12953460911) (lf 7010456379322219577356) (lf 12953460911) (lf 12953460911)) (lf 51683154083866) (lf 94567060471852)) (node (node (lf 1319049) (lf 119852807913544) (lf 1319049) (lf 1319049)) (node (lf 12819325083) (lf 7674737332057157451802) (lf 12819325083) (lf 12819325083)) (lf 1621361844068098120) (lf 139647037456480)) (node (node (lf 12953329823) (lf 1080989262948466788) (lf 12953329823) (lf 12953329823)) (node (lf 42336097181763) (lf 107764488405060) (lf 42336097181763) (lf 42336097181763)) (lf 1859763) (lf 1026906483659112476)))) (node (node (node (node (lf 548883) (lf 864785692092792876) (lf 548883) (lf 548883)) (node (lf 55528357404707) (lf 630578721601978376) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120453701) (lf 936859780147445834) (lf 44535120453701) (lf 44535120453701)) (lf 140203706269886)) (node (node (lf 1663115) (lf 98964100251700) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 855785093397463048) (lf 26941055082509) (lf 26941055082509)) (lf 1712209) (lf 3227975)) (node (node (lf 1812111379) (lf 102262635036730) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 7010483405318030360596) (lf 12148170915) (lf 12148170915)) (lf 14967070879) (lf 981884783653765174)) (node (node (lf 8043618171440365453450) (lf 1144046255204073544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823350956091) (lf 828753601907441700) (lf 69823350956091) (lf 69823350956091)) (lf 69826438324303) (lf 810733700471226396))) (node (node (node (lf 1597603) (lf 981879284820557868) (lf 1597603) (lf 1597603)) (node (lf 15369281669) (lf 675614717875765256) (lf 15369281669) (lf 15369281669)) (lf 99740291233317385788735498) (lf 3244301)) (node (node (lf 385041) (lf 1053941276905127988) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 7453376393276635529224) (lf 4228259887) (lf 4228259887)) (lf 131955422773452) (lf 3342697)) (node (node (lf 10182836931262867980292) (lf 981890277923422272) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 828761849185206420) (lf 747680008495218710) (lf 828761849185206420) (lf 828761849185206420)) (lf 1859779) (lf 105562445381696)) (node (node (lf 2214846491) (lf 125351037239380) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588751548574) (lf 7674737338654227218470) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 140203773485263) (lf 837755300651417628))) (node (node (node (lf 11074117765) (lf 819754096281436212) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 7231844327605877866504) (lf 11879637129) (lf 11879637129)) (lf 42336164282380) (lf 3162395)) (node (node (lf 1695883) (lf 1080963973643829302) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 828743704692031500) (lf 16040452263) (lf 16040452263)) (lf 46734747664404) (lf 85771235688476)) (node (node (lf 1499287) (lf 8855464081656258527296) (lf 1499287) (lf 1499287)) (node (lf 12953526455) (lf 999881587628425238) (lf 12953526455) (lf 12953526455)) (lf 15235342503) (lf 131950724382804)) (node (node (lf 14966579355) (lf 1053962167626055770) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 7674737340853250474026) (lf 4765294659) (lf 4765294659)) (lf 16175186096) (lf 8412634117704157593628))) (node (node (node (lf 1188959098322862084) (lf 98961684234292) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831877675) (lf 7453232278088559411208) (lf 58827831877675) (lf 58827831877675)) (lf 5302214727) (lf 3260711)) (node (node (lf 3288604689) (lf 1026920778652483638) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 7010483400919983849484) (lf 106114751766673) (lf 106114751766673)) (lf 122610245001371) (lf 819754097556504628)) (node (node (lf 1269787) (lf 131948912214088) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 7305658338692754096160) (lf 855786745484361882) (lf 855786745484361882)) (lf 60480320978986) (lf 125353654681700)) (node (node (lf 12953329809) (lf 1144042956669255786) (lf 12953329809) (lf 12953329809)) (node (lf 55531042086981) (lf 114361558171728) (lf 55531042086981) (lf 55531042086981)) (lf 8121147447) (lf 8634103132980131954716)))) (node (node (node (node (lf 1138821) (lf 981879282807144492) (lf 1138821) (lf 1138821)) (node (lf 55528894275589) (lf 666607518621007880) (lf 55528894275589) (lf 55528894275589)) (lf 44535120453641) (lf 3252619)) (node (node (lf 80999653353768227677749252) (lf 8634058110177997701172) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26391299260428) (lf 936849886690279432) (lf 26391299260428) (lf 26391299260428)) (lf 53331750395977) (lf 3162443)) (node (node (lf 14161191059) (lf 102262635135034) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 855765300040679444) (lf 12282388627) (lf 12282388627)) (lf 53332689952801) (lf 100064887242806)) (node (node (lf 18143888236557) (lf 112158239785036) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705591) (lf 7453250307880231714852) (lf 69823216705591) (lf 69823216705591)) (lf 13503584177088541343790) (lf 810733702887145500))) (node (node (node (lf 1409359877) (lf 8634103141776224976940) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 6272586614173472079880) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 129206375243971) (lf 3244303)) (node (node (lf 385031) (lf 837769591081353270) (lf 385031) (lf 385031)) (node (lf 7449468971) (lf 8781541966586139164680) (lf 7449468971) (lf 7449468971)) (lf 131955422757008) (lf 3285391)) (node (node (lf 10537312389) (lf 1144019866924679232) (lf 10537312389) (lf 10537312389)) (node (lf 531458844581576726) (lf 855785094336987158) (lf 531458844581576726) (lf 531458844581576726)) (lf 57731139018789) (lf 125351037042695)) (node (node (lf 2080595991) (lf 1080989262411497556) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 1071947978162110502) (lf 1581121) (lf 1581121)) (lf 9372026984762365821102) (lf 8043645193033766928412))) (node (node (node (lf 13221798021) (lf 8043618184630142189620) (lf 13221798021) (lf 13221798021)) (node (lf 12416491657) (lf 720650714149552136) (lf 12416491657) (lf 12416491657)) (lf 112713566560397) (lf 3293467)) (node (node (lf 1433759) (lf 100062001266742) (lf 1433759) (lf 1433759)) (node (lf 62126769446959) (lf 7453151215494289850380) (lf 62126769446959) (lf 62126769446959)) (lf 1826967) (lf 1026906486276390940)) (node (node (lf 12416458903) (lf 1080969471739166784) (lf 12416458903) (lf 12416458903)) (node (lf 1581241) (lf 7305631313796454940698) (lf 1581241) (lf 1581241)) (lf 15168225446) (lf 139647305891924)) (node (node (lf 1318945) (lf 1080989262411497568) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 7305766433879904206896) (lf 13624713411) (lf 13624713411)) (lf 974947) (lf 1053928081825890332))) (node (node (node (lf 1188989885118226438) (lf 1053941275965325364) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 90068884478223274941366282) (lf 828755799051681800) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7449731143) (lf 3195179)) (node (node (lf 10805715085) (lf 1144014369366933558) (lf 10805715085) (lf 10805715085)) (node (lf 16174817457) (lf 7453223273088327909388) (lf 16174817457) (lf 16174817457)) (lf 120410617757850) (lf 98965106982964)) (node (node (lf 85231410240267290920763402) (lf 1053962166686400584) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1532061) (lf 7305703374689027883040) (lf 1532061) (lf 1532061)) (lf 131407411962027) (lf 131950724448368)) (node (node (lf 2885984291) (lf 5682227753418909384712) (lf 2885984291) (lf 2885984291)) (node (lf 112163408068740) (lf 7674728344649111994430) (lf 112163408068740) (lf 112163408068740)) (lf 991350) (lf 1053928082765594652))))) (node (node (node (node (node (lf 155653) (lf 8412526040109193527340) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 828739306377019400) (lf 15235063971) (lf 15235063971)) (node (lf 12027628456416746422278) (lf 1071961172301643838) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 69826908110910)) (node (node (lf 106507) (lf 8633995059783214399540) (lf 106507) (lf 106507)) (node (lf 8633913991695816810634) (lf 828759097586614280) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 16040730831) (lf 3309873)) (node (node (lf 14026940553) (lf 918836583665827898) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 891813890684928012) (lf 3691421747) (lf 3691421747)) (lf 53332690034719) (lf 98964099989511)) (node (node (lf 120409073885339) (lf 1053967664244621384) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482909) (lf 7305766425083811184672) (lf 1482909) (lf 1482909)) (lf 130857655943338) (lf 774704903452196892))) (node (node (node (lf 1335431) (lf 8633995055385167888428) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 828744803935240200) (lf 15369281699) (lf 15369281699)) (lf 57729796874249) (lf 3211529)) (node (node (lf 112710479093893) (lf 98964100350004) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 7305766411889671651336) (lf 97318390243469) (lf 97318390243469)) (lf 53331750363153) (lf 3244369)) (node (node (lf 14161240211) (lf 1144016568389992506) (lf 14161240211) (lf 14161240211)) (node (lf 3557179428) (lf 7305604289999667413014) (lf 3557179428) (lf 3557179428)) (lf 1859683) (lf 1080966174479351866)) (node (node (lf 15944663597068) (lf 1053954471044661324) (lf 15944663597068) (lf 15944663597068)) (node (lf 140200686117047) (lf 7305676356389798494246) (lf 140200686117047) (lf 140200686117047)) (lf 16175194319) (lf 8412535038512355262492))) (node (node (node (lf 4630618117) (lf 1144008871808794668) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 7453178234893030866952) (lf 1368227) (lf 1368227)) (lf 8634058124478159274122) (lf 3227925)) (node (node (lf 1187979) (lf 864791189650931766) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 5534689831825006821388) (lf 11879702695) (lf 11879702695)) (lf 1794259) (lf 3219847)) (node (node (lf 1252017190627065862) (lf 1026926274868314176) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015642742935) (lf 7305766419586253045782) (lf 105015642742935) (lf 105015642742935)) (lf 125909316706469) (lf 9060679752)) (node (node (lf 6375858207) (lf 131949449314388) (lf 6375858207) (lf 6375858207)) (node (lf 4362469408) (lf 936849888971980842) (lf 4362469408) (lf 4362469408)) (lf 62129454063665) (lf 85767544700956))) (node (node (node (lf 319495) (lf 9371783757939645825076) (lf 319495) (lf 319495)) (node (lf 101166211170440) (lf 7305649318299359805448) (lf 101166211170440) (lf 101166211170440)) (lf 112713499443340) (lf 3277089)) (node (node (lf 1140957193) (lf 1144014369366638646) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 7305586270103599759372) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1794139) (lf 1144000076588236828)) (node (node (lf 1220745) (lf 1053954470104891464) (lf 1220745) (lf 1220745)) (node (lf 34088820228122) (lf 828759098794573850) (lf 34088820228122) (lf 34088820228122)) (lf 66527500738633) (lf 131950455947360)) (node (node (lf 10625756950164884652048) (lf 8855491123045232099428) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 104465953521726) (lf 15235375299) (lf 15235375299)) (lf 679987) (lf 8634058096983858167836)))) (node (node (node (node (lf 286731) (lf 819749698234925100) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 7453115184498247565320) (lf 12013887651) (lf 12013887651)) (node (lf 1468216364241534982) (lf 909835983359918150) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 17114710238)) (node (node (lf 1155211) (lf 1026919677798547508) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 8191147077034557440008) (lf 26941055131685) (lf 26941055131685)) (lf 14966972615) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 1026922976333332538) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 891789699013197836) (lf 3959873587) (lf 3959873587)) (lf 105785658228184424664121374) (lf 100064618414134)) (node (node (lf 6862900449933387776138) (lf 1080992560946430024) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 7674737335355692335136) (lf 35738356244535) (lf 35738356244535)) (lf 69826572574827) (lf 6715425576528734748700))) (node (node (node (lf 1597579) (lf 94566053740588) (lf 1597579) (lf 1597579)) (node (lf 15369347237) (lf 7453160220494521352200) (lf 15369347237) (lf 15369347237)) (lf 58829979607107) (lf 3326217)) (node (node (lf 7527046286980976582794) (lf 1026919679140855860) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 7453367386077380771848) (lf 1433647) (lf 1433647)) (lf 101553901350691461298454544) (lf 3318163)) (node (node (lf 46731190509573) (lf 1080966173204283450) (lf 46731190509573) (lf 46731190509573)) (node (lf 12148170917) (lf 828752501456273430) (lf 12148170917) (lf 12148170917)) (lf 15369789635) (lf 105562444988480)) (node (node (lf 10805813389) (lf 1080983764853276756) (lf 10805813389) (lf 10805813389)) (node (lf 140200551833775) (lf 855775195645329446) (lf 140200551833775) (lf 140200551833775)) (lf 17114718443) (lf 8043618171436002656284))) (node (node (node (lf 11074084997) (lf 819754094670823476) (lf 11074084997) (lf 11074084997)) (node (lf 12416508069) (lf 6493974564656153624584) (lf 12416508069) (lf 12416508069)) (lf 42336231399437) (lf 3277079)) (node (node (lf 1695889) (lf 981884780365283382) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 6124985642184786214924) (lf 12819226795) (lf 12819226795)) (lf 14698569875) (lf 819740903416971292)) (node (node (lf 1237139) (lf 981890279936835648) (lf 1237139) (lf 1237139)) (node (lf 855785096552431766) (lf 7674737329858134196246) (lf 855785096552431766) (lf 855785096552431766)) (lf 15369535652) (lf 112159515148364)) (node (node (lf 14966595743) (lf 8855464095949909688410) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 7453340383171314171946) (lf 106115691389089) (lf 106115691389089)) (lf 62129386946608) (lf 1080949679992668188))) (node (node (node (lf 1368199) (lf 864790092555223092) (lf 1368199) (lf 1368199)) (node (lf 32438747504683) (lf 7010510420318724866056) (lf 32438747504683) (lf 32438747504683)) (lf 5436465223) (lf 3162407)) (node (node (lf 2214731785) (lf 100063611977782) (lf 2214731785) (lf 2214731785)) (node (lf 16174686383) (lf 7305604284502109274124) (lf 16174686383) (lf 16174686383)) (lf 51683154018330) (lf 1026915282369413164)) (node (node (lf 1515681) (lf 6443139144) (lf 1515681) (lf 1515681)) (node (lf 12550824091) (lf 828752502127362080) (lf 12550824091) (lf 12550824091)) (lf 1925227) (lf 1053967666459263076)) (node (node (lf 10805813393) (lf 9372026978707803340900) (lf 10805813393) (lf 10805813393)) (node (lf 46734412161093) (lf 936857586492899398) (lf 46734412161093) (lf 46734412161093)) (lf 1728691) (lf 1053928081825988636)))) (node (node (node (node (lf 548899) (lf 864785694508711980) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 8781280757807751200776) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729259987013) (lf 1071978764487688286) (lf 57729259987013) (lf 57729259987013)) (lf 3187075)) (node (node (lf 1155085) (lf 1144013269855010868) (lf 1155085) (lf 1155085)) (node (lf 26391299309604) (lf 882806691161735176) (lf 26391299309604) (lf 26391299309604)) (lf 62127843434573) (lf 3260743)) (node (node (lf 1812127763) (lf 1144016568389795898) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 747678908983590932) (lf 12148170899) (lf 12148170899)) (lf 17114587343) (lf 100064618610742)) (node (node (lf 8043618172539877081226) (lf 139646433427528) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356211759) (lf 7305658340891777351716) (lf 35738356211759) (lf 35738356211759)) (lf 13503584177088541573166) (lf 810733701276532764))) (node (node (node (lf 7158066364012550996100) (lf 9371927868729675431980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 5903651732698609958920) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 120410416455883) (lf 3293453)) (node (node (lf 647185) (lf 9371999930721760002100) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 7674737322161552801800) (lf 7449485359) (lf 7449485359)) (lf 114912791199888) (lf 3162479)) (node (node (lf 10182981046450943836164) (lf 1026926274868215872) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 7305676347593705472022) (lf 1499191) (lf 1499191)) (lf 1859747) (lf 9060384840)) (node (node (lf 2214846487) (lf 8053850196) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588751483038) (lf 891803992664358950) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 140203773485231) (lf 9371783744745506291740))) (node (node (node (lf 13221601413) (lf 9371765743541136310324) (lf 13221601413) (lf 13221601413)) (node (lf 12416508041) (lf 7305631303900850290696) (lf 12416508041) (lf 12416508041)) (lf 43985633050636) (lf 3195163)) (node (node (lf 1302663) (lf 100063611781174) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 7010429357724455305228) (lf 16040583343) (lf 16040583343)) (lf 5704810516) (lf 85770967351324)) (node (node (lf 10134659209) (lf 1026926276210622528) (lf 10134659209) (lf 10134659209)) (node (lf 1515703) (lf 1071939182069088278) (lf 1515703) (lf 1515703)) (lf 16040648871) (lf 8053751815)) (node (node (lf 12819095703) (lf 1080983765390327898) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 891806191687614506) (lf 5033730115) (lf 5033730115)) (lf 132507124760752) (lf 8633995046589074866204))) (node (node (node (lf 9740205138888510980100) (lf 981883680853655604) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 8191102041038283653128) (lf 58827831894059) (lf 58827831894059)) (lf 6375989323) (lf 3309863)) (node (node (lf 5436088337) (lf 9371972910223507357750) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 7305631306099873546252) (lf 132504104607917) (lf 132504104607917)) (lf 122060489244874) (lf 98965106786356)) (node (node (lf 50031738724379) (lf 8053751880) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581243) (lf 747685506053357600) (lf 1581243) (lf 1581243)) (lf 60480320782378) (lf 1080992562758418538)) (node (node (lf 864779649745649808) (lf 1144046255204139120) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311491) (lf 122058139566174) (lf 125907840311491) (lf 125907840311491)) (lf 8523800631) (lf 8855464061865049227292)))) (node (node (node (node (lf 1204357) (lf 1026915279751938092) (lf 1204357) (lf 1204357)) (node (lf 10773132750418740527108) (lf 5682272789415183171592) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 57729259986953) (lf 3260675)) (node (node (lf 81000833945388945089052676) (lf 981883682867068980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 999900281473581064) (lf 97318390292645) (lf 97318390292645)) (lf 62127843418185) (lf 3195211)) (node (node (lf 10403111059) (lf 1144016568389894202) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 7305793440084505690132) (lf 12550824099) (lf 12550824099)) (lf 6510329936) (lf 1144014370239397942)) (node (node (lf 15944730714125) (lf 1144026463994544204) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251522628260181950494) (lf 7010555471708161441828) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 16175194347) (lf 9371756723147742019612))) (node (node (node (lf 2483101701) (lf 1026915281094344748) (lf 2483101701) (lf 2483101701)) (node (lf 1324083581831888902) (lf 6493947543058389352456) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 129207314784459) (lf 3260687)) (node (node (lf 385055) (lf 837769591886659638) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 7674755336560062316552) (lf 4228243495) (lf 4228243495)) (lf 1728595) (lf 3309935)) (node (node (lf 12147925125) (lf 918839882737614912) (lf 12147925125) (lf 12147925125)) (node (lf 531454995955236886) (lf 882806692101259286) (lf 531454995955236886) (lf 531454995955236886)) (lf 57181383442500) (lf 125351037042699)) (node (node (lf 4228112411) (lf 125352379449428) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 828759099868315690) (lf 35738356162593) (lf 35738356162593)) (lf 1974385) (lf 8412580074508629049372))) (node (node (node (lf 7231862348606289805445) (lf 837768493180338228) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589961) (lf 6272631650169745866760) (lf 12416589961) (lf 12416589961)) (lf 114912724033677) (lf 3326235)) (node (node (lf 1695903) (lf 1026920777310175286) (lf 1695903) (lf 1695903)) (node (lf 35737416605713) (lf 7674512144379207122956) (lf 35737416605713) (lf 35737416605713)) (lf 1630359) (lf 85769960259591)) (node (node (lf 1319063) (lf 1144019866925072448) (lf 1319063) (lf 1319063)) (node (lf 1531963) (lf 720660609754202138) (lf 1531963) (lf 1531963)) (lf 15973531814) (lf 1026940571136852058)) (node (node (lf 53330676293663) (lf 125352379449440) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161584323) (lf 7453340386469849055280) (lf 14161584323) (lf 14161584323)) (lf 974931) (lf 1080949679992766492))) (node (node (node (lf 9731907717) (lf 1080962874132201524) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532267569981440010) (lf 7010528434717234380808) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 7449862223) (lf 3244331)) (node (node (lf 11879456909) (lf 864793387868880954) (lf 11879456909) (lf 11879456909)) (node (lf 16174686353) (lf 828755799320117260) (lf 16174686353) (lf 16174686353)) (lf 999919527894007962) (lf 1026919680415924276)) (node (node (lf 85232590831888008332066826) (lf 1080983764853276744) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581237) (lf 792721502327144480) (lf 1581237) (lf 1581237)) (lf 131407411765419) (lf 139647305891960)) (node (node (lf 2886000675) (lf 5903588682303826657288) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 882809987549134910) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 991336) (lf 9371999917527620468764))))) (node (node (node (node (node (lf 286725) (lf 8633886968994110799916) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 7010393326728413020168) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 7453376426261984362564) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 69826907979838)) (node (node (lf 221195) (lf 918833288083767348) (lf 221195) (lf 221195)) (node (lf 8633913990596238000266) (lf 7010555456314998652936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 13893198023) (lf 3162431)) (node (node (lf 11879587985) (lf 102260219117626) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 101164465848332) (lf 3959857203) (lf 3959857203)) (lf 69825498701903) (lf 98964099989515)) (node (node (lf 120407194820755) (lf 1080989262411497544) (lf 120407194820755) (lf 120407194820755)) (node (lf 1417373) (lf 855771897110446112) (lf 1417373) (lf 1417373)) (lf 129207784521898) (lf 8412490002516081475612))) (node (node (node (lf 1597575) (lf 918828890037256236) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 7010438362724686807048) (lf 125905692565667) (lf 125905692565667)) (lf 1663051) (lf 3227913)) (node (node (lf 6346382602072256233604) (lf 1144013269855109172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686285) (lf 7453340364479616499720) (lf 11879686285) (lf 11879686285)) (lf 62128917192721) (lf 3293521)) (node (node (lf 7748434236364146507923) (lf 1026922977675739194) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557179412) (lf 828750302432985110) (lf 3557179412) (lf 3557179412)) (lf 7181475939) (lf 102262634921991)) (node (node (lf 17594132365324) (lf 1080976068808933452) (lf 17594132365324) (lf 17594132365324)) (node (lf 140200686117039) (lf 882806693175001126) (lf 140200686117039) (lf 140200686117039)) (lf 16175194287) (lf 819740902141902876))) (node (node (node (lf 2483200005) (lf 819754093060210740) (lf 2483200005) (lf 2483200005)) (node (lf 1433767) (lf 693629116385280008) (lf 1433767) (lf 1433767)) (lf 1679437) (lf 3162391)) (node (node (lf 1187975) (lf 8412580088802280210486) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 5682263784414951669772) (lf 12819243183) (lf 12819243183)) (lf 1728707) (lf 9060483083)) (node (node (lf 1252030384766599174) (lf 1053947873035190336) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 855785096552530086) (lf 855766399552307222) (lf 855785096552530086) (lf 855785096552530086)) (lf 15369781444) (lf 9329115208)) (node (node (lf 10805829787) (lf 139646433427540) (lf 10805829787) (lf 10805829787)) (node (lf 12953575609) (lf 101166479114282) (lf 12953575609) (lf 12953575609)) (lf 62129789796432) (lf 981870486714122268))) (node (node (node (lf 581639) (lf 864790089333997620) (lf 581639) (lf 581639)) (node (lf 101166882275464) (lf 8191093033839028895752) (lf 101166882275464) (lf 101166882275464)) (lf 114362968211596) (lf 3195173)) (node (node (lf 2214731789) (lf 981884782378696758) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333678096) (lf 675616916899020812) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 52232909840411) (lf 94567328710700)) (node (node (lf 1515669) (lf 1080976068271767624) (lf 1515669) (lf 1515669)) (node (lf 32438948806682) (lf 7010555466210603302938) (lf 32438948806682) (lf 32438948806682)) (lf 66528037642313) (lf 9060679776)) (node (node (lf 10625756967207516225552) (lf 1053967665184194660) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8338874188302428700867) (lf 891820490707484740) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 64877763379250) (lf 981870488727535644)))) (node (node (node (node (lf 548875) (lf 837764095133827116) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 7674476113383164837896) (lf 15235113123) (lf 15235113123)) (node (lf 1630403) (lf 999907975907491910) (lf 1630403) (lf 1630403)) (lf 17114710206)) (node (node (lf 1269899) (lf 1053941275965423668) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 792708308187611144) (lf 26941055131661) (lf 26941055131661)) (lf 16040714439) (lf 3162439)) (node (node (lf 1204243) (lf 1053944574500208698) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 828747003763834900) (lf 12282405043) (lf 12282405043)) (lf 12913288357382577569822) (lf 100064886849590)) (node (node (lf 8043492070650799079562) (lf 128650914381896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244527) (lf 891800694129475616) (lf 35738356244527) (lf 35738356244527)) (lf 62129856929871) (lf 810733699665920028))) (node (node (node (lf 1335443) (lf 1144008871808499756) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 7674521149379438624776) (lf 12148056197) (lf 12148056197)) (lf 99739700883462732043010058) (lf 3178765)) (node (node (lf 7527046286980775231620) (lf 9371972909123995729972) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 7674728314962298044424) (lf 3288719403) (lf 3288719403)) (lf 132505178595533) (lf 3342687)) (node (node (lf 46732801187861) (lf 1144016568390189114) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170901) (lf 7305649325995941199894) (lf 12148170901) (lf 12148170901)) (lf 15369789603) (lf 105562176749632)) (node (node (lf 720662262378037388) (lf 119854821228628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7084410014100092207262) (lf 882796793409601574) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16040943823) (lf 8412553052910864777244))) (node (node (node (lf 13221568645) (lf 8412535051706494795828) (lf 13221568645) (lf 13221568645)) (node (lf 11208532105) (lf 828750301493461000) (lf 11208532105) (lf 11208532105)) (lf 43985633099844) (lf 3293463)) (node (node (lf 1302667) (lf 100062001168438) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 6272559594774731063308) (lf 16040452267) (lf 16040452267)) (lf 5704925252) (lf 864776899690758172)) (node (node (lf 12282224791) (lf 105561170116672) (lf 12282224791) (lf 12282224791)) (node (lf 12416639157) (lf 891795196571336726) (lf 12416639157) (lf 12416639157)) (lf 16040878279) (lf 119856096297044)) (node (node (lf 10671579287) (lf 1026940569861783642) (lf 10671579287) (lf 10671579287)) (node (lf 12953460897) (lf 7674701312056231444522) (lf 12953460897) (lf 12953460897)) (lf 132507191877809) (lf 85769960620060))) (node (node (node (lf 1630343) (lf 9371810779537410097204) (lf 1630343) (lf 1630343)) (node (lf 58827026571307) (lf 7231871349203642138632) (lf 58827026571307) (lf 58827026571307)) (lf 6376005711) (lf 3211559)) (node (node (lf 3288473609) (lf 1144014369366736950) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 6493974566855176880140) (lf 12953460909) (lf 12953460909)) (lf 50033282596890) (lf 94566053412871)) (node (node (lf 1515657) (lf 125351037141064) (lf 1515657) (lf 1515657)) (node (lf 12550758555) (lf 7305649331493499338784) (lf 12550758555) (lf 12550758555)) (lf 61030076604459) (lf 1080989264223535204)) (node (node (lf 12953329821) (lf 1144039658134372452) (lf 12953329821) (lf 12953329821)) (node (lf 55530505183301) (lf 108864000032838) (lf 55530505183301) (lf 55530505183301)) (lf 15168323762) (lf 85769960816668)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918828887084433452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 7231790284410349322248) (lf 29140078338053) (lf 29140078338053)) (lf 40136939708425) (lf 3195139)) (node (node (lf 42333143932933) (lf 981883681256456244) (lf 42333143932933) (lf 42333143932933)) (node (lf 26391299309580) (lf 891813890416492552) (lf 26391299309580) (lf 26391299309580)) (lf 53331750412361) (lf 3293511)) (node (node (lf 10403094675) (lf 918836586618650682) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 855785094202769428) (lf 12550856883) (lf 12550856883)) (lf 17114587295) (lf 1026920779927552054)) (node (node (lf 1286173) (lf 1053954470104957004) (lf 1286173) (lf 1286173)) (node (lf 69823350956087) (lf 828755800930730020) (lf 69823350956087) (lf 69823350956087)) (lf 13503521126143666798638) (lf 8412526031313100505116))) (node (node (node (lf 1089541) (lf 1053936877919010860) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 6051225685288554807304) (lf 1368103) (lf 1368103)) (lf 129206509478091) (lf 3162383)) (node (node (lf 253963) (lf 1080962874669400116) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 8191246156226359771144) (lf 3154468903) (lf 3154468903)) (lf 1080978823360118928) (lf 3211631)) (node (node (lf 10537312403) (lf 1080969471201968192) (lf 10537312403) (lf 10537312403)) (node (lf 34638307581975) (lf 7010555464011580047382) (lf 34638307581975) (lf 34638307581975)) (lf 15772442819) (lf 9328820296)) (node (node (lf 4228128799) (lf 139646433230932) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588483047582) (lf 8781541983078813581350) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 17114718415) (lf 864776895194464284))) (node (node (node (lf 11074183301) (lf 837768491569725492) (lf 11074183301) (lf 11074183301)) (node (lf 12416589989) (lf 7453205256490795139080) (lf 12416589989) (lf 12416589989)) (lf 114912724082885) (lf 3244315)) (node (node (lf 1433735) (lf 1144014369366540342) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 7231790286609372577804) (lf 1450033) (lf 1450033)) (lf 1728711) (lf 85771235786780)) (node (node (lf 1237141) (lf 9371972915721065496640) (lf 1237141) (lf 1237141)) (node (lf 12953526453) (lf 828750302701420570) (lf 12953526453) (lf 12953526453)) (lf 15973761222) (lf 8053751819)) (node (node (lf 14966579351) (lf 1144034160576233562) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 8781541985277836836906) (lf 5033746499) (lf 5033746499)) (lf 132507124760752) (lf 85768350105628))) (node (node (node (lf 9740205138888510980100) (lf 98962489540660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831861283) (lf 747672311913824264) (lf 58827831861283) (lf 58827831861283)) (lf 7449731147) (lf 3326247)) (node (node (lf 5436219409) (lf 1053942376416755766) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 720652913172807692) (lf 132503030833297) (lf 132503030833297)) (lf 122060489244826) (lf 98965375221812)) (node (node (lf 50031738740763) (lf 119853210615880) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532085) (lf 7305676353091263610912) (lf 1532085) (lf 1532085)) (lf 58830449360938) (lf 128652189565034)) (node (node (lf 1335331) (lf 5460866824533992112136) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 130854232637544) (lf 125907840311429) (lf 125907840311429)) (lf 8121139304) (lf 1026906485001322524)))) (node (node (node (node (lf 1335429) (lf 1080958476085690412) (lf 1335429) (lf 1335429)) (node (lf 10773348923200854310916) (lf 5903633718300100444168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 57729796874309) (lf 3293443)) (node (node (lf 81000834017446539126980612) (lf 1026919677798645812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 101164197412872) (lf 97318390292621) (lf 97318390292621)) (lf 62128917192781) (lf 3244363)) (node (node (lf 12013723795) (lf 981886981401952314) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 882786897804951572) (lf 12550824083) (lf 12550824083)) (lf 6510329888) (lf 102263910105146)) (node (node (lf 18143888187405) (lf 112158239883340) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117051) (lf 7453277329477995986980) (lf 140200686117051) (lf 140200686117051)) (lf 140203907735787) (lf 7084369465202851627036))) (node (node (node (lf 4630585349) (lf 1053936878858616876) (lf 4630585349) (lf 4630585349)) (node (lf 1324087980348203014) (lf 828747002958528520) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 8043708269824413548682) (lf 3293455)) (node (node (lf 647199) (lf 8412553067204515938358) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 909801898499457032) (lf 7449468967) (lf 7449468967)) (lf 6107603027) (lf 3342703)) (node (node (lf 810733704834072708) (lf 918839885153534016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091751) (lf 891813891356016662) (lf 105015777091751) (lf 105015777091751)) (lf 57181383442468) (lf 125353654517832)) (node (node (lf 6375596059) (lf 1144039658134208596) (lf 6375596059) (lf 6375596059)) (node (lf 4362584112) (lf 7010555475006696325162) (lf 4362584112) (lf 4362584112)) (lf 62129856913489) (lf 864776898415689756))) (node (node (node (lf 1105927) (lf 8412553066105004310580) (lf 1105927) (lf 1105927)) (node (lf 828759099600830600) (lf 6493992579054663139336) (lf 828759099600830600) (lf 828759099600830600)) (lf 114362968260804) (lf 3178785)) (node (node (lf 1695919) (lf 1053942375477051446) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 8191020978444014092300) (lf 62126769446957) (lf 62126769446957)) (lf 14967005383) (lf 85770967646236)) (node (node (lf 12416376969) (lf 112155823800392) (lf 12416376969) (lf 12416376969)) (node (lf 34638576050203) (lf 828752501724708890) (lf 34638576050203) (lf 34638576050203)) (lf 130857051930790) (lf 119856096542810)) (node (node (lf 53330676293661) (lf 128650914381920) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 882809992917844030) (lf 15235326147) (lf 15235326147)) (lf 974899) (lf 85769960718364))) (node (node (node (lf 1122437) (lf 98964100153396) (lf 1122437) (lf 1122437)) (node (lf 129204361715875) (lf 7305676339897124077576) (lf 129204361715875) (lf 129204361715875)) (lf 14027448523) (lf 3309867)) (node (node (lf 14026940557) (lf 864793388674187322) (lf 14026940557) (lf 14026940557)) (node (lf 132504104607889) (lf 7010528436916257636364) (lf 132504104607889) (lf 132504104607889)) (lf 1826911) (lf 1053941277911760948)) (node (node (lf 85232590957989897410068490) (lf 119854821228616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581229) (lf 855785095008075808) (lf 1581229) (lf 1581229)) (lf 129207851638955) (lf 6641602571436743295004)) (node (node (lf 11208532131) (lf 6124949611188743929864) (lf 11208532131) (lf 11208532131)) (node (lf 125357547602052) (lf 7674737351848366751806) (lf 125357547602052) (lf 125357547602052)) (lf 2089087) (lf 1080949680529866780))))) (node (node (node (node (node (lf 548869) (lf 810742498980167724) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 7231754255613330292744) (lf 12013854883) (lf 12013854883)) (node (lf 1468213065706651654) (lf 8781541999571487998020) (lf 1468213065706651654) (lf 1468213065706651654)) (lf 69826371108926)) (node (node (lf 352267) (lf 981883680853753908) (lf 352267) (lf 352267)) (node (lf 8633913991695749628042) (lf 7231916385199915925512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14966972619) (lf 3244351)) (node (node (lf 14027071633) (lf 981886979388538938) (lf 14027071633) (lf 14027071633)) (node (lf 3557187619) (lf 7231979437793722482700) (lf 3557187619) (lf 3557187619)) (lf 69825498701855) (lf 98965375615028)) (node (node (lf 120409073901723) (lf 125352379449416) (lf 120409073901723) (lf 120409073901723)) (node (lf 864793395117523100) (lf 7305793446681575456800) (lf 864793395117523100) (lf 864793395117523100)) (lf 1071985919098699946) (lf 8633850931400998748188))) (node (node (node (lf 1204363) (lf 1026915279752036396) (lf 1204363) (lf 1204363)) (node (lf 12148121765) (lf 7231799291609604079624) (lf 12148121765) (lf 12148121765)) (lf 58829979623499) (lf 3260681)) (node (node (lf 7526974222789667537028) (lf 8634103146174271488052) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11611185293) (lf 855758702970912776) (lf 11611185293) (lf 11611185293)) (lf 101553310987325458780586000) (lf 3342673)) (node (node (lf 1220629) (lf 9371972912422530613306) (lf 1220629) (lf 1220629)) (node (lf 29140413874196) (lf 7305631311597431685142) (lf 29140413874196) (lf 29140413874196)) (lf 1876195) (lf 102262634921995)) (node (node (lf 10805813403) (lf 1144026463994839116) (lf 10805813403) (lf 10805813403)) (node (lf 140200686117023) (lf 101166210678822) (lf 140200686117023) (lf 140200686117023)) (lf 140203907735759) (lf 9371765730346996776988))) (node (node (node (lf 4630683653) (lf 819754093865517108) (lf 4630683653) (lf 4630683653)) (node (lf 1499303) (lf 6125039683181291503624) (lf 1499303) (lf 1499303)) (lf 44535388921925) (lf 3211543)) (node (node (lf 1302673) (lf 864791192066850870) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 5903624713299868942348) (lf 16040468655) (lf 16040468655)) (lf 1728659) (lf 125353654517767)) (node (node (lf 1252030385236402182) (lf 105561170018368) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 855785096552530070) (lf 7305793441184017317910) (lf 855785096552530070) (lf 855785096552530070)) (lf 15369781412) (lf 139647037456456)) (node (node (lf 10805829783) (lf 119854821277786) (lf 10805829783) (lf 10805829783)) (node (lf 12953575585) (lf 7231979454286396899370) (lf 12953575585) (lf 12953575585)) (lf 62129789796400) (lf 85768350007324))) (node (node (node (lf 1122439) (lf 864790090139303988) (lf 1122439) (lf 1122439)) (node (lf 101166882259080) (lf 8781388844198808289288) (lf 101166882259080) (lf 101166882259080)) (lf 1695823) (lf 3227941)) (node (node (lf 3288473613) (lf 9371927874227233570870) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 828747003226963980) (lf 132503030849709) (lf 132503030849709)) (lf 51683154083914) (lf 94563637493771)) (node (node (lf 12416458889) (lf 112158239719496) (lf 12416458889) (lf 12416458889)) (node (lf 12819325099) (lf 891813891624452122) (lf 12819325099) (lf 12819325099)) (lf 1621357445551784008) (lf 9329115232)) (node (node (lf 10805829789) (lf 9371999957110039068772) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 936856486981271620) (lf 1613893) (lf 1613893)) (lf 1859795) (lf 9371927859933582409756)))) (node (node (node (node (lf 286739) (lf 837764096744439852) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 8190984947447971807240) (lf 1351717) (lf 1351717)) (node (lf 1695943) (lf 1071965570348154950) (lf 1695943) (lf 1695943)) (lf 17114579134)) (node (node (lf 1400971) (lf 1080962874132299828) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 8781442887394336833544) (lf 24741897609229) (lf 24741897609229)) (lf 16040845519) (lf 3211591)) (node (node (lf 1543675923) (lf 1080966172667084858) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 7010456383720266088468) (lf 12550840499) (lf 12550840499)) (lf 17114587355) (lf 100064886947894)) (node (node (lf 8043618172539944263818) (lf 131949449314376) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244511) (lf 936836690403262496) (lf 35738356244511) (lf 35738356244511)) (lf 62129856929839) (lf 7527082315773431414812))) (node (node (node (lf 1597587) (lf 8634058105779951190060) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 8191029983444245594120) (lf 15369412773) (lf 15369412773)) (lf 99740291179273090748661770) (lf 3195149)) (node (node (lf 253969) (lf 8855491096656953032756) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 882780300735184904) (lf 3288719399) (lf 3288719399)) (lf 132505178579089) (lf 3309929)) (node (node (lf 46732801122309) (lf 105558754000960) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148056213) (lf 7305658333195195957270) (lf 12148056213) (lf 12148056213)) (lf 1925347) (lf 1026926277485690944)) (node (node (lf 1302559) (lf 1144034160575987796) (lf 1302559) (lf 1302559)) (node (lf 9371810785588751548590) (lf 7453376409769309945894) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16040943791) (lf 8855274910680699322396))) (node (node (node (lf 10000375941) (lf 8855256909476329340980) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 7010483398720960593928) (lf 12416589991) (lf 12416589991)) (lf 43985633099788) (lf 3326231)) (node (node (lf 1433739) (lf 1026920777310076982) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 6493920523659648335884) (lf 12819226791) (lf 12819226791)) (lf 5704925204) (lf 85770967253020)) (node (node (lf 1302679) (lf 1144019866924875840) (lf 1302679) (lf 1302679)) (node (lf 12953526455) (lf 936831192845123606) (lf 12953526455) (lf 12953526455)) (lf 16040878247) (lf 125351037141003)) (node (node (lf 12819095707) (lf 9371972930014716657754) (lf 12819095707) (lf 12819095707)) (node (lf 869299194036617376) (lf 855777394668585002) (lf 869299194036617376) (lf 869299194036617376)) (lf 16175186128) (lf 1144000075715379228))) (node (node (node (lf 1122313) (lf 918833285130944564) (lf 1122313) (lf 1122313)) (node (lf 32438613270563) (lf 7305658325498614562824) (lf 32438613270563) (lf 32438613270563)) (lf 7449747535) (lf 3227943)) (node (node (lf 5435957257) (lf 8855464076158700388406) (lf 5435957257) (lf 5435957257)) (node (lf 16174686381) (lf 828750301761896460) (lf 16174686381) (lf 16174686381)) (lf 122610245066955) (lf 94567329103916)) (node (node (lf 828750302433935496) (lf 128649974677576) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911211163) (lf 738678306798600224) (lf 105015911211163) (lf 105015911211163)) (lf 60480320979018) (lf 125352379449351)) (node (node (lf 106113677893777) (lf 1080992561483350122) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042054213) (lf 111063023288394) (lf 55531042054213) (lf 55531042054213)) (lf 8523817079) (lf 1144000075715575836)))) (node (node (node (node (lf 1106053) (lf 94563637723180) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 7305577260705321746440) (lf 55528894341157) (lf 55528894341157)) (lf 57729796874311) (lf 3227907)) (node (node (lf 42334217805837) (lf 8412697181293080428596) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741830492172) (lf 909828288926007304) (lf 24741830492172) (lf 24741830492172)) (lf 62127843434569) (lf 3342663)) (node (node (lf 12013707411) (lf 1026922976333430842) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 7231979442191768993812) (lf 12282388643) (lf 12282388643)) (lf 1144036915530023070) (lf 1080963975456096310)) (node (node (lf 18143888236565) (lf 1080976068271833164) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956063) (lf 7010528450110397169700) (lf 69823350956063) (lf 69823350956063)) (lf 110621361578709332567638062) (lf 8633886960198017777692))) (node (node (node (lf 872488965) (lf 94566053838892) (lf 872488965) (lf 872488965)) (node (lf 30239724199971) (lf 6125012661583527231496) (lf 30239724199971) (lf 30239724199971)) (lf 120410282221763) (lf 3211535)) (node (node (lf 385035) (lf 1144013269855305780) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 891787499989942280) (lf 4228243499) (lf 4228243499)) (lf 131955422773392) (lf 3260783)) (node (node (lf 12147925139) (lf 105561169920064) (lf 12147925139) (lf 12147925139)) (node (lf 531458844581576742) (lf 7305703369191469744150) (lf 531458844581576742) (lf 531458844581576742)) (lf 1876069) (lf 119856096297032)) (node (node (lf 6375612447) (lf 1053967664244621396) (lf 6375612447) (lf 6375612447)) (node (lf 9371806279240076607646) (lf 999890383721447462) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 17114718383) (lf 864776895999770652))) (node (node (node (lf 13221666949) (lf 837768492375031860) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 7674566185375712411656) (lf 11879620745) (lf 11879620745)) (lf 114912724082829) (lf 3277083)) (node (node (lf 1695879) (lf 918834387595395126) (lf 1695879) (lf 1695879)) (node (lf 35737416622125) (lf 7305577262904345001996) (lf 35737416622125) (lf 35737416622125)) (lf 1827015) (lf 85770967449628)) (node (node (lf 10805764233) (lf 1053947873974894656) (lf 10805764233) (lf 10805764233)) (node (lf 1515701) (lf 7010483408616565243930) (lf 1515701) (lf 1515701)) (lf 15973761190) (lf 9329115220)) (node (node (lf 14966841503) (lf 1053967664244621408) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 7231979457584931782704) (lf 13356277955) (lf 13356277955)) (lf 16174940336) (lf 1026906483659014172))) (node (node (node (lf 1188989884648439812) (lf 1026919677798449204) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 90067113590792198824411146) (lf 6494019600652427411464) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6375989319) (lf 3162411)) (node (node (lf 9731940489) (lf 1080963974181027894) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 7010501415318493364236) (lf 12953460881) (lf 12953460881)) (lf 122060489179290) (lf 981883684142137396)) (node (node (lf 50031738707987) (lf 1026940568519524424) (lf 50031738707987) (lf 50031738707987)) (node (lf 1532077) (lf 765699904562872352) (lf 1532077) (lf 1532077)) (lf 131407411962059) (lf 131950456012912)) (node (node (lf 2617548835) (lf 5534653800828964536328) (lf 2617548835) (lf 2617548835)) (node (lf 125358017388738) (lf 7305793463174249873470) (lf 125358017388738) (lf 125358017388738)) (lf 8121139304) (lf 9371972895929856196636)))) (node (node (node (node (lf 1597573) (lf 94566053642284) (lf 1597573) (lf 1597573)) (node (lf 10773348927599370608644) (lf 6124994647185017716744) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 44535120437257) (lf 3318163)) (node (node (lf 81000834017453136398098442) (lf 1053941275965521972) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11611234469) (lf 1071957875511640072) (lf 11611234469) (lf 11611234469)) (lf 62127843418129) (lf 3342667)) (node (node (lf 14161207443) (lf 1026922976333529146) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 891794097059708948) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 53332622835744) (lf 102263641866298)) (node (node (lf 17594132414484) (lf 8634103159368411021388) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115691372719) (lf 909828290805055524) (lf 106115691372719) (lf 106115691372719)) (lf 132507192090799) (lf 819740898920677404))) (node (node (node (lf 1409392645) (lf 9371999926323713490988) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 7010456377123196321800) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 8634004080183119200394) (lf 3326223)) (node (node (lf 647215) (lf 837769594302578742) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 936823496263729160) (lf 7449600047) (lf 7449600047)) (lf 5704933443) (lf 3252619)) (node (node (lf 1237015) (lf 981890277923520576) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 101165136936982) (lf 105015777091735) (lf 105015777091735)) (lf 55531914428452) (lf 128652189450312)) (node (node (lf 4228112407) (lf 128650914381908) (lf 4228112407) (lf 4228112407)) (node (lf 4362584096) (lf 855785095679164458) (lf 4362584096) (lf 4362584096)) (lf 62129856913457) (lf 9371810766343270563868))) (node (node (node (lf 73735) (lf 8855274923874838855732) (lf 73735) (lf 73735)) (node (lf 101166882275492) (lf 828752500516749320) (lf 101166882275492) (lf 101166882275492)) (lf 936861435992506508) (lf 3211553)) (node (node (lf 7600842271574581133446) (lf 1080963973643927606) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446929) (lf 666609717644263436) (lf 62126769446929) (lf 62126769446929)) (lf 14966907031) (lf 85769960259595)) (node (node (lf 1515671) (lf 981896874993221704) (lf 1515671) (lf 1515671)) (node (lf 34088820293674) (lf 7305658335394219212826) (lf 34088820293674) (lf 34088820293674)) (lf 66528037642341) (lf 1144034161448697946)) (node (node (lf 53330676293649) (lf 131949449314400) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 936853188446388286) (lf 13624729795) (lf 13624729795)) (lf 811091) (lf 1144000075715477532))) (node (node (node (lf 1187977) (lf 918833285667848244) (lf 1187977) (lf 1187977)) (node (lf 6862972516324592599178) (lf 7453250292487068925960) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14027448519) (lf 3178801)) (node (node (lf 10805715081) (lf 8412580091001303466042) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497320592) (lf 7010555458514021908492) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 53332690034767) (lf 1053941278180196404)) (node (node (lf 87421711769747) (lf 125351037239368) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581213) (lf 891813892027105312) (lf 1581213) (lf 1581213)) (lf 130857656139978) (lf 774704902646890524)) (node (node (lf 11476967587) (lf 6272523563778688778248) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 891817186803892286) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69826438225983) (lf 1144000075715772444))))))
set_option maxRecDepth 524288 in
private def p22316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf741ed85ec8cf733fc63a8c808ccf199c33d4ccd8ce230dc0a041ab80a206ac6814ccb83560292662c23d192e100a30fc0830c3d31be0318c6e990f018c643466b81ca19aa661c0891999184e0328612990706cc6414c7788da31da648c2b1192132fe0448cc28a1b11ec2864cb98576334a649c4731925322e0d98cfa8d8701b467a46c18366331235fc1b319711af62358cca8d770ad4645407780be01da039c05f00e505e60428178813b020c04e4279810e09e20bdc08502f505f6042817c880f0194203409981060262217c089085d100e032840288170194205440980ca102211fc063047d08f6031823c828701840a1414580c205120a3c061028d05060308140885b0224216409b8106026a04fc083013d1ae624e844c84f7021c13d4431811210c230bc6bf0c2d199e35f86668c871afc32146b38d8232fa358c6c10d651a6636086988d171a2c35e46af8d161ac2356c68b0d591a9e34586a68d571aac35d46a98d561aba334c6ab0cd1199635c86a88cc71ae433146158d86185230dc6c30cc9005630d80148c2f185c00a46158c2a0052038c0eb00be01c2636c06318d932060898061190132be0d88d04988f023c62344b9811e12e2622c08f18890a7e047829e887b024421e40ad811602b2054c08b015110fe048843e850f023c143427f811e09fa140c08f05010a0e0478282984b023c6124285811e0a12053c08b014d029604580a48157022c055418d811a06320c5c08d03150646046819080e332bc0384d05810a04440cb8178993703b464d4d0381f2022c15380a49a030ac407883bb05c132b60dd8063066a32b2322c6c10c8a331267fc05f00e11a1e324868699fb145c34fc4c309f119ce345869e8ca31b04328461d802a18743394cfb821e050267cc08d03a233c231dc149024908ee031823a818318ec0604cf780c60cd46434cf5821233ce23f80de99e30424677c48101bd187e30f809c85d30ba406f4ced85d6037a675c5c1095133a61dd81e099cf021c64e4ce58d1a1882671c6530d1d33861a9834499bf13f4270467d8cfa0792661c3d51985321e64380c098db0ad46364cdd821218d266dc68f0d371b0c34d4635811e0b0406f44418122110203ac05f018218d4360862100ea001463742f585ea037a66cc343076d110e048844299af01ac16180de99a706ec0428cd299ab0cd411c4cd38226334619a8c9c999f189433d4ccd81da11c4660440588d2017c1ea84049997017c202c41908091a8635084a88c7f18fc060450d8bfe1432664c5ff0735331e06086350d82188403a4cc580be050a661c56d0861330620d805f0c3132fe31a80c098df31bc11d4cbb80be32ea65ec6250d0101e602f8078997700ec0384cb981d60abc11c4cb780be31a265ac05f007a10840394c9187760b9263bc519095508e602f8c910d5619cc11c800f000a31da648c05f0c5219346484c87990e08f2344c6b90d1132ce324865498fb00540608c7d0c291a5e34586968c3f187c06046378c6e0302658c2c70b9d32be64f81e0995b044c0a04277810e09da64ac391077919f632486608c6719f435586328547022c07d82a319291876355861c8c7b18f40604cab860a0c92654c30b07320d82653c30506c1329624180de81ef123c28b404981ee0122651c305064519de360867699430ee4172466f8d7e19ba64fc6610c4b1afc3124c9b80c6326a64ec0611911326e01c80708c5f1b0c3174c6b98d60b8a64ac0510149322e043806303f6325413c866d0cf31b0c33c4c87991619ba348c063192919ae0d881990182026c30fc6350d8218b2024c08b00920292309c66b0ce6184c30f86210d2a321a31cc6390181186606086350c72184c30c86210d22321e643807499331afc3484c978ce61aac34a4c9583f608ea649c3d50815324603880030281323e0488c8d88fa037a644cc890181192635f864899171afc31c4c898c7630dc0a046838c3e1a0a643c00708093216360864498f7018463d4c8380c200ec0758c6980e2030463486208caf1ae432b4c818372050263fc6c10cd5194e36186528d1b1b043464c7d8d8618da32ec65d03c5063e046818e98f7044c63cc0c10c72186432481428c97192c35c867098ef05040388c758c8a1b0431046418d861902639c61f0ce531c6292856e98df19cc060861f0c7931b60fd823898d7030433f8c698d8218d2633c49108b9064e0468192876317bc2fb43af876203641d74c658b421832104c5650be9081e10382090bd9318e250851a98c30d842f184e898bf05441a44c5d87ce119262dc173033d31662f7860498af0b541de4c55820e07ca629c4bd09d131462f98604989f07741df4c4d8922173a625c4af0ba9312609181210bd9311e10682cd05013116165827e89730b2414044b18962032c25c4c438be60e5419b4c41803600bc1fc429f83fe0a7c13f4c2b87be30aa61fc091090a0f7c2214c3d85c630ee33586c10cfd1a16360868498731a4c61bc6b90c95080e10082030bd930d624780de9867140428f4c31818a034c0f94c2f90260ddc4804c2d81b207ca1e6c3cd020a0bfa615c091090a10f2614c09107b2115423e843c984f109c2734c25840a09fa611c4270ae5308621384ec983f17c42fc4c1d8bf217741914c1b85ba172a60cc30b07160d7a60bc2dd0525305624d84a11339) (ReplayFast.packedGroup 6 0x388e036806b1c43149c2ac4e1f8c4e1a4c20c8403000e01ca2bec57b0afa155270ecc75028d386e1578c6e8c27184c11d4d15857a08ea253c4a71a2a1a8a70cc52f0b0d33661678cd89c2f13940be4cc983860afc6644e15898a0f8c2f64e13837e050268cc1b90226065c68c4e11891215dc1f1843e9c1f16843054e0d87de382e292853a9c13176c2674e078746183a702c3ed0ac614ea701c55f1beb14f46d1c5d90bed2f9e0e48db897af149c2a24bc38a8e151402c8da2960f14042734709872a0efa365c05301590bb6045808f05da089c15444b58e121b2c25a8b070ead2eee1c4860c960f2c1c586c091011613341f38462960f024404684bb097a13e43ae4afb86160e646ed44b58d961bbc6fa8bc301a2030c25a8b070eea1d2c57d8271052e025c5864b078e961d5c06780cd0122022c0158019011e34ac366877107fe0edc3bd858307e20e642e68bc7160e0a345eb4afb8d961d2c3ab86ef1bea033c0668091011600ac00c808f15f61dd469586cd0ee20ffc1db877b0b060fc41cc85cd16ae2f1a57dc6cb0dde0d641388d9b0116023c2e68bbb05222bea5ddc08f17752f0e1ac86cb0dde1d9c5e1875f0ef12f0e3a58757012200ac00c808f093a2f0c3ba8d2b0ee20ffc1f88be6978709c45e14e018712376a6ffc5e709c137f6048808d09ed37ee25085c49bf3127428d4df787d613326fac6cb0e3137ce048808f1a611c3e1f8853a8d971c3c3654df1842e328a365cc1f0d951d7e17c85d68d970dfc365470f8ebe307c3874def8b12180a3afc75f1bdb04b46c1475f983e1d7a6f0c22f0a8d359611582a897370c0c1924b57851e0a2c57f4af795ee0a345cd4b118a4a14f2586c37f0dc1055658681551bc21c2438c86e106160d840b9875d0122023426186e309f61dec27e8c50961b0e240aa870909b2183c38c83990ef52bc62388d6495d3149c2f6471184e215c2371c091011a130c28784fa8d9b02440478d3a8333022c046815b83322ba20aac71102be056c0aa8de10e121b3458686ca8d9b1c24371871102be056c0aa8de1027e2c3436646e389b23784384813f15e22c443658deb07120e6430786e296231c240aa815f0e22056c5864af186160c143afc37b0de11c4626c869f0e1204fc388830b1bd60e241cc860f0ebd06660cc8b1103362bc2366c5f106161b32574cae916ad2c360b9808b011a2d54573819d161937ae2f883389bd30c2c0b983609bcb12dc23046cd9bca1b326f3c50109d11a7e048808d0d3d37961c583389bc70e4462c4de1811602340aa815b03591c263848c1f0e51377e048808b08c12c3e25e84ce95d32c3c0ce8ae88333065c0cc8ad29bbb033406181f29bb709c41af4dd9841608342f64cdb810e0ab431e40fd81fa0e14053443188e20f542058cdb0861375e23a83d5081537566bf84429ba7022423986b29ba30aec0e186389b9f039c07889fa9b9b073c1b7818a9b97072406f4dc9820a072c06f4dc785820a6c0ff827e9b8b149429f4dc385ba0ef26e0c10701f22b6a6dfc46b0832339667284089b7b135c2a6860a9b7706e408981789b73023c16580de9b6f160461f4db5821e044c5624c7980c231e26d9c28d03f609da6d8c059006536be29885ec9b5b032c06486090b7109e615681f9051609e26d5c479080536a62e082e49b4f073c1b782cb075910061b78c4487ef17643004115822a062a00fc3f7003e100207ec0fd0151369602984591b470f641fc4da186060c8a6cfc5010a3936760a884e09b370be42e84d9986060e5419c4d978bce151c2a2805907b60fe26cac2230065364e18683309b2305441a34d8f8a5215fa6c6c43b09e5362e29680329b1314042754d878bde17e26c2c2cb0765360e26785db0bf13606296852b0065060e0c18d7f898613d2173c2e705e916a62d480de9afb04b40d14d7b87120efa6bcc5290a8d35de626844e9aeb0c141b24d738112021c6b64d71893a113a6b7c1dd034135b629285749ad712f42764d6980c61a5464c8c730c72002c11d4d67811211d43594d6587aa106c6ad4d638396041c6774c3980c2324c61c81409ac300f4076842100e5357e297857e9abb00f420a8d5b8806339667280729ab3130c2794d57839a046c0c54d55819603246a9c52f0b7135462de85949a9f17b410180330a5608ca6a6c1bf066a05026a5c3771a930de40524d299a5216e26a3c54d0bd918ce0cc86329a8b0cd4656864b047d19a610d86690c99350e2d3860a8d230ad43484d418b62182a69fc3c9075934f629485449a7716742c14d398c9a34de6398c6c9a6b0b140eb8cf0986b075c61a466783f209e4333821c9a6716e4698c52f0b09197e0f1809b0c5e197a697c3dd07f934b615785bf0b2930d61698c349a5714a42c246438c8618c2694c52f0ab1349e325823c993f327c0f14633851e18ca692c3330759348e23f84b29a430c141af4d1f87ae0fe268ec30b06c130f615785bf187a08ea32ec6b30cb91a8635986a09a370edc1b983b49a33050c659817a9a2f0d6c1d64d158c4a01ca689c3d1080534460dc81130285343e61b81429a1b182416983b49a170d6c1dc83ac81330264684c6311a0f189467f40718362065c01c80709a0b33fc681c621190a1b02667cccf19fd18ce02081f9013218cc13c4cfb8c92050a67ac0cf0759334e63a8cfe87bb)) (q (ReplayFast.packedGroup 6 0x6543308af3148a37340c58b7506b636ca330c165002a01c4036829d032a01a4593810f00d62dc464d8621190a35343148683055e03b40628017014a0a241df82e08c83108c2108b8b08b62e1a14ec06d00d62dc464d86230c5e03b401c829d171619045c38421171919060368025002e0fe4222845b01362bca14ec06d08462e320f1c0eb00723412038c29d002a0594075803901aa034c036806b0dd21b140388093033a1904330849717622da41ac835319fe19ec31083350ca22ff468b8dba80e30a7437486c5002a0594075803901aa034c036806b00d2017467f86210c4e3214328866303c61be45d88b4b16d2322c0cb8dbb00e232b4199835b07720eb45fe46f9802a0594075803919fe1884328806d00d2125c1ac835706a61cb437c87130eca0c0c38f8b231bd606c40888197071605e238fc0eb007233fc3108c85018a01b40358017021e06cc64f8195032e02945af83771a9a329c38f41e3853a1b1400a816501d601b43208a45161206cc24b81e28d8b005403681a90d8a2c242118b0a8dd3059409386d780d2019c0b746c582ca06740d4864103660054075803901a601b403580210cc2125c5d886c503160db41b48bd117fa0ad466a46c580d601b45d881b301d60354069802306f20e141bf827f17a20ad466a82391a4a2ff2330c1b301d6327a320c16500da01a459e8b4b15c6125c32041a981a603140108017035238e4052464181aa01b40348023033a1b5c1bc838504fe1ba4599828d051e2cdc12a8b2c853b035c06a80d3018a01b4034829d036606c40da8b3d16462d0c1e283690766389425b44a38072341a1e9cd0902610a7614e80d7018a12cc222801502ca03ac01c806d00d233fc3108623190a18bc09884a315c50a7606b80c5096e12cc00a816501d600e403680d500d2005c011845b08ae33fc3108623190a0a741538d4904fe0f4c5a384a3821e1b021e9c03900da01ac034805d08422ecc5a68c0b17a6043c1e9429d81d601b406a80c500ba005c0118b5905de17346a4827f053a128c3208d67180a10846054641980e108460744a3857a0ad45ea429d80da01ac0348b2f175e2e8c5c98bb501120ae423a8c82802b019c03680691452059454a816b14a606cc08781430c9219843268683186e191c00a8ab301e6125c0f18195033a0a7450444978a32128a14ec0f300ce01b40348a290366043c0a1864d0d0630dc0358a6f018a017400b80a50512298c53e8641053a128424b8a890d8a0abc0604a6381e6019c0368069145206cc08781430c921984323867900d629bc0698021010e0ad40fd8c7904ee12541ad81e30316065c520401580ce01b452980d7018a12cc25b85bb002a298c01f80471412116c5544a63888a18bc033806d00d228a4087806b14de01740988a0908b62aa422b8641156229f41e9c3d3157d19060628017014a0a24035806d00ce29bc14e8a89055e03c41714131833a2ab200ac4450c8218bc033806d00d228a4529810f00d629bc06a805d002e008c0ca8385156e282422d845715522ac402383d302622afc0448015064229f40fb828114c634f41194abf810e07ec30a4ab7807e2ab6072809a942f0cd40fd823e834f034c01081a706d2062a32fc19d0cbd28560368067142e28545544a17955a2abc2088abe942b2acc20e8ab682cb2c6c71a806d00ce05945498a9482cb2c6c0368067142a059450b4b1d80da01ac2ac4a159c6a2c6c50a4aad882e2ab250cc4131461285650c80670826059450a4a1980ce059450c4b1b9636108458e8e3500da2b040368165163d393619a86be993f327c67f4e4b8c4233fa5f2c29101392c6e0368e35163a2f940b28b1a963b38d40368ac11c6a105420d8165163914262848e498d5a193a723c069169139161388c189c8701b40348dfe9c6b009400b8e349c8303b41578e3f8d6631e4310800319fd38f60fd8c6e9c77085c1944e3986ee062a5acc06b16b138de64c840a953b17342ad4a93953a104c5494e359c460ff2719c5dd0649340e6818cba955b104c5564be98a4e151a5acc06704c12bae15d8cd495832b04210841517d92b065f2841b17d11dde006840a894701b4033877709462a542118bec826706740994a45948a2d640cd8af2948b06740cb8aea894729143bb84a302ca108c0368069169a2c7c0b58039021e34145c646018bde1802522c77700ce01b455a8a45092a128c0b2816b142e294c033806d00d228a40d9810f00d629bc06b80d501a631e415e82b505760abc55c8a7d15462a2430483c90a2e0ecc271836f1a322902522c06700da02240428ab1148213c40c947778942291420b85fb0eed29d60fb8e1a948b106420b84950932128c24880d701a601ac0338ac1153a38a453a8e330a2e173c0c98609148a32e45534e33882e10640338165143238a45608e3302d63032719c1b309c6043c68c8143148a191c278869b157a0f542164c7b837231ea0c9c0d30042064c0c64e31897a1332717c3351911190e32189fb033628ca321c19d032e27e2099c09b0c8604ca716c06d00ce2a5420b8a9c9c57004c0028d5a9c5301b403480671462105c5144c0d80da019c52c841714a52b060368067158230342118ab49583106420b8ac09abb0f446ae4d538ab2354c2ad4ccd999a08fa713c39518a1064e1bc81929c4b01b403585a10ab5) (q (ReplayFast.packedGroup 6 0x324a098c1d1026106360e8818c8e5b074c66c471f83ae3432389c1cb18a90a7e165829e8df30b2461246e78df2020c04382970dcd1be637382170e9d1ba604280871ae91a6610b82968cd70c541a24661873a183232fc3a30c19186630c8001001a356a328c37106ee311a07cc0f91995190e2f485588c8303b425146318bd60d22309cc7500e512e61458d00894738ac3094497891e075c304851688b3143c6bf445780aa04f2217c3f11b890f4e60e879a878b21dc4b6812d0f91026601b809883c7192c0a341a983ee0aec11f41a78f021e141f88782832714cc01941658af63752099c2050971026607180988263121c278851681af14d421c857e80bb32cc0be402380a6029200bc085022606e463e4015802e005403480670046105450c4023834e05ac0348067002e00540b280d701aa0314035805d004606a450f8a1d0266289c0f18a2d09661904222845513ee28ac01f819d08e20f54098862d0ca21a64216842f09c615ac0c98a1b022206c43358179056a0d6c1438a2083c7005c71441a980d2106420d8b4f083601a40b58e47165201a432080d7018a12cc222841b007203ac1e98ae48267035403480670046021c0418085144227dc50d82a106da09fa07ec4bb099903a601f865e804b19b411d4017802a05940d381e301fa03a400b841702d6303424b85fb0ec9005e0b58067004a005c0d4813314ae115c22283f8826706a41f3816b00da01ac3308445078a00fc087806b00ce11645238a7101ca04c423883d5026618b434c8e310859116601f8093021e019c22b8a4b14aa373c157847107aa11640dc81bf1466293c251868f0815128e033805d004218bc55f809b149206546e6445980ba115c01f80930106043c03380211912288c19a862f157e293c04d8a49032a37343214457807e043c37c41a982d6043c03580670352190450589fb13fa0224238871308ae28021e2ca9d0c6106a60b5810f00ce2aec52b847107aa06cc0a1864f0d2e102a074c0fd004a005c1fc80fd0352078c0d3816b02ca043c033844508b2128c0748a5703660f12074c165007e078c0d3816b01d230340d984970cbd128e0f1801500ce283420b8a1088af0abc11b418d89e206320d4c4550cc103f60f181a702d60594087801501ae03140338a1501fa128c0d984b3088a115c0d48a07078b06743748ab68353035c06284b308ae11140d9810f00ce011c2098a230c5e04c450840fd802a078c50a80fd0e3e069c0b58165021e01ac033805d078a06a4238872d14da29445438aa1055e06cc0788e2e8e5b019c2098a590826019c5468413021e01ac033872d14d60ac411b472d81e206cc087806700ba0abc6448335154d06a603381a8853f0d9c14f43c5834e285406a80d3078a28a439680c5002e352a514c0d7018a118c2594237836608da0d4caab08262af207ec0850106021c06a80d300ce008401180fd13f227fc1b6827f070a062a07ec085011203140338017035203f422b8a429447191c0a14a1583c62852504c3331b4d1cb61a983ac8e3f078c50a87138c621734035806d0ab518c606b80c5096d128e0338a51082629620f1c1a702d6005420a841b0c62078c25186411711128e0f180150836069c0b5806b16e6078c00a8165034e043c389841b02d62bd4251825516dd1c4e0f18631034e05ac00a81650e26038c0768aec8e271984222816b01ae031438f87130b7612da38fc41b16f51c4e20d8c9b055e18a434182e315ea0a240878c9b0c4232146a686230c5e106c01c802301360a340cd8b5b170a10045bb41e383c60592318c01502ca069c0b581e30832106c5c744a383ee038c65d8621190a31fc0a180bb0475078e08781e2846f03c463c41a780ce128c0d38e2d1531069e03384a3002a2a4c0b2806700d2128c511810f00d629a400a805d0c82280c01f8661088a115454b847107aa08dc52687130c8e35343188a910372069c51e4713810601ac0338a6901aa0174011869b0c5e185455f842f03ee29e42b58a5f05020a2414d809d01ce2a0a318c4a300ce059403482a5144508de01f8083021e06cc09880e50c6218b432486170d6608dc0a046f9836604c4374ccfb0c61198606b80c509651906062801708b603f2251c01501ae031403684190836128c0718ac117e22c1422d84b28947059401c8cff002a106c20c81650072035c06a80c500da01ac034805d0046188431186990c5e2b045d38b3f17e2043c259844508aa116c5f78b0508e20f54217809d157e15ac144828117890fa60d982a5821e050a038c1c1028500560368015054a2b0400a816500da0a94038803901ae034c062802117da108c5f584b3088a116c58180e319fe188c317809b032a066c6188b6706e6062a152c16b00e10a760e0814081530b741e14071802a0594036807116fe0a745bc83e9054a01b40628017015219045c643e980da01a4593810f00d62dc401c805d004a005c579808301c6198425186310136111412a8b6d197607dc311861507d20fe45c344a380da2bcc07184a28cc301b457980e300d22c9c0358b7100720654522866117061b160df8aea8cc30084069818b06b601b46e68b750cc20a3c12a8b6c8cc301ac0368b7103f60ad40718ccf04ed0a760b2806d00d201c4593810f00d62dc400a80d30042326c15786210cee32146a68b83053a) (ReplayFast.packedGroup 6 0x1a842eb82a308ca0fd401984c3040509b613680fd01220ddc0d38b3d0e6610dc35086e70ea711542a285e70bd208c46a746e78e661a840ca85d7054621fc23246a18a96151c1fa8d8a8b230e2462b444f89221f62136c42506ee069c07e844f04da164421286a10ea61b9c1b989448dcf1e4410b8b110ac61b9a3c8c37312851d4e1b989468dcf0dcc49746a1904e20a440088108b2310941bb81a701fa113c136837310cd09b6136879085b726c42b1896a84db11142dd826d1b0e26fa136c7950dce361c4dd87531366085c6b68c7103ba14745888dc504da164429085070bfe107435082db07811e566c3882a8f232234445888903ba31c42c485210a3a12442ff8b690ba5113e4e089bd136a0dcc2278949092228b236ec1dd07850f4e65885d681fb069c3c8837901fa0f4c6c38b3d086e024436e85270a8a0fd4019831b0f290f4e3ff8be9041e0f4a1b5c315069103f60d3879101fa04b459e84370122130c6bf836b0bda14b4721803307ea297c2a540fd81fa0dcc43581a701fa1e4445181dd1162065421285210922173c2eb85890ade177c5f482a314e103f66f687911b0e2d7c18a85270a8a17b41f380fc90ff0fd46ca48698a4e2dba3cac4c315d11e463ca879110d2060c3fc48698f2a1e441bb886906f21e643c482171b8a0fbc3e6486983061fd23cac7910f2a060c5b347d987860b542eb47958f221f643ca444f8a4a113c2e747d986f21e6c593878c8f2b0de43ca479186ee1e443ec8ded13ca20f4411c21714ad200e55e83268fb30ddc3c8812d0fb2200c71d812d10d1200e401812d173623c2401c12d084a208c1b988031c76204a401c315025a200c434c81f10730fbc2694823904620b61b9895290470c54212883b100704b419483250bc215d4134828f051635f41de817107120dc23f8c329064a178c2ee84d10a7217da3eccded0f231e4445988a711622c9c43c47d385f633b23d0c5ff10a51e463c887a10fa60dcc43547d386e621942b18e0c8f430dcc4344791884a1e143c88c710b12173c2488a2d11451e4663885890f2222941d8856310e91e460ee8c4d0a411e1e1238ce08f0b22b46c388aa834f383c0d3444f8b1215ba0d3c379034e113c3ef8791163e1e1441187d68f0b10943ec8b1f18e216242ad82351b36091c3db87870f41113e5bb8377034e1e144148995012e223421289b7042e0a64441844e8f0b2ddc0d38377084a1f4c3c283730fe120064408c708fe310943f88c710b122c7c59b47f1963e250c5a7843f07c20f8c59185550fa2236a3e9c80110fe222c04b8c710b1235da3c3c30318851e164cd882d137a025c10b8c71089e0a643bec589150d069e1bc837710061df40d387d30f0e1e145bb87f08f0b085c1f884518a7e177c26641a796ee0ddc1bc8803034e0dcc58f84250f0a11443fb87bb169e10fc1f083e3164615543d187d18b122bb23c2cb1f084a2de43e8478187c615520d3c4250f021e140d38b728f1f085c6d0477d963e1df43c78823957610fc402c47d0f2f12245ac478f884a1e5c3c7879508a30fc46b68451051e10ba401cb7706ee200c402812d10462d0c71d899e904704b4411883907e2134a402c42516ee2012401cb7710052d665f4855b0492174a410c20f17d1200e40183771bda20840968b75012e35f40b884f507c22d625bace3b13412086212882116ea20ea410cb1f084a20845bccc710b122cde2aa85cf07c62cda5a1c097168635f2401c80316ef2aec5ac4b7587e22dce6388589189a1132401c37706e6200a440c5891b35200e4018425163e024463885890b9e156c2e8847d021210fc66b83e1030e13d2401c8691102200c04b8b431ade2272543c2d5150d220e16a8b32900b2014453888307e2025c2284b7186062d1a384c1dd0e112dbe123855896db361c4594b6985aa0f025b3c5f90bb617bc2fd8c1d099a14e43fb4b5f983e214a5adc4e10686156a5acc43f169f11f45a6c4890b9d2d2e1c483bc968f083c1914b4382e235fa59ec4cb031213d259bc47d087d2cce24885d6965f0ea43074a3394661342596c4990a412c9e2b183b096470c546d74b1f87be121421f44eb82e213aa58dc88710ce211c4448891112614041ca8c58961716246384b09812635ba582c55f0ac621ea581c55f0ac61f2a57bc44308fa119257ac55f0ac226323a1c0150e852bce262803295db17cc1ca860295cb079c06f4ae3825a32aa560c489059a2b0255dc3e315752b06143803108852afe1f38bd6957b178c2674abb87b2151255bc55f0bf52ace70a8442955b17c42fa4aab825a2aa60ee81a4953b12f45834a9980660c7454ac4c70bd92a4e0ee851c951b0e444924a8789221752538c521092231742664a6f825a133a536c12d173529a62f0832494c70fd42324a5f841e0ca252cc12d0649295e096832894ab0d441a546f3802a1bca529c22b0a9529461f78dc4949f08ac2a34a4d825a134a367c0150d9d1cce00a8732949707740cf4a4983ba2562523c1c503e529162678a338bc60c92516c1dd0a41129e07784a682cb12240b240e981ca03a2514c0ef1c3d288e5ab8af6943f03d46d44a1d80c6374250cc0ef1b7d28560e08c38942311e46a846518bd21942506c04117c9281e0318abe940306f470b49fd81e631da4fdc0f119211e0e2388cbe8a1b070c286474f80ca)))) (q (q (ReplayFast.packedGroup 6 0x2adc3b1460180da01ac2ad8e250b1218043b4461d83ee18740d44a1f8566287a560c57b158128360738a0c973b19c43138cff000a08ea514ca29083230dc36080110006356a5ccc08518f514b629683c296030ef41468b00972708ac5f44b8f8b6e18325a6c20f04d20aa257bc89918c916a616e83c08b4f169c2d447e3858e37221d3c3a7074a037a3a3c5271bc11c6e2808c508de7160437c855c81ab0e0c1c280d48b3f0e4430144cb81160244231445b811a024427c43f993922a5206ac0d50e8600546c3874685d7023404880cd19fa37f206acbd70a4e03520a4c149069103561bc837f0a8e03541078b9305d60d4c06680cf07660f4e1238a6285d7361c60f871a8357103c2d1855481ab0fe40ff82db07e600cc2a380d50356132c0c084f91b4a115421983d3171d06ae2cf813518920bac22d81ab0bae095c12a8af685d704d4230817f035a12b425780df02d605a4175826505a217422cfc455169a110a0ffc3f50fc503561fc837906fe0b6c29485450a8e0fd410781ff1b4a115421a859f171e1bcc1a980d4971f02445ad817f01be275c17d8b8e8b3f0bac2cf85d297271c1c6518728868f0d2c12485470bd20d1a1fccbd707f22fa429382470ab208c468f43f998820de45f4823104460fe418f83dc8de71bcc00a8da10e152e3e03f810a96b32d644ad4b8d862a317a5c5c2711ae92e1e138829297070a2c1de4b7f8b3616025bdc5dd0c092de61458d2096ef1be42ab4af995f22e741468b9896eb288c5de8afd05222e5a5adc09116b52dce1c8836096df0b04163858096bf2d7c6bc4b69858209fa43cc0c710f12d9e02c854496bf14a45e181fe96b70f640194b239646201a1f0c3e108792c6e58d884296b324b41c588f8969f0e441df41ff8a52363c2c281ff160d2d2e263812495cb175c57285d0968700ec50c4b3d9232328c4484a5f939217b20f3ca5f03cd22e61c888b8966f251c1c88918964f0d2408f85ec9647218413888b0963727c4138892c960f16142cf827e957b0c44189803293930c5c55e40d580d603544e44af7829605ba572c48309652af618c8032950f018c7204a718bb613320f3c9010732231a0bfc17f026a079c0d64a69898e0c642f64a6382a20d2a30cc0650c3123f647e83991185297e1ca8391117d279e1c8835e93c7252c280894c822f045c08c85ec93af07ac57249cf83920eca4e4c06901a60ecc1a549c1842e380a4dbc55f076126c62b188d4933f032406383b4932b22d42b0887c928b0ea463248db87e2236a46ec841042e22d246dc3ef12cd22ce1f883ef12bd22b660f8d8711e5229e2068554914317b40c9c5310325227e110822d0065227660e8e310a7217ea44cc5a11c1e174469a85ce911b370c4e1488b87e20fbc4b243f787ee15c2441c5250ae1220610b832290ff0fc4705487981b612ca41fc42518cd11062438440906b13142f6483385ba1722417c2dd0b8d20a6243843e9023124427e851a900b0d4c62f4801889217223fdc4bd1bed1fc627e8e0e8fd712f46f347e38462152a3ecc50f0305028e0518a628faf022c04880c301a237923cbc8af0aca21e218ec8750aca228218dc31b063a00ca3cac4a118351e4e1c4860e8f232bdc231478187b210fa373c2470a4e155a35bc5e106451ad62c5856f0bb2180a1b8c31516960dc2344c12d149515d616e86dc8a5b0a4419443e387c6157c2b2898287c7278c2b1898a814b1404302404f809e03ec0524369983e23ca16dc52d0446151a136ce330bf1089629682250a8d069e04b8d6e82f30d4c1b440fd81fa09b40bc81a7111a03f44db83771052085c5a7844307c20f8c16d8da111b913ae1ca83bc85b70c542f641a786e6383c07e826d02f2069c07e84eb05b625246c3894685b7149461f842505b626b44e289b30a0215d463882690b1236245838e2702e212ec4708b5b09db0c541b842db8b760d6c21286e709da26d416d83b089db14942ba8c710572361c2fc85db09da139c27f859889db1adc34486b50ca6176c2ee85f109ce13b41928cc9195e0efa373cd87135d13ae0bc89bd1b0e26ea0d3ce0f01fa30fc0d384eb1576110c256879689d730fc4028440834f05e444480fd110e224c28088910bde109444586051ada2c6c1c48269062a13ac1b841799c1e03f40bc81a7084a1b9c1bc87eb153a1f8a373c3790ff519ae1f884cc8cb30fbc266417981fa09b40bc4369848e19aa0bcc377034e03f421281790cb20da46c38a9d06f21fb21b4cc3f084a361c4188369042e31c42c48da10ab6091c47246598cb22a741bc87928cb3361c44d4179884a1b9c3c0817906f21ffa0bcc4bd0b760d6c3c88c711ada1fc415c812909ce35ac23d81bd02f2196435585988f230de43fb478193aa273c4198753842e3072373c3790f35069e07e826d034e03f41bb8753025a10943c086e71c7620bc54e88348f03279c71d883e8ea7109444c88b3153a227a373c9c9153a275a369c0970349069e0d380fd025a30fc2128b4f08860f8c2aa858914d215ba1b4c9db153a27320d3c0fd187e109413681a718e216242e7847d0f02110a151c5e90aa909b655d8b4f0885069e44b88ad153a227207ec0fd08b20da430740fd834e2cf41bb80fd04da1b9c1bc86d3086e0244350875305451b9e07e826d03061f7c3eb87dd0bde17dc2b187c28547) (ReplayFast.packedGroup 6 0x290219fc08b011e2dd2126ce21049a2fa2113c08b011e35920a9c22702a60cfa1aac37705fd0d0e06780cd06a90cfe3b887450ac21de419f83430b42156c12885d086ab12d41d64343819e033468d433f811e1c64045871718ca1cc43bd8395067e094412682a916ea1bba19fc7d10ab50a3e2ad808d0ca215620abcac90a722b520a9c33f02a6091c1474153811e2b9c113833f0ef6023c046877506860d5427687290722054c1a68c8c82a7023404784ed0e52022c00c802907fe0964126823306960e14370815702a6056a1ffc08b011e0ffc17782a887ff023c37785b904e22e5a1aac3b90ee2033c066802b00320ecc1ba83770b720d543a583fd09950d56217875686870064014873105f20df41a18233181d0d0e1bd8730867f1dc4123855b0b421de42b0874485db1b8c3ae428f81a2033c6a9422786aa0cfc176813f1bfe15641478227019e03341a14355844e0a3c06780cd0122023427c85e70ab20d0e1238d1a85db0bb434f833f844e0344066851685db0a3c1138091011e02341768a3914fe288454084e506850bb61768227051e033c06683551a36024419f8a9686ab089c1478a8906aa0d0e06780cd1a36024404683430ab2179c27d875c86ab0f5423880cf019a0234205869518e6346c199834318da28dc2728a7285db2a24517809114560f540468a1b08ee139404589f705da10b4222844b07fe289a176c4771c6e1a72147c22715120244047808d0ef60a3c17684ed0e52091c1ac873107222a9453d8a6b08e20f5464b869085db0a3c113877b15121c641ac8731072a0d543838303168e0d540478a7b011629842dc837705520bbc3948155049e0bb21aac091154a0f54238808f14f6022c502832108161a3c34a861b18e61a44535824b049e2984511804103f2086a147c2270ef6282c38c828f0e2e1cc2147c3951521089e5448ab1051e319411387710eea1de42b089ff14160d5438bc37d06e612d21aac77106421cc41aa83770e2d282e12385590bd20d124ffcab10eea1dc41908c6506b21cc41aa837706a61c5e39480650122022c040808f011a1c640aa838b140a2a9451f8a2514f611c41ea811304ea100c3478615008601046e243558e621de406780c3003200a417f86ef046616e416e8a5c85db0244045808d05da28145528a3f144a29ac53083d502260ad40fd804100490bb6048808d06ba28dc5218a1b08e20f5419a87150e2e158461c422798ca1dc43ba870706ea089c1768355191a12d2113c7790ac21cc4113834d13fd089e04683750e520194048808b0102023c38c8155071628145528a3f144a29ec23883d5022609c413a84030dde1a3c1138615008229824ffc0cf0186091c1c082ff04c90a3e558828f0eea02440478a79152e27fc2b68a9e93ff0a3c0488a97011a28f43048dfd15361d724fcc74f19c62802147cab115121dc43ba8525051e16242d087790ac215bc5588775051e18246fe875d011611c41ea84030d1e1a543178c7313fe1a4421389f909ca283c539824b049e29945068a8a93f3022c0468a3713f2092c1278a35141a28ea4ffc091011e023451c8a8109ca33ba147c08b011e156c125824f05521bbc1478a0b0ada27fc52d829114ed282e5098a8f0522299a147c0910116023c505828f14fd2ac62978c7695130234520808f14fa033c0618ab519f62ac430485a115461de41ae872906e60ddc39882ff0dde0b745444ab986ba2a8a558c08f14fa02445588ab90aaa15b4297877487ff00ac00c83fe99f703440668091011a33f455ac08d1482024455a4cef8eba33b626184fa956b13dc55a875c99d700c4017831e99b3091c177835304bd132601784c917e313e45f884f2999f023c0488d2a9997143c3054cc784a205ba662c3cb0e3d325e64b840a997f25ac09687c6997b06fc1524cb3825a1f32289c5131a8532c63f6812d136532be1078ca2995b17cc1cc8602993f14bc2c04c9b974e2cfc19a8be2992714bc648c5ab0b0132361868d90991737641404bbb8b122eea644c2171be931de2d5855498cf16ac32f43f987f200ca3f1c48f0fc5317628a860e989b16ac2ab42e185c232ea605c39906160d7a5bfc48f0b5d2b9e2978b7e833b06746058ae6988f166c6af419d833a2b9a620c2bb047930e615d8cc4986315ec1404c2588f2128a607c34f181b091c12f4aef8abe382a573caef032e2b9a605c19b16a916e63b886ef042e1c1a2d7c2d30b7109f62d7827d0b01301e6ec827e9537139454d4ab5956a13945584c059bb23112170ccbd05c11e0623e878097e307440c5467d836619f40a04bef9ad2100c5f6c00d17d7004c6374a0788f611bc28d4025940e00925f2c43b09f12f565e889c918bd2f4e2d1855697a314c4206855886770cdc19d81bf02852d7e243843c960f1514583845516bd2f1625b843508c52f0e0f483a1079d07b61a881ed079d2be602c8b5a8ce7143c6ac428f84d20a3c57c4641855e1902083c1c5011a041c646409f87aa11c40328089037218fc31b86730cf218bc216827702e6027a5dac0f519d52ece02f8cc69763040c03381d719dd044608881b102f50836141827f041a15fa5d7c5290b0116462c885d4974716742e84b1d8b3a1602130c23304c11da607680728ecb0e341de47638716329a3b0c353069518063b28b1d1c46390c3b084fd0c02)) (q (ReplayFast.packedGroup 6 0x6e40de835595860cfe26f8adc823702f42788add038206dc5618ac702360cfc6e68acd0d2219d4353868b0956141c2cc433f8192005c4eb4309811211a403a430799aa2b0a17dc2fb143e105c15985c101ea11ac032830908061a5464c86a90d561a8c2b38569142216642558d73060e18e2184c5c1056603d420b846b00ca0034204869519321aa435586a30c7215a42cc84ab060f0e5c2838c5885f7105c235868119321022176c2ed05df092c56842ed96862b22175c15f15a10a3e3048d1a851b11ac23c8adb15c230d43048e11095e355213dc0170b7a16fc56d8acf058a1b0a139c3d108f2102a10dc1f90516086c653827684df0bec2eb810304cd09ae546895284cb23cc4aa838b124d098613088c5073223fa130c395072222f2126c4d50bd908ce0f38b5883c303ac0f04215928e1ef4096886a81330d7413d408b80ae04f2040c121031500a61ca88b88033238c48d838b1291005e00b80990032149c2d08e0f09ae155200bc019002e09845eb83e71c62361c3ac4019802e02042b1808b0dca020410a80170ac61cac00c80290116093419082330102085c00b856301320be46078da10e19093610a80170102158c395837b0de9085600c802901160854119801704c2026404085630122023c37286f515ce1e3c10b873f0e1a0c8c1948dc506a6091c1838309008e2e445ca8b9f056a10ac012422786ae089a10ac35706ea005c04580810ac6026404786e50e3a2b9c39f82711832089c386408b802e02042b1808b07021bd2045c0170102158c04c808b011e0bbc1548377041e328c38e40818132022c04782650df6020417782a906ee083c6518720810302640478ae70dd61dac00c802904ca08cc37d824d0e5e005c363826101220204047808d04d60ccc1a9824704be0b5410a83710e4108561388bc116c22e545d0842b02ee085430e83bc84d7307c38a424d84ca093404c426586f60dd4390809907021bac1ab8261019e0334045808f0e5e09941358715075a0e2c5808bbe84d70dd439083810dd60d5c18683830db205cc13586cd0ed60d14138838906c5099604c83810dd60d5c1ba824704c909ae06780cd07663642132c72f0e42033c066808f0e2a0eb41c58bbf15ce09c43b54099813209cc1374227848e0c3462f41ed848e099204ccccf002e02643b985650e7d026604c875104c22afc71840999726005c2b28227013207b41b9871c83db005c2b28be9041e09841ad8271096a2e1c16a85bf0ae217846ed8365071205cc0f686d08133005c2b28b93044e1cac16e87470131089e00b85650dc9026600b8261044e0f0c0ec85650116023404c85270da2151439a83e7097a04b426842618d3e09ac130875a84d71d1c34f826a84e7005c2b185650ed909be00b87410abe1cf2135c0170dee09ac130c261002d09ae60e88210eb509862b18736849b0064014837d05f208cc6078716813306b40938379064a0c1419488210131089e00b87010aca1bd204cc0170e42157c39140178eae026400b82271bbe03440618e0f096d089e3a582ed0ff61d1200bc4d7002d02666f9809902ab034417540998eea1d5c3ae84bd0ece1dec280809881cf09c44414099984e2c343a5409587ce133201bc2ef0ba1005e04c8375012a01bc045808f0e52039c38c8017070212d437783430e620e2c0a9877504e200dc57e41538122023c70c4037806e038c048808f17962bc45e44017812a01bc04c80e706ea0e040aa87190e52017c06780c30122022c047808d096a1bbc1a187310716054c3bc82ff05ba2d945de8bd915fe2f6c59a826f04d611c41ea80e3006e005a0a9c08f15ce16843ba8afb0ef5039e1ba8729069a091c1c0855904ca098c377852f05aa083c5c387748133025403780d1019e02640738731069e089c12381531416156c17c83a31a51089e073837d0e61039e383808b011e039c126837705de089c394424d8132025403780190052091c710823306a6098a073c3b90132025403780cf0186039c17f8153803200a41238e2104c1039e04c82470c86039c1c48ce081cf0ddc39487070116023c1de8ca305aa083c15440998132025438b873101ce1de438387190116023c0a9824d077a0b743778b71055109363bc8389072a0ddc3bd86ef0c1a162441984230e89054e06780c306a9026638c824d012a1c5c39887190e520e2c06780cd075a039c3bc87070dc2054c04c82dd070a1bba04cc08b011e2ef46d08aff16ae02620a9c7310716315a073c7070e2e1cc40a980e70e521c6417786ef183209c43ba8ccf0f1e1dc2126c70714da1d5a073c7170e62039c126871882a71c5c398871902a609361c4839518ca1dea0a9c71702a6039c39841538e0e1c6439880cf019a022c0478729075a054c113ccaf0551054e1c587070dde2dc419f40e78ece0de462786e0813f34cc2c14095812a21a40a9409582a602545f482491c41025604a8153019e033404f82271a360d0c1ce8730813f054c29380950712033c06683b9076a15542d082270ef2370c377409582a6333c048808b0102023c0468717049a1b2438c87750e620a340aa872907fe0e2c51f8a7b140a2a945428a2504e609c413a80e708e20f540dc8113013e030463e84270cae02540bd428d999e022c0478377051e1bbc5f4824b14f2280c1468a8287ff023c0468a7d1572) (q (ReplayFast.packedGroup 6 0x2b2c00289f506e22b240fb82d504be0abc0d780db018e057456180670475026661b86c0800b2b7c0e58acb000a03ac56381c703922b0c56983350b7219346398c40800b02640e58acb035e001456b841b17de0aec56986d918ea01e2002c16515b202240e58acb0c4a2b7404c81af01a603341ff8ae1030e32d465d8cff15aa2b2401a800507ae13542a685ed18de386c18d82b5159e371c566418783962b2c03181af01b6031c3108dd3055e2b3c2e684b682cb0f7c0e58acb0c4a036c06c816515aa00f421080730c4231fc3488acd072e30fc6ea84c3030e376414343978a5e15ec2ab40998166189456e847315b202642108ad502cb115443c409982ca2b84059862515ba11dc56b8099072d18960e58acb035e07540eb8ac30acf2bac5694165816602fc0e58acb035e11ec56e81d503ae0c1c5694099990a19dc05981cb159606bc0b28ad301322b740ea8aeb158505960e481d3039e2b1c5618db50d81026605980bf03962b2c0d780db09fa11cc56c83df060e07345628dd502ca15ac56681fb0131072e37181cb01db03c407685078ace2b1a0e5c6d1035e03645688253049627d456f8ac900be141c0e5862915ba1a0c3728ad30562374c56c86251586071c56383bb097234043118acd05122b841028c308c4b2b4412986e515be072c56e86d1190a189456381c51b6a01c2372c6d1190a1b660d781d3039e2b0c6da81428da3188428386d88c470acc311450795be1b8c076807908362b5c2a98ae109b6141c56145b9838e07143688ac28397075c0e58625158d141e2dc81c90a0e2b1a36cc4d913e916e626c85b9010a2b140e286d9158d16e64fa8ad3057e1b6456381c503962b1456e847b0dca00ec56482490b7203b456746e583962b7423d82bf00c206bc63480ed0dc7093c56746d98c4a2b7a283c4d903ae2b7423d81cf158a27d407585071731189612786248da3320456246258c4a2b8406c8681959e0b864fa8ad307760ac407582ef159200ec170828905162b34102855305022b5c2bd8af115b118964fa80eb15a6093c56785bf13f61a04177862519762b22127c24f15a1188e2df82e48b7302140d785b9196d141e06d80c701a627d405882b9057e0acc5668ad3159e2f9c0e981cf158e2b0c6da82491a062b221ffc05f057a31bc35980051c95046e036801701be36e415582cf058a2b345658acf010e07ec11d80ed1c3619d408d868b084634b456d856d07fe2b62255c2bd08ce122c23f84850b322b7456d8ad9084603bc1848507095517fe0588af10b7300ec0894393893a07941c983bc8b2b09442dc8ace89b3094c568417b9a4e051a07acae10b8211bc07a82ab09b62b0c03081bf087e2b2c1648551159a336c35585950b3215b42ff8ad915ba05ec6db443f837e018419a83d10c723274337800f047d0f46004800b19990f1e2e080f505560b3c1658acb159a0f4456486911876145a10ec08703f6386a0bdc15709be2b0c2788ac5067e2b3c0dc8db509c6021c155821d15b608dc0a18ac70c8e194c0be817b06ba065456983c70e250cfe15582c3058a2b2c56981fb1a89087607a8b9882af2b8407fc47908f62b5c065c4d715b90196043855315ae019456f80e10196031c06480c302ae27d408180ff0d522b6c5638acf08d6170c156828b18d606dc26c8adc82af07e4107855315ae2b7c07080cb0076106c0398af10c42188c3148ad90cee0cfc30d8683159e0ab41458279043a0b8c2b581570b860f6456d8455087d0cfe0848adb067e1b26235846f15ae154c570433f82122b6c01d833f14322b5a19fc105158e038402f80870aa62b8415c8c830d662b0c0db833e8cf30f2438f4277855a0a2c1708d0b04ed19b6346855315ae102420d8ade843734fc568411395a2092c564406780ce19b433886790c3630dc0a38143066a000c0898db515a22b4c0468259039e36e456480df159a0b1410d8ace8023004400981430c9608ea363c6930d2a30dc63981430d5f003c11d46a980ce040406f415982b22b42352c2af056a2b3c66e8acc87bb0f746d844d983661362351c41715bd1a7607f8dc113ea15a401d80ef00e5059e0b38ad08ca32b3c30ec25b15a116e617d8ade8ad310642b3c16913e9145e14582e2867b0cf456844fb810e38f2276cacd1b4e2b1226cc4d915850f4625483d0896b05b456844a981ea0af420c8c2488972b5422a8780885f30d4216c01715bd08f622a8ad4823702bc34886750d1608f42b5856d15b2046c61f423d871216fc00b82af1a5a164c237847b0bfa2b6c56e81d7085e00140fd8acd05962ec44fa842d00e608f431483330d0632841da442f8b7e0abc11d86750d5e31642b4442d98fe0e5e3108078850716fc1578397010e02140058acd158a30f411d836f05960a2433a82830d1615ac2ca4397855e31bc53a81fb15920a7e14f8acc823706bc05e811b09220ffc6e08ac7036206dc1cb43ff890a01b42df82af1b722b340fd8691187a19d463f828b0d16188456485950ad62c7c22a8ad51ac20f464fa837184b22b4208dc5bf017a06bc1578adb05f62b5c036848507be0dc41e88ad3023636e456686910cea1a9c3458bb50b2a11142b5843e87a3070c0dd839795ba13c4562437187be12142df8c2b088611142b584a91a5a1aac352411b95b60bec56b848500da16fc157811b158a) (ReplayFast.packedGroup 6 0x2b5c030806508d6059213dc0750296047c092414382862b7a0e9c14b158602140dc810d00ca32720a1c17100ea2b5c0a58021004e001409282d10286119c23580df15b6370408481030d022b1a0a1c14b00ea05c409282d1023e052c56181b9010a01d456b806515a2094c66089f4824b0a8c2aa85e7024901d60a58ac300c2019403a814303a62b2c2a98ae115be0a0c562808503720d9c31e86830d5609ec569824f159e16fc31182f1872a166213dc14b158601840a181d315960a0c56281b900ca021456f855315c209142a88075066600bc00d8021004e00b4002827b15320bc21b3c1d3159609140108027000a038407780df08fe2b6a178c3b70bfa182c2cc848b0d16037c070863e8507048409180b683a7052c56181d30197070406541d3805e009c010801b02962b0c03a833515a601940a182590666001456881d3159e0f241d6831b0d862b6c07784fb159a369c5a541d382962b0c0e989f500ca04340768d0f1739096616282cb159e2b3407684fa83a701d40a58ac306e20d9c002814302962b0c0b38ac703660bc40e98adb01de2b4412d8259159e2b2456f8a75050602145708ac50a9a3122178c2c5048a0b2c5678acb159a0876076821c8287050c4fa807502962b0c178837195a60cd41b3c4d915950bc60a189f508ce0084013800505e2037c169815685e3040c26b8adb08da2b720a1c0b3017a052c5618065021a050c61b8b9d1596154c0ab42ab82962b0c0108027000a34d40848ad319ae0cd4565417b86de2b3203ac14b15860194086807508ce122c242847f15ba2b6456d81c1011203bc64e407582962b0c032800505562b6c03a89f502ce074c56381b3048a05ec565407580ea2b3c263814b1586043426b8add0382050461b80ed02962b0c0328b9d159602dc2a9812115c22b1423d8b9880eb0aac56d8021004e001403a810901e6055a155c0cb01de131c0a58ac300ca04340e0846d193a02141e88ac51596048405b407582962b0c086807505860b141608acb15a62b3469c8e1280eb052c5618065021a0084013800501be1b0c35480e1020a2b6c4fa8ac70366050464e8c370002189c03a80728537122c2428add09ca2b62140c6550cde285a0f2c335047d078e0ac8ac680273454009840a83ab15a461289f483a313d4221411f8042009c00280e101de037c2418ada823b2fac20540b78aa217b2032c0b703a22b840328ac3023a047c0694065817604340a1802705560084002806503a22b842d680df15be075456b80bf0162193c61b86970c4e075c20b840883af2b6c08189f5083601e20eac0b70aa62b840e8c1d1016d074e0108027020633ca032c0b700ca2b840e8c2b30dc50196032848d15ae122456c83d5091e2b742418adb016e02fc086802f003600840138adf082e100c347865303a20d6c18d8a0101a6048c56241d180ca16d42448ad9091e2b742468ad7016e0aac086802d000a0a1c56682b715a60edc3968333142a2b0a032c0b705560084013802d000a037c0e88287159a019408941d1804e008405b802f00360c6c26380d38a9e17b205bcacb05760ad45698acd06ce2b2c1578acf000a009c15580b705762b4c01080df056a2b3415e8ae1005a0a1c622857905e229a41d640b795960ad456682af159e0aec56982bd15c20aac0168005016e034c1db83b3050e0c641e48579164d034e15e8ae109122b642468ad707aa123c56e8021039a2b6c15a8acd05762b4c05f810d06b60dbc5628a010caa326405cc6a3080502de15e8ae109122b642468ad707aa123c56e8021039a2b6c15a8acd055e2b3c15d8ad3017e02ec05c80b70556043401685fd0b620a04143829b06b60dbc5648ac503ee139450086550cb6185c356803b0a1627d428c80d2839b0af4570800509061a920e5c2bd047619d4353868b09550726237847908ea2b6c56b8ad901221b0a0c3c5530d7a2b5a0aec249159103ce1638ca480cf0cd40f18c4080c7193469b8acc800b06bc0e58acb000a2b6c0778067039227d40b38ac700c62b740ea81d703a22b0c5698ac51b6a0aec19a8085193a12540ae4063800a2b6c0e489f502ce2b1c28c846d01de072c5658063035e03cc56181d3039a2b4c56282bb010a0304331818681e7001456d846d03ca073c0798ad283cb07244fa81cb15960794157865083cb2b140028adb08da03bc5cc41c980ce001456d807588462b7a033c00515b601d42368add00ce071e26b8ad682bb057433e407580ea12d44fa418783ca05761dd865081e7072c565800515b603bc07981af057633da079c00515b603bc0e58acb010a02dc56281cd039e2b0c21f8ad280eb001456d80ef03962b2c03a80850002002456281cd039e2b0c56986131a9901d60798ac7000a2b6c07781cb159606bc312807515ba0aec157851900f2189c33183bd03c903ce0028adb01de072c56581af02ce07140e489f5158a2b4c04282bb00e903be07780f30a0d034e0b38ac680cf019c0a78ac280cf001456d8067158e03cc23581cb1596018c0d7815d15a6073c562808501a6059631c8c990d461022069c1cb15960abc567800515b6019c563846b01e628a4069415d800a2b6c0338ac708d603cc0e58acb057610fa033c00515b611ac0e58acb02ce07140e489f5158a2b4c0778cb8800b019c567800501a718744fa40678396))))) (q (q (q (ReplayFast.packedGroup 6 0x2b22058c41b094501be25a89f500de0192013c017096a27d40028027058e2b6c06f80ef08ce1234244848f15ae2b6456e840501121a5464c8c7315e200ec564824915962874348829f15a502be199814680eb2b0c0df830680e314a42a4406f81d6078a032cac3002e03b456780ef15b6001403780630d862b5c20d80b3015e02c40328add19e201ac56580110d8e100a032cac3002e03b456780ef15b6001403780630d862b5c20d80b30812106c3498697186e18ac038800300ed018e4fa80eb158e056456180ed159e0b0c56582c515a602bc033405d883636aa013c10901e5008656389f5016602f405f802700d600845658acf15a201745698679066608e202ec0b3017a01ac017caeb1595009e216800500ba0b1c67840218042004c002806b00da2b2c56b86bf1c9a11c41998ad315b21c7c3048027076e36d4562835b005d017656389f5159e0174565806313ea00841708ade80c72b1c4fa805d15961824031813115b211c40e34063800a18240108db5158a00bc1ad833d076d017601080050d7e3934199828f15a500be05e849709c60174360402786fe0632010c2d105a62b2c7268ad2802700bc03a8ad700262b1409081230042119c23c847708e22b8456e8ad909e2110c2bb85ec8043004c562814b158601940868021004e001407b8add00c6041c57080b9091e037c0698adb1b8233e45638237159d034e03180f715ba04740698acb00ea2b5c0a58ac300ca047c56381b300c1047e03a8ad701a62b2c2b480270042041c57080f715ba1f8c56781670c8227d2083c06301ee2b740108013158a041c5678cf915b601d456b80d3159604740a58ac300ca01840d98ac702ce0752083c07515ae034c56580f715ba018c08e814b15860194010802700c206cc56381671ac627d42548ada80c7034c565807515ae052c5618065020e018c08f8ae1087e2b4c16282cb159e2b341e3869115b619d434b8dd704e62b646148ad480c703740698acb01ee2b740a58ac3021a02bc07780ed15b62b3c15582c100c6050208fc0d31596052c5618065021a0b4c1668ad3159a06fc19a8ce6820f034c56580f715ba004c562814b1586019408684f115b20224083811f15c20b4c56981bf19a1047e0838013158a03dc56e84f115b2138c0698acb00ea2b5c0a58ac300ca10fc2188ad30ada0b2c566410781ba03dc56e814b1586043405780ef01da2b6c56782ab058e0b040a08ae1159a191c34d8013158a01d456b84e309e21e0c56c40d381a60b0c56780ed02962b0c1678ad3037e0b245668087020d034e0098ac50246048408f80d315c1047e08f812513ea01d41768ad6824b01d42ca8ad6823f03dc56e811d02962b0c0108027000a2b6c6b18481158e037c0d9810313ea03dc56e8013158a01d456b814b158601940868c790c32022420a8ad915aa13c4614411d8042009c00280e101de037c2408ada820f01940868c7881ef03dc565814b1586070403a8ad700ca093c5678ad101da094c125810713ea2b2401d80730c562ecc34b8776820f094c56f841b13e903de07b8ac7023a2b3c03a8ad702962b0c0328ad1020e03ac09241078382018207bc11d159e047c0a58ac3000a041c07b814306660cd410d8ad2823f052c561810d05820b145668ad3066a34e414e4107823e2b8408e8acf02962b0c086835b020e0b14569833519921a1c14e410780ea2b5c0a58ac30382004c5628065004203dc0778adb020e2b64363874e823f0474567814b15860704032810d058e047c63c80b980262b14017802d010e022456680b915b1049612d89f4823b03b407bc14b1586070403a8ad700ca018205cc4890af60a1c0c4844280c335a45f6840a802701d456b814b1586018403280850372049456580b9159e03b40098add08ee18fc34b811c8027059456980270042049403a8ad7002611c456c828d0ab1004e0098ae102ca2b4c304802701722b3c07b8021000a052c0b8802f0036074c19983b706362d2a0e9c085024a2b2c0a58ac3037202e456780ed00ca321a0b2c0b902ca2b3a05cc01315c2052c561808500ea2b5c0328021004e0014163811f0172037c0848adb08d631ea05cc01315c2052c56181b9010a01d456b806100ca119c24484830c7e2b6456d869707aa02e20b2c0f701da0494565814b158632e403a8ad702962b0c0108027000a119c23580df15b6040c6e089f51c9a2b1a07bc0ed00262b840928acb02962b0c0dc807515ae0194086802f000a037416982cd15a62b3419a835d0502074c0be847708e2138c56e8ad9088616cc07b4013824a2b2c0a58ac3037201d456b806508f2004c0b28acf01da075c19a825915a50596009814b15860b0419f8acc802701d456b81251596052c561810d0042009c00281650026038407780ed0286037c56d8acf066a120423e8ad315a22b7456c83c91a2e27e2009c07515ae11e40928acb02962b0c0dc808500c2019431e863f18e61a5c00941d780ea2b5c23c81d282cb01d456b8479024a2b2c0a58ac3037202140328333190e050e03a8ad702962b0c0868021004e001407080ef01be2b6c240847d15ba285456c412582e2052c03a812502ca2b6c0b88143059e09ec0a58ac3037201d456b810d0042009c002848315be037c0eb81030c4219144fa416582e2050c167827b02962b0c0dc808500ea) (ReplayFast.packedGroup 6 0x387465d400985d62b0c00384b508d611e423b8adb1b822b840108adc80030bac561802f017200bc03086290d061884346867705d62b0c0e08add03722b1400480011596003c0058acf000e004c6e0803d0682017456b80271592017c0068acc80bf001c070827900c615ac2dd85c11b5a2b82013c0071b82031406184b513ea004c0138ad5083e344a02ec2eb1586070456e84dd016d00f6003802f00c2188433b82eb158606e4562800900022b2c007800b159e038406484b513ea004c002803d159a00d4089403d9b9a07bc6d3403583f209da017c00900022b2c007800b159e001c07084b513ea017c6348035007a00ec02e8ad4801f004c0438085159a2b14006c2051b9a0e14200400180120bac561800701c212d44fa805f001a0ee400086210c4e003c3318ac70366078435980850345000600380e1096a27d467f8061000200ba007c3cb15a100360068acf00120bac5618007019212d44fa8005001e00bc0dc81c103662b1456e8ac71b8201843108c7f00ca2b5c2548ae10e3e182419983b318da05ea032c2eb01962b0a030c00705d62b0c0d98ac71b82070456e80e1096a27d403c8569038d00be0068acf05d62b0c25a8a8713e9003e1758ac3000e038425a89f5010e021405a8acd158a282411c400d80120bac561800701c212d44fa8105158e06cc11c8ad106660f240058087010a13b2005c2eb1586001c0828ac70366038425a89f500be38fa004c2eb1586001c07084b513ea2b4c0df802f0dc6001c07084b513ea017c1758ac315a606fc00486390cde19240058acb066a07940078e1280170bac5618ad3037e12d44fa805f000e038400486b30c42002c56a800d006a00ec02ecac903fa001c06280c3096a27d4009803316b60f5c56c8ad719862b7a006c2eb15862b4c0df84b513ea017c00380e1001231a2005c4b513ea00f4006400995a60bac561800100160024564800d0c4231fc0f282ef1595003600380e1096a33fc4fa400980120bac5618ad3001a2b2c19a81a90ce230dc709400d800e2b4c0308ac71b8212d44fa800d00120bac56181bf000e038465d805d0c4218a434686b10d06061c5708adf0b7e0bc450f4061896a27d400482eb1586001c0708d0280bb050463a8cba804f07f41ee4007800e2b5c01380610916017456e406180ca2b4c013806f000e2b5c03684b513ea00140308ac3037207045628add011a30d40398ae080cb009c00380b115ad009e0598acd011e01dc56d806f000e2b5c036802700ca2b2c15784b513ea03b402f800501a618e40448ad9090a03ba069c0b3159a023c03b8adb000e2b5c0368027000a034c077cdb901be2b4c16680f481a719bc25a89f500be009c076806f00ca2b2c157800715ae121456c80890c6e194c2458add1ba619fc03b8adb091a2b842e082e5077203740598acd000a034c56980ef0bfa0ed46c2833306b60dbc11f8ac5001e0a6c0be40ef804e019456582af01da12d44fa805f00de001c56b848515b2022431f868b00ee2b6c2468ae10b8231ac14480dd01662b342cb856b09aa322a069c02700ca2b2c15780ed096a27d402f800715ae121456c848b15ba374c33f807715b6123457085c113f62b440b58ac6816701bc0138065043a2b2a03bc06f000e2b5c036802700ca2b2c15780ed000a11fc03b8adf002e037c1668acd09f601dc0038ad700da11fc0028adf002e037c16980b2817306cc56340b395a602c60df81c306a901de032800715ae009c570807715a601bc56582af01da10fc26d8ac280ef001c56b847f00de12d44fa800500e7046c56f406f82ae01bc56e802700ca2b2c15780ed096a27d4030807515a6001c56b806d085d01be013806515960abc07684b513ea018403a8ad3000e2b5c036800508da11ec2398adb15c22b641698c8e80c3001c26d8ad6800f018405e800680c312d44fa802701da019456582af01622b7a003c07300d20184238847715b2001c56e4061804e019456582af01da0182003c06f15b6120425a89f5000a323c0038415047a12ca003c02700ca2b2c15784b513ea03b46128ae1059a2b34348867518fe1a5c3108407000e1da2039c06f15b6009c0328acb055e12d44fa80ed15862b440398ae115be02c423b8add02d60082039c02700ca2b2c15780ed08f20182037c02700ca2b2c15784b513ea03b420c846b09450196122806b000a019456d8c8f15b201cc0378ad680e7019456d806b000a11fc039406f80ca2b6c035800500de2b742408073885a037a037c06515b601ac56f8027096a27d4002801701be120c57082b31986017602e8ad080cb01ac0028adf002e037c56f8065081e2b5a032c4b513ea108c01380ed05f62b842448ad9080a1a5c315807880c70ab428b405d82be07045614027959e2b7c25a89f5004e01a4035806d00ca2b2c56b841b15a2095456481f7007601cc310868d18fe08ec05f8408804f009c5708017096a001402e8acb0ab601bc31a80df159a018c16280870d222b4c33784d701fe287456e405d804e2b8400b84b513ea001466b840f15ae106c0598adb08fa2b641ea805d0d2e18ac1248ac9007601da059c0ef02ba12d44fa841b0076119c672406f857a005c25a89f5000a0374233806f01622b5c361848b090a2b6c56e8ad90b7a108c18481cb037a070c0fd8ac515a62b341b78dc703ee)) (q (ReplayFast.packedGroup 6 0x2dc06381af038a06140048b1f0ad6348c297824d06020c7c00e81f5040e376410180a7020e2b9c64f80710552162416a8d5709c604f401b816d0022046401280750b8e01ba03acaaf175a2e245a480eb0d8900960b2802500ea2c0c2b18325025a02c4482407583ce27ca012c0730abe079a008c3af1aae05c403a8011004a1e1408583bd02ba02c43db401180222d0203acbab0d762f3a012c07502c9004658b8aa117522f1c0878039056a0044012407580de14e403989b70ac2019e6518910806f0ebc01b811900ea019c5d38b910a722e9203acb3f165614e459d403797be2c5459c8be116fa11b428c80be80130e141bb8d5706fa047c26180b7030a13cc27083df00da05c422d8289001200dc08a88ad11e224944f689db00ea254a08ac11f022a05646c38923129e1d8c4764159924205744d94115823e04546c385fb028f307c4d84115822a22fc01a8ca6822b0454654876312b504564968c2f0e121ec201bc4c308b613cc1c283771aae138403683df016e06140048d8d070202ec08a838506ee130c2798425023e0e043c28b0b006d04c61c58d1c822b130c6c6838101760ddc1c2811f09e6109408a40098d42149c1128008822b1e140b28c71022a17ec45b41158b1617ec45a40b7898613cc1c283771aae13841ef848500da0df408f845b07020454040818b0bda006c0a381310a4e351c05b81590f0a0ebc271816502be059c5fa8bf319361e820b3c16d02d605f40b3817b162505f66098b531772070c033417b82ce2cc45db8cbd1c9214320b3c2bf02ce2d445948a310a1a03ac3328b9c82cf06fc033415f82ca0ebc1fe815f02da05ac58c8b8518062d145d58aa707d20af40758c3717390596582899482bf2f8c5ee8b0510fa0fbc44841478a5e2c7a098c4c309e60ddc1c2811f1b1a04c404085ed0a46355c270848500da109422d8d4702b2051c60f8d8711c5051e4df89c51386162c2b7413189860ddc1c280810bda13cc6ab84e1090a01b40b8837d023e116c1c0815d0a4e351c0a38159148a04c40968ab70f6105761828a5902ba329c1c8838b0f4d05763de8c1f0f3902c61828a59064a057449d88c3016224bc4a08ca9032e2cb20aec15d0286065c086415d969e00641df415985ce17420abc9491bda21b20a5c1dd169d051e4938d871249047e261850f08b2047c6ab8dbd09c1050e4da81dd0fbd05062618a4703e6144427a41338f66246c6f6892c82631ebc096885e824b02dc1a4412393be29243fe4121832e2d3a08fc4c30a1e116430785ed039e020208ec7bb025a250a08dcde3137a37b43fb411984c20992089c3051afe05c45b941118b3a332a086c391194d042e42e89170f5a37b449241078bd201b41fd8b5b0402151a082cb030fe503fe68e835f1a22192c34840f78242064207ac39918a103ce21b84c8818b031463240ef8c122dfa076c52f18990386299827c81af065c08840d386a22f0a065c319164d03167128898817f142415240bd8bea176470240bb817e22bc05e80ba8187146c41f84e6817f02fc2fd88b0817f16ec3cb88b0817b1bfc37e8af681772db445840b982e613a205ac24714a902ce096819e8163252409687be815f16ac6af4099860a0c9a046c3890c2100861c480208113143c2618d8c810f1adc29e40798a4617646f7858080ef00142f38be480eb17cc1ca83030c0a0c942808d99169e34645b940738ac2157c4c9406f911625c41f6899680cb0e9c62e85a680af015c697406394e217e2030c38b073224e202fc24118bd017608c8af2807b12841f785611bf6150426685210b96281c1098219097e13040ef81db05b231f201dcabd0bd900d60f388f8806300c413f8285059a035a017c59d0c19009e2b185fa804309a41af40138a62229a007c2a906ee2b04230400d88ca11841ec844280170c1410b8b8b04e21a640cd8326801308c45ad8544800f0c0c5a38d78800b10ec2c2400385a6372a000c0091596093c0048acb096a27d40028001017e001c0708acf02160ab40018acd15ae2b7c2ff8ad91aba15f4225400995a2000415a8acd05762b4c15e8ae1000e03140e68adb055e2b3c1758ac3096a27d40028ac7017e02ec07083c900122b2401d8cbb0c4e18ac33186a715be108c00586791b4e2b74562851913fa19ec1c984a6801700041758ac3096a27d400380e100122b2465d8621190a02ec057400980020abc12a8ace800b00040038105159e0acc57082af159602fc25a89f5000a19b43104005800e0414567800315ae00041578acb0d3a044a001c00105662b84157855315950006175800701c212d44fa80010016000c6e0846d08de1b2456e8ae1159601d45688cc515a5000e25a8ac705d62b0c4fa80051596000c3108c8518fe1abc3604003958e001456582eb158612d44fa800701c233fc00180991739001608984b513ea0034567800b000e038406480051976188431486770d06002456684b9006a2b4a004c6290d061884358800d159e002c000800915ae001c070855315c22b7c2df862305c627ec1dc828915a6267c09985fd0ad6164a006c00b000202f41758ac3000e038406484b513ea001408481c915b62b8423686c915ba2b2c56886790acd002e000833300162b2c05e82eb1586001c07084b5047227d2005c333017a0bac561800701c212d44fa82ef1592) (q (ReplayFast.packedGroup 6 0x19603283a70c19043e49585611221042e1f189e515ea27ba071cbe907f9036e4e18e3113a5031e277848707c102fe1f88452814f20d41fc409d91ee25641c5892a8117115c0458548812b031c06d84b680eb06142888d7e807f04d40d6403d821212da011c4610046117201cc43b1abd00de04981a2801300e4004838106fa00f401b88a310d6226c0ee807509fa13fc2818501116e183c707860b071216242d580bb07820e0445a837710c205cc1be886b03ba1c14381828905be0b645c98637115618bc62d8c71084e35bc01f809c80eb0e0401c8377006e00f40048861113605cc6298890806f00e4004803d06fa0a2401b8c2f12960c140b9894706c20e2462984fd13c6183c4ad4043973622fa01bc07500720e14004803d06ee32ac49081dd077e010c01b81bb033d010e48e8d9f026500de0ee83770e4a0e141c0828907860efc158838918ca183c306892b09fa16242d582df12522e4c053851f124a0694021803718e101d601c8385001200f41c08377025a26cc03a80bf021500f601c8009070a1f9401c83850fda0df41c0838500721ef43cc80950dbe1b6c3e687fd0fba00f45c987f4812b0ddc1c2803906fa1ef407186cf0f621b8408787ff012a2044707410f8a020e4464a86070efa146a071c38500721fb41c0838500721e641be8377070a00e43de87b10dc21e941c58b930fea038c3fe80c50e361ffa071c6db0dbe1f7401e87cc8073038c01c826c820f00a448940e3807200241c0837701c62164587885681c70e04004813d01c6225444484bd02e613a427e85fb1b0e0c7470788a481c700241c080e30072360c44340e3827a0e041be803918b607745878866812b16847078c650a26175428a83ab05e900e608a8151070202540048385020e307c1bb8353023a046c0ec8169028617ec07181730071038e43985631726225a01ccb21147a068408781450072038c669411b86ee0e14004811506a604740a880950702307c095811b051206740cb82a1054e2c845b08b5d021e051402281f90cd104ae08a815106a60ddc1c28009023a0e0404a8107183e0a245928b55021e0514323861b028605cc0ce888710e60a9c2fd812b0ac6087c5b54143812a04f61c0838502371e346c385fb02361e6a08ec0f7031e073c6c8411580120e041c28095020e307c425884710921bc43c584bd02e6379c4298b93109a2adc062884e817b158c05e409586fa04541c2813d06fa00241c28115025a1ee425e811d0286083c04a854a8287328c083411d822a00241c2837d028604b408e87b9097a19643da414386fa0e1408a813d8012041c60f88c30f6e24fc0b98ca7024b0d4c1c483d2822b00241c28115025a04946c387cf0fce12f432c8b930fed049608a812d024a17ea010c5ab0c1a008464f4125802e046c062838507022c0c5c983c482370e142b2811b1726041208dc017018904561c28733022a1b543e18d870fbe17ec2b28af70fb504560048d87022a26bc4b485fb0e9a159406289aa822b041c08a810700120e1408d8125135205cc3ea4125870a32fc09685fb0ac62e4c3f4411b870a0024083810d194e0e2408d812d0fc21fbc25e860f09fa13a208dc1070012049c1c28ca70712043460f837711b226d462e818f023607641dd815106a6298c6638b62823700241c289a90faa05cc0d0809307860e143ea8009135205cc16a8ca3169a35d208ac17302171b746518d7505aa083c1348b090551041e1bb83810012041c42c8857097a02541c08377070a042c1bb8381020e215c0048859097a196442a4107820e0ddc0048385025a1eac25e87a9070a0e041bb84cd0cb20f9c085ca530215041e1c28377070224142fd85631726042a075c38b061617c4075833681ff05cc65440eb81fe0ce203ac86100ea1ec205fc173135a04b444d40b783321b82058c269193d029e48c8861149a1ec2040c173016501d60968918806f1124234861e804b12f4537400986fa0ddc1c2811f09860e0400484f509fa00dc012811f00ea22943cd8a9310d901d603a87ef12462b8c4da407580ea37b4549894880eb1ecc3df87df0bf2328c2fd85db041e13345f480be806f00246c384c309ea0df41bb8381070a13f414484e3016200dc03a83910c0e18142ed85dd06be0ae404089b3114629bc3f64081810a14745498a0703b6077c36d87dd0182133c32b80d6801300246c380a680130e141bb811f0702002409988628013029c1bb838506fa047c1c0800902ae1efa004c377070a047c00484fd070202044528a930f3502060538377070a0024288808109fa05c408f84c30bf6328c1078d7504d20c141c280b70fbe018c57480bf8a72046a05bc38514b2050c0d083c301260b5415440a7870a0ddc00484fd06fa047c05387ff13c22a4c4ad40a786ee0e1400484fd02e20df41c08289014d02c64908c2f15261ec2053c0a7124230bc3d888610d122462053c03700eb0e445bd8b72806f0854655886a804b1ffc45b892d15c62712004c38506ee355c261800909e613841ef806d08b600dc012822913920d4c0924025898636341c283771aae002412384f309c2121408f8cd906a60d2c2d78024806f0e141bb8d570012091c26184f309c22c7c297824d0102073c3b04025848e317c008c5e90aad002626184f3070a0ddc6ab84e107be0df408f83810512) (ReplayFast.packedGroup 6 0x262023c379001f003c0ab8087001e011c03780cd00ee143c1be80c280ef263c49b850f00ee2602061c81f09860224279898d084a09c46b640778c16183c2c4838900ee21f41c0881f0b5207741c187cc80ef3484653826902e201dc27b80c313190336007850f010e0334007806f008e17e42ee84c301121164279898b02e21094638858902d1033655b8046811b162404640c3884a31c2037c04700de25c455b897280df011c061898f00de018a061c00f156e259c0a289810d7210943394047801e030c4c38c1f008e233a061c0c312da021c0078987183e233c04480ee8187261c4c28087001e2584061893312fe37e460f84fd1c0e233a061c961018621dc18286730986143c22c817102620d9446782691b3a324c58f40c3930a25fc24e8a2d07061f2204cc3811035021e007815702f9011e2878e06804b005457b8c65019a33d2007c01502b2003c0238087004a241439a896d102e144c03284af05fa17542c4859d01ce25ba012c047001e00944be85a10cbe307c4654025801e011c043802501860dec25e80eb01321dfc6f8878c81d70f1458740c386fe011a012c90706fe1ea4012837b10a9021e1be8047801e011c4b4890512da002440b8df110e20e0c3e181731c1e319427e838918c1011e0078087018603ac4988975008e1f12075c4bd01f203ac04c87b481d70404587814301d621f2080c4bd0202383c27e8a93113a03ac3c640f981f21f22061c0090706030c4bb897d10e61d4c40c40c382b2003c0438009018604120aec4dd180d030e1c180c310fa37c440f40c3897a38c41f3889d070621d43f880c2820b1cf4062410181321f1a075c38301d61ed407cc1730fe2314a075c4bd070603ac24880990f8e1fc428d40eb8b42164463240b58a5e1bca04cc7f10171021e007890b122223ec4838909010e227442a408787061ea4023c1dd0fe21472010c217010d003e007802112e225b44b9837b10e2157c1be8c89102d00860078021013224444c3837b008e059204cc0370132157c1bd816506fa207410b80b51b42234205ac3a31c0e0d44057ca0b09be02d204cc37b10ee0c1452c837f0f9100de485855f121d0086007802102ba00dc1bd887d008f0df440f821706fe050c04c403782b2003c010815d06f600dc4bd84bd155a234470384fd06fe02e43e54037806e21cc1be8c89103100de25e80370746381c32f84fd0b12139c2e285c7084a124416a837d06a20f3c22e846100a603e201bc37d155a20244e088448043003c4bb890b130e261425e873b0e7200844c185f50bb217c44678e070cbe13f42c4897f18a6139c2e285c70ae22c3c252842b08520ab413a8e31008e059a010caad18ce233a007c159001e25a44b8892f120a25b44b9855f004225bc70583e7001202bc40b402192da25cc2af8aad1192008440b882f1836162424880eb041e00dc10b8870806f0c341a683831b261f0c093805702e600dc23240eb982e14f413485230b0100861c08871060a0082007c00f02f625da057c2dd04e2306c14a8d6d0922024c212845e801f05f405784bd0202003c08581770a4a03ac4c7818711a6091c082881f05ba09c45c38571041e14e410b858909a221f40088127069a0cc2082c4bd07020594651853903121342075c55f01d62344123889d02ca0c341a68381068a20741c4827106c605cc1c18104801f0564057817d020217ec4c7898d1622083c49b800f097a05b42674189870a050a0c3c30b0716376c0c2c009103d04064c3893301d6233c077c24701de004440240ef848e16dc0778877060a328c52c820f0f920d4c12f8263070a040417f40ef848e260c1868381069a206c1a2827101de04ca0bec90b02bb243c55b8910815f0574057817b92f62adc4be4177926a157c49b416d82da21f410b8143070a207a0b6c60b070613f405c87cc801f162441785c50b8e207c24882d5070a003c3e68093070205cc6be887c82d730640afc269192505764bb80af815e109425e815f09cd031e165820d018e301209ecd3b027a2c720acc15d02d625744af84bd12c2240c7078c6509fa0e240ac89630a4a02e43e0816d0bba376c004881482db1794182838310dd05ae0b5897712d225f4459806282d705740b6816b02eb1cd4062416d82ba25b425e816d13061fc4613416d8b3a1cf45d185cf002a183469a860a82bb05744b38965156e25820aec15902ba25a44b7896d084e31c42c4897112da25cc2af896912de109c3058441096225ac24e8c1082d302341b0416782ea05dc63e415d82b2059c0b4815d12f605ae25e866a82bb05640b3816907e205744be8aef12f105760ac816702d20fc40ae810b084e05ac638415d87e2382c0ae898c82d716f42264169930625dc25e8c21184e05cc27e87c9026609c41c2881a82cf2434485890f1222157c43f415f89fa04d20aecda30e1d05665588c2b015d031e1f080c71a8102b629785ab0b0d014605686cb00a201c20abc5a1199505164b988db130d050e6598972827b14d45af41358b56182a099c60f0c160e242c4835f0bc215c2095c8c902f22412036c171026101ae271843c80d30e2c5c18c18802b01a41a9801480d301a436b81270e86360c399406980d601a400a863103b201b43008d9d023b13f428e40158e86005460f870a823726042b089de822b15fc2c282cd180d)))) (q (q (ReplayFast.packedGroup 6 0xb540b7813f02b6016c03b8b030ac2036a03bc5c702ee1f6a023c047079a099a02dc7f51bd61e8a027c43500b6028406c809916de099a013c233004e0462019cbc508c900a65f4832d00321f5c1c0838300ae00a409b813b0156051c019879104860124027825c80532fa402b837b0276064c070824300520974024807f08ca118c04a812a8053013c17f810908c900661bd8375075e0e0400c83310bd600a403180a704662fa40368187033100a65f4837b06ea0e0c1c084b100320cc40368029003e02f403e805b00ee099a05ec375070217a42f5811501220ebc06f840d033900a60368233017a046200cc01906f60dd4031823309620ebc1c08be900da007c0cc8161182a2fe200cc019065a049c1bd8375075e0e0c5f4852f00da17b4261819b02450066093837506f600a46bc801882fb26fc0be8918835f0fbc4df41898bd606220cec19d035e2fdc20e8bfc833b2ffc0d98c00831b24944f688f1037620ea018c5350062067200cc11910720062091c01f00da12c40918161837a06fc4dd412397f230540b081231701062e03182330315006600c88fd07220e5445d418b924a23c44f2830b037103fe0c580ff14a226cc4e288e1135a029448c4187803e12c460a8bf9179a06340de81bf030d063e2c2818f0afd06fe1f583ef134106f61f683ef133103ae469899301d624420ddcafb13c906e64928ddb107506b60d6882a832330540c8419b817a066c2b28209076238244de40bd8ac602f40bb83b1133502de6ee80b6836710445fd41af882e104c5fc41ad937e376c48c41a5861e037c01881a483532b9c297859b16ed036606c82ff04cd06962f4819d01bd055607981550065068e47b87fd13a637a449541a195f624620cec4390b09066e4dc8b0f139503fe07f89ec833321044f7892b11ee2bec4f9419784e21ec20c9cdf3032503fe3fa89cd124a03fc478418b831623d20c9c52f152a02ac019415997a2056401d40fb971e03ec3064191931e259c24e8980831f0b3413f418d937e0fac4d1418b8ff224a46f489d0831317a41f24187922e09c4413417d84e220aa0bdc499134905de1f78175899a177c29d4121821a0484655416d801e2622046c4fd0119059e2f4816701bd05a663283430189059e206855c828f1a7c261814280c717ec00bc1470e8e018c00b80031192059c4384017828e1d1c03180170aca000c46f888f02cf2dc45f4814682732dc45f44017828e2fa41178017028e03145f48063041e04e2031c14717ae0f9c0314147828e003c2b285630006059c0a3800f0ac6000c00b85130b42383c27e851502ca174c248851b183e23a202ec15900b9051e6c3800306d2000c0a34167983e23ba082c5a3081e156a077c03301de20d2001c1670005040600b85291af234f409e8a4f05b60524080810507b60c5408a41678a4e091c5e88a69002e05365f4814985b608c4019413d8a5229a209ccd87183a224a098c3a1029a0d2a069c3d70a89015643c8c54809700cc07783f30a8900de25784ad0131004610685828007000c123801702a20d4c402813114c600dc1b5801100fa16842d28263139e01540b74037869e0be40f68c0f0096091c00b80370272034c03f8159073e2f4c04c413986a6091c00b8ce114160d2c008848d029a169404c816500fe07b2074c0e90531000e001856302d102be17b83ce806f0c640a44003806e091c00b8353015e298c62f81eb0022190c246800281f716d404c40af848e005c0a88131027201f40b74037806e01861a98247171900de01b87f30aca1f2201bc247015e00dc4ec895103ba03ec186834d1af60d1201bc0af0aca04f401b8061029624ca057c34f02da02bc0b3416d8aca05a66c38060815f0e8c0578e0682cf361c4f5413d92fe15944ec410785ba325207dc7f3137237b445440ed81da032637c8c9280bb01742f640ab898a050a039c0ab11a6244403680c90f9a0dec43e807312e503ae4c68afb103d03261bf806c814b0e6438d406d815626040078993126e244446983990be60294302897d09fa01b46bf40c78b36366a055cc1f001e361c46a407386162962030c00f131201cc4c8402980522304014806111f500a6083838b00522352053cdd90509021e2ce8087005d01962ce806505fa312a043c0c70279011e0648c2c806f00dc488400f801e0dcc02340658a260192037c2f701d5011e023817500dd01de07d80aa808f021c49b807710ca011c6f687b4802b00540534165802a1f4a02ec01500b9056600a8192828700544504131802a2f5201dc0150075019600a8064825700546474105802a0f72080c01515f1000e00a800281f3005452f40ef802a3602075c01505d1037e00a8abc819b00544e440c3802a227a04cc01501bd00ce00a8032810f01dc0078099130221f406183790f9a050c0ee8a2d149612440b88b9b010d030e007814509a638c40a187d912f90266007806f06f2307c70784fd01322a4c4a2879e81332514466406f80de003c4b8896d12e6157c1ad8aad11920ea40954087834a024c28e84d3099e2c3c27e83e709762cbc22f88cb087610cc21b81d080ef0dd4007406f80de01dc49a8ab7126d01de023800f00ee263c4c087cd03ba02a41bb881e80ef011c00780770f9637b41ba887a80ef2adc037c933130e011c3e4897f1bda21dc0ee89850152) (q (ReplayFast.packedGroup 6 0x20c095414f810619720a4c0830c29030604180c0828b020c31b41438106185a007c003001e25f20a0c9c70dba252a09bc0091061034604b8aaa801f0034439800f17d2083c60e403b995e00ea001c9d50bf6000c60f88e6800b14bc00240cf852a20042b9409f910a1e6404b8806810b020c26684c1097e31f2041c063010a020c36f4085801a1c1437483790e4d020e041800d0e09020e04280831afa1d52048c137023d023e0478091019e034404f4017802e21f209fcca3123104ee00680b4826f32ac08a4135893a034c1de41318a02181a095c39509d60efc16f812a81c306d4070405f86a6017a05ac063116901de1488aa880db09a460b4059872201da00bc01700e601b405a837907ce04c45f482231b0e2fa42a183150e920162098c7cd149a25ca05ac0730a4e02d2091c93705ba207a05ac54500e501b65f4820f1946244c0368910815732bc6bc40178156005c46940ab91aa0ec4469407380e602d4499407380e6048c467407382da0e54039890b12fe04c40558c4f0f9104c6713816c816b01cc1b9890a80e705b44c385ef06b602d403941238246261a055c4fd030602aa095c30315da389c6d08c4308f606dc53a412380da05b208fc063114500ce2d586610065046663885c5088e14ea08bc0e71776376a08ac1151242003460e885a822b083c5f48909123e003442d89210ac60454644880d070a01ea08ac9211212003448f856310b632241be880c822727cc1c88958809f013c405410b900e20ac03c8a3282130dcc494410586e6244207fc00d10f903de5b385468197032c42840f38a561522064c80f10860e44409404f819223c200dc01b11c900ce2d58033009e04d205ac0030bed013e027815d016903ae6578be881c7018c4d940e181e233a206fc5a10dcd00e61c8803881b7018c4ab88f5071624a206cc4270d69034e1c4860f0c1a13f42c4851f07761722065c7a5025a238205ecccf00df0d3c0374079813a201a01dcbe9001d00d6031898e803710ec00d8c4711ed006e044801b0f4a0de401a80ca803710ec0ca84c317ca34c4134852f06da2f940b88719117e03cc05e8d75003600ec42840778bc201dc03c40398b161ad430384e5021900d61dc803511f2034c01c84fd098635646c684250d6a23d201cc0390c0d034e45f88f911ae034c27e8df911d5034e006811310a1032e1bf88c68193085c06440398b12162c01c88f48193003442840c38b5a2eba03fc31900fd012e16d81ff009502f621d8bf0816f14a4583406f8a4e1b9c1238559091a02dc098806e816f091c29380cb0ab23034069814880b315142a38059002902ae0b6850112ed029e1f983f5019902863fc812d137d0276415812d0f1102660c889df02f6263a008c43500210256145835e811710340c4405f862e017a043c5891abd01fe263863a80fb05cc3f5407b80120e1a03bc26913cd01d62d085d080db000c1d8406585f2303a02ec6cd00c9016e6758e1480af045c045405582a205ba029c39d005d01260f481f10091013e2d58bae8093333c2d985b1013100ce1d28b8e8057276c3fa81dd12a500361ba800c804b26cc1f8899c801b089c1c1800d023e0092013c3ef08a100961c1838100c60dec00680250056013c0138747009200ca027c1370276003429785ab0192054c2ae816702861374305402b86f6018c1ab800d0702014c0128027009e00ac024c04900e615840bb404f86ae0e04006852f0b5603240a9855d081a324402783110626059c5b480c300fa099a027c331152a030a026cb110b7e2e1a024c91911c2251c0be8c18808f05840a2403784d627b2019c953124a1fd447889cd1bd224941c588f08057254c4f2892511e2391441d4029808e2792013c09d034500662ce80870c1500361ab800c8027025c14a400d86f60dd41c0802b0706018c00c802900a600cc1d78027016e0634036804f001a083c110822d01fe055403a804d0ba2175c2d28036801b0dec1c180b707020dd4198826f0bd60c042f48311062606b41f781ab00aa012403e80df02aa05642068013001a09142c480370c0e053c66f405584ce0b540b2814f02de07640a08e310782252a015c375070206a400c4027804e01b2014c38107060154024837500320cbc09d8137065a013c0d4802901c600ac055402988ca118c256802880ab0cbc09d8137065a013c3a382630486015c265805c809f013c03f807d06ea0e0c00c805b00a60dec0368027075e2b94031825704a202dc1988bd101bd013e1ba838300b6014c1bd806d003e0ebc031823302c22a845fd8423009e2fe402a84db02dd016e0b1832f024e0dec00c8375075e0e040d4874704c6018c075801f0df208cc0b08bc709a605f2029c22f0a8e17a4198404f809e2a8420d8bf6809f10842098aa2809b092408281648067018c421806313e224b44ad8e4511f100a60a38ab280330e0400c822f00520dd41bd8063041e01b40cc818d0ac200cc58881ae80671504019810a808f2494138883a806737140c5402980320cac11682210325006600c802906620c041ba837b00c60e045f4806d03320634119856102ee06b200cc383070200643eb80290662069401983750bd617a408a843b01ee35e4180837b008d00ce024804d00f600ca023c43b00da009c3eb83af009e0f9c029804702de136c05a858904ce) (ReplayFast.packedGroup 6 0x18c46b41bf80c620920dec063110906ee031893c8373018c4d241b780c626720d9c0630fd906be03187fc835b018c3c441ab80c61fe20d2c06310d5068e03188608343018c428419f80c622420cec06312ad066e03189be8333018c463419780c623820c9c063105506460318840831b018c41b418b80c6204a0c4c0631079061e0318842830b018c4ef418380c623aa0bdc06312b505e603189f282ef018c4d3416f80c624b20b6c06311f105a603189c482cf018c494416580c624520b1c063101d0586031892a82bb018c45f415b80c624620acc0630e51055e03188b682ab018c405415380c623da0a8c0630f79053e03187b0828b018c3ff414180c6201a09ac06313e104ae0318798824b018c3d2412380c61f72084c0631385037e03189bf14ae1fe2050c37f00c60dcc00680bb014232ac49440db80c6036c4ab80df0211046603183031102006206dc06313ba018c06d80091079036e03180db0ff2077400680bb0142017206fc063001a02ec06d87f915c626fa06dc06301b61dd406240db80c60dfc4ab83790232036c1bc80631252049408c8063001a02ec1c28ca3107a037c10b80188233018c4f78dc3070a20f2088c063108220f42c5884281ff018c45b80ff016904161a78151068d03ce1f980f281a3143c0014015814e0052060ca69009501ce039809a816703c4060409599da000a040c42500a713cc001403785b21d9200ac05f002900ae1f58016805301e40be8b23025a065c050401980321fd4091802900a6249200cc019025500a64168019824600643fa89bb025a002441d83b913b600ac02e401986f200641dc8037124a041400c89ed02421fd200cc00d115626ec00c811913760e1400cc02900321fd41bc80948033003445580291342276c00c895301a220ea014c0291376006409a802b0fea003445580b308b100a60148379001a22ac00c895313b61fd401589bb025a017441d8377005101762968aa88053000c00c800d1156249401487f5005602044dd402993b61dc41c280c5005100664ed805d06fa0064014405d93420df441d837f0fea025c00c89e9001a22ac4ed8d71137610940968673161e000a029cae3137500660a28141022201740298018828b0bcc5d1814193ca0ee41b989250256003445587f502ae000c0b98b8b06fa20ea09fc3890f0d04d61bf8953001a22ac09a87d90a1e24943c98104826b27b41bc892506fe254c00688ab0722041618283bd19460d7c14583851075025604a892481a72de46514095812a0ee40954095907606544a98383020a22ac4f683051946034c04a83bc80d301a465141058bfa20ec1ad838311560c14651837f12a600dc08283bc81a720ec4d08953071e0e341c4876f0c1a162463289e9015220cc069849f0926053a069c2dd026900a641d89e900521fd41bf80d28053003445589bb032a04b409f802b06e6249458780030112143c4f28029026504fe4dd800d115604b40cf8171161e04de22c800282570dfc4a940d392a6370c06984a1002d048e00688aa82331fd457183771249045e64a81058516279a07fc58b0175000e031800280e718bc0a24057842e0c8c2f0853f07da005a010c6b70a7d000e02b80030bfa00844e9807301aa2732039c057020a03fc039891c8043015c01089cd06f224745f4820f001a328c44d4105870a20c2010c021011b158400b402180ae0e14010400f8b12327a001c00f138e04144e984a10006015c1c2837f1062252c6e18833011a146a082c003001a226c02b8379070a24744188305020a037c44089cc820b05a400140ff86f2015a03bc49b002d009e013801680cf0fbc00b405780ce03fc08280630fca015c48e800d1136019c1bb8831028201dc09689ac80af003402b8caf1946018c5f489cd042e04da082c063138d03fe031894a80e700346f8889a8043003444d80211061019e03380630fca26b4096837319562472033c00d00af018c44d400180ae000201dc92d1256162c49440358a4a046200bc06301fe04143e68067002e00ec4c94017820a1f3400b8073126e00d41c28123192904160398937002e00d44c08575030901ce1bd887d06fe1f344b9812d19560412033c3791221005e07f801706f2002440f811700e6085c0334117802e1d1406280d4802f1f3400b88d3060629644b94017822e14dc190833301be005a08bc7cd0012207c039882312e500462d880108037006c47a4101924a085c43040e38c1e123c306407780ee0ca2059c171016503860318946818306d415880e10cc60302017c12b022e038c4a3800d112200bc4df837912320c146518ddb042e01a44dd88e101be25cc4e184a101a500be0068891005e23846d0878f041e054a017c13f071205e41c4802f1386038c08b8947001a224448c8b3d0716085c47089bb02021e544b9413f822e251c4468117128e0ef416a8ba282571f7408b894701c607742ba83bf13860e241e1860f05aa13f4599851e822f003409f8373025626fc006889112320c1408b8be9137504fe0068891027e0dcc59e821702a735e44dd413f801a0dcc095c20f167902de3ab80c50456088c095875f1b3604fc1b980b6827f04ac4e2822b10561d5c4df806f06e60684470412b82561f74071800d1122083c4a38ca31b42313c48c88e1071205e2095c20f001a22441bc813e8107))) (q (ReplayFast.packedGroup 6 0x220425f8187039e06040a18b4f0caa035a045c0090026022c1bc815b02c613342f188810121022e004805d0026056c526814e803f01840e3800d034a007c00c808b0332328c107821719b2062a045c07502f601840e381c50732029468e80f5008205c427e8002803f00340d2801301c2293406a81508027003400981a50116062c1bb81c7003e004c0458099870a062a045c013001a06941f3809906f2071c0458ca28133003400981a5051203840a88ae300ba071a009c3e7001a004c1bc8099033e0e140c9815b035202dc2a540998026019c048c0d50031022e107821702cd004e004809107ce026400680130116019c00c854b041e200c02e812d0139022e03a805d0115027603a8145029e02041828116802704ac00981dd02390266006811f03de32ac02e811481230024006807502d2048c0cf812100ba056a045c163031606340c380df169d01ce0208527013a03e405380730115020665181f70651011e09e814c808707bc048402b95c606ba012c3e707e2069a00fc1e5195500060068001004a007c0de819f03f203b401584bb01a2020435c401f804a007c03180430032011c0468e0a808703ac02140978032011c0468174803f010c0558075013212c40128019003e011c0468c08804b00340218075016a0094028c13701a205c43c98ca6804b01d40dc80ed0211000603a8185001a010c08f8ca3041e03f4000807502350006006811f0086328c00080630336009470540018012010c0af818d035201440af837f031a06dc0d9809703de00020afc00d023d0146006811f031a07140288019042e057c60b40518156010e004805d00850006006852900a200020d3cd3d0031010e0b2804301da056a082c3010f0d010e0b2800902c60414021413f841e2fa4080410580ea058408a849d06fe071c6e18833071204fa021c00d0346002403a816102c604540a78575038e07dc0218329034e0d3c1d1810103b204141e7413f8b12034430840cb811220a4001409d80822ba2030c00900bb0de41b9813f0642018404e80cb024a060c0cc805d02a9027609f809d027e0c0c6d08881033504c610782170261051e0a38168813b02745cd413f801a0dcc0958141034a04fc03a81fa827f069400984fd02ae389c0d08315027d07ee05a8575023d04fe095813f03ba047a09fc13f077d0286063806280ff028403f41a99be20062002c017016a05040ab8005020e0692002c14106b601ac0ab811f000a067a00bc14106b6005a007c00f181501f60a086050bba01f40d4806283f3067c01584cc83ef053c096815a81db00ac71840578032015c05a81a501da023460d41f5801a0692098cd79003100861f88020810f2a740988425010d07ce25e802f805e064a0f8c16901c20424041819683bf05e40bd81e71b8506ae0b88094834f32ac0b181650da6053a0c7c20f01ff2fa402740dd81fe044410b80dc80df37c40378018828f055c09681448267083c10b80fd97d20062007c269001e32b2076c0b500ee06f206ec06302222e1c01d40d38a4a14fc705808d03d101f600c85250a7e376c080405389fa014a035c0ff01a5004e095811f03ba004c0d1806b01ba03b409d807502ae367c03e804100a501f603e80fc81db047c09580090aea050206ec12b023e00240a081a70379031603e809480d705c40358041000501ae00481410256047c0ee806b015202d2035c12b03ba01d40ab844f1865004e095811f03ba00240a08013169e055a009c35b023e077403a8017016a06f42d482dd00260d740d3405b80b601aa001c4f50005022627c800280fb10ec0014073886e000a020c4c3000500b6072863280230374008401d8112000a00bc017051203b2002c1a3000a000c03e80c4800b0a2421d852f000a063c00e802d0416051a00bc1a300c6005c2c480ff0082197c30681a107120c2c6ed4041802e02d4031858f0b1a0a240f681a3023e11140ea81a505ba0a4c14a80411b8615d4054838f03be01ca00bc28903da018c05a81a301a6047c09984fd18c6005a069c15700c6068c57d80d30341067644182930337208400c40d38346018c0ab8189034a07b40eb806f01a506262cf83910bba376a0c0c075030e04341bf818a81ab01d406a406d842e20bc2c4806d193d04d6006815681bf06b40ee818a81b705a40cb839902b5034e4418018818b0dfc09540bb860a0c0c0ae4075818a01d417c82d518ca0e241de81c8814306040014063801a02ec06f818901b6028406981ab026a0674090806281bf066c06981ab001a02ec06f8a4d1046083c1f381678a960062069c3850312059c06d80a1033a04d41c883bd001a034c05d405d83ba01720b3c37902cd018e1bb81668053018c01441ef80c632c200cc0630031010e03180428077018c01d40b780c602da00dc063003504060318100805f018c017409f80c6027a065c0630195044e0318112809f018c027410b80c6042a064c063019101e6031807883db018c59141e980c6237204ec0630139009603180248133018c04c404780c6011a0bec06302f9046e031811a821f018c08741e780c608ca0f2c0630429078e0318b3683c3018c58d41d780c61c1a0eac0630e05074e03186da83a3018c37041cf80c61bb20e6c0630ead072e03187788393018c39841c780c624020e2c0631299070e03189588383) (q (ReplayFast.packedGroup 6 0xc8409f8003860a000c192801103dd000e00883210006004c0a38caa80270024001830506b600540c9801701b6376c0098062802f00240c981cd00de001a00ac0090022001c57181d1035a01bc005801115c604941cc80428007001c1be8051000613f400380010022002c2dd81f309d2139c05c842503a606b400a838906ba038c3068589002e006400d806308520674059851c80370d6402483cf015e00f401140178b12220c2d58062802b0c146908ddb04d202b40314003800e000400883050c1e0e246538015003200240018173035a376c01980628007004465381711a420d6c19080c5000600a40be84bb099d0056004860f0712348413480151926018a00ac0110c1e0e2465381711a42182c2c4835b064215ac638802902fa10945878094802705a400781968017002c1ac80068017018400580110026083c0404013800e0df402e80070026031c006800700260df40f6800b00c6068c03a815703ae067c0a0820f15f600740d08019052e2f5c29380d5013e03dc1f38e3100e5002e5f480150026001c1be805d06fe003400c819f0326048c0ad800b01410056009800717d20064033837d06fe003417c84d300f211442668045042e08442ed85e3097e13040ea814904be0194323823506760682009c00706e604ec0b08109005600461bf8007801a001c030807a800f004c00880150002001c0bb801700360de40b7401b82f60e140c3806305ba0d6c00f8b87019e083c00680dd01f9005e00a8001000e0de40b7801719460e0c0ab4017802a00040038385030e04c409a4007801a005c0038379002a0004008801b00c600840048163032605040648305077a0efc1928ca305b204bc08680591a4200bc016870f0b8602fa010c007002a008200dc007002a006c010c385037d006e00d80190022162c0468034803700442b58017000e0de400a801b037a059401c810d02e2365c0658abb0111006e2c5801b07221ad430180d90c0e10942ee84fd03562dca00dc3790109005e04c8007851201740038015037600440e3801700c6162c1388c230ae215cc1fb85e1084a13f40d58364802f001c0fa81c70262328a003c3790022001c00b8013002a000416e83bd0722078c0b282dd077a0e4400d8021041e01dc4198d790075008616e83bd07120414191401b864200640808020802f0de4008810700f900560088017003600340048015034a055c0838140802b006c0098017004a023c01380071946083c00a402f831600dc33389e6804f006c0048025002e004400c8027042e064c0c3818b00b20234033853a804f328c00d40258012018c006801b002e0de40088013004a09c4035802702f604cc60b4027800e006c008858b0312072401385230a4a030400c4027803600442c58710804b018c00b80130222004400d8017030e062c006814100720de406480410d6a10940298606803f018c13881e1192a062a00dc00d06f2005c0e380130022001c1c28163003600ec00f8019021e20ba00fc1590a4e030200dc3790062058c1bc81c7034605640238019021e01b200bc3790022001c1998195002e071c1c2800d02b617f40b182dd034611146e180a9027e06d41948293053204bc15b80e501360e6c342862c802f004c00d8385002d0076013819e802f003400b401b9946006c1c2802e802b14a403883f50029006e00888210032023403381748023004c1bc8161070a004c00680b51946004c00d800d016a0c141ad819102f204240008007041e07a400c8353030a32ac093801d0922148428d81d909fa015408184b70022120c0318e010c21007607981cb014603342a583e71c6201fc02f80ee8037004c09d8013038617f41bc816102260584182838513ce328c5c18190800f0de400f8013000e07c400381e70026022c00f8385007e006c00e81528037004c00f80bb0116001c0f38385007e012c0b6815505ba376c03183c116e606c401284450036063c04380e9065100960458013003e0c8405d800703ce0e1401f804b02da05546ed8b7302e2279c13480630382009402b8d2b0186016a012c1c1008202242128183004a1ae2025c1e7007e020c0ef8186807f070c0cc804302f5001e045801f0026001c0a981c3070a00760348190800f022c00f801d01c2065c1c2819318321e3c0be8007003100760278099003e013c0cc8119009e022c00f80bb007e018c000804b041e01c41f38e310039012e00f8ca3011500fe0e48001070a062c5c58ddb04e205c41c4804d00322fa4025820f052e024c01f817f03d603ea026c217009a039a027c01f0642022c009804f070a024409c801900ce034a048c15504e2305c107828901fd013e00f80630122328c10780091af2013a048c16b00c5022e00f815d06420e140b1813f1b4102161c28162803f007c1bc807d801a068a00fc00d003d010e2f986030b12162c60580b100c5007e00481a50342004c05a838b1b860502009c075001a004c00f804301160de403a80090282055c0d1811f0722022c0cf81d5169e325407881db05ae035400c807d09a61144282804504220212045c11f0012055c095805d0296068a021c01f0026003403a800901160d6c04880431956042c0a3814b0139024600f808b0012004c1828075194602440b481170325024665180d50032084c6558129008a0c1403a8e31099a) (ReplayFast.packedGroup 2 0x48003001616ec00680070002001402e81a2800f0034004805d000e000c00585bb001201740d1819f000a025a003c009001a000c0d18141001616ec0358157000e02f400781a08007001c008800300c20df40b1401185120174009800302b6004452b814e8027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22316 : (runProg 6 (evenMask 217) (s22316,get4 s22316 0) p22316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h94 h107 h108 h115 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u115 (R u107 Z3058 107) 115) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s22316 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5198 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z6720,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z7789 u116 116),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z194,Z5367,Z194,Z194⟩,⟨Z1072,Z6826,Z1072,Z1072⟩,(R u71 Z2012 71),Z3547⟩,⟨⟨(R u71 Z366 71),(R Z5519 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z6992 u28 28),Z1235,Z1235⟩,Z2404,Z4304⟩,⟨⟨Z632,(R (R (R Z5691 u100 100) u112 112) u124 124),Z632,Z632⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7453,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R (R Z2767 u118 118) u125 125),Z4926⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5262,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z892 84),Z6752,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1834,Z3351⟩,⟨⟨Z286,(R Z5400 u112 112),Z286,Z286⟩,⟨(R u94 Z1110 94),Z6848,(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2047,Z3689⟩,⟨⟨(R u65 Z430 65),(R (R Z5570 u112 112) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R Z7178 u28 28),Z1288,Z1288⟩,(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),Z4400⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5741 u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1585,(R Z7568 u28 28),Z1585,Z1585⟩,(R u115 Z2856 115),(R Z4956 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5310 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),Z6772,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1921,Z3413⟩,⟨⟨(R u7 Z317 7),(R Z5431 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R Z6881 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2093 57),Z3866⟩,⟨⟨(R Z514 u12 12),(R (R Z5610 u106 106) u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1378,Z7257,Z1378,Z1378⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4504 u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z5785 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7646 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2888,(R Z4991 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5338 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6797,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R (R Z1974 u110 110) u118 118),Z3471⟩,⟨⟨Z334,(R (R Z5471 u106 106) u124 124),Z334,Z334⟩,⟨(R Z1203 u20 20),Z6900,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R u107 Z2241 107) u123 123),(R Z4116 u124 124)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5657 u100 100),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7333 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2678,(R Z4650 u112 112)⟩,⟨⟨(R Z779 u12 12),(R (R Z5852 u112 112) u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),(R Z7738 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2946 57),(R Z5029 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5210 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z6724,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1790 u43 43) u51 51),(R Z7810 u116 116),(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,Z3257⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5375 u106 106) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z6832,Z1076,Z1076⟩,(R u71 Z2019 71),Z3610⟩,⟨⟨(R u71 Z370 71),(R (R Z5525 u100 100) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),Z7017,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2423 u43 43),Z4316⟩,⟨⟨Z644,(R Z5697 u100 100),Z644,Z644⟩,⟨Z1553,(R Z7466 u116 116),Z1553,Z1553⟩,Z2825,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5273 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z902 84),Z6757,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1885,Z3357⟩,⟨⟨Z296,Z5405,Z296,Z296⟩,⟨(R Z1125 u118 118),Z6856,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2053,Z3754⟩,⟨⟨Z450,(R Z5582 u124 124),Z450,Z450⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7200 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u121 Z2538 121),(R Z4416 u124 124)⟩,⟨⟨(R u94 Z686 94),(R (R Z5761 u106 106) u112 112),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1592,Z7597,Z1592,Z1592⟩,Z2860,(R Z4967 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5319,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z997 84),Z6781,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1928,Z3425⟩,⟨⟨(R u71 Z321 71),(R (R Z5444 u100 100) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z6887,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2126 121),(R Z3966 u124 124)⟩,⟨⟨(R u76 Z522 76),(R Z5616 u106 106),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1391 u123 123),(R Z7270 u116 116),(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R (R Z2611 u118 118) u122 122),(R Z4512 u100 100)⟩,⟨⟨(R u71 Z739 71),Z5824,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1637,Z7653,Z1637,Z1637⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5346,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z6808 u28 28),Z1023,Z1023⟩,(R u7 Z1981 7),Z3495⟩,⟨⟨(R u7 Z338 7),(R Z5488 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1213 84),Z6923,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4226 u112 112)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5664 u100 100) u106 106),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u94 Z1476 94),Z7378,(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R (R Z2691 u20 20) u51 51),(R Z4670 u112 112)⟩,⟨⟨(R u76 Z790 76),(R Z5860 u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1713,(R (R Z7746 u28 28) u116 116),Z1713,Z1713⟩,(R u121 Z2962 121),(R Z5036 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5237 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z871,(R Z6729 u116 116),Z871,Z871⟩,⟨Z1819,(R Z7835 u116 116),Z1819,Z1819⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5380 u106 106) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z6839 u28 28),Z1088,Z1088⟩,Z2030,Z3645⟩,⟨⟨(R u1 Z392 1),(R (R Z5530 u100 100) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z7073,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u107 Z2440 107),Z4340⟩,⟨⟨Z650,(R Z5706 u100 100),Z650,Z650⟩,⟨Z1557,(R Z7491 u28 28),Z1557,Z1557⟩,Z2839,(R Z4942 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5290 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),(R Z6762 u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1897,Z3375⟩,⟨⟨(R u7 Z305 7),(R Z5413 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),Z6863,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2077 u100 100) u112 112),Z3800⟩,⟨⟨(R Z461 u12 12),(R Z5590 u100 100),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1338 u122 122),(R Z7225 u116 116),(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u121 (R u115 Z2547 115) 121),(R Z4464 u124 124)⟩,⟨⟨(R u7 Z707 7),(R (R Z5768 u106 106) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1602,Z7613,Z1602,Z1602⟩,Z2865,(R Z4977 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5325 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),Z6785,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3441⟩,⟨⟨(R u71 Z326 71),(R Z5451 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z6891 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4076 u100 100)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5640,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u76 Z1426 76),(R Z7290 u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u115 Z2655 115),(R Z4580 u106 106)⟩,⟨⟨(R u71 Z746 71),(R Z5833 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z7668,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),Z5006⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5353 u100 100) u106 106),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1032,Z6812,Z1032,Z1032⟩,(R u7 Z1990 7),Z3503⟩,⟨⟨(R u7 Z342 7),(R Z5497 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,Z6937,Z1222,Z1222⟩,Z2336,Z4256⟩,⟨⟨Z599,(R (R Z5669 u100 100) u106 106),Z599,Z599⟩,⟨(R Z1499 u125 125),Z7416,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4688 u124 124)⟩,⟨⟨(R u76 Z801 76),(R Z5871 u124 124),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1729,(R (R Z7761 u28 28) u116 116),Z1729,Z1729⟩,(R u57 Z3022 57),Z5043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5250 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z884,(R Z6746 u116 116),Z884,Z884⟩,Z1825,Z3322⟩,⟨⟨Z268,Z5393,Z268,Z268⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6843 u28 28),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2041,Z3661⟩,⟨⟨(R u65 Z422 65),(R (R Z5549 u106 106) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z7143 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2463,(R Z4364 u124 124)⟩,⟨⟨Z654,(R (R Z5715 u106 106) u124 124),Z654,Z654⟩,⟨Z1566,Z7506,Z1566,Z1566⟩,(R Z2850 u51 51),(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5299,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),Z6767,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1903,Z3385⟩,⟨⟨(R u7 Z312 7),(R Z5419 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1145 7),Z6868,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2082 u100 100) u112 112),Z3823⟩,⟨⟨(R u76 Z477 76),(R Z5597 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z7248 u28 28),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,Z2576,(R Z4489 u100 100)⟩,⟨⟨(R u7 Z716 7),(R Z5776 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z7632 u116 116),Z1606,Z1606⟩,Z2875,Z4983⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5332,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1010 84),(R Z6791 u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1957,Z3447⟩,⟨⟨(R u71 Z330 71),(R (R Z5466 u106 106) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1191,Z6895,Z1191,Z1191⟩,(R u108 (R u107 Z2222 107) 108),Z4100⟩,⟨⟨(R u76 Z578 76),(R Z5650 u124 124),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z7300,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R (R u115 Z2663 115) u116 116) u123 123),(R Z4588 u106 106)⟩,⟨⟨Z758,(R Z5840 u112 112),Z758,Z758⟩,⟨(R u65 Z1692 65),Z7698,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2939 57),(R Z5017 u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5359 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1046,(R Z6819 u28 28),Z1046,Z1046⟩,(R u7 Z1996 7),Z3519⟩,⟨⟨(R u71 Z362 71),(R Z5508 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1226 84),Z6953,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R Z2346 u110 110) u125 125),(R Z4286 u112 112)⟩,⟨⟨Z620,(R Z5683 u100 100),Z620,Z620⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7437,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2758,(R Z4724 u124 124)⟩,⟨⟨(R u1 Z817 1),Z6715,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1760 u100 100) u106 106),Z7771,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R Z5052 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5202,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z6721 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u43 43),(R Z7796 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5369,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,(R Z6829 u28 28),Z1073,Z1073⟩,(R u71 Z2013 71),Z3550⟩,⟨⟨(R u71 Z367 71),(R Z5521 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R Z6994 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2405,(R Z4305 u124 124)⟩,⟨⟨Z635,(R Z5694 u100 100),Z635,Z635⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7454,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R (R Z2769 u118 118) u125 125),(R Z4927 u106 106)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5264,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z894 84),(R Z6754 u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1837,Z3352⟩,⟨⟨Z291,(R (R Z5401 u112 112) u124 124),Z291,Z291⟩,⟨Z1114,Z6849,Z1114,Z1114⟩,Z2048,Z3691⟩,⟨⟨(R u65 Z431 65),(R Z5571 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7181,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2507,Z4412⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5748 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1586,Z7571,Z1586,Z1586⟩,(R u115 Z2857 115),Z4960⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5312 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u115 (R u84 Z947 84) 115),Z6773,(R u115 (R u84 Z947 84) 115),(R u115 (R u84 Z947 84) 115)⟩,Z1923,Z3415⟩,⟨⟨(R u71 Z318 71),(R Z5433 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z6884,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 (R u107 Z2121 107) 121),Z3868⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5611 u106 106),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1384,Z7258,Z1384,Z1384⟩,Z2596,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u7 Z725 7),(R (R Z5786 u106 106) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7647 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2897,(R (R Z4992 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5339,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6799,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R Z1975 u110 110) u118 118),Z3472⟩,⟨⟨(R u7 Z335 7),(R Z5472 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),Z6910,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2295,Z4120⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5659 u100 100),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7343 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2680,(R Z4662 u112 112)⟩,⟨⟨(R Z780 u12 12),Z5857,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),(R (R Z7739 u28 28) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2947 57),Z5032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5220 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z6725,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1791 u43 43) u51 51),(R Z7821 u116 116),(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5376 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z6836,Z1077,Z1077⟩,(R u71 Z2021 71),Z3613⟩,⟨⟨Z386,(R Z5526 u100 100),Z386,Z386⟩,⟨(R u57 Z1248 57),(R Z7020 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2425,(R Z4322 u100 100)⟩,⟨⟨Z646,(R Z5702 u100 100),Z646,Z646⟩,⟨Z1554,Z7469,Z1554,Z1554⟩,Z2827,Z4937⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5275 u106 106) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),Z6758,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1888,Z3359⟩,⟨⟨Z297,(R Z5406 u124 124),Z297,Z297⟩,⟨Z1129,Z6857,Z1129,Z1129⟩,Z2055,Z3756⟩,⟨⟨Z458,(R Z5584 u124 124),Z458,Z458⟩,⟨(R u94 Z1319 94),(R Z7205 u28 28),(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R u121 Z2541 121),(R Z4424 u100 100)⟩,⟨⟨(R u94 Z692 94),(R Z5765 u106 106),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1597,(R Z7603 u116 116),Z1597,Z1597⟩,(R u115 Z2862 115),Z4971⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5320 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z998 84),Z6782,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1931,Z3427⟩,⟨⟨(R u71 Z322 71),(R Z5446 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z6888,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2128 121),Z4064⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5630 u124 124),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1392 u123 123),Z7273,(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4548 u124 124)⟩,⟨⟨(R u71 Z740 71),Z5825,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,Z7654,Z1638,Z1638⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4999 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5350 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,Z6809,Z1025,Z1025⟩,(R u7 Z1984 7),Z3498⟩,⟨⟨(R u7 Z339 7),(R (R Z5492 u112 112) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1215 84),Z6925,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4232⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R (R Z5665 u100 100) u106 106) u112 112),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u94 Z1479 94),(R Z7401 u28 28),(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2719,Z4680⟩,⟨⟨(R u76 Z795 76),Z5861,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1723,(R Z7749 u28 28),Z1723,Z1723⟩,(R u121 Z2963 121),(R Z5038 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5245 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z6730,Z873,Z873⟩,⟨Z1821,(R Z7852 u116 116),Z1821,Z1821⟩,Z3318⟩,⟨⟨Z247,(R Z5381 u106 106),Z247,Z247⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6840 u28 28),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2033,Z3647⟩,⟨⟨(R u1 Z398 1),(R Z5531 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),(R Z7105 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u107 Z2444 107),(R Z4342 u112 112)⟩,⟨⟨Z651,(R (R Z5707 u100 100) u124 124),Z651,Z651⟩,⟨Z1558,Z7494,Z1558,Z1558⟩,(R Z2847 u51 51),(R Z4945 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5291,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z915,Z6764,Z915,Z915⟩,Z1899,Z3378⟩,⟨⟨(R u7 Z306 7),Z5414,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z6864,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2078 u100 100) u112 112),Z3818⟩,⟨⟨(R Z462 u12 12),(R Z5592 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,Z7231,Z1341,Z1341⟩,(R u121 (R u115 Z2548 115) 121),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1603,(R Z7616 u116 116),Z1603,Z1603⟩,Z2866,Z4978⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5326,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1004 84),Z6786,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3443⟩,⟨⟨(R u71 Z327 71),(R (R Z5452 u100 100) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z6892,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z4082 u106 106)⟩,⟨⟨(R u76 Z574 76),(R Z5641 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z7292 u116 116),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u115 Z2658 115),(R (R Z4581 u106 106) u124 124)⟩,⟨⟨(R u71 Z748 71),(R Z5835 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z7671 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2927 u116 116) u118 118),Z5008⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5355 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1038,Z6815,Z1038,Z1038⟩,(R u7 Z1992 7),Z3505⟩,⟨⟨(R u7 Z343 7),Z5498,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,Z6939,Z1223,Z1223⟩,(R (R Z2342 u110 110) u125 125),(R Z4266 u100 100)⟩,⟨⟨Z609,(R (R (R Z5670 u100 100) u106 106) u124 124),Z609,Z609⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z7421 u116 116),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4712⟩,⟨⟨(R Z808 u112 112),(R Z5872 u124 124),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1744,(R (R Z7766 u28 28) u116 116),Z1744,Z1744⟩,(R u57 Z3031 57),Z5044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5252 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),Z6748,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1828,Z3323⟩,⟨⟨Z269,(R Z5395 u124 124),Z269,Z269⟩,⟨Z1103,(R Z6845 u28 28),Z1103,Z1103⟩,Z2042,Z3663⟩,⟨⟨(R u65 Z424 65),(R Z5550 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z7145,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),Z4368⟩,⟨⟨Z657,(R Z5716 u106 106),Z657,Z657⟩,⟨Z1579,Z7513,Z1579,Z1579⟩,(R u115 Z2852 115),Z4951⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5301 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z940 u20 20) u51 51),Z6768,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,Z1905,Z3386⟩,⟨⟨(R u7 Z314 7),(R Z5421 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z6869,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2083,Z3824⟩,⟨⟨(R u76 Z480 76),(R Z5598 u106 106),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z7249 u28 28),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4491 u100 100)⟩,⟨⟨(R u7 Z719 7),(R (R Z5777 u106 106) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,(R Z7633 u28 28),Z1614,Z1614⟩,Z2878,Z4985⟩⟩,⟨⟨⟨Z87,(R Z5333 u112 112),Z87,Z87⟩,⟨(R u84 Z1013 84),Z6794,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1963,Z3449⟩,⟨⟨(R u71 Z331 71),(R Z5467 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1196,Z6896,Z1196,Z1196⟩,(R u108 (R u107 Z2224 107) 108),(R Z4113 u124 124)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5652 u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1447,(R Z7305 u116 116),Z1447,Z1447⟩,(R (R (R u115 Z2664 115) u116 116) u123 123),Z4628⟩,⟨⟨Z768,(R (R Z5841 u112 112) u124 124),Z768,Z768⟩,⟨(R u65 Z1694 65),Z7699,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2940 57),(R Z5018 u106 106)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5360 u100 100),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1049,Z6820,Z1049,Z1049⟩,(R u7 Z1997 7),Z3521⟩,⟨⟨(R u71 Z363 71),(R Z5509 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),(R Z6972 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2347 u125 125),Z4292⟩,⟨⟨Z621,(R Z5684 u100 100),Z621,Z621⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z7442 u116 116),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,Z2761,(R Z4732 u124 124)⟩,⟨⟨(R u1 Z823 1),Z6716,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u100 100),(R Z7774 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),Z5053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5204,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z6722,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u51 51),Z7797,(R Z1788 u51 51),(R Z1788 u51 51)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5371 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,Z6830,Z1074,Z1074⟩,(R u71 Z2016 71),Z3606⟩,⟨⟨(R u71 Z368 71),(R (R Z5522 u100 100) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R (R Z6999 u28 28) u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2409,(R Z4307 u124 124)⟩,⟨⟨Z638,(R Z5695 u100 100),Z638,Z638⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z7459 u116 116),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R (R Z2770 u118 118) u125 125),Z4931⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5266 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,Z6755,Z897,Z897⟩,Z1871,Z3353⟩,⟨⟨Z294,(R Z5402 u112 112),Z294,Z294⟩,⟨(R u94 Z1116 94),Z6850,(R u94 Z1116 94),(R u94 Z1116 94)⟩,Z2050,Z3694⟩,⟨⟨Z436,(R Z5575 u124 124),Z436,Z436⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7192 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u57 Z2512 57),(R Z4413 u124 124)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5750 u124 124),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1588,(R Z7589 u28 28),Z1588,Z1588⟩,(R u115 Z2858 115),(R Z4964 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5315 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u115 (R u84 Z950 84) 115),(R Z6777 u116 116),(R u115 (R u84 Z950 84) 115),(R u115 (R u84 Z950 84) 115)⟩,Z1924,Z3422⟩,⟨⟨(R u71 Z319 71),Z5437,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z6885,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 (R u107 Z2123 107) 121),(R Z3947 u112 112)⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z5613 u106 106),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1389 u123 123),(R Z7263 u116 116),(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u71 Z733 71),(R (R Z5788 u106 106) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u94 Z1633 94),(R (R Z7650 u28 28) u116 116),(R u94 Z1633 94),(R u94 Z1633 94)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z4994 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5340 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6803,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R (R Z1976 u110 110) u118 118),Z3489⟩,⟨⟨(R u7 Z336 7),(R Z5486 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u20 20),(R Z6915 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2310,(R Z4208 u100 100)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5660 u100 100),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7344,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2683,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R Z783 u12 12),(R Z5858 u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1706,(R Z7741 u28 28),Z1706,Z1706⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5034 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5228 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z6726,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u115 (R u107 Z1805 107) 115),(R Z7830 u116 116),(R u115 (R u107 Z1805 107) 115),(R u115 (R u107 Z1805 107) 115)⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5378 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z6837 u116 116),Z1079,Z1079⟩,(R u71 Z2022 71),Z3642⟩,⟨⟨Z387,(R Z5528 u100 100),Z387,Z387⟩,⟨(R u121 Z1265 121),(R Z7058 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2427 u43 43),(R Z4324 u100 100)⟩,⟨⟨Z647,(R (R Z5703 u100 100) u124 124),Z647,Z647⟩,⟨Z1555,(R Z7472 u116 116),Z1555,Z1555⟩,Z2828,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5276 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),Z6759,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1893,Z3372⟩,⟨⟨Z298,Z5407,Z298,Z298⟩,⟨(R u7 Z1132 7),Z6858,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2059,Z3757⟩,⟨⟨Z459,(R Z5586 u124 124),Z459,Z459⟩,⟨(R u94 Z1320 94),Z7208,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u121 Z2542 121),(R Z4442 u112 112)⟩,⟨⟨(R Z700 u110 110),(R (R Z5766 u106 106) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1600,(R Z7610 u116 116),Z1600,Z1600⟩,(R u115 Z2863 115),Z4973⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5321,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),(R Z6783 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3428⟩,⟨⟨(R u71 Z324 71),(R (R Z5447 u100 100) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z6889,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z4072⟩,⟨⟨(R u76 Z525 76),(R (R Z5636 u112 112) u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 Z1422 84),(R Z7276 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u115 Z2651 115),(R Z4560 u106 106)⟩,⟨⟨(R u71 Z742 71),(R Z5826 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u94 Z1646 94),Z7655,(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2914,(R (R Z5000 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5351,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1027,Z6810,Z1027,Z1027⟩,(R u7 Z1986 7),Z3500⟩,⟨⟨(R u7 Z340 7),(R Z5493 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),Z6935,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4245 u124 124)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5666 u100 100) u106 106),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u94 Z1481 94),Z7404,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2735,Z4684⟩,⟨⟨(R u76 Z796 76),(R Z5862 u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1724,(R (R Z7752 u28 28) u116 116),Z1724,Z1724⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z5040 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5247 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,Z6740,Z881,Z881⟩,Z1822,Z3319⟩,⟨⟨Z265,(R Z5390 u112 112),Z265,Z265⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6841 u28 28),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2035,Z3649⟩,⟨⟨(R u65 Z418 65),(R Z5540 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R Z7128 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u107 Z2446 107),Z4348⟩,⟨⟨Z652,(R Z5713 u106 106),Z652,Z652⟩,⟨Z1560,(R Z7502 u28 28),Z1560,Z1560⟩,(R Z2848 u51 51),Z4946⟩⟩,⟨⟨⟨Z35,(R Z5294 u112 112),Z35,Z35⟩,⟨Z917,Z6765,Z917,Z917⟩,Z1900,Z3382⟩,⟨⟨(R u7 Z308 7),(R Z5415 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z6866,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2080 u112 112),Z3820⟩,⟨⟨(R u76 Z467 76),(R Z5595 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1358,Z7239,Z1358,Z1358⟩,(R u121 Z2550 121),(R (R Z4476 u100 100) u106 106)⟩,⟨⟨(R u7 Z713 7),(R (R Z5773 u106 106) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1604,Z7617,Z1604,Z1604⟩,(R u115 Z2868 115),(R Z4979 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5328 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1007 84),Z6787,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1951,Z3445⟩,⟨⟨(R u71 Z328 71),(R Z5453 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z6893,Z1182,Z1182⟩,(R u108 (R u107 Z2217 107) 108),(R Z4084 u106 106)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5642,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u84 Z1431 84),(R Z7297 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R u115 Z2660 115) u116 116) u123 123),(R (R Z4583 u106 106) u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z5837 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z7672,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2928 u118 118) u128 128),(R (R Z5014 u106 106) u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5356 u100 100) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1041,(R Z6816 u116 116),Z1041,Z1041⟩,(R u7 Z1993 7),Z3506⟩,⟨⟨(R u7 Z344 7),(R Z5504 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,(R Z6944 u116 116),Z1224,Z1224⟩,(R (R Z2344 u110 110) u125 125),(R Z4268 u100 100)⟩,⟨⟨Z615,(R (R Z5680 u100 100) u112 112),Z615,Z615⟩,⟨(R u126 (R u94 Z1533 94) 126),Z7427,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4716 u124 124)⟩,⟨⟨Z811,Z6713,Z811,Z811⟩,⟨Z1757,(R (R Z7768 u28 28) u116 116),Z1757,Z1757⟩,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R Z5045 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5255 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u20 20),Z6749,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1830,Z3325⟩,⟨⟨Z270,(R Z5397 u112 112),Z270,Z270⟩,⟨Z1105,(R (R Z6846 u28 28) u116 116),Z1105,Z1105⟩,Z2044,Z3665⟩,⟨⟨(R u65 Z427 65),(R Z5564 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R Z7150 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R Z4376 u100 100)⟩,⟨⟨Z663,(R (R Z5736 u112 112) u124 124),Z663,Z663⟩,⟨Z1583,Z7516,Z1583,Z1583⟩,Z2853,Z4953⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5308 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z942 u20 20) u51 51),(R Z6769 u28 28),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,Z1919,Z3388⟩,⟨⟨(R u7 Z315 7),Z5425,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z6872 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2089 57),Z3825⟩,⟨⟨(R Z491 u106 106),(R Z5606 u124 124),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1372,(R Z7250 u28 28),Z1372,Z1372⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4492 u100 100)⟩,⟨⟨(R u7 Z720 7),(R Z5778 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7634,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2884,(R Z4989 u124 124)⟩⟩,⟨⟨⟨Z88,Z5334,Z88,Z88⟩,⟨(R u84 Z1017 84),Z6795,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R Z1971 u110 110) u118 118),Z3469⟩,⟨⟨(R u71 Z332 71),(R Z5469 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,Z6898,Z1197,Z1197⟩,(R u107 Z2226 107),(R Z4114 u124 124)⟩,⟨⟨(R u76 Z580 76),(R (R Z5653 u100 100) u106 106),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1461,(R Z7310 u28 28),Z1461,Z1461⟩,(R (R u115 Z2665 115) u123 123),(R Z4644 u124 124)⟩,⟨⟨Z774,(R (R Z5848 u112 112) u124 124),Z774,Z774⟩,⟨(R u65 Z1695 65),(R Z7733 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2941 57),(R (R Z5019 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z5361 u100 100) u124 124),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1062,Z6822,Z1062,Z1062⟩,(R u71 Z2007 71),Z3524⟩,⟨⟨(R u71 Z364 71),(R Z5511 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1228,Z6973,Z1228,Z1228⟩,Z2401,Z4298⟩,⟨⟨Z625,(R (R Z5685 u100 100) u124 124),Z625,Z625⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z7444 u28 28),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,Z2764,Z4921⟩,⟨⟨(R u65 Z840 65),Z6718,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7777,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3211,(R Z5054 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5206 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z6723,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1789 u43 43) u51 51),Z7802,(R (R Z1789 u43 43) u51 51),(R (R Z1789 u43 43) u51 51)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5374 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,Z6831,Z1075,Z1075⟩,(R u71 Z2018 71),Z3609⟩,⟨⟨(R u71 Z369 71),(R Z5524 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1244 57),Z7001,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2411,(R Z4308 u124 124)⟩,⟨⟨Z641,(R (R Z5696 u100 100) u124 124),Z641,Z641⟩,⟨(R u94 Z1547 94),Z7461,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R Z2771 u125 125),Z4933⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5271 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),Z6756,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1879,Z3355⟩,⟨⟨Z295,Z5404,Z295,Z295⟩,⟨(R u94 Z1119 94),(R Z6854 u116 116),(R u94 Z1119 94),(R u94 Z1119 94)⟩,Z2052,Z3696⟩,⟨⟨Z440,Z5576,Z440,Z440⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z7195,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u121 (R u115 Z2535 115) 121),(R Z4415 u124 124)⟩,⟨⟨(R u94 Z681 94),(R Z5752 u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1589,(R (R Z7595 u28 28) u116 116),Z1589,Z1589⟩,Z2859,Z4965⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5317 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u115 (R u84 Z952 84) 115),Z6780,(R u115 (R u84 Z952 84) 115),(R u115 (R u84 Z952 84) 115)⟩,Z1925,Z3424⟩,⟨⟨(R u71 Z320 71),(R Z5441 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z6886,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 (R u107 Z2125 107) 121),Z3950⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z5615 u106 106) u124 124),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1390 u123 123),Z7265,(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4510 u100 100)⟩,⟨⟨(R u71 Z736 71),(R (R Z5821 u112 112) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u94 Z1635 94),Z7652,(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z4995 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5342 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6805,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z1977,Z3491⟩,⟨⟨(R u7 Z337 7),Z5487,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1212,(R Z6922 u28 28),Z1212,Z1212⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4215 u106 106)⟩,⟨⟨(R u76 Z589 76),(R (R Z5661 u100 100) u124 124),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u94 Z1475 94),(R Z7355 u28 28),(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R (R Z2689 u20 20) u51 51),(R (R Z4668 u112 112) u124 124)⟩,⟨⟨(R u76 Z785 76),Z5859,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1712,(R Z7743 u28 28),Z1712,Z1712⟩,(R u121 Z2961 121),Z5035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5233 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,Z6728,Z864,Z864⟩,⟨(R u115 (R u107 Z1808 107) 115),(R Z7832 u116 116),(R u115 (R u107 Z1808 107) 115),(R u115 (R u107 Z1808 107) 115)⟩,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5379 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z6838,Z1082,Z1082⟩,(R u71 Z2023 71),Z3644⟩,⟨⟨(R u1 Z389 1),(R Z5529 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z7059,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u107 Z2439 107),(R Z4332 u106 106)⟩,⟨⟨Z649,(R (R Z5705 u100 100) u124 124),Z649,Z649⟩,⟨Z1556,(R Z7481 u116 116),Z1556,Z1556⟩,Z2829,Z4941⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5288,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),Z6761,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1894,Z3373⟩,⟨⟨(R u7 Z304 7),Z5412,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z6861 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2072,Z3799⟩,⟨⟨Z460,(R (R Z5588 u100 100) u106 106),Z460,Z460⟩,⟨(R u94 Z1331 94),Z7220,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R u121 (R u115 Z2544 115) 121),Z4448⟩,⟨⟨Z705,(R Z5767 u106 106),Z705,Z705⟩,⟨Z1601,Z7612,Z1601,Z1601⟩,(R u115 Z2864 115),Z4976⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5324,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),Z6784,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3430⟩,⟨⟨(R u71 Z325 71),(R Z5448 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z6890,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z4074 u100 100)⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5637 u112 112),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u84 Z1425 84),(R Z7285 u116 116),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u115 Z2652 115),(R Z4567 u106 106)⟩,⟨⟨(R u71 Z745 71),Z5827,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1657 u128 128),(R Z7658 u116 116),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z5001 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5352 u100 100),Z141,Z141⟩,⟨Z1028,Z6811,Z1028,Z1028⟩,(R u7 Z1987 7),Z3501⟩,⟨⟨(R u7 Z341 7),Z5496,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1221 84),(R Z6936 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2332,(R Z4248 u124 124)⟩,⟨⟨(R u76 Z593 76),(R (R Z5668 u100 100) u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1487,(R Z7409 u116 116),Z1487,Z1487⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4685 u124 124)⟩,⟨⟨Z798,(R Z5869 u124 124),Z798,Z798⟩,⟨Z1726,(R (R Z7757 u28 28) u116 116),Z1726,Z1726⟩,(R u57 Z3019 57),(R Z5041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5248 u100 100) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z6741,Z882,Z882⟩,Z1824,Z3321⟩,⟨⟨Z267,Z5391,Z267,Z267⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6842 u28 28),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2036,Z3651⟩,⟨⟨(R u65 Z421 65),(R Z5545 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z7137,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2451 u112 112),Z4360⟩,⟨⟨Z653,(R Z5714 u106 106),Z653,Z653⟩,⟨Z1563,Z7503,Z1563,Z1563⟩,Z2849,Z4948⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5296 u112 112) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z928,Z6766,Z928,Z928⟩,Z1902,Z3384⟩,⟨⟨(R u7 Z309 7),(R Z5417 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R Z6867 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2081 u100 100) u112 112),Z3822⟩,⟨⟨(R u76 Z469 76),(R (R Z5596 u100 100) u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z7241,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,Z2560,(R Z4484 u100 100)⟩,⟨⟨(R u7 Z714 7),(R Z5775 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1605,(R Z7630 u116 116),Z1605,Z1605⟩,(R u115 Z2869 115),(R Z4981 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5330 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),Z6788,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1954,Z3446⟩,⟨⟨(R u71 Z329 71),(R Z5462 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1184,Z6894,Z1184,Z1184⟩,(R u108 (R u107 Z2220 107) 108),(R Z4094 u112 112)⟩,⟨⟨(R u76 Z577 76),(R Z5648 u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z7298,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R (R (R u115 Z2661 115) u116 116) u123 123),(R (R Z4584 u106 106) u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z5839 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z7697,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z5015 u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5357 u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1044,Z6818,Z1044,Z1044⟩,(R u7 Z1995 7),Z3517⟩,⟨⟨(R u71 Z361 71),(R Z5506 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),Z6950,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R Z2345 u110 110) u125 125),Z4284⟩,⟨⟨Z618,(R Z5681 u100 100),Z618,Z618⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z7432 u116 116),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2757,(R Z4722 u124 124)⟩,⟨⟨(R u1 Z814 1),Z6714,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1759 u100 100) u106 106),Z7769,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5256 u100 100) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z890 u20 20),Z6751,(R Z890 u20 20),(R Z890 u20 20)⟩,Z1831,Z3326⟩,⟨⟨Z271,(R Z5399 u112 112),Z271,Z271⟩,⟨(R u94 Z1107 94),(R Z6847 u28 28),(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2046,Z3670⟩,⟨⟨(R u65 Z428 65),(R Z5566 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,(R Z7156 u116 116),Z1282,Z1282⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z4394 u112 112)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5739,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1584,(R Z7525 u28 28),Z1584,Z1584⟩,Z2855,(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5309,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z943 u51 51),Z6770,(R Z943 u51 51),(R Z943 u51 51)⟩,Z1920,Z3390⟩,⟨⟨(R u7 Z316 7),(R Z5429 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z6876 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2091 57),Z3854⟩,⟨⟨Z493,(R Z5609 u106 106),Z493,Z493⟩,⟨Z1373,(R (R Z7255 u28 28) u116 116),Z1373,Z1373⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4500 u100 100)⟩,⟨⟨(R u7 Z722 7),(R (R Z5784 u106 106) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7643 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2885,Z4990⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5337,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6796 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R Z1973 u118 118),Z3470⟩,⟨⟨(R u71 Z333 71),(R Z5470 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1202,(R Z6899 u116 116),Z1202,Z1202⟩,(R u107 Z2233 107),(R Z4115 u124 124)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5655 u100 100),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7325,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2677,Z4648⟩,⟨⟨Z778,(R (R Z5850 u112 112) u124 124),Z778,Z778⟩,⟨(R u65 Z1698 65),(R Z7736 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2945 57),(R Z5020 u106 106)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5363 u106 106),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1070,Z6823,Z1070,Z1070⟩,(R u71 Z2010 71),Z3545⟩,⟨⟨(R u71 Z365 71),Z5515,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1232,Z6983,Z1232,Z1232⟩,Z2403,Z4300⟩,⟨⟨Z626,(R (R Z5687 u100 100) u112 112),Z626,Z626⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z7446 u28 28),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,(R (R Z2766 u118 118) u125 125),(R Z4925 u100 100)⟩,⟨⟨(R u65 Z843 65),Z6719,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u106 106),(R Z7780 u116 116),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z3231,(R Z5056 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22316 ok22316)
