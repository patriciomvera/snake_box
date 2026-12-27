import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s34194 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 999900282278887444) (lf 57349)) (node (lf 12953264273) (lf 126452897726540) (lf 12953264273) (lf 12953264273)) (node (lf 106115691372703) (lf 7379562415175108132908) (lf 106115691372703) (lf 106115691372703)) (node (lf 195719848542276) (lf 1080969472141819968) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 9740205143287027277830) (lf 3408255) (lf 999883785980543002) (lf 9740205143287027277830)) (node (lf 11879637157) (lf 7379472332187444281368) (lf 11879637157) (lf 11879637157)) (node (lf 8486466154191170060422) (lf 864790089602433076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941733) (lf 1117010363385856086) (lf 1941733) (lf 1941733))) (node (node (lf 1812111379) (lf 85771236130844) (lf 999903583229689918) (lf 1812111379)) (node (lf 11879702695) (lf 9150593950447406153752) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434573) (lf 7896107283534492270646) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781943) (lf 6493929528659879837704) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 1080963975187660854) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 9150485866255372320796) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882073) (lf 1008923970718318650) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293463) (lf 7674512144379207122956) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335429) (lf 3424599) (lf 6493992586751244533782) (lf 1335429)) (node (lf 11476967587) (lf 1080981567373705302) (lf 11476967587) (lf 11476967587)) (node (lf 12953575601) (lf 94564040409132) (lf 12953575601) (lf 12953575601)) (node (lf 13208400242012121219110) (lf 963880279876485192) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 42334217805837) (lf 83572212318232) (lf 999889283538681892) (lf 42334217805837)) (node (lf 1515657) (lf 7896026202248525037592) (lf 1515657) (lf 1515657)) (node (lf 114912455614661) (lf 1008905279020564532) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175194287) (lf 1080987063388209242) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 94567328858156) (lf 122058139484248) (lf 1220629)) (node (lf 11216124826914795126800) (lf 8855211860285916020764) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080978823360086160) (lf 8486466144289054965814) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1720444884563640414) (lf 7305649318299359805448) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 87421711769747) (lf 123154631229498) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115288719541) (lf 1008892084881145884) (lf 106115288719541) (lf 106115288719541)) (node (lf 745549) (lf 1117018059967332410) (lf 745549) (lf 745549)) (node (lf 3260711) (lf 6272640659568023879692) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 936849887629803542) (lf 1409392645)) (node (lf 11611185315) (lf 9060728922) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 94566456442924) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 1080973870188331080) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 83571339624459) (lf 882796792335859750) (lf 1187975)) (node (lf 1351106279510458404) (lf 8486367048604578218008) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198019) (lf 1116991671688183860) (lf 13893198019) (lf 13893198019)) (node (lf 17248952529) (lf 1080987064327864416) (lf 17248952529) (lf 17248952529))) (node (node (lf 12147925125) (lf 864790088797028363) (lf 909835982286176326) (lf 12147925125)) (node (lf 12148170915) (lf 819740899189112860) (lf 12148170915) (lf 12148170915)) (node (lf 1720468) (lf 9150620988537844842550) (lf 1720468) (lf 1720468)) (node (lf 3293443) (lf 936849886690279432) (lf 3293443) (lf 3293443))) (node (node (lf 10537312397) (lf 1026926274868150283) (lf 10537312397) (lf 10537312397)) (node (lf 136902151184537) (lf 6715425585324827770924) (lf 136902151184537) (lf 136902151184537)) (node (lf 123710025162959) (lf 900825487046672448) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309873) (lf 936825694213242892) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7231862348606289805445) (lf 3539313) (lf 999881586957287446) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 1117018060974129252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 8264961099116549947444) (lf 1630279) (lf 1630279)) (node (lf 1876169) (lf 1035951066443415628) (lf 1876169) (lf 1876169))) (node (node (lf 3288473613) (lf 85770967400476) (lf 101166881636400) (lf 3288473613)) (node (lf 8707655931444491223180) (lf 1116976278525280280) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 1008906378532044854) (lf 6375989323) (lf 6375989323)) (node (lf 135255098540210) (lf 7305541231908302716936) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 118209782161559) (lf 98965107228724) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915996881045) (lf 864776895462899740) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976631447) (lf 963880277192015930) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260685) (lf 909801897425715208) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 1035937874518523976) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244535) (lf 8412535047308448284716) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248821457) (lf 1035933474257322048) (lf 17248821457) (lf 17248821457)) (node (lf 3277119) (lf 7674584206371291693076) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548869) (lf 3490121) (lf 882786896731209748) (lf 548869)) (node (lf 1008893188419813520) (lf 131948912148491) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 105565935485086) (lf 8486367059599694495788) (lf 105565935485086) (lf 105565935485086)) (node (lf 195719848296484) (lf 1008916274136842312) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 13490135177) (lf 83571943604235) (lf 7010528450110397169700) (lf 13490135177)) (node (lf 12416589991) (lf 774702707247513624) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453701) (lf 8855301945472603127860) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 8855446079352376918102) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570224147) (lf 819749699509993516) (lf 107764488273988) (lf 5570224147)) (node (lf 12819226795) (lf 9150611964845915668504) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418129) (lf 9150485880549023481910) (lf 62127843418129) (lf 62127843418129)) (node (lf 206716307161176) (lf 7305586267904576503816) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10268876937) (lf 100064618856502) (lf 10268876937) (lf 10268876937)) (node (lf 105015642841255) (lf 1008892084881031196) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426767385) (lf 117656200593466) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162395) (lf 6051207673089068548108) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597575) (lf 3490139) (lf 8781388851895389683734) (lf 1597575)) (node (lf 12013854883) (lf 117657073336406) (lf 12013854883) (lf 12013854883)) (node (lf 17248559289) (lf 1116987273641558060) (lf 17248559289) (lf 17248559289)) (node (lf 15504007367) (lf 1080973869248626760) (lf 15504007367) (lf 15504007367))) (node (node (lf 95118293049477) (lf 900803497686532120) (lf 828759099599880230) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 864774695634288664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614601) (lf 1116991671688069172) (lf 114912455614601) (lf 114912455614601)) (node (lf 1974385) (lf 1117018059967332442) (lf 1974385) (lf 1974385))) (node (node (lf 29138736029701) (lf 1035922481355735084) (lf 882809986475393086) (lf 29138736029701)) (node (lf 16174686381) (lf 810733698726395932) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 1035927976699183158) (lf 1728595) (lf 1728595)) (node (lf 17249018097) (lf 7305658325498614562824) (lf 17249018097) (lf 17249018097))) (node (node (lf 86871821664394) (lf 131948912001035) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115288719513) (lf 1116978477548650524) (lf 106115288719513) (lf 106115288719513)) (node (lf 630813) (lf 126452293746746) (lf 630813) (lf 630813)) (node (lf 3195179) (lf 7010528436916257636364) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 7305766419586253045782) (lf 4630683653)) (node (lf 125905692565667) (lf 1026943867054456843) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 1026915281496997932) (lf 1613893) (lf 1613893)) (node (lf 16711999717) (lf 1026938369496236108) (lf 16711999717) (lf 16711999717))) (node (node (lf 1302667) (lf 810733698323546123) (lf 936839987864404006) (lf 1302667)) (node (lf 97318390292621) (lf 7896107267041817853976) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 8855446060660679245876) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 9150666049822886068324) (lf 974947) (lf 974947))) (node (node (lf 47830433718291) (lf 98961147199499) (lf 1071965570348023878) (lf 47830433718291)) (node (lf 819754100241744018) (lf 9150404801462079504412) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48934106587207) (lf 1116992771602710582) (lf 48934106587207) (lf 48934106587207)) (node (lf 3514795) (lf 7231979435594699227144) (lf 3514795) (lf 3514795))) (node (node (lf 1302559) (lf 1080969472745799744) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629418) (lf 810742496027377708) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269340830) (lf 1026926274868248640) (lf 123160269340830) (lf 123160269340830)) (node (lf 3473717) (lf 6124994653782087483412) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3375481) (lf 6272640667264605274138) (lf 319495)) (node (lf 10846928735012479320070) (lf 1080990363466727526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 819754096684089396) (lf 56630687883331) (lf 56630687883331)) (node (lf 2040009) (lf 1080989262411497548) (lf 2040009) (lf 2040009))) (node (node (lf 5436219409) (lf 1008892084880637963) (lf 7305793455477668479024) (lf 5436219409)) (node (lf 1433647) (lf 8412679151501408124952) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1116992771199549494) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 6124985639985762959368) (lf 8121147479) (lf 8121147479))) (node (node (lf 7895918115861830975622) (lf 900819985864507399) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 846776247694688404) (lf 8412580074508629049372) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804653068439) (lf 1035937872303685690) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211535) (lf 1071931485487562760) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 109960223506504) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211743) (lf 819749698637578284) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778806339) (lf 8412724209487914467392) (lf 6778806339) (lf 6778806339)) (node (lf 3408193) (lf 7305658332095684329492) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3342667) (lf 7674755343157132083220) (lf 548875)) (node (lf 1008911880117485712) (lf 136348770959436) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 175926223028272) (lf 7896107278036934131756) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 1117002666804346952) (lf 15369543845) (lf 15369543845))) (node (node (lf 221195) (lf 774702707851493400) (lf 891813892295540772) (lf 221195)) (node (lf 1368201) (lf 7896017195049270280216) (lf 1368201) (lf 1368201)) (node (lf 44535120453641) (lf 7896107282434980642868) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574799) (lf 8855464093750886432854) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013707411) (lf 864785695783780396) (lf 108863999901766) (lf 12013707411)) (node (lf 16040583343) (lf 1116976278928293912) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298454544) (lf 1008906378532192310) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130745) (lf 8191029983444245594120) (lf 16712130745) (lf 16712130745))) (node (node (lf 828746454143238280) (lf 109955995090955) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505322663) (lf 1116978477548535836) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376087627) (lf 131948912263226) (lf 6376087627) (lf 6376087627)) (node (lf 3293467) (lf 7305586270103599759372) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335443) (lf 3244383) (lf 8191102048734865047574) (lf 1335443)) (node (lf 8338730055520019054755) (lf 125353654517850) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 8412679162496524402732) (lf 4765294659) (lf 4765294659)) (node (lf 16040911015) (lf 8486511190180933402696) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907479523466) (lf 1008889888475185176) (lf 891813892429758502) (lf 774704907479523466)) (node (lf 11611234467) (lf 83568923983896) (lf 11611234467) (lf 11611234467)) (node (lf 13490495625) (lf 8412679166894570913844) (lf 13490495625) (lf 13490495625)) (node (lf 202317723467824) (lf 1117024657037197402) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10537312403) (lf 94566456066055) (lf 909831584239665214) (lf 10537312403)) (node (lf 8855301943827497320592) (lf 8264952078723155656732) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12470404365078690807826) (lf 8412724203990356328502) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17248952513) (lf 6494019600652427411464) (lf 17248952513) (lf 17248952513))) (node (node (lf 1946378253) (lf 8456192011) (lf 1946378253) (lf 1946378253)) (node (lf 136901614297241) (lf 8855446047466539712540) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825498701915) (lf 900825483691229248) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375405) (lf 891813890684928012) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3244399) (lf 882787996242837526) (lf 11074084997)) (node (lf 15369347237) (lf 1117015861950873696) (lf 15369347237) (lf 15369347237)) (node (lf 11953832472922519257092) (lf 1080958477025542188) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1974503) (lf 117656200593484) (lf 1974503) (lf 1974503))) (node (node (lf 1433735) (lf 85765799510027) (lf 891813892698193962) (lf 1433735)) (node (lf 103915728511141) (lf 8855337958876459368472) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167947789) (lf 1035926878798266420) (lf 5167947789) (lf 5167947789)) (node (lf 679987) (lf 1080990362862747750) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 1008905279020367883) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347856916) (lf 85767007715356) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641470487) (lf 105559156588602) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211529) (lf 8191210127429340741640) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 105561572507659) (lf 4228112407) (lf 4228112407)) (node (lf 12953559221) (lf 9150395803058917769260) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 105561572606016) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 7305586274501646270484) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1368199) (lf 3473785) (lf 7010528444612839030810) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 136347898544135) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 98962086772788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040878251) (lf 126452293746764) (lf 16040878251) (lf 16040878251))) (node (node (lf 14026940557) (lf 1026906486276390940) (lf 8191246178216592326704) (lf 14026940557)) (node (lf 7449485359) (lf 1008889885857890328) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 7896071254737473241142) (lf 16040730831) (lf 16040730831)) (node (lf 8523800631) (lf 7305577260705321746440) (lf 8523800631) (lf 8523800631))) (node (node (lf 1253401) (lf 100064886882358) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 864776898818342940) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 117653516156986) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326223) (lf 6124985642184786214924) (lf 3326223) (lf 3326223))) (node (node (lf 15100797081) (lf 6040420363) (lf 15100797081) (lf 15100797081)) (node (lf 34638576148527) (lf 963864884029112364) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789635) (lf 8486529200181396406336) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 7010528441314304147476) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 6272586621870053474326) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1008923973335646294) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421873) (lf 8486403088396713525292) (lf 106115691421873) (lf 106115691421873)) (node (lf 56631493189671) (lf 8412679177889687191624) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1269899) (lf 819738704125280280) (lf 8781505953182282924068) (lf 1269899)) (node (lf 1515685) (lf 9150395792063801491480) (lf 1515685) (lf 1515685)) (node (lf 48933166948361) (lf 8486403092794760036404) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503584177088541343790) (lf 1080981566769725526) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 14161207443) (lf 963864887317676076) (lf 111063023157322) (lf 14161207443)) (node (lf 62126769446957) (lf 7895981168451274506268) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085524113) (lf 100064014467126) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105533) (lf 7674539163777948139528) (lf 2105533) (lf 2105533))) (node (node (lf 50031738740763) (lf 117653516009483) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925142) (lf 8412679153700431380508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 1117015860944044090) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309861) (lf 6272586616372495335436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3490145) (lf 792716003695263766) (lf 872488965)) (node (lf 55528357404677) (lf 136348502523994) (lf 55528357404677) (lf 55528357404677)) (node (lf 13356277955) (lf 1026915279752085548) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 9150611991234194735176) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385055) (lf 1080947482513244184) (lf 999900283486847014) (lf 385055)) (node (lf 26941055131685) (lf 864774696439644184) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 1008905279020679220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194289) (lf 1026943868799320160) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268876933) (lf 819754097288069172) (lf 891820484265033796) (lf 10268876933)) (node (lf 3557187619) (lf 810733703289798684) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 1008906380545622070) (lf 14430134467) (lf 14430134467)) (node (lf 3187075) (lf 792708307113869320) (lf 3187075) (lf 3187075))) (node (node (lf 10537361549) (lf 963875882433953856) (lf 10537361549) (lf 10537361549)) (node (lf 12416622745) (lf 1035913684658733084) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451407) (lf 8412616123096857378880) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522861) (lf 999900281742016524) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 8781541974282720559126) (lf 13221601413)) (node (lf 99517413499013) (lf 123154631475296) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369576645) (lf 7379517383576880857140) (lf 15369576645) (lf 15369576645)) (node (lf 16712081637) (lf 131948912263244) (lf 16712081637) (lf 16712081637))) (node (node (lf 1695919) (lf 900805696441352220) (lf 8781505956480817807402) (lf 1695919)) (node (lf 103915460010125) (lf 83568924131352) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 900819985864540214) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 5534653800828964536328) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 1035926879402246196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103915996995733) (lf 1080949679992553500) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215151126) (lf 1080969471201902650) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 7453376393276635529224) (lf 3326217) (lf 3326217))) (node (node (lf 1302679) (lf 963880277192015883) (lf 1302679) (lf 1302679)) (node (lf 12685058205) (lf 7379517379178834346028) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457315920) (lf 8855401031261475225664) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440955) (lf 8781325800401094754324) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 999900282681540634) (lf 9739988966106397196292)) (node (lf 12282355879) (lf 7379400274593406222360) (lf 12282355879) (lf 12282355879)) (node (lf 118211393151171) (lf 1080962874132086836) (lf 118211393151171) (lf 118211393151171)) (node (lf 130857723052202) (lf 1008923970718351446) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1712273) (lf 1080949681804935196) (lf 882809992917844030) (lf 1712273)) (node (lf 4228243495) (lf 83571340165144) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 8486367065097252634678) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 8781316786604770230280) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945329673) (lf 1008906381149601846) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512784544503578646) (lf 8265042150715703230492) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 126450682921018) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 7010429357724455305228) (lf 3162391) (lf 3162391))) (node (node (lf 15100780697) (lf 123154631229516) (lf 15100780697) (lf 15100780697)) (node (lf 96111964126363120197550110) (lf 1035922479140782124) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 8855473088855513284672) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 792714904183635988) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 7305766418486741418004) (lf 90117)) (node (lf 15101075609) (lf 126450682920971) (lf 15101075609) (lf 15101075609)) (node (lf 864796144030826654) (lf 864785691555921964) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848542244) (lf 1116998269160849472) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 10268778629) (lf 3441023) (lf 6272640672762163413028) (lf 10268778629)) (node (lf 12416508069) (lf 7895981166252251250712) (lf 12416508069) (lf 12416508069)) (node (lf 8486466157489772093574) (lf 7896071253637961613364) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941677) (lf 117656200626262) (lf 1941677) (lf 1941677))) (node (node (lf 5570207763) (lf 810742494416699403) (lf 1071961177267748926) (lf 5570207763)) (node (lf 12819243183) (lf 1008889887871205400) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 8265042165009354391606) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577650871) (lf 828744803935240200) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893321) (lf 1080963973643681803) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091735) (lf 900805695837372444) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 1026938369496236090) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326231) (lf 666609716570521612) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597573) (lf 3178841) (lf 7305649325995941199894) (lf 1597573)) (node (lf 12013838499) (lf 1117010364392734806) (lf 12013838499) (lf 12013838499)) (node (lf 12953559225) (lf 1008900880974053420) (lf 12953559225) (lf 12953559225)) (node (lf 13208400238163494748198) (lf 1008916274136957000) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 80999653353768227677749252) (lf 864774700399067160) (lf 1071946878650351652) (lf 80999653353768227677749252)) (node (lf 828759099600830600) (lf 8264961083723387158552) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490512069) (lf 1026919677798481972) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 1117015860944044122) (lf 16040911055) (lf 16040911055))) (node (node (lf 29138736029715) (lf 1008900880973791243) (lf 130854232637528) (lf 29138736029715)) (node (lf 11216124835161333678096) (lf 9150359765465805717532) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1080987069898670224) (lf 963870384271835190) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1720444884563640382) (lf 738665111585325064) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 711654513434574986) (lf 125353386082362) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12416639157) (lf 1026906483659063324) (lf 12416639157) (lf 12416639157)) (node (lf 745501) (lf 125352782102586) (lf 745501) (lf 745501)) (node (lf 3309863) (lf 828753600296828940) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 101165136805910) (lf 2483134469)) (node (lf 12148056227) (lf 8456454155) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 9150593961442522431532) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 1117002667207360584) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 83572212875288) (lf 7674737338654227218470) (lf 1302673)) (node (lf 1351106279510458380) (lf 8855301930079440338968) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 113263322349706) (lf 98964502954036) (lf 113263322349706) (lf 113263322349706)) (node (lf 16174948529) (lf 1117015861346893920) (lf 16174948529) (lf 16174948529))) (node (node (lf 6641530511650192507012) (lf 900818890580885556) (lf 936857580050448454) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 819740900128636956) (lf 12148170899) (lf 12148170899)) (node (lf 14094467220) (lf 1035927978309894198) (lf 14094467220) (lf 14094467220)) (node (lf 3318163) (lf 101164197281800) (lf 3318163) (lf 3318163))) (node (node (lf 12684861589) (lf 1035933474257108999) (lf 12684861589) (lf 12684861589)) (node (lf 16711622809) (lf 810742494819418156) (lf 16711622809) (lf 16711622809)) (node (lf 123710025162911) (lf 963875879145537600) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375413) (lf 999876089399148556) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3359091) (lf 1071939182068957206) (lf 1105927)) (node (lf 1368103) (lf 1117018061242564708) (lf 1368103) (lf 1368103)) (node (lf 56629748359235) (lf 8412535051706494795828) (lf 56629748359235) (lf 56629748359235)) (node (lf 16712081609) (lf 1080987063388209228) (lf 16712081609) (lf 16712081609))) (node (node (lf 5435957261) (lf 85767946993675) (lf 999900284157935664) (lf 5435957261)) (node (lf 8707709976289488486540) (lf 83571340050456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 1026920777309962294) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7674476113383164837896) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 98964502642699) (lf 118209782145171) (lf 118209782145171)) (node (lf 846777897163571364) (lf 7896071240443822080028) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 118211661586583) (lf 109957203165242) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 936823495189987336) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 1080973870792310856) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244527) (lf 8486322023603420708908) (lf 35738356244527) (lf 35738356244527)) (node (lf 140752589668560) (lf 1080969471202115648) (lf 140752589668560) (lf 140752589668560)) (node (lf 3309887) (lf 738671708655091732) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548871) (lf 3162443) (lf 7674737328758622568468) (lf 548871)) (node (lf 1008911880251736216) (lf 131950724382796) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 864796144030826654) (lf 9150449846254446313516) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 125909316706469) (lf 1026930672914759752) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7379382255801213173892) (lf 100064618266635) (lf 7674611236765148987428) (lf 7379382255801213173892)) (node (lf 1450151) (lf 7084360455804573614104) (lf 1450151) (lf 1450151)) (node (lf 48933166964805) (lf 9150449850652492824628) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 9150593984532266614870) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 94561892663303) (lf 1071964475802632260) (lf 5570256915)) (node (lf 16040452267) (lf 9150620972045170425880) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 900819989488533558) (lf 62128917192777) (lf 62128917192777)) (node (lf 25233924214) (lf 7453160220494521352200) (lf 25233924214) (lf 25233924214))) (node (node (lf 12416393365) (lf 100064014286859) (lf 12416393365) (lf 12416393365)) (node (lf 105015642841239) (lf 1026906483658948636) (lf 105015642841239) (lf 105015642841239)) (node (lf 12691792317210438467608) (lf 123151745499194) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195163) (lf 6272568601973985820684) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3195229) (lf 828753600967917590) (lf 1204363)) (node (lf 15235080355) (lf 123154362794074) (lf 15235080355) (lf 15235080355)) (node (lf 17248559281) (lf 94566456328236) (lf 17248559281) (lf 17248559281)) (node (lf 15504007335) (lf 1117002666804461640) (lf 15504007335) (lf 15504007335))) (node (node (lf 6346382602072256233604) (lf 83571944030232) (lf 7010555472807673069606) (lf 6346382602072256233604)) (node (lf 10994466657705893576714) (lf 900803493190123544) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13490512009) (lf 98964502839348) (lf 13490512009) (lf 13490512009)) (node (lf 62129856716849) (lf 125352782102618) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182728842672787832836) (lf 1080958476085461003) (lf 7674737351848366751806) (lf 10182728842672787832836)) (node (lf 132504104607917) (lf 7379508363183486566428) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107619411) (lf 1080963973643976758) (lf 6107619411) (lf 6107619411)) (node (lf 17249018081) (lf 7674593206973476683784) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286173) (lf 136348502523962) (lf 1286173) (lf 1286173)) (node (lf 136902151184567) (lf 85770363420700) (lf 136902151184567) (lf 136902151184567)) (node (lf 1567305452923486236) (lf 1117024657037197370) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3244331) (lf 828759097855049740) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3359079) (lf 855766398478565398) (lf 4630814725)) (node (lf 125906229436579) (lf 1035951068658057312) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530236715075) (lf 9150620983040286703660) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504023753) (lf 1035945568885194828) (lf 15504023753) (lf 15504023753))) (node (node (lf 1433739) (lf 810733704162213916) (lf 999890383050309670) (lf 1433739)) (node (lf 103915460059301) (lf 900803494398197784) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436448837) (lf 9150593965840568942644) (lf 5436448837) (lf 5436448837)) (node (lf 974899) (lf 1080989263351119972) (lf 974899) (lf 974899))) (node (node (lf 30238650343447) (lf 963869285364187188) (lf 999910174259609674) (lf 30238650343447)) (node (lf 1482805) (lf 819740902544556060) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 900825483422728250) (lf 52232775721031) (lf 52232775721031)) (node (lf 3547567) (lf 7305766411889671651336) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 1080969471201902603) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629402) (lf 810742496966901804) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123160269275294) (lf 1035933474257207360) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522869) (lf 6272568606372032331796) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3408249) (lf 828753601236353050) (lf 581639)) (node (lf 10847144907794593103878) (lf 1117019160485757030) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 864790088797077556) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664420122824) (lf 1117018059967332428) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 9731940489) (lf 1008892087766876188) (lf 882802289893998640) (lf 9731940489)) (node (lf 3288719403) (lf 8855401009271242670104) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 100064014319670) (lf 14027448523) (lf 14027448523)) (node (lf 8121147447) (lf 828743704423596040) (lf 8121147447) (lf 8121147447))) (node (node (lf 7896026202252887867526) (lf 900819990092513334) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 846777897163456660) (lf 8486367050803601473564) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 135804116066455) (lf 1080973869248479290) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244303) (lf 5534689831825006821388) (lf 3244303) (lf 3244303))) (node (node (lf 10671595673) (lf 117656804573260) (lf 10671595673) (lf 10671595673)) (node (lf 69823350956087) (lf 864785690750566444) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778806307) (lf 8486511185782886891584) (lf 6778806307) (lf 6778806307)) (node (lf 3440961) (lf 7674593213570546450452) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3391821) (lf 936830092259754004) (lf 286739)) (node (lf 1335331) (lf 9060728908) (lf 1335331) (lf 1335331)) (node (lf 21475369022) (lf 900814489514475564) (lf 21475369022) (lf 21475369022)) (node (lf 1062975421309026468) (lf 109959619117128) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 352267) (lf 774702701744422923) (lf 936849888569327652) (lf 352267)) (node (lf 12416589989) (lf 810731501850624024) (lf 12416589989) (lf 12416589989)) (node (lf 48933166964745) (lf 900818887560986676) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574767) (lf 1026938371241181270) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 900814492534374444) (lf 999907981276201030) (lf 14161191059)) (node (lf 1450033) (lf 6641602571436743295004) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 1026920777310109750) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249018041) (lf 8781325793804024987656) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269787) (lf 5100748811) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 85770363306012) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087579) (lf 136347495645242) (lf 6376087579) (lf 6376087579)) (node (lf 3440925) (lf 675616915825278988) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3277151) (lf 8781397859094644441110) (lf 1597587)) (node (lf 1351717) (lf 126452897726554) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 8486466138791496826924) (lf 5033730115) (lf 5033730115)) (node (lf 16577781959) (lf 9150593976835685220424) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907278172292) (lf 1026904286984699928) (lf 909828290939273254) (lf 774704907278172292)) (node (lf 11745452195) (lf 1008889885857628184) (lf 11745452195) (lf 11745452195)) (node (lf 14027399305) (lf 8486466143189543338036) (lf 14027399305) (lf 14027399305)) (node (lf 16175194349) (lf 131949851967578) (lf 16175194349) (lf 16175194349))) (node (node (lf 12147925139) (lf 94567060717612) (lf 936853182003937342) (lf 12147925139)) (node (lf 1466419) (lf 8486313007608072929308) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 8486511180285328752694) (lf 1761491) (lf 1761491)) (node (lf 17248821441) (lf 7305676339897124077576) (lf 17248821441) (lf 17248821441))) (node (node (lf 1946329101) (lf 900825487650652224) (lf 1946329101) (lf 1946329101)) (node (lf 12953526453) (lf 9150593952646429409308) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 7896107289032050409536) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391789) (lf 909828289194442764) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 7674737329858134196246) (lf 13221568645)) (node (lf 12148056197) (lf 1117015862219309152) (lf 12148056197) (lf 12148056197)) (node (lf 11953940559313576148996) (lf 1116987274044571692) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711999689) (lf 123151745499212) (lf 16711999689) (lf 16711999689))) (node (node (lf 1695879) (lf 85771235573788) (lf 936849888971980842) (lf 1695879)) (node (lf 97318390243469) (lf 9150485864056349065240) (lf 97318390243469) (lf 97318390243469)) (node (lf 12248998395249496195084) (lf 9150666023434607001652) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1666396739890462770) (lf 1117019159881777254) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517438318590189256710) (lf 1008905281906409524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1387137825643986964) (lf 85767947239452) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 47834326425623) (lf 1008911876090232890) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 7305793433487435923464) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 109960223096904) (lf 6375596055) (lf 6375596055)) (node (lf 12953559213) (lf 810742499382820908) (lf 12953559213) (lf 12953559213)) (node (lf 6510338137) (lf 963875879414054976) (lf 6510338137) (lf 6510338137)) (node (lf 3522871) (lf 7453160227091591118868) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1630343) (lf 3506553) (lf 891813891624452122) (lf 1630343)) (node (lf 11745419427) (lf 136348502573176) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848774) (lf 1008905279020417076) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040681643) (lf 1117024657037197388) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187977) (lf 1035913685262712860) (lf 936845485422542896) (lf 1187977)) (node (lf 3154468903) (lf 1026904284635807768) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 864791190053584950) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 7674512142180183867400) (lf 7986798679) (lf 7986798679))) (node (node (lf 13745439023113) (lf 963870384875814966) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 900805692481929244) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108003719927611542) (lf 6040420410) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178773) (lf 6272559594774731063308) (lf 3178773) (lf 3178773))) (node (node (lf 15101075615) (lf 9328869452) (lf 15101075615) (lf 15101075615)) (node (lf 69823216705591) (lf 94564040261676) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789603) (lf 8855464081656258527296) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 7010555462912068419604) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 828747003898052630) (lf 1106053)) (node (lf 3422871587) (lf 1008923973604081750) (lf 3422871587) (lf 3422871587)) (node (lf 12953575613) (lf 9150485875051465343020) (lf 12953575613) (lf 12953575613)) (node (lf 61029808136231) (lf 8486466154184659615816) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1400971) (lf 819738698689216523) (lf 7674737337554715590692) (lf 1400971)) (node (lf 1351817) (lf 819738698957897752) (lf 1351817) (lf 1351817)) (node (lf 48933703852041) (lf 9150485879449511854132) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503584176538181550126) (lf 1117010363788755030) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013756563) (lf 963864884028997643) (lf 114361558040656) (lf 12013756563)) (node (lf 62125695672337) (lf 774704903854850076) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353681) (lf 963870381855916086) (lf 132506252353681) (lf 132506252353681)) (node (lf 1941693) (lf 693629115311538184) (lf 1941693) (lf 1941693))) (node (node (lf 85231410240267290920763402) (lf 117657073008698) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 8486466129995403804700) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 123153758814266) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162407) (lf 6493947545257412608012) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 8781442895090918227990) (lf 1409359877)) (node (lf 55528894275589) (lf 136347495645195) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624713411) (lf 1035922479141044268) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 1026930674659786824) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647199) (lf 1080947480969019403) (lf 1071957877524906022) (lf 647199)) (node (lf 26941055131661) (lf 7896071238244798824472) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175202411205714526218) (lf 1026919677798596660) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 141303419363537) (lf 9150621011627589025888) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147957909) (lf 819754097556504628) (lf 8191246189211708604484) (lf 12147957909)) (node (lf 3557187603) (lf 819740897981153308) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 9150611981338590085174) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 855785093397463048) (lf 3195139) (lf 3195139))) (node (node (lf 12684861595) (lf 105562176700480) (lf 12684861595) (lf 12684861595)) (node (lf 16711622837) (lf 9150666010240467468316) (lf 16711622837) (lf 16711622837)) (node (lf 105784551419033653416149022) (lf 8486403099391829803072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 8781505939988143390732) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 909809594007109654) (lf 11074183301)) (node (lf 125906229502117) (lf 1035953267681312868) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495621) (lf 819754093328646196) (lf 13490495621) (lf 13490495621)) (node (lf 1974501) (lf 136347495645260) (lf 1974501) (lf 1974501))) (node (node (lf 7600842271574581133446) (lf 85771235721244) (lf 855785096081817648) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 1008889885857775640) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 100060658876470) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 6051162634893771505672) (lf 1859795) (lf 1859795))) (node (node (lf 100615582834835) (lf 1080962874132037643) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 1116978477548388380) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511405016791359471638) (lf 1116998268757737530) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 7674737322161552801800) (lf 3178765) (lf 3178765))) (node (node (lf 1564831) (lf 109960223211592) (lf 1564831) (lf 1564831)) (node (lf 12684992669) (lf 819749695282135084) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 963875881829974080) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473723) (lf 6051225691885624573972) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 855768597501820954) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 702645110793535512) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044291) (lf 1116991671687921716) (lf 127008023044291) (lf 127008023044291)) (node (lf 129757540335786) (lf 1026938369496268886) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14027202705) (lf 1116978478555529244) (lf 891817192172601406) (lf 14027202705)) (node (lf 7449468967) (lf 8412724187497681911832) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 8855301946572114755638) (lf 16040714439) (lf 16040714439)) (node (lf 16712130775) (lf 5682272789415183171592) (lf 16712130775) (lf 16712130775))) (node (node (lf 1261056275853262868) (lf 1008906381418037302) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11437512780695877238806) (lf 8412616103305648078876) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348761) (lf 131948912148538) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543))) (node (node (lf 12953297041) (lf 125353386082380) (lf 12953297041) (lf 12953297041)) (node (lf 96114251527134608588390430) (lf 1080958476085575724) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1859779) (lf 9150620994035402981440) (lf 1859779) (lf 1859779)) (node (lf 3162439) (lf 891813891221798932) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 855765298966937620) (lf 155653)) (node (lf 15101075601) (lf 126453166161996) (lf 15101075601) (lf 15101075601)) (node (lf 105565935550638) (lf 864785692495446060) (lf 105565935550638) (lf 105565935550638)) (node (lf 1603336999258325028) (lf 963880277192048712) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 13490004101) (lf 3473791) (lf 828753601907441700) (lf 13490004101)) (node (lf 11208532105) (lf 774702704831594520) (lf 11208532105) (lf 11208532105)) (node (lf 8486466157489704943750) (lf 864790090541957172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 8412724221582542372950) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812127763) (lf 810742500255236140) (lf 891820490707484740) (lf 1812127763)) (node (lf 16040468655) (lf 8486529178191163850776) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418185) (lf 8412616117599299239990) (lf 62127843418185) (lf 62127843418185)) (node (lf 1117028512710705334) (lf 7010438362724686807048) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12416393367) (lf 1116992772206690358) (lf 12416393367) (lf 12416393367)) (node (lf 101717107859607) (lf 963856087936237596) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 1035945568885194810) (lf 53332287234073) (lf 53332287234073)) (node (lf 3408153) (lf 8191020978444014092300) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204359) (lf 3277145) (lf 7674584207470803320854) (lf 1204359)) (node (lf 15235063971) (lf 117656804900950) (lf 15235063971) (lf 15235063971)) (node (lf 12953559217) (lf 1035922479140929580) (lf 12953559217) (lf 12953559217)) (node (lf 13208400242012120989734) (lf 1026930672914874440) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 81000833945388945089052676) (lf 864774695634010123) (lf 6494019617145101828134) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 8412535036313332006936) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1035926877187440692) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911023) (lf 123153758814298) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465171) (lf 1008900883859898412) (lf 1071978769453793374) (lf 29139004465171)) (node (lf 12953460911) (lf 774704906270769180) (lf 12953460911) (lf 12953460911)) (node (lf 8855446076609906933904) (lf 1008906378532306998) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1720444884563509310) (lf 828753600028393480) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 711654513434574986) (lf 125351036928011) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 101717107974297) (lf 1035913683048022044) (lf 101717107974297) (lf 101717107974297)) (node (lf 794701) (lf 1080990361923141690) (lf 794701) (lf 794701)) (node (lf 3326247) (lf 6494019602851450667020) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 999900282413105174) (lf 4630618117)) (node (lf 15369281699) (lf 9329164378) (lf 15369281699) (lf 15369281699)) (node (lf 15235342531) (lf 1008900882987483180) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 117653784674380) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 774704900767711243) (lf 891803991590617126) (lf 1433745)) (node (lf 1351104630041640972) (lf 864774699795087384) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921925) (lf 8412724202890844700724) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419117745) (lf 9150621013826612281444) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1237015) (lf 900818886352863243) (lf 8191291226307494019142) (lf 1237015)) (node (lf 12282388643) (lf 8264961085922410414108) (lf 12282388643) (lf 12282388643)) (node (lf 1605780) (lf 9150666024534118629430) (lf 1605780) (lf 1605780)) (node (lf 3449251) (lf 999900281473581064) (lf 3449251) (lf 3449251))) (node (node (lf 12684861581) (lf 1035933476472012864) (lf 12684861581) (lf 12684861581)) (node (lf 9150449853405433594008) (lf 7084360466799689891884) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 123160269340878) (lf 105559156686912) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391797) (lf 1071933684510818316) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3391859) (lf 6272631660065350516762) (lf 73735)) (node (lf 56628540137507) (lf 125353386295396) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630151028807) (lf 8855256909476329340980) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040049) (lf 1117015860944044108) (lf 2040049) (lf 2040049))) (node (node (lf 3288473609) (lf 85771235835932) (lf 7305766433879904206896) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 963853889181499416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 1035927976698921014) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 630578720528236552) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782210711) (lf 100064618299446) (lf 118209782210711) (lf 118209782210711)) (node (lf 846777897163571348) (lf 864776896402423836) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 135804653068487) (lf 1008916274136809530) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326221) (lf 8191291192222633558024) (lf 3326221) (lf 3326221))) (node (node (lf 12819095703) (lf 1117002667811340360) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244511) (lf 8855256905078282829868) (lf 35738356244511) (lf 35738356244511)) (node (lf 1859683) (lf 1116998268757950528) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 6272640663966070390804) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 891794095985967124) (lf 155659)) (node (lf 1008911880251736208) (lf 136348502523980) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 105015575691422) (lf 864785694911365164) (lf 105015575691422) (lf 105015575691422)) (node (lf 15906676933) (lf 1035937872303718472) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 117656804573195) (lf 7010555471708161441828) (lf 1138699)) (node (lf 12416508041) (lf 7379508360984463310872) (lf 12416508041) (lf 12416508041)) (node (lf 40136939708425) (lf 864790092957876276) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574823) (lf 1008923972731666518) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659219) (lf 94561892663307) (lf 909835988728627270) (lf 10134659219)) (node (lf 12819226791) (lf 9150666008041444212760) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 963870381587398710) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161176) (lf 7674521149379438624776) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 101715094446217) (lf 105557411708939) (lf 101715094446217) (lf 101715094446217)) (node (lf 100617327796375) (lf 1035913683047907356) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987498008) (lf 125351037190202) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3244315) (lf 6493929530858903093260) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3277149) (lf 7305658333195195957270) (lf 1335435)) (node (lf 12013887651) (lf 123151745499147) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595545776) (lf 963864884297777196) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577847527) (lf 109959619231816) (lf 16577847527) (lf 16577847527))) (node (node (lf 702640716170477700) (lf 963853892201398296) (lf 855785095410728998) (lf 702640716170477700)) (node (lf 10994520702000933650442) (lf 83567984459800) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027399365) (lf 963869282344288308) (lf 14027399365) (lf 14027399365)) (node (lf 202317723713616) (lf 1117019159478976602) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10182836931262867980292) (lf 1116987274648551468) (lf 891817185730150462) (lf 10182836931262867980292)) (node (lf 12953460881) (lf 810733699934355484) (lf 12953460881) (lf 12953460881)) (node (lf 5839151171) (lf 1116992771199811638) (lf 5839151171) (lf 5839151171)) (node (lf 17249018049) (lf 747672310840082440) (lf 17249018049) (lf 17249018049))) (node (node (lf 15944730714125) (lf 136348770959418) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639129) (lf 8412724189696705167388) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 131949851967546) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 7010555458514021908492) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3424615) (lf 8191210135125922136086) (lf 9463472261)) (node (lf 12148121765) (lf 1080987064931844192) (lf 12148121765) (lf 12148121765)) (node (lf 55530505183301) (lf 1035922480751755308) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892581) (lf 1080981565829988428) (lf 1892581) (lf 1892581))) (node (node (lf 1695883) (lf 819740903148535836) (lf 1071947978161979430) (lf 1695883)) (node (lf 103915460059277) (lf 8265042148516679974936) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 1008905281033994292) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 1117018060370149476) (lf 811091) (lf 811091))) (node (node (lf 47830836387863) (lf 98965375369268) (lf 999913472794493008) (lf 47830836387863)) (node (lf 29140480991253) (lf 864776894657544220) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775720983) (lf 105558217064506) (lf 52232775720983) (lf 52232775720983)) (node (lf 3383707) (lf 7674701293364533772296) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 1116998269764829248) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814563866) (lf 8412526040109193527340) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926440472734) (lf 1080969471202000960) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359031) (lf 828744804740546580) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122439) (lf 3424633) (lf 6494019610548032061466) (lf 1122439)) (node (lf 10847144912192639614982) (lf 126452897923174) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 900818886352912436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960227) (lf 125352782102604) (lf 16040960227) (lf 16040960227))) (node (node (lf 1187981) (lf 1026906486007955484) (lf 7674737344151785357360) (lf 1187981)) (node (lf 3288719399) (lf 9150548914451132366872) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 7379562420672666271798) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 7010429355525432049672) (lf 8523800679) (lf 8523800679))) (node (node (lf 7896026205551489900678) (lf 900819985864507403) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 8855301932278463594524) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 1117002666804314170) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260687) (lf 5682263784414951669772) (lf 3260687) (lf 3260687))) (node (node (lf 12953313437) (lf 117657073008716) (lf 12953313437) (lf 12953313437)) (node (lf 69823350956079) (lf 900814488306401324) (lf 69823350956079) (lf 69823350956079)) (node (lf 15504023779) (lf 9150593972437638709312) (lf 15504023779) (lf 15504023779)) (node (lf 3473729) (lf 747678907909849108) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548883) (lf 3178833) (lf 999880487445659668) (lf 548883)) (node (lf 2617548835) (lf 117656804606038) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028272) (lf 8265042159511796252716) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 963880277460566088) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 774702708119928856) (lf 101166076330020) (lf 614411)) (node (lf 1450149) (lf 8264952076524132401176) (lf 1450149) (lf 1450149)) (node (lf 48933703852101) (lf 8265042163909842763828) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291503) (lf 8855473100950141190230) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 900814488306286603) (lf 1071965575314260038) (lf 10403111059)) (node (lf 62125695688749) (lf 7379472334386467536924) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353743) (lf 1035927976699068470) (lf 132506252353743) (lf 132506252353743)) (node (lf 140754200477880) (lf 828747002958528520) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 32437539397651) (lf 9328754746) (lf 32437539397651) (lf 32437539397651)) (node (lf 7010591510958326464662) (lf 963856088204754972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107586587) (lf 8456454202) (lf 6107586587) (lf 6107586587)) (node (lf 3195173) (lf 8781325796003048243212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3318163) (lf 6494019608349008805910) (lf 1597603)) (node (lf 55528894275619) (lf 126450683035659) (lf 55528894275619) (lf 55528894275619)) (node (lf 5570601027) (lf 963864886713696300) (lf 5570601027) (lf 5570601027)) (node (lf 15503777959) (lf 1008916276150272072) (lf 15503777959) (lf 15503777959))) (node (node (lf 253969) (lf 1026904284635267083) (lf 936849888703545382) (lf 253969)) (node (lf 783720904639398026) (lf 83571339903000) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 936859236700815496) (lf 8855401024664405458996) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17248952559) (lf 136347898544218) (lf 17248952559) (lf 17248952559))) (node (node (lf 10537345173) (lf 94566456066059) (lf 999903577189843006) (lf 10537345173)) (node (lf 3691421747) (lf 8855247889082935050268) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 8855446061760190873654) (lf 1728707) (lf 1728707)) (node (lf 1157561459784024256) (lf 765686709349597192) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1279038238836817932) (lf 105562176585792) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115288703129) (lf 1008892086894460956) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232909938767) (lf 900825484630753344) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440941) (lf 936849886958714892) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 891795195497594902) (lf 10000375941)) (node (lf 15369412773) (lf 123154363039840) (lf 15369412773) (lf 15369412773)) (node (lf 13490495683) (lf 819754092120686644) (lf 13490495683) (lf 13490495683)) (node (lf 2040039) (lf 125351037190220) (lf 2040039) (lf 2040039))) (node (node (lf 1433759) (lf 864776899422322716) (lf 101166478983210) (lf 1433759)) (node (lf 103915728511117) (lf 900803496814116888) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1080962875072053300) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1117024657439916144) (lf 2023651) (lf 2023651))) (node (node (lf 84023517546404981246148614) (lf 1026919680147488820) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 169328347742228) (lf 1008892084880883740) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232641372183) (lf 1026926274868150330) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 7674728314962298044424) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 963880277192015879) (lf 6375858207) (lf 6375858207)) (node (lf 12953559197) (lf 819749694074175532) (lf 12953559197) (lf 12953559197)) (node (lf 6510338129) (lf 8412679173491640680512) (lf 6510338129) (lf 6510338129)) (node (lf 3359035) (lf 675621313871790100) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3539321) (lf 909828290133966874) (lf 1122313)) (node (lf 12282290339) (lf 136347898544139) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768159698950) (lf 1026919677798334516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857723248842) (lf 131949851967564) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14026940553) (lf 1035913685531148316) (lf 999895880608448560) (lf 14026940553)) (node (lf 4228243499) (lf 1080947480969560088) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 8265006136212335362102) (lf 14966972619) (lf 14966972619)) (node (lf 7986798647) (lf 666607517547266056) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346069) (lf 100064618561590) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633159703) (lf 7896107269240841109532) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553853078) (lf 123151745384506) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195157) (lf 6493920523659648335884) (lf 3195157) (lf 3195157))) (node (node (lf 10537345169) (lf 123154362794060) (lf 10537345169) (lf 10537345169)) (node (lf 69823216705583) (lf 1008900880973905964) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 9150611986836148224064) (lf 1892579) (lf 1892579)) (node (lf 3195205) (lf 7305703368091958116372) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3227987) (lf 693636811892932630) (lf 1138821)) (node (lf 6644097059) (lf 1026938371845161046) (lf 6644097059) (lf 6644097059)) (node (lf 106115691389105) (lf 900814491930394668) (lf 106115691389105) (lf 106115691389105)) (node (lf 65427854647335) (lf 8855401035659521736776) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1663115) (lf 819738704393715736) (lf 891802892078989348) (lf 1663115)) (node (lf 1515697) (lf 7084369463003828371480) (lf 1515697) (lf 1515697)) (node (lf 12101460473106039095364) (lf 900818889976905780) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175194343) (lf 1026943867054456922) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 963864887586111532) (lf 999913478834339920) (lf 14161240211)) (node (lf 62126769446929) (lf 8264916049926136627228) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080987069898670280) (lf 8265105215404137693238) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17181802684) (lf 6272631650169745866760) (lf 17181802684) (lf 17181802684))) (node (node (lf 85232590831888008332066826) (lf 9328869434) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651826838) (lf 8855401011470265925660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287405265141786) (lf 1035953265466703930) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211559) (lf 828747003226963980) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 855785094336987158) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 136348770959450) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161584323) (lf 1080958476085837868) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 1035937873914544200) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 1116976279532273688) (lf 7305793449980110340134) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 864774697379168280) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500821782538) (lf 1035926877187555380) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16175177937) (lf 1035951068054077536) (lf 16175177937) (lf 16175177937))) (node (node (lf 10537312389) (lf 98959939239947) (lf 936856480538820676) (lf 10537312389)) (node (lf 3959873587) (lf 7084369465202851627036) (lf 3959873587) (lf 3959873587)) (node (lf 14161584277) (lf 1026920779055136822) (lf 14161584277) (lf 14161584277)) (node (lf 3227907) (lf 882806691161735176) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 105562445135936) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526425) (lf 1080949680932519964) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424395685918) (lf 8855337980866691924032) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211569) (lf 7674737324360576057356) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 936831191771381782) (lf 13221666949)) (node (lf 125905692565637) (lf 1080989263955099748) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 7896026217641687826484) (lf 15369543813) (lf 15369543813)) (node (lf 16711983305) (lf 8456454220) (lf 16711983305) (lf 16711983305))) (node (node (lf 1187857) (lf 963856091224653852) (lf 891813893100847152) (lf 1187857)) (node (lf 6936768500368374268044) (lf 1026904284635693080) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 963870381587251254) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 6272523563778688778248) (lf 1859763) (lf 1859763))) (node (node (lf 118207768879251) (lf 1116991672695062580) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916265447573) (lf 85770363158556) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038389123694614) (lf 105561572507706) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195149) (lf 891787498916200456) (lf 3195149) (lf 3195149))) (node (node (lf 1826975) (lf 1008916276754251848) (lf 1826975) (lf 1826975)) (node (lf 864795044384964764) (lf 819749696221659180) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321425) (lf 1008911876090445888) (lf 15101321425) (lf 15101321425)) (node (lf 3506491) (lf 6493947549655459119124) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205138888510980100) (lf 3359103) (lf 7305793443383040573466) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 9150287705672744402968) (lf 15503646887) (lf 15503646887)) (node (lf 7896134315035445444742) (lf 98964502691892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130857051963562) (lf 1035945568885227606) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1204243) (lf 1116978478823964700) (lf 936853188446388286) (lf 1204243)) (node (lf 7449600047) (lf 8486511163792654336024) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 9150449851752004452406) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 6051207670890045292552) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893333) (lf 1026920779659116598) (lf 10268893333) (lf 10268893333)) (node (lf 101717107957927) (lf 8486403079600620503068) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 136347495530554) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227927) (lf 7305577262904345001996) (lf 3227927) (lf 3227927))) (node (node (lf 15100780689) (lf 125351037075467) (lf 15100780689) (lf 15100780689)) (node (lf 96114251522628260181950494) (lf 1116987273641410604) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859747) (lf 1035933475868033088) (lf 1859747) (lf 1859747)) (node (lf 3211591) (lf 936849887495585812) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3457353) (lf 7674728321559367811092) (lf 286725)) (node (lf 864778000343957648) (lf 131950455947340) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 105565935550622) (lf 8265006130714777223212) (lf 105565935550622) (lf 105565935550622)) (node (lf 1603336999258325028) (lf 109957203198024) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 13490069641) (lf 3539327) (lf 7674593222366639472676) (lf 13490069641)) (node (lf 1368229) (lf 9150359763266782461976) (lf 1368229) (lf 1368229)) (node (lf 1646665) (lf 8486367063997741006900) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 8486511197877514797142) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422740499) (lf 819749693805658123) (lf 936856486981271620) (lf 3422740499)) (node (lf 11745452199) (lf 8855464059666025971736) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 8486403093894271664182) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 7231799291609604079624) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462601) (lf 1116992772475125814) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669479) (lf 85767947386908) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769369) (lf 1080981565829988410) (lf 66526963769369) (lf 66526963769369)) (node (lf 3490073) (lf 8781316788803793485836) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335431) (lf 3342681) (lf 738672808166719510) (lf 1335431)) (node (lf 11476983971) (lf 117656200593419) (lf 11476983971) (lf 11476983971)) (node (lf 12953526449) (lf 1080958476085723180) (lf 12953526449) (lf 12953526449)) (node (lf 16040911075) (lf 1035937872303833160) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000834017446539126980612) (lf 900803497418096664) (lf 828755801064947750) (lf 81000834017446539126980612)) (node (lf 32438613270563) (lf 819738703521300504) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027399367) (lf 1080962874132234292) (lf 14027399367) (lf 14027399367)) (node (lf 1080995317645164718) (lf 1035953265466703962) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29139004497941) (lf 1026915279751708683) (lf 7305793463174249873470) (lf 29139004497941)) (node (lf 12953460909) (lf 6715425576528734748700) (lf 12953460909) (lf 12953460909)) (node (lf 1080987069898621072) (lf 1026920777310224438) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1720444884026638398) (lf 7231871349203642138632) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 86871888846986) (lf 126452897726522) (lf 86871888846986) (lf 86871888846986)) (node (lf 12953526455) (lf 1080949679992815644) (lf 12953526455) (lf 12953526455)) (node (lf 794653) (lf 1117019159478976570) (lf 794653) (lf 794653)) (node (lf 3162411) (lf 828755799320117260) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 1071957876451164182) (lf 2483200005)) (node (lf 99517413499043) (lf 1026943869403299936) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 9150611975841031946284) (lf 14161633475) (lf 14161633475)) (node (lf 16175128805) (lf 1008923970718318668) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695889) (lf 774704907143184412) (lf 8191246172719034187814) (lf 1695889)) (node (lf 103915728511147) (lf 900803493458673688) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388921869) (lf 8486511179185817124916) (lf 44535388921869) (lf 44535388921869)) (node (lf 9445818464107209818288) (lf 1035953267077333092) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 30238247673875) (lf 98965106819124) (lf 999907975236354118) (lf 30238247673875)) (node (lf 12282388627) (lf 8412535038512355262492) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1080963974583681078) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 1071957875511640072) (lf 3482023) (lf 3482023))) (node (node (lf 846763051944411276) (lf 1080969471201902599) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 34638576050203) (lf 7379508371979579588652) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926440472734) (lf 1008911876090331200) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424565) (lf 5682272796012252938260) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3252619) (lf 6493992588950267789338) (lf 188423)) (node (lf 56628540203047) (lf 125352782102539) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 9150404814656219037748) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974473) (lf 123153758814284) (lf 1974473) (lf 1974473))) (node (node (lf 5435957257) (lf 1008892084880637959) (lf 8781505959779352690736) (lf 5435957257)) (node (lf 8707709976289488437388) (lf 8265105198911463276568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 1080963973643714614) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 5534689829625983565832) (lf 8121147495) (lf 8121147495))) (node (node (lf 6715326495144419672198) (lf 100064886734902) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 828761849185206420) (lf 8265006121918684200988) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976533143) (lf 1026930672914726970) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162383) (lf 999873890375893000) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 1117002668079775816) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956091) (lf 9150404810258172526636) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913040483) (lf 105561572720704) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 828753600833699860) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286731) (lf 3244363) (lf 8191246162823429537812) (lf 286731)) (node (lf 1008911880251703440) (lf 136347495530507) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1581121) (lf 900814488574951468) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 1080973869248512072) (lf 15906676901) (lf 15906676901))) (node (node (lf 106507) (lf 123154362793995) (lf 855785095276511268) (lf 106507)) (node (lf 1515687) (lf 810731500911099928) (lf 1515687) (lf 1515687)) (node (lf 48933703852103) (lf 900818886621462580) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856897103) (lf 8486529212276024311894) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10403094675) (lf 94567328596012) (lf 936857586492899398) (lf 10403094675)) (node (lf 16040452263) (lf 1080947481909264408) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 100061598548022) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 25233924184) (lf 675614716802023432) (lf 25233924184) (lf 25233924184))) (node (node (lf 12416393353) (lf 109960223064122) (lf 12416393353) (lf 12416393353)) (node (lf 105015642742935) (lf 1080949679992700956) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900403601495359512) (lf 126450683035706) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3277083) (lf 828744804203675660) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597579) (lf 3211615) (lf 747680007421476886) (lf 1597579)) (node (lf 15235113123) (lf 123154631229530) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 8265105209906579554348) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 8412724213885960978504) (lf 16040911047) (lf 16040911047))) (node (node (lf 774698310208405636) (lf 83572212580376) (lf 882806693175001126) (lf 774698310208405636)) (node (lf 11745468587) (lf 963853888912834584) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 8265105214304626065460) (lf 114912455598217) (lf 114912455598217)) (node (lf 202317723713584) (lf 126452293746778) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10268876947) (lf 1116987274916986924) (lf 8191246185913173721150) (lf 10268876947)) (node (lf 16174817457) (lf 810733700873879580) (lf 16174817457) (lf 16174817457)) (node (lf 5839151123) (lf 100064014581814) (lf 5839151123) (lf 5839151123)) (node (lf 17248952545) (lf 8191102041038283653128) (lf 17248952545) (lf 17248952545))) (node (node (lf 1946378261) (lf 9060728890) (lf 1946378261) (lf 1946378261)) (node (lf 16711622839) (lf 8486511165991677591580) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 136347898544186) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 855785093665898508) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 7305793441184017317910) (lf 10000343173)) (node (lf 11611185285) (lf 1080987063388209163) (lf 11611185285) (lf 11611185285)) (node (lf 55530236715013) (lf 9150666019036560490540) (lf 55530236715013) (lf 55530236715013)) (node (lf 16712081639) (lf 1117010363385823308) (lf 16712081639) (lf 16712081639))) (node (node (lf 1302663) (lf 819740903416971292) (lf 7010555475006696325162) (lf 1302663)) (node (lf 130303739125901) (lf 8412616101106624823320) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436448781) (lf 1026919679543509044) (lf 5436448781) (lf 5436448781)) (node (lf 811059) (lf 9150666050922397696102) (lf 811059) (lf 811059))) (node (node (lf 47832447000599) (lf 1008905281637974068) (lf 1071971067906162768) (lf 47832447000599)) (node (lf 169328347856932) (lf 900805692213379100) (lf 169328347856932) (lf 169328347856932)) (node (lf 48934106488855) (lf 963875879145439290) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 855758701897170952) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 105562176995392) (lf 6375596059) (lf 6375596059)) (node (lf 1414162721943142426) (lf 8486313016404165951532) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122609909481630) (lf 1116998268757835840) (lf 122609909481630) (lf 122609909481630)) (node (lf 3408183) (lf 7010438369321756573716) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1237127) (lf 3449251) (lf 828755800259641370) (lf 1237127)) (node (lf 10847144912193109417990) (lf 1117024658043895920) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 98961147248692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040878283) (lf 1117019159478976588) (lf 16040878283) (lf 16040878283))) (node (node (lf 11879456909) (lf 1026906483658555403) (lf 891809489148756016) (lf 11879456909)) (node (lf 4228259887) (lf 963853891597418520) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 864791189114060854) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 7231790284410349322248) (lf 8523800663) (lf 8523800663))) (node (node (lf 7896026205551422750854) (lf 100064618446902) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307680295) (lf 9150449837458353291292) (lf 34638307680295) (lf 34638307680295)) (node (lf 999917328870719638) (lf 109959619084346) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293455) (lf 6051198665889813790732) (lf 3293455) (lf 3293455))) (node (node (lf 15100797085) (lf 9060433996) (lf 15100797085) (lf 15100797085)) (node (lf 69823350956063) (lf 94563100737580) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876195) (lf 1008911878103760960) (lf 1876195) (lf 1876195)) (node (lf 3522881) (lf 6494019607249497178132) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548899) (lf 3211601) (lf 1071938082557329428) (lf 548899)) (node (lf 2885984291) (lf 117657073041494) (lf 2885984291) (lf 2885984291)) (node (lf 21475369008) (lf 8412616112101741101100) (lf 21475369008) (lf 21475369008)) (node (lf 61029808365607) (lf 8265105225299742343240) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1155211) (lf 810731504870522904) (lf 999900283352629284) (lf 1155211)) (node (lf 12416491657) (lf 8855247886883911794712) (lf 12416491657) (lf 12416491657)) (node (lf 44535120437257) (lf 8412616116499787612212) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503521126143398363182) (lf 1035945570495938646) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013723795) (lf 94567060308012) (lf 936859785516154954) (lf 12013723795)) (node (lf 62126769446959) (lf 774704902915325980) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353737) (lf 1116992771199696950) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105581) (lf 7305604282303086018568) (lf 2105581) (lf 2105581))) (node (node (lf 50031738724379) (lf 117656804573242) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 8265105201110486532124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107521051) (lf 1026943867054456890) (lf 6107521051) (lf 6107521051)) (node (lf 3227941) (lf 6051225687487578062860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 8191120063133374562326) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 131950455947354) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 1008900880974168108) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 8486529204579442917448) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647185) (lf 1035911486239457304) (lf 101166210547750) (lf 647185)) (node (lf 1417261) (lf 7379562404179991855128) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 963869284760207412) (lf 1663051) (lf 1663051)) (node (lf 16175194321) (lf 8855464099248444571744) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516071190661) (lf 94567329153068) (lf 7674737355146901635140) (lf 99516071190661)) (node (lf 3959857203) (lf 9150395794262824747036) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 9150593966940080570422) (lf 1728659) (lf 1728659)) (node (lf 3162371) (lf 7010555456314998652936) (lf 3162371) (lf 3162371))) (node (node (lf 10537361557) (lf 105558217064459) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184565) (lf 1026906485403975708) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825364451415) (lf 8265042170506912530496) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 101164465717260) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 8191246163922941165590) (lf 11074117765)) (node (lf 15369281669) (lf 123153758814219) (lf 15369281669) (lf 15369281669)) (node (lf 15369543875) (lf 7084369478396991160372) (lf 15369543875) (lf 15369543875)) (node (lf 1892553) (lf 126450683035724) (lf 1892553) (lf 1892553))) (node (node (lf 1695903) (lf 864776894657298443) (lf 999900283755282474) (lf 1695903)) (node (lf 130304007577741) (lf 963853888912982040) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 1116991672091082804) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 1026919677798285323) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973740181) (lf 1035913683047759900) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 1035933474257109050) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 882780299661443080) (lf 3293449) (lf 3293449))) (node (node (lf 1302683) (lf 963880280480464968) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 7084369473998944649260) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018385) (lf 8486466149786613104704) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 8191029990041315360788) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 101165405241370) (lf 40133852209157)) (node (lf 15503515811) (lf 136348771008632) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 1035926877187293236) (lf 127008023060679) (lf 127008023060679)) (node (lf 130857723248810) (lf 136347898544204) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1450129) (lf 1080949679992307723) (lf 1071953475720118320) (lf 1450129)) (node (lf 7449468971) (lf 1116976278525394968) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 8412580088802280210486) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 8191020976244990836744) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945346057) (lf 100064886997046) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437512784544503578662) (lf 900805693421453340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 125351037075514) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227925) (lf 828743704692031500) (lf 3227925) (lf 3227925))) (node (node (lf 12953297049) (lf 123151745384459) (lf 12953297049) (lf 12953297049)) (node (lf 69823216705567) (lf 1026915279751823404) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007363) (lf 1026926276613275712) (lf 15504007363) (lf 15504007363)) (node (lf 3293509) (lf 7674638249566820237332) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 6272631657866327261206) (lf 1204357)) (node (lf 11208532131) (lf 1035945571099918422) (lf 11208532131) (lf 11208532131)) (node (lf 12953575609) (lf 963864884029259820) (lf 12953575609) (lf 12953575609)) (node (lf 13208400242012121219142) (lf 9150548940839411433544) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155085) (lf 83566776221707) (lf 936838888352776228) (lf 1155085)) (node (lf 1450121) (lf 819738700165857304) (lf 1450121) (lf 1450121)) (node (lf 12101460469257547055112) (lf 98962086920244) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175194319) (lf 1035951066443415642) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 94564040146955) (lf 1071971072872398928) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 8486276978811053899804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322158224) (lf 8412679167994082541622) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 69826438225983) (lf 6493992579054663139336) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590957989897410068490) (lf 123154362794042) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 963856090620674076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794715) (lf 1080989262411497530) (lf 794715) (lf 794715)) (node (lf 3227943) (lf 7010501415318493364236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 891813891356016662) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 8456454151) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235326147) (lf 1116987273641672748) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941351) (lf 9150666034429723279432) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 83571944439832) (lf 7674728331454972461094) (lf 1187979)) (node (lf 26941055082509) (lf 8412580072309605793816) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500754599946) (lf 1080962874132348980) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507057660081) (lf 9150666047623862812768) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12147990677) (lf 98965375107124) (lf 999906875724726340) (lf 12147990677)) (node (lf 12282405043) (lf 7379517370382741323804) (lf 12282405043) (lf 12282405043)) (node (lf 1720516) (lf 8855473083357955145782) (lf 1720516) (lf 1720516)) (node (lf 3260675) (lf 891813890416492552) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186381) (lf 1008911878707740736) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711688377) (lf 1116978477951549468) (lf 16711688377) (lf 16711688377)) (node (lf 105785658223678075989245982) (lf 9150485886046581620800) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244337) (lf 891789697939456012) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 8191291199919214952470) (lf 13221798021)) (node (lf 125906229436549) (lf 1080989262411497483) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026930679425286276) (lf 819754094268170292) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2040037) (lf 1026943867054456908) (lf 2040037) (lf 2040037))) (node (node (lf 1140957193) (lf 963856087935844363) (lf 936849889374634032) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 1080947480969445400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 100061598400566) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 6493884492663606050824) (lf 1728691) (lf 1728691))) (node (node (lf 100615985504407) (lf 1116991672963498036) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 7379562406379015110684) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 109956263641146) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244301) (lf 8191246156226359771144) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 1026930675263766600) (lf 10671579287) (lf 10671579287)) (node (lf 1564735) (lf 8264961094718503436332) (lf 1564735) (lf 1564735)) (node (lf 17248821471) (lf 1026926274868363328) (lf 17248821471) (lf 17248821471)) (node (lf 3162431) (lf 6272631656766815633428) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9740205143286557491204) (lf 3383707) (lf 891797394520850458) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 7084324427007554584600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 7379562419573154644020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974509) (lf 1080981565830021206) (lf 1974509) (lf 1974509))) (node (node (lf 1543675923) (lf 85770362912779) (lf 104465953390654) (lf 1543675923)) (node (lf 11879702699) (lf 8855446045267516456984) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 900819986133090358) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 6124994647185017716744) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122774184073) (lf 1035927978913873974) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 8855337961075482624028) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106505241) (lf 8456339514) (lf 48934106505241) (lf 48934106505241)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079))) (node (node (lf 15101075613) (lf 125353654517836) (lf 15101075613) (lf 15101075613)) (node (lf 106115691372719) (lf 94566456180780) (lf 106115691372719) (lf 106115691372719)) (node (lf 1876069) (lf 9150666030031676768320) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 101165002588180) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p34194 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16fa3ffc0bd2492054a3b5c0bd0ece1dac43b88670e9e1ffc962846ca5970e3c20652c980e20c0406d52c7892e1432962c00900f94b0e2e88510a58303dc06d52bf86e6489295ec36d08194aee01c80a6a57317442de52b780ca124423752b5a4ba028a90ed21d01791dc63b880bca56702f43b388770e9e01f2958c75310314abe3b380bca41b48341915219a43209aa954d2a90179219643d88650da54ab61f98d50a49f019492752ab8ea61efa040c0650101493e01e8078a44b019492788350f4609a400980072449493e03287570f02493a923d24704dd0fee38f83faa5531db43f0c8530fc11e363be878ca45b006405e922d0e751ebe41a87ae900b1f94402525da4ba02f23b4c769017948be1e380bd245e066a953d297082d4a9603280df014601ec951c7530ebd4a86082815085530f1c154529f81260aa294ec3e708214a6e0e981d123fe0f2c44087d790f61f5a94cc8530f594a5e43687eaa3c320d43a047d5a3c21f52436c86f10d91dbe3b780bca35b0cdc1a847a78f4e46b418f5295824215028f4c41123d21f52140c281072d4a4e8fb834ea5231bbc2d98724a51f0cdc1a7528d83c21032945c6e50e1506a60ef81a8a513076c2045287867a0fcc1e5523f81da48fa43ec87f10fa47fa942c33707964a0e3ea887f10d21c2a940c4f101b549fe27e85ca8f3703ac3cd5209818603249045275866e49d293ec2ab24f702f491687a8a4f321dc3d3479f90ce1e7a3a9c8670ea549ae034926aa4ef019c05e924902b149d61a7822b079549ce43f87d4a4e3035c206526fa3ee1c2a936c7a90f7a0c828d2c04f234949ae01d8078a4d30cdc8fcd1f90e151d7643c875ca41f483c19040af812e02ba933d167107d487e369921f107d4996224853ea4a7024c034821924a60aac931c79d24c321e43d45247a48e1e7a057c0f1015d497e0349252a4bb1d9c43b875aa487038415f83208f37025c02680aa8e87013402781c68e731e6c3d187390e861d3c4019242a4b71dac05e5243a48601f292cc8670ffd495e258853ea4ab1e8c41a8802a4a708641355251886e155423a524f80f200140a8524d81460c7c3ae87bd90f21ef2925c09d09d6036a922d24501791df6433877ca4931df4923c8670ed549163b691a102a11f063a187c0a48700242375241812e02ba91fc0970382482291ec8770ef1482e03c80bd24161d3a91dc8530f1d48e6250845ea46f025c0565221a4421e6a91ac1cb02a148ce186839aa46321dc3cd478b90f21e2a3fdc8770ff548be3c5922d90f21da2915c1db24530c0c2108408a43b48743b741a78132069a913c10d02cd1dfe3bf88530f4148960a8807924471de4910c8770e9d1dd643c8774a43f21fc431521d84d2486e3a187a2a4331e8c05e87430edd485e1c19215883e10120d4c0990351484e10c8268835304540d45211863e483e05e920d8f76482e43b8766a4130154055520781862176062840c8e8f1d1c42e52058dca1d3439151d588b214fa8b4c09903511f4e3729168880f13e42f14405880e0354202474b8e961f4a115d1d50fa908a6114822b0dc1480e8f2874d8e9a21f2900c161073547fe3728724a3a347443ea51fd866e47ee38691f986a247de43587c590f61f123a2c86d0e8a1fac208481f903e1d363a688690e1947d637984670aad47ce19f8364a3e304841a851ef8dfa1cb41d58714a3db1b9438651eb844a00da8f4c74d0fcd479e29991e2a3cb1bc439251e3827e15028f0c74d0fce104a8efc41306f247763f387cd90fe1f328edc53323b304d42a047c78f8e104c3a287eaa3af21f48eac87f0f85474e19a83508f0f053c1bc47498e921e1a8e8c87f10d1473e3a287d106f1473643f881ea3971e4c8e4c86f0f8d471e0a78558a38b0c2415a51c3863a105a8e0c45100321fcc43b8736a37f1c84356852790fa21fc42b451d8a3a031c29351bd8de20fac1bb42cb84420b2c15a51bb8ace157c08f51b986b604440a14575888215d28dbc3b3236b0f441b151b382fa46c60868142a35f1e6c8d6c8770f7546ae27c81e70ace171a3efc8770fbd46a61e9871ca34f031c06b8208a34b01b4079818901150006004800500021364247854f08da054c8d1c8012343214c3bf519f88fe467631486330dc1466e06680d3006d089611182250dc1466603984f308f9465e27e80daa32b13bc8c94fd7a02a3f5c2a7900ea32707742e3519181e607640c1820884230304067820c84170844061820aa31f17748c6c4ef0a49462e21280f70661462628687fb10ee20528c3c3050d4d15d604e84f3098515be2ba86d70add46162f0871ca30715c42b786ff0b9145f604e843b22f917262768073094210e423f45c58b92035c2e2518183ba177427785caa2ff01b407a84af011545f627584c284bf13b4254847c8497097c1258036a2f71bac2c3870ca2f30f6c38e517787aa1c728bac227056945ce385860322e321ac420c87b108145be36f86d7075a09f41cd516d8dbe1b5c0ef81e107311466289851901b545ae37286450d1645a6385872310d2459e43f887ca2cb1ba42c0870ca2c71cac8b0c3b10e29069608e81a4a2bf1bac386515d8a6a14dc01b515b86321ac28acc33d07c20f228abc227060e09fa680d1571a02160c68e51578af215f4681515586320b028a9c5050a1639928a8c4670939) (ReplayFast.packedGroup 6 0x46c0d1538b8302059a9c4c1d106e605429c3c10f03ae06dc0d1538581c6011426680a6a68b1a049a2526d8572085c93652f780b2490290ec09100d20be40e6921c8c7b17f497b46378c6e18f43705383888a110c3705381900a11b2917c09305ea48ba9bfc3d906c5483604982f5078e48329bed22104d54a861b992a10efe09a29bdc37301fe484c3bf8150884b10ac212871ca6f314cc29f535983824d629bbc2d724814a262109288a6eb15340a95373842a493c9108268a6e30cfc1b1536f89f212129b6c4a308fd4dae03781e501b54da62ee820ea6cf00e424b84cd26cb01ec9b1d2a301494d860c08142a6bf079c0b3535d830a081a20ec41d08054d6e0ed8402a63b0bcc10c809300d2496c3cf931ca6b305f410352e3864e1e6a362c06f25c51afe36286bf0e39181e2f38606a6af036428f535581ee147c29086bf23094d4e2ee820ca5b703bc02b82d3248107a618181e925b5465e0f49196a4a7085c1559253047d4d46353934f8bea19ea9a6c43108d94d2e34f80daa69304340b7534789fa4c228cbc311232d4d162f7867aa68719fc33d534189f211f299fc33707914cf626680a4a67706b4095533989da11f299bc34f0f8a1fa420853358efe09c2999c15323421cfa997d32d265d4cc6276851ea65f03b4290532d8d821af438e42db818a030c20442d985b60b6438e532b806a117a994c49b01014c9e0a9923d0ee54c968bf8544a64715540ac53218872121298fc21924624c76134931b86da100a98cc59f03394c5e2a3861509094c561128260a6271d4c03e531189f64c3e21c847ea537039424d929aa61b06ac095530b8da61f0a984c3110d4d4c1e34182de85c304340b342dd85c21c6c16e526d85d649b4155530580ae03b416c9303838a02aa980c0ed24814bfe2078402a5fb10e422f52e58d060b8a970c77702554b7604982b9042e1e9a963c0f904114aee3f78412a56f10fc21e86e0a55f015c16d9240a54b01e49119234a5371aac26e850ea50b0c4420552558f9a1f0a929c7970f554946176887f81c2010c15f887ea49b03e428f5247873a05a2056c05501590e763818396872b0e5436c839ca4334954237519f8fc20fe21fec1d507f91e9e17587a690ff023c926487b80d2486243cc069248d21de375928490df01cc8cf486783964a6a39cc06b0e710aa604982a890c701bc970485f81ce4b1a2dfc4e90b7d2156270925090a7023c952484f80e64b72426c4d9256d212e04792ba908b0bcc929407d80ca01f203cc06500f101fe032807e80f7019403d419b8122066a134c06904d1029e04780a68557024c155419d812206720cfc091033d11c6035847088df01ac23740a3811e028a25dc095097511b6035846c88eb01ac23a447380d611ca136c06904d909c6034827084df01a4137415980ce05620a9c06702a50556033815482af019c0ab415180ce054225cc095097112f604a84bc814b023c05242ad81260ab225fc095097d210e0c292e4907721bc426482190de20823e8c86f0fa120e64378842902721ec40947b390f61eca298c8670a611cf6433873c8f2f219c3cb477790ce1dda405c877255d1cde43b87368fe321dc40547ef8fe21fba3e5c7f10f951ee63f887b8906f20ec41c4829907620a2404c83b101120d642f884e900f217c403483390be2112369c87f0da520b643f884a8fcb1f9441b48278fca209a40dc7e510351fe63f287f8905720d442a4799906a1e622d5c8530b5520964298832903b214c412474190f21d0239dc8790e751fd643c87f48f2b21e43ca46d390c61b4a2d5c82d0b551d0641585aa8a63207429840198e82006239fc73f00311cf639e80188e771cec00c47378e6e0062909c069242548d6082806724694bee37d8714a38b026c8e251b980b646e2165c09b0595097e039825ea31f03e48c744c3813a130a059c097016509fe038827e856b026c15a5175813645d223fc07308fd059e037816682db01bc0b6416f80de05ba045c06d011502ae04b80aa8163025c058416b80de05aa0b4c06f02d1069604c81a4834702640d1448180e61202241c073090511f6039847ca33311048cc515780e2455a056c1c101591e9e3d382aaa5f301bc0ec818502cd489e0ec806f02fa489a97bc5fb006d4bd639a871ca5e70b14978c7c90f6f217c3db52ef80aa48da935c0e524d54bb61e982dea55301bc0ec818302cd1ef608681190a811ea63de87a8a54307340348373254146562ee91948b7301340759236815b025c07680ac8b6b184422f43fd8b6a49dc0ac85b90f021f8c1fe45b58b6e16d495483fc890b01cc242529983ba173a3c7d2990f1d4bae07c85208fc720d43f152e98b6630b2408c7e510211e2643b8788a3c3023c07082bf0086028a3d1c01923c21e8a973c09903c64b6a972c07103b20e140b352e383b2036a93dc15b023d483693d82aca2ff014c8bf40bd817a1aac906426b80d209aa970c1830cae022a3b6c76d01794b7e02680eb24814b7607d84ed01b54b6e07d92d989de036a96bcb3b07d62d3296ac6ab0a1d1de63bc88770ee604aa969c09324ed4b463fd874e882b10543f787f110c2456a967c8610fe21fbc20b52cd895a1482923d2470179484e1799212901b21e440652c581360bfc06d476780ca02f43b388770e9e01f40039218a49303dc10445bf8e3e)) (q (ReplayFast.packedGroup 6 0x29dc47285a111b5254e8b38722920b07fc482897a924b1a1438e49058dd607fc1ea80970132071c090813f24d2254a478c5a711e224140fb85a71249241648289258b3e2392482c09701320f540e38121027e167c457894d112a45ea463c67b0cfa19fc353489d8d161c8a44ac86b0f8a46b21afd451113a0d7c7cb8909124222540ff859f1249225649083b3120a0ef444a8099118e294c09381971f8e053c9e0891c9f2f0c9c4b34a778b52168c4f9496787a6257e04b809b25c9228641987c886bf0efc4af89670dd60d7c435870a86bf227448783bf12be259c1af88d30f8a228249fc3d3012e026c195945691430ef41d988a1127e298e19a812706a1294e015801d13370ef41d9814286bf07fca2f89a10466266c090835f127e0cd41a987cb10ea45ec1de88a093370f4c465c0970132071a44ec3bf12be514444e89670dd60274015801d01360ef41d988a1127e0cd4465814311a6049c1a887c3239a26749e0899b0b02053c29585591f963f4c2cd8fda919724fc19a88a1012e02641ea81ff134245ec43587c514c60d4244ed451113a07fc465893b92f623c62cf897691970ecc213841f1196025c04d88f112760a3c52982bf1f160dcc7d04a53a06a0dcc852493b812e026c86782bf1f5123c61d98427083e232c04d88f1051e3e5a478c09d01360adc00e802d11e1232e15b809d012e007404d802d1f360f1c7d688f11f3d22761d983bd056e514404e801d013600b4213841f1196227453b802b003a050c04b8197078e3f747bc82bb1fe5227620f8427005600740a180970136294c49d889d024e3dcc4b8c0a112e1294e015801d0286025c04d80991f32065c7d28fdd1ee60afc5294fdd915e049c4a64a5394a63fc47ef837305063f927cccf99203241b48388373057e41a414190649197232c4674f9b856e027400e809b005a29de7cd8a7711e34d1413048cb813a026c48083f3268a232c15b8097003a026c016826111e208dc7cf90889fb7025c04c8f6d05760af47ee82931fb53fbe1f987d29f4b025c04d8fa5035a3fba7d6c2bd05723eb2833c86b0f8a4a3a7cdc09701320af415c8f9a9f3f3e7c15d908c9f2f422480f83732105298e09081c694a7294c20f8fce94a73f2c1e38fc6935b1bdc3c3495f935a257c52988fd032e28f2529c1ff130f294c2cf8a3c92bf0ecc4af898728be24bc213809d013629dc11b934514c529de04b809b01323e5c83282bb20cd261e1d9895f130e08cc53b9274a8bf025c04d842705b9517619382dc8c4f189c370545b91fa168c51e545387ae514aa2cc7470d59515e34382e294ef0fcc53b5455948a0fcc4bb544b86f2512c3855453849a0b92a28c0c9005605bc91393c0a89b1baca2651cfa39e220aa27d44b06f151361bc870d28971d2c43a5449807201ec951884aa4ab1bac19e835124aa0de2a23c6eb067a0f848ef544588b24de2a21c5a31339510637d943f8e5a1c52a1ec1610a6614fc2b8857309f24db2a1dc22d045e1b82a1cc09305d61dba057c0af07b648daa1bc5cd0186148aa1ac069042a1cda9b6c43926d950ce27184370c3611d2a18c1050ffd50be04a84e1101550b617c81d524b550ae10a823ca853175c2de54278dda1c8aa12c0f72847076c06d542181ee077406d541f89f6120aa0ec22105694fae86e90fb03b64faa234c1050396019c3b4925b24ee1cec3cf846904e1506e028808a90fb21f443454198c1245c4385540b80de502aa0bc4c7098a3deaa0ac6af28271d1c4385411a752457aa07c5330ae550367c181771ed5502e039856ea81303e40768f80a80f00e4a02c4c70149500e24d849720a15006320827ea73710e429f52e1839604140cd44bda5c21d7a005c4e305ee038c26380a50eb649e43f884bb097a002c00b939b03320ab29ffd2a301454ff6024812aa7f7026c18480daa7f31cec3a847ff80ce1ffa3c6c0ff035a072c0cd878d02a54fde02f8036a53f17dc38086e08f530bac18f87a9253d4fd6175821705720aaa9f9c1df022a05ba9edc4f327b54fc619f83d906c94fbe0f08309080503be16b80ef24814fb68e487eaa4070fcc90153eb860610329f4d1670e414f9e2f38602a7cb18849f1c82d107d4f861268362876b04ec1da8364a7bf1cb438e410f821e068a165c30b05954f7633f871ca7b7110423f53d981f2083a9ebc7290e394f563d98858946b1f2c1a7459d8b6e1672501ca3514050f361f383cc946b168451a53d384b60da29e8c3b506d54f3e3818398a79b14cc2a153cb88b215129e4c3d104aa0daa9e3c7330bc54f16397871ca7870cd41f58378a78314cc2a053bf87a21c729dec33f06cd4eee1e88364a7731f648e491aca76f17bc33a53b58e0605842b853b38612102240bc7f5102d4ec6398871ca7574eac1a853af889218029d6c13d0a8517c62f985f1006d4eae365870ca7534a5c20953a783fa07bc06d53a5827e0da2161c31905854e8e12a8362a7430cdc1e7539f864e10b2946c30925194e76034880324b2486c92d800f04d54e6e04a84e310154e6604b80ed01b54e5e078939580b248da9a9c0f926a54e4e3ae87fca5b311bc968807c834b13e40eb855f034a07f42e351a383ba03e496c485580ce155442a91a302b14e462fa8674a1d343ac877849921d143ae246849321d54aa608a92a8a71f077c08a81a2a71b) (q (ReplayFast.packedGroup 6 0x177448b8ef709fe121c06980c128da29442928651149652dc2be93c1143152dea368a510dce1c244388869100e473424e84490a8614a429991f51431526e249849120253bde77b849327824054a44c0d3019e173aa3ad32d0a413bde9e08ef6843b087410d86d2a00f1b4c4344ef39dea123c7794ef780da3bdc0378ee7122e3bd4247854f1de6177450c4917890e034c060806d0ba2526c48b90070a3e3bca803c5d1122e51b4a4d94b7090e01b4a328f628c331b6c36a857282132024439410785da018c3b4876f26261cec90d861d0c32041c08482690da6522443487091179245ea4d94750926401c48b54bb85f24afaa54c29d21e53f26135836d1f91245ea3a8493122e52a4a4d848728da034c0608071297614948648299213e00f410a829d21e603941768fc1117a01e49b983bd075a1d3c7e4923104d53f0603890c905da033c06081710412083c0d581c1081e21fc7e054bba8ea1234a4d946d0ca229ac23394bb1446196c53085e728ee29cc37187211fa62202a5dc493090e034c06080710c3652e628f90c8a8eb245ca369475296f160c2c288bd026a169c47d5475a952245ca4d848701a6030403991430a4a062ca33932ca00f1c3c43988370bb13fde37f94769fd7519c9d8820e9fc31f141aa4917a936121c06980c100e6245c28f900a922f52a4a4d84870052006c2469465200e117c0388feb019e03042ff86111fc200f410a8917056e08fc3cb87950f7e1d4414e8ff701ca0bb418f8079081e51d248bc0c1003649047c08917057e0a747fb49178b4a245aa54d49b090e034c06094b700e6526c24380d30182124ca5454b78a3e446aa5ac48d220d52ce2439464a953147c887549b80e601b4a4d94a91e7e126c88854a9a952125c24d949b0a06142c2438073227200a400d8a072963196c22f54af82e64152a56cfdb0e1d52ae3728720a95351b4a5485830b0a15dc51188bd03164f02a54d49b00da01cc7ae54a7883e083aa52c2152625528e014801b0d0a117aa50c3e723fd527e2058f4ea93b033c0129168a937123ca359480a9331f141a754978bce180244ac8950e1d525611b8608a927183422f44bd897a0292a48d4871e7d26064c08978a91f1f1c8d652d9802e001c96c548d8cca2882a45c61b1e2526062858980a913052c0a3922ca90f124424b9104a90b1d3c3fd846ca7274e4c05254838d121c72a40c07300da3d9c248914684cf493c3a78267101551fe34689e8a66f0cd499b547d8df651daa3dc07300e201b4247849b1e514a164508600a29f24ec9f34f6980e601b47b4861b1eb93f26067807300de41748a183730c3644cc942914e9dff01c4037806d28f63bfc0bc8fc8a8f701c4036817702ea3ba2a3cd47928f628642c289d6a8f715ec2bf89dca8f322c44538577115951de039806f281d51ce3fa8450a8bf01cc037806d1ece3c442a78f5e87570eac4b9841f28bd51b6a3683bf28e551d60b8820ea8e751b406780c10786083aa36c06d28d63d14a35946ca8e31bb4a37505f80de01cc2b780d3018214948a6905f228a124c2a789d6a8df1a348df546d80de01cc2b7912122264114249854f0cd2275aa35c0d3019e172aa34c2710efe0562a33c0cf0182083c1ea8208a8cb034c060851ea8c7033c060820f04120f540699461a65a1492a2fc06f00da3c441b98f50a0033d148228173200151761f591e528ab1044a21c7ef110d4df6038806f067e0e6a472c0d3018223929a7c75510021244236800900f54c4e176887a8e731ce413551df839607348ef52e5a3ba104a965c431091611b2934c21523530bec135517b8a1a442e989881881d70134075808aa19f008c014802f006a42968ae8542a11b466c23f508989f611fa841c30d259541c621d84c2a0db0bc4070925a833f166c0cf5069839604140ac506580ce074c3b7503782fa05a280cc2f304e13fce0de810e9fe306ac0cb81a71e313f960e881589fbf4ea43874fdd80de05a401580da9fb721ac7e9c8410c013f2e37387089f8f14cc7d6c7030dc13ea639991a89f4b15042a2853508bd3e8637e83af0e293e7e45083509f3b1c0c2b84f9b889a18027ccc6cb0e153e5e0ed93fa859717bc9a282cb0ce92966381856c94a70d0c0998368946b0fac2094a17813a026c9a74a11885a268618986ae930f442c7a3848d222925de79290af091a42c24b8c83910b524ee51a8848925f1f141a9491d812e026ca2e48d391a6230a484c09701361a2412d82e491a7025c04d8327049a0b72467c24d06d5230e46188cf134207fca2188d291b74df403e48cf8b3e26722acd1cd0ab1230e1af88c30e66233c38a80cd0196027404d86d50df2231a467c8c303fe236c1af892f11fa025c04c8a110142233c51e48c391b6230c4c348cf832e3e72461c35f1186233c39680cd0192025c04d809925f624742e38fb920f2435c1e382bb2202108487148cf86be1cb446188cf0e29241628286ac919f1bec50b8a1b0b6228a2461c9051212233c2a3835f28a2033406580c9081a17340fb809b013241e488083f3078e230c0a790369213151c467835f019a032c06480990b8e1034482907922020fcca2a8197120124164828a2f0b662912482c5af0b6e2962472c6b70a49233e49d835f12ee07fc467819711ca2422478c6d70e29239604b809912e23e7246dc8f1120a) (ReplayFast.packedGroup 6 0x62c51185891159041ea5c85ad281601cc037810706ea126c82981770a9a062c456437580e651ec2d6806f228643bc82a80e709b60bb40e98299213600f4a5e80cf018201cc03185e30e66062c10381ab03823efc04782bf2569041ea5c85ad281601c403784e509261244864905d21e60a640e9855501ca001484f888d02e201dc10a8fc12626178c2318713020d0dc624380d3018201bc77385b506e2124c1ba90571fa90dd61d583710aaa121c1638ee70b6a52cc246849306ea16b4a0580cf01823ba47fc9009000a53240b882d50532081c7f1918507b6071448c82bf1f050dd606980c100e2415c7f643718b6a121c06980c100e601c41b890571fd10dc62da848701a60304039806f06e2415c7e84371858e3b9c2da848701a6030403983711fea43a4a5f94c90e3a1b0429043719dce16d424380d3018201cc1b8817720ae40321b8c2ed1dce03941d581d30b6a52cc2d6940b244a4afc1b6837506e23bbc2a688ad07860ee451191f912953bbe2438073201a44b4a5f88e50e3a1af4a6248e581a2033c399840a800b139403181d30aaa223407282ed10161ffc3a7800500f116d677383ab0b5a502c24380d3018201cc03785b50a4a23947778493207e15347794eef8b5a502c039807100de444482190b72246155430d8651143d16d67738073058e121c038806d0052006c7779111091a44242da82a29ddf01cc1d585ad28160344067807100de124c86e903f216203940e981770a9a0bb491292bf115a0db487d820308053b9e1d585ad2816121c06980c100e601b47738f3f1e86152c2458f3d0a4201c40368f2500e63cfc014801b0d6e117c78a8f469dcf3b9c774d4bf29953b9e1d585ad2816121c06980c100e601bc0368ef11dce3bd42aa848b1dde148403680711dd201cc778802900361adc22f8ef91e2b191c78a4ef3890e034c060852514321aa42c1948d1445265e06980c105aa1494211932c85ab1ccc211871c858f01b416382d5053a3baa16ac2c705aa124c14e8ffe85ab01cc14e8ffa85a301cc168949b20150b46039806d1de63bc2163c3ab299e0b1c14e94b8858f1c6c18980d1019e0304039807100de265ca5f86c3038610948c58207058e0b4416a8171270e3cbc81f90b1212243447d89073007a085417980df254a4a841b693ea9e5f01c403784e50926410c85b8fb721aa41dc0e98555011e037c7974f158c36287a4cbc29d0b5a502c039806f00da3cfc7818555038623749c38997142a065c78a54cf890e034c060807300da0a74a5c94d31e7e3d0c24586bf1e7a533c29254d3a972121c06980c100e61b0c29294d322221264a679104a9a752e4243848d09264424a67d4c9230952e603994b91def3bdc24990f18922446a77bd1110c3b126c88745db853a44221d5c3ab21e2124c2488ef70c3a176ca6794bf2235533e77b861d075643c42ed8493299d534610c887a847f08fc2ff845ea99f1774a5f9120a99b08dc1aa94c3914218222edc5db2986532e243947581a60304a3a54c38926123424884870052006ca60913ca1e33bdc30e83ab0bb6121c0398029003643c4a658499093644dca61910ea99701cc2438029003644448a18497298644e292fc2f324bd52c6a588520a993034c06094a30a4143c61d5861d1dee1774878543d8e0650f2a62c0c101a61482a5bca6f0632273287ac2a522b143c624380d3018201cc8a391130936451482bd4bf28e9176e039905721ea52dca6285db053a43c2a62c073053a43b424d90eea1eb124424990c70bb652a488d50c7a2420a7487a50578e5e121c06980c120ae124424985df0a42453282bc07300e252dc82b90c70bb651eaa5bd1112226126c2ed910ea0af5314176905701ca01cca5b8299213952de0bb849b296e074495f54b78e561ccc06880cf00e652dc20594c9298e0eb445e54c9875a22faa62c2ed20ae039439980d1019e01cca62817709364dcc1b68373081652da82bc07300de415482b849b0bb6414aa62c5df228d52de89585db225d0eae30e8ef7090e01cc03683ab296e52e4a648f5d1eb61254a628f52a99352e403683ab090e00a400d94c91ec612247ab85df29855326a5c806d0756121c247848b1eaa53162ef94c4a98f21f494554c58052006ca61d4bf2983524c38e54bf8316009400d835d0386050aa5cc07300da3cfc7a1848f1e8152de77b861d0bba0eaaa18c0c101a61484014801b29614fa6343871ca0bf49bc8e94f2f85e650c21d5c06d1e8a01b40398f5f1ece123c7b2945f281601c4797848701a6033c060818b115a162451183ab040e070ca3a49f58d7a148248bc35d0e3918764fa8917090e034c06793e90922124c30e8a4b1fee1734328905e8c3b121c06980c100e21874a5c53e993ea245c06980cf00e201b4a5b8f671e5a18745258ff70b991876a368a510c3a186c384886927d229524fac9f501a6033c03994b7228e14fc29985c693eb245ca3689f514a152f606780c100e6062c104820f0356070420792511f7d52de48b946d14a23bdc2c4857d1162286409d9477129e2954381928b12f2403e43587c523a527d624380290036117c80789f4a8f701cc03890c528f6430a84dd09d0936426a807c65b0c9a293452585050dce1c2c43887470d5a1a3452a4ef79dee01cc0368ef1201e402e805849b2019403e0398ef7201e)))) (q (q (ReplayFast.packedGroup 6 0x15542ef4423820e009c0b9812b055211a421185ad0aaa502c2ef88ac884704ac2348795004e124c0838173092203fc154807128da22f42ec883d0fde108c41b90c9077a273414e90f324d61d3c91e9389082520de24380d301825182211c423139a104c4d583e1075a26123caca5128da16b42aa940b143111a624380d30182147c234878d80de01cc3bcd46b0add11a609580270922124c06980cf08d215542e3914c88d3041c01381730256124401d849301fe28643878873106e176411f85a70ef1009e09581070242009c2a78469278228642c182a9090e177ca3c44698256009c2478469020e05d42a781212782033c060806d004a006c4568a1503f223740d18ff11e321e3491b8ee288d3041c01381750256153c154812108d21e542ee81f92816222646e85a314291e569e08a190b06177e1e18a2288d301cc03788ad0ade16b42ee88b128da160c45e4027804e0aa4095810700da11a47b184d91112177c4458ee901fe01b40318151248a1dec04780030eea1e547724ee980da11a47b181070242034c06781d329024f042e745df80da04ac2348f630552041c07f802709b2177c0388f2d01a2033c1b68373293d260636d8540911301c40368f2d05da2222445c06d01d2222614e8f388bbf01c40368f2d00c6109c20f8f391e9e0bb4074837303a2491444483a9111511a624380d30182041c09580270a3e033c060806d004a006c2ee940b1ece155445681f911ba068c78d81ad246e3b92013c1070242009c2a2437182421512013c06d020e05c40388f2d055204ac0908487019e03041b88f63004e083ca338429083e3d3c1b9871d090e01c403794a30a82260436b86df073d009e24382a90052006c013842908465302013c487025601b408382a902e20dc47b180cf018200a400d8207004e524c095806d1ec613640388f2d020e03fc154871d053a1c4c2ef872f1e72502c7b382ed01d2074c2aa8a21111a288c51286ab24ee0dcc3e9402783561364038806d1e5a03fc06880cf00c6009c0e281bb07b63b9478d82b5011e010407181cb1e6a0bcc10c922f08d24c6c7a7437180da033c060917d29923d8477485dd230a502c7b382d50aaa081c0dd83711e353ba6a6480d3019e030477442a9820e01b41548ef702e605d47a14ef7825601bc0368f030926410a774cfeb0a490aa6a5c82a90256041c090848701a60304037806d0a3e4f042ee8f4303223d142a588ac93eb532406980c10036147c29080af27890aa6a5c812b092601bc821812b092601b409581070242121c037819128c61774a0591210aaa22b211fc1d30aaa054a095c12b020e01bc039823f207e05cc0368121090e3bdc888819128c61774a0582a9222508fe095848701a60304039802900360a744fa823f21de126ca5890ec847f121c4fa8107025600ec78b817301fe08fc774947b24d61d443ba87949e43164c0ce47958182006c9869236847f3c5c0b9803b090e01cca18947b24d61d443ca8299213608fc7de849b1f7d08fe10a802900360afc11f4f1781ca00ec039848700de415424d817920a601e43ab87c11dd23e44037807300e240b417680d3018200a400d852108be1aa43088321057e408a774c0d30182006c057932e8f2f0afc10a82ed10fe3ba4207875f0f2e1e7ca15826906960db41e24ee9857e028a4fac12b020e01cc4fa8ee89deb0c6420b49f5890e034c06089f529660b5414e8073090e0344067807100de43a477a9055218a05cc07f926b0e9e48f49c4912d28ca46147a3907f263648d277ac073090e034c060807100de05e424c904f217a03fc935874f247a147c039806f209e46142ee8f47227641f40e793749dd33ba424d8499226d3ba689c849722853b860e894ba903f1ba440f855685531534456412b80e601b408382a902563d72166c09304321cea095c06d00e601bc7848175019e00941668ee102563c5c0dc81a2825701b4039806f1e1205d41668ee10182006c91b806d00e601bc784817501fe072c0a9877b0eea1e2c1668ee10242034c0d5812b033a01240238f531e4241c47ac859b1ebe030495780d3019e071438e85df2782171a166c06d00e601bc78480ff293a3c5c0e593271f810aa6083806d00e601bc7848f3f090e3ba477a8f5b1eba05d42a684951ebe3d4c2ef8f231f4a3d2c154949d1e2d0aa6036807300de3c2407f80711e524e243bd87751f62498417c80c100363f04770930501560b3479082b71e6608541544fc180824cea7d8c06d00e601bc78480ff0356071409580411dc13e9621180d1019e10227a3c0cf004a3cbe0dd81a29e47048400d871d0c1a3e9278ac6d70a813bd6774806d00e601bc78485dd1ebe15347ae4eef8db6150a774c06d00e601bc7848f5d0a9a3b9e2bb857d28da2942053c2bf014d23961b688788d830f6c10345b5842a09a2231c1b9246d0eae346861e86eb1a341f594268213042424e43718b362852168c2d11e7e126488242d18926122c79e42c78dd21c32083c3ab0b5a502c038806f00da0b1c1b894b905a2041c23184e506ea3ce47b18f0f1e5a03a41768555111a0a648328f2324360854134836d06e63d3c2da88e50bc516d606780c10316529a1bac4630b5a502c243854b06ea062ca3c4375a8160dd2231c07300da16b4a05806f1eb63d7478485d70a9a28641bac5e30e26) (ReplayFast.packedGroup 6 0x1ab2a54c4fb08f9529e15c86aea3e347c42a1549f986e1684611549d9a4a1684688507da0fa1ed2a4dc467075546fe28586ed0d1a16cc8df5499846e1b94a49d28b291b45cc43586cf293124ee365893aa90304d42a252038b62480aa3dc5a50b3e3952a3cc3eb252151ce09390909ccb51cc2d0859f1cc951ce75185a51cb551ae38085f90dc1519e2db85b11d15328665085a11971518ea18859f28c3169472e54378b3e349aa1ac5a51a3150c673385a11d49371ea188dc70b423772a18c59f0b4a3712a16ce5f0b423a72a15c43b2853111c29f5425a2ba14fa6f4cddf0b3e37a2a00c5b71d094ffe41d861ea7d745c438453e980ba117a9f2c33b06a14f7e37f86e0a7934f245c885a517654f262d485a71cc94e2e9c585a50b4e2e2a9dbd3b71b8e16a45b353b78b4a169c5b0538b9cbe16a45d65389a712399c2d48bb4a71316942d38b92a6f73ae42d28e6ca6ef4ddc65085a916614dde2d285a7165940de34390368e8b1d14385533787d64cda9bac0a11f714d66233857d26b21c329b3c82d10d14d6643888350c3d427e37a909ea6a7179c3739172a69f0cd437a86d2a67b0cbc216533b91420d52997c70107354c9e06a8206a5270cd4949870c91170cbc445531b8dce1c2a989c237261b0cd41a7530b800a25aa02bc057246d4c164508352a6070c4c16f509187d6424296cc60122e247b295ac6e91bb54abe27584f70d8d4a9e95d8886a54b00144ee4ee99dd215ba950c6f90c8949ae37f8644a0cb0f4c832522f832e2dea7f0cfe10e19489604e915d0a7e150421d8131006d2b3e2c18587159d483606b840aa40716cc73d51f7874e0e528e5c3d327bd46a61f09410a2f700144f45175800a27924d9c0051365452e1f59410a27f0784204513b806245a2879c72b0e3943b629c8036a1d74a9c38650e98de20fac39150c98dd61c2a863c3e72516474499f50c1a35a47dc94550a1a10641468288882a13f0cd498591d2a13703e429250918f8e474a841c6ed0d1a1c8283ed1c906a93f867f0886aa0ef14ec37050738b6e3a1a836c3e70e4508ae9d0822b251d21f643e870ca0cb0c9c173505ba2ce413a807d00f22bd415e3e591d2a0a70974309505190da4a2a827c68d284d40de195888a928700144a15027a3960d52811c00511b14076073917aa033161c7ef500b8de2480a803c1cd245d3fe60e6920c8f4f024c3d343ab8dda0eaa7fac0e7269d3fc6047906c9fd701a4a164fe989de50da7f1c4db285121560e988549fb707449bd40a78086029a166c06905990b2e38d82ca833f073c0cf4fc981c64cf27e1c30328491676295859c9f83038c9b3486381e6218a2dfc1d50b7d214e01c88528973135c25c41e383c6068a7dec1d9206d3ec60f29082876b0f441da4fa5861e50027c8c3eb23c902be07880ae9ec307749a94f5987664f2279cc0f126ed212e06f884a9e6b1a049db490987ae2422799c72b25f50f061e094409e470c1c8ba4f1b8b3e16944f84a098d52282278cc05704c13c5e328866708fd3c4678389a49e1b117c29f4f0b8c361ce2783c09101264e82780c23705893bf6436870a941319fc5044efb8e2e3bde478853e92a325442d289489de720e43014ee994b2489a773c0ed26053b9635894130e1d3b8e36f839a8e734b6439c4ed984324062379c6f30dd21bbc76948178072205a4fac77f02ad265e10a82f904d124660f1810e91bb17e401b43fd8dca0ff2446c4392671222e39886c6897310cc26284b8907b18bc844483781ea12cc045481781be4ffc03c4795823a45a23a6c1d901da4d62360c3db0bbf1cbc9f445db887614fa2ecc10d06fe4e2a2dec21f04fd11a62f393e70d1a4f92211c495099a011426c843108464b2ca3987fc88471254266804501c615ec22888170a190b5602984b101150aa61048fa9040d06ee37385e71fb61c2a095c5e7200e1c2a083c61b2351001606980c100de121c083812b0552001421184930922417428f806f000a04ac08382a90846124c248905d0376177483041bb890e108c249806f092241742469051299216b416a940b00e240bc14e903913ea3e4c06f917d20b600ec06780c1230a0a6481382bf08d2081c0d583db03761e5c48c901d0caa119c2cd8a3288d301bc0388423092640bc2469051090e124482e829d20720bb44fa8f9301be45f482d84df012a018c0b8926b0e9e202c0e7949d2039108e037806d0242121c06780c11e1e123c2458f0d1e0e45f4a6489f5053a3c2c76c8f0108461774a0589971e22152c2348a230e561c7414c8efd057e24641e186c088d301bc0368f0f019e00942c488ad142a166c0fc81a31df5108e9e08ef30a963b9a1fec74d0e410fb63ce8268804f1e7413540058256009c2488493000a041c15494a900e243240b980ff01ca49ac176874f247a48c414c9389213e44cc9b98215083e3f22002c423090e04ac013810702e603fc2ee940b000a45f44fa83ed115a15542ec400588461774a058107004e05cc095848d092601c4860913f0bb6001487543ed820e108c10185dd28161744243812b004e124c0b980ff0552018c8be89f50bb2074c2728555047e11a444689b90f061f9438785bb0b7a21d43f78413082e0fac1f683e701ca0ff22ecc12b020e00ec24982a900e2432c7e1914b218e023c21b926b0e9e50d414c90a088d3)) (q (ReplayFast.packedGroup 6 0xec03e87530b8e41842728fea8f0b06ac09081c102f63e4c3c2887f125d1d2e037854701a6033c821854b0b9a41121bdc07100de40acafc806f00e601c481692a514a21ba42a380d3019e0eb41dc8979129e0cd41bd874b10ea1c342a585c7206157e60378071254a29444588581205d4fe69fc807ca54b19a495255f7867a0f841bb55f5862610b23d1c2150f46265a234c6ed08d13fd626c8ff4ab7f19fcadf40a781c2029a7dec10d1f79458e37e91628f2f037c3cb426780d2099a922c06724894c7e179931ea433186c90c8106abe7125c01f807aabe31e843aa8079000e09aaaf7c04f01154f861eb93e0abdb0d0c1b2528181f24a0294ad295235957ae9d4870aabd30cdcaf3c12723f557961829420aa27544ca8c55e39ffe3d0c0b99042a4a3438484a8fb724a242daa2ac3e728a957860b185732b4215c2aefc1630735577689085552221576eac69592abb305849da86df279d575e2c991feabab0cdc1f395a2aba71b5c36c811eaba30f9c63655cfaa325702ae6c6dd0daa0e622f9c5f3048a572e13a82308c7f18fc3704a9b87ce2a6aae4c70302c215caacfc8cb026a535aac3c373208d519e0eb91689d47519cac38ea2aacb567c70154fb8e0653ea379c6f32ac9571e19f929eab8b0ae420855c388ae433aae0d5c11b1616846ba55c18b3e16946b94bf597de16945fa55bf8d3a19daadec2b9267d56ee60185a5180d41de37f907685b7076c16d820ea27744ec15a55b9a1aa438415d8fb6ab570274ad54bd587d60f9c5ea55b789de1732adac2ff060a19daad9c2ff0569540e0619502ab63077c0b44fafa1b63ebc15f908e9f9301147e455af8b962962ad6c1df022a059aad5c43b006d56a607f8152ab4f111c26155a587360e5c0f281688d7317bc35c55019f5a564ca8055a38f8e0d3aa9dc0c32a7516663eb88650b320f2aad0c4f908fd06860d081d9023d4f0e37893c2ab3f36bc1f08d48aa330f9c2094fad867e3eb2923d2470729513e372944f23d94016a8c9004ab131c04ac686e0aaef55dcac4559d87ce3362acdc03b00f5535621c958e95932b24a6a55998736565e08c86e0ab2b438484a82b921a9564e3819076ab2319ec35082b4ab1f0d041a18036ab1b0d14ac6556780e20344ab346b98d7219daac6c347006d562e277851eab13356c1f98cfcab0f16cc740537385f6039c9b9558594a60da41a08036ab07295452085af1449509e381853b068e1b828fac52b0b6e47d275dd15d006e04c42a047278e4e509c75685b11d7548063819200ab0305841ca557f8dbe0e5a66ec3e707d63372a8cd519209555f62829150aaf70f9c1e44ab587c22ad2a8cc1731e9d2b9ea8c8af10b6e2b9aabccaf90b5e2bbaabbc3eb07ce33a2abacd510b6e353aab9c3e7131d55c637e956c8223044408986e0aadf031c06b820eaadb0d1c1cb556b866e0cd46705563a0ce4a2a35cc5ef0d0619ec27b83db04a20b7c35c95629ff308647fc556987ce413aab3c06f019e10241ca55658dce3a5aa72c70b25165392ab1c3db05be19348c35051a0a252aaab0c6831f51390674c857d1c81557e6e0857d1bb5557636f853ea987530c1a7555b8b423842aacc57326be15b2609cc0f0b42304aaabce750b423acaa49c2372925555665f85a1194d554e15f8816aaa3330c2d08caaaa9f03c497b554d8e563e8257bcaf70b422b82aa5c0c50186102aaa4c08b0545551e13a839aaa8b10e424049db8b42276a669c5b719a5550e0a79042a38f54bc1b14cd38a56471a627cc4f046e334aaa0c3af1e6554fe18c9454aa7b510c391553b818e173aa9ccafb0b023a12a9bc5790b0e2ba2a9ac5a5194554ce2cf951c927724ec30148dd8dfe1b842fb88dc998f06ec663487d8dca21f299ec731267915662ac8868aa6311242a252f3866a4bcaa97c24304a600daa96d173046646daa95c7b30fd139ae2d08e6aaa53104c94b9164aa4f1bc437b8e8c92a7254c42b55258eda20942dd55238b6e391aa90cd2507d63a92a85c2372a15547e36b91d8aa3b1694610551b8b6216cc73f52e98b624ba28ebcf9123ae4c32979c23725e554662d885b315c941f611b907d05894b3e96786b0882b0c6420a5517aa0a1042a8ac9710d61544e9f68350aa231f143c2550f8b4a382aa86d2b708bd542e19a914eaa134e0c2425507818e1732a82c7470fd9540e06b851eaa0314e412554ff823205aaa7ec0f9041e035c29154fb8a721b82a7cc7750ff953de98094f580b2071aa79c6ed1c3553c618c86aea9df20b442b54eda962504c7e55301a602071aa75c3190e894bce979834ea9d30cd43758376a9cf489c8c154e58dce3342a71c005114d538637286eb0dce350aa6fc169072953762f982450c25536e00289d30b4a27720fac13503ea4bdc0e354d9827e1512656ccad198616bc65b4cad8b6616c46564a9195222a542c08cae9523161c2bc8a90994332842d2859f193d2b262c385790b062b22a6bc0bf0192083aa6ad4d50b02162470b54d5959a15f457354d38be608c2a67c6eb0dd233c2a5bd4b71259532e0e380ed041d53262d2859f1a1d531618c8410a983168475054bf8dd21bac68e54bd8b4a39daa5cc5a51ce551be2d28e44a7af1b94a3751f18a521b448f846858d0a4f5aa2ad4550e455166438850528b152ce2db94aaa82b505494554b18d1a) (q (ReplayFast.packedGroup 6 0xf7c189842d07a646da473c98710d6197c5d68655175e210411993e690c72d544318bad1766239c3e9865b11d62ec2473c863175a196c5d888e711d71a343268bae91cf2d9c4318bad130e21ac3e283f3168a23ac598928f0cb62ec419b8bb321820fd41fb886922ce21c43a388e911ce52ac5cb86ad14aa50525cbc7d70d5a505426d831b05721da41e7878b02023c82475c3d104aa3e4a431cb6717661b944c3886922ce21c43a3886b108223a44738b971762218c58e949316620ecc1e888eb0d5a52ac39186af09b6075418a831b0ed21d745aa8fef168a3e4c7ea8233247e180c9f394190bd62ebc43d8fc904fa3e8a475cbb30dca2e5c5d88b1d29262cc447583b3130e21ac3eb868b0d1a2ebc2fa867716aa0a9479183c907be0fcc5a2833f0e020e5a475c6cf066654b2431cb67172e2ec45d986e5130e21a43e6916710d61f5c3e288eb02560adc1e983271fae419416f82a505622d5443187d3209e4cfc3458baf166217d49c883b327c24dc41b583330db20d0c5a2805506ee00dc13184410c89218e5b388e911ce0f7c1f983f507ee2d141d390310d1a2ebc13e82a3072a0134431503190d2459c43887470d5a52ac52a86ae9faf08cc1269060972f261c43588410cce19445bc8baf0bce3e6c5c449879fae2ec49458bb30caa0efc32f8669175e2eb45bc85e70d1a2e5c189829f0d5e216442d8841107618041d5844908c2123424489871e8213c48c34b979fae2ec49458bb30caa2ebc346865f175a179c39683bf172e2c7481c90810d5e46dc818860307a221245aa8b310f964a3a8dbcb1d046e0afc15c8b3107a246dc1b5842d068248fc8e28fa6a103216442b884122ce4f9c827823707be2cc41e8842ca07340e45d88fd78cca3f5a81cd039175e08cc346928b17660efc396865f175a4f9c816884910820f7c3e588590d5e0c4c21683d120c32d549478b30a07319547eb50158a7615ca5cbc3d3064e40545d68b9704663f5c818c655077e1cb45d7842d07be40b43328bb0a05b413c93393e6972f40545d6832707a60b9c9458bb30caa0efc3968baf085a1bb42f383df01da076c10483c1172e19943348bb116f2413c346846727fe220a80ac65f1faf4a2c5d94fd5874247ca7c9c3a126e1295607484db2421294602f95aa949b166c8354a4ba34613b42b64a4781d24b52515c065256528660e9854d2b5126fe27292ca933f13642a792ca911f026c18380da8fc7137c21b846c8f2312642649364845f0ad411786748f0b074c99140f181e213ac91b802309851d2e2f786768da742dc1b990fe8b8f039403e4553856e028a235c6e923f90f8e1f1841084cf1d5403d421d8dde473c948419b8336034c06785cd025601cc038806f04ce11ac37286d323da21a48b385c70b664a44a2f9147219641847eb899f05f2154c3a580ff03a205cc0a8821d2669171e23582670da6066c06980cf0b9a171c002807300e201bc0369147219641847b3901507fa21f43a584e708e603fc0e88173100246840a946d3937e11ae133846b1446171ca36446b825616cca36846a84cf1e14095419b82561e14095888f0b8e51b406980cf0b9a152413386ef02560484067807300e201bc012801b0af2451c86590610aa61b4c0cd81ab0286068c0b89081246a1e0490d887d132e3f820cdc6ef025615e403890cb00de418403991470aa61b4c1338121019e009400d87910286068c0b890810396041491a877b0f1647f40cd4791826a1bbc095857900e2432c037906100e6451c2a986d30242033c060820f036e103c84081cb020a167c0ce879110fa1f8c8fe82f907f128561f594c69427510ca8c49eb8b3e26ea4eec4e7042a48624dfc12b0af2223a4cfc07100de432c1b9906092f3050c2a0494f8b3e169c47049478cce148a497c1bb116522c619b83ca911f16944f547858b4a284a3a5c61b07f91b4e43e83730ab3156416345c78256560c2d985b114291526095846b8b4a2832133c12b0b4a251a095d2a514a204ac50c8267149611ac5268a550d1a41442d6940a88d7001433389dc86f7504c385412b8256292c133c0050cae2772095c12b12f24a9452886e9000a1c2c4ee886b0cc2210452393e704660dec133894e86f70344067807100de0e8c19f8395236e1022133d2a514a21c2c43588410bce18042248869133e08463e2833723e21b4a095c12b254a29440a788b104ce0ef400289dd0cc2291c0dd844929020842133c267254a2944374807100da0a8c18992a514a201cc03680050e16277443886670cc21d1c5268a4703761ac41b7c44909fe12d2133d2a514a21ba411980050e162774435866110824f9c523412ba54a2944039806f04ce41542c088b10dd240fc1d683b912f2253c19a836f024204ac2958a2a86df22c40378073207e0ee44a783ad12f20cd495291f914a1099e9528a510dd21d2c1b783bd075a0ee44df8979129e0cd4133854b0a9204ac09083510f86459c7c88a5482574a9400289dd14a24f2c523812b0cae292a133c74b06de0ee44a783ad12f20cd41de89bf254a05c400289dd06f62944374888f00de01b47879293289a0fa432b90eb14960394235826686df1d2c1bd92a514a2151c458858100de01b478788b1000a223c06980cf0182083c20f8209081e0ecc1d384272096253c4bc903906de0be407287851faa) (ReplayFast.packedGroup 6 0x3dcab33ced7052f0a5c7bb48db8006003c46d52bf9ed6503495f5665a42a3ddab31cf7505e203a42488f0b1ee2598c1418f76acc73dd424886ab09b203a47b7803d00fa1d6440d8a470b4a1442b30c28f1eed597e7bb965d830e596e76b965989263e0a90ad2f9022a3db40e692151ef14ae60838f7c9e2f0a847bb462d8c3610c427384748a4b151c2b38f171f0a1494274871f03aa4ae2313c62d0c4d44f6251883c9eaf59647ab849122795966244848d1ec5595e2d18e548e4f1c8c3728726976f2edc2d18eaaacab1a1c1949636ab074c6c9b38f8c9b53560c6d483e11a85594e69e8df707c2368a672cce519ee0fcc6aa4ce587d60f9c6714c0dab060fac1f38ce497af2f545eb8beb07e630325eacbd517d20f845ff55778abe15941144ab595362ad45624a9b95362a9aab2d5772ac9408667a83f31aa53e362f386229f133e2415e82b91f193e267c482bb204159462b586e0a79f56349e7564f82ca3e72808d64f202213247c0564f899a13147bf564d890a4c84885c4430a7d3bee073910b1df5592e0ec8168ac9303fc92254578126515aa24c0df28913bee2628efaac835904172564781ce126c28892b100f52a7600a846c95372a6c54e52a18bea4a82b22c3e707d63382b21c0f52bdd56761f5959c9b13362469183e11bb553ce71a85a51c25514e37794f2a7bf54bc1b34b3f99fe16a459f53438a664f7a8e8c7ef2539457e04e809b268528c68af91d122b128be04b809b28a527fe4ff85a1146127e651789f90b3e27ca517c5a10b4a28bab20c01d005a59029ebc6df0a81232e1ec813f11950d7e06580c906bd3e469eb8f90ac830ca4130551388924de2a2bc2f524893cc63418a169e3f025c04d94569dbf4d4433c4edd866e544a1afc40d06bd3b6e76e8f1f1db60ae476f4f1f85760af478f435f86be3cc2b1fc0cb01921022463c0cd0196027404d88c6a73f00bc00e845e9e63025c04d88c307a60c9c78e871705c53c761e9939e86bf0e9c1af4edd9dba3c7415f8f30ac7b0f445294b5596aa362c2d38b5296ab168c2cf8b54ac772eac2d38ea4ac73026c04e9344a0a71a2422e9052ac6f0f5c12682deac6b0f9ca9ed53d2a3158ce079941aac634f9c310823304c60a8a8b8d17127cd58be9118154ac5b076c9e7562b83564e4ab14c0ff02a9086e10a821b069d589e10a826ca4df1bac937930cac4b1b3c1a756238ff6208a03fc07f2c434b443f1521f89d614825dad21f0c01218e4318bb4ac3f0bb4135561d8ff61fca8c4c4d923121f8ab0dc5e7269d4e4e07187e3098e4e4ab0cc27f0545585e0e895a8ac2b039caf95613898e4072abcc6eb2bd52a6654c82371611239e4738eb895cf2b9cabc8b02817b03a405e56118d0617d433b530387c2456420882a52605583e224821083cb0e5c1cd81e52b323f1c0b4532b846e24ea010c02126555836072924eac1703cc10455dbabb600daaf2c4fd2bc95456a8a8608ac1313f427a9390ac0f00e4515560580ca019c0358f08ac074aac92756018a6657229b0c533278214fc02e9360abff14cc9da55fda78257ee02e853eabf30fcc19e83c8ab7f17d4adf55f58b52029a9b8c3a326e14a0604d830b25012c468168b10ab634f340b4557f8dae55faac1cdfd1aae0fcc67c4f0b89ce3c2aa21c0df00f947a627684828da345641f091e88ab71f4441083790da2156a9ebd443146923f607c85e291f323f448088f927ae23d21bdc37b0d6154b601e807aa997168458d54ab820a054aa49c10503395236a1d82b4a8db13d4838545f85760bac18f5413887e117a955d2ab063d4ffe2a7858a911b12844465361821a4d829f8c03900f54d9608c816ea5db007c9765335867a0f2a991c1e702d902f617880bc8f53085c15c87a8804f0bcc01352ed8066117a96ac45f259700d40198349256d4ace5a185a11681484604982eb05724842952d0b106e643ea949c7f90ec948661ed868321e5083e07981d9041d48165c18b790b622dda8f8c1d92995473e08a95b0a363013c8d851b789e6110424240118022461e00b887a8e971a043a542cd89d21a6a013c2cd004d45ce07582a2a1031a1c9765061830240e6086816a927740e4364893aa0735234385503190ea0b1a77dc4d70a1d2ece02f8260975f04849e04bad827e4fc25b3c4f5098520be2dd819d0f1620ba598c68d1fdd284634693e7205a21041ef885914212c76282844d12e31ab44b8860091cf365c1f98d3090c72d9c4318b31163a2ecc3328bb10e2e1c6c5d788e706261a341df8681175a179c3578859108218042248efa91cf0efc21683df209e2214473865f17592c76431868116ce218c8188bad0e0e2c72598cb6710c640c432a8b1d0c9a2eb258ecb310d062c72598cbb3251621ac3eb86e529262cc44758b55168a0fcc94394c70b262e82818cb670466183c5d69031175e19545d986e528322e24226865716f140c638d871720722ec48188665176540e62f386ed0d1a4f9c816884107be45cc42c8bb30d5e0efcafa5031a7ce20cc438928a9faf0a9499f4f938d164812790c3df04c60e5a5cbc8351109261e28294b08213042438448eb87a23e4a473c68d0bce20cc41a87470c020eac35684890cd22de2431cb67130e21ac438886910821d1c8b388630caa0efc3968baf0cbe2eb4473866517621a3482793e70d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x20ac79a863b0b363e1427c84ef1efa3e0430d84370d2e11bc28284ba8c771354019801f097e10dc2198f7d1ef6117c24384a51dae485c040419f89aa13ec27e84f71efa3e1431d8f7e830f0a347b88069022a3db40488289039a061c2df819f09aa13ec27e84f70ee23df47c28f7f102218ee2cd8437097d067e0c385bf022a3db40e6828d1ee2024408c81170512265c0cf86150c6e3df47fc8f730c7619cc7c28f7f09ca166cb3a4ff9851208641e3925f1f4b1e74472d261055918ee338863b0dc1067e0198187033e16fc08a8f6d051a3dc408b8119005600944cb80db0a3601a44cb863b0dc219c4472463b8ad2173a0cfc1870b7e04547b68091051207341468f7100d200cc08b8119005600944cb80db0a361dc4408863b247603f47c28fa51efe166c0cf83c71ee619c437084bf086e3df42b596969f4b3db4034867311cb3fe47b9451b8a363e1427284e11efa3dfcb4b866f2ca1146e4cb88e51efa13647c0851b09be3dfa28dc6a70a3619bc37085690b9923962b396968c77061c2df81151eda07341468f7100d2024408c81170512009401589970eda135406d863b1f0a239426c84d71efa3dfc2b38637236d23960c381151eda07340488289051a3dc403485bf0eda00ac012899709aa190ea0480da8c77136ca0445bf804a00ac4cb80dd2d5a036c2788f80830f04547b6828d1ee2009401589971f0e061c06e96ad01b63e0427684ef09d63df47c28f7f0b3659e4a1996a10b7d061e7c381151eda07341468f7100d20244144863b0c7e1db492d882524b2061c2a386431efa186c8c384748c87151c08a8f6d0ace3e142df859b059b15d47bf4187822a3db40488289039a0a347b880690c7e1dc4408876f105600cc0c38f85059a186c7be91b709025a1c7bf84a31f02166c25c8f7a859b1c7c14482cc830f18fc019936f1efa3ddc1468f710c3601a408a8f6d01220a240e6925b0ea64964321932302e2061cb2e969f1dad190e1468f710c3604547b6809105120734472463f822e045427484e709c63e147be8f7f237646da31dcf87051a3dc403481150066009401589970c761b5437f863f09aa13a426e84e71f0a3e047be85cd0a324ce231fc6151f0e3db40e68091051200c43b7882b0d361c7c7c2863f09ea5afcb04463f932e173a31dc119022e17d4370428d870a046408b803104fe0a347be862b8c76190c370428d8232045c018827f0c723e1c08a8f6d051218fc1468ed71f4a18ac0e78f8509de3e04944c28b2cc53e9607294688c5718e41468ed71f0e139c03580910c563e9231fd69d005600944cb80db01ba046408b803104fe18e47c384e700d604547b68091051218ac31f8fa5a41600f4b45463f805600944cb80db039e3e14a0494212cc518ae4cb817102da1bfc31586e085130ba431f8f8700624a24144863104fd0a2694482891eea0bbcb3b4641806600c47d286410cde0d1cac9463f8c7e4a22ac9d5932d2d5afe33e8683056918fe17894688c7318e431f52899ee20bb47ba82f91ef20ba49445217a81a485c7bb56bd83aa48541c18f78ad6f01942eb84db2d5a202c40a85752d6d5aee26e84e709c63e047be8f7f013a213ab5cc4dd05fa496ab5bd6ad09fe3dfc80884d70a195ad6b5a90cf8872433ab5ac4f92d674f0423e56b1a4363b62b57c02301155ab607396a2ad4b4db47bd569f80f6002423754bb89124d32413c783104e162a4cbd6a3132e076c7bc4997932e07647b54997ad3e59847b883732d4a1e0490d96611ee20dcc0e494bb132e03947b782951ee9488e9118080ad5719cc7bf56a9a81a3b5ab53c0e52d455a960ec81d71ed648d47b65677acee3de2b51cf171dad5a864128800ad3f0764a06569d851a3b5a144c2891eed5a6e2a68f82ad33039c515569789f61212b4ac0f70d89580e26b8433097551a61458f74851b0a347bb42719eea004e14e8f76801b07440338373001a496c93b879f002609c2006c00d001e51a28d7c6ab01d20ba418683091ee23dccb398f6f24be46bcb3d506985d20c041818f711ef208641b982710efe41a2acbc1172b2d4886910807ca5874b0c2e6557789ae136426d8f7f1efa3e14abb91b6a5ff0bac15c92ff2c055a0e2a385552d055a16b428ed6ad270c34018811b2d261b84ac986ff04fd5a4e018830d0c7259dc13f56918ace3e12b47c4dd1f015a363558320883b10747bb568b9eee0a0c7b74297852e3dba0c2c1851eed5a2626c84d709ba3df47bf8f870c5e46dab43c4a726714fde95b93f6a553079c0b44fdd842a0bb407484fd09ee3e147bf809509b201acb3e8fdd1006496490d925b04d2074c0e7836d1ed64aa47b65685acfa3dd4074803d00fa1d3c3fd96631f0e13f427b8f851efe59e43f1568382de3daa7eec43709be1f8c2378fdd1f0e186cb40c2911ee13f762a39681243a3dac0ec8fdca43b153c7c14fdd81e6060c0b491cf02da3f7400f8f6d06da0c14188830b061e20dc7ba8f791ee63dc47c080e904324872b40c4fd2cf23e12b3fc0e700f959f62478f82acf70ae41904385870a3ddab3cc54b1f055426a848f7cacef0e047bb567580d21dc443d8811002e12faa68c09329a159ceb369666ace3186c27392590f3e11bcb37c017020d59b607482fb09223c2ab35c2b9108959a62af8540a41f0bb4034887b241e084c10c82b7238a) (ReplayFast.packedGroup 6 0x2de14480b70006185408a8f6b02a20dcc7bc80bb02a20db407ac997081902ee18183091eea3dccb5394d0816f02dc76b8151022a3dac05d8f7906e65a0205dc0b71dae135401980250056265c05d80db06224f047c3825f2d1d02ee04380f52d6a3e0426d8f84816f0454a0681e9016e02ec26a80030c2a04547b5828901fa00cc040848708fa151c0a991a12be2099e31a8f7083d302ec08a8f6b01fa1d3c91e81530a8e07a4b448f8083d300cc26a80fd017604547b5874f247a054c2a384a708f9061e7bc93fb1ee503ee08a8f6b004a00ac4cb81e901f63de496483731ee1000e019818708fe18dc019818708fe121c08a8f6b004a00ac27f96ad00063e141338ed7281a0a3405d81d11ef23f0c7ba84a31ef657cc3ac881b078e143c2ba9010878f1aa435593471f0d0a5e77d82cc851b00cc0c38485022a099c76b940d2d5a11fc24385471ed603f4911815284cf00cc0c3876680075ab4019818708fe04547b581d309b6000c2558ed6800700cc0c3847f090e12142a381151ed60a2407e828d02a61ffc8d0800304cd0a3608a940c830f04547b5828901fa135427c84f309da3e147bf8f8103a60254b568187052e1ffa0c3c1151ed613e4b4d8f8482a304547b5828901fa054426a84f909e613b47c28f7f1f02074c04a96ad2d3649da0a8c0332d660454243815123421d5478b8ed7078e3dc40c38f75281a5a9c04041878056265c0c38301109e5aec1468f80878f3c5c76b815123421d543c0921b090e0a240d283c71eea02dc0c343c7890e0a240aac15500f906962e38155800e09a20a8c487022a3dac1e38f7902a202d405d81d303963e147b68f170236047476b81a51ee205543158637894e3e020aac1151ed603f42a3940d02a918ae0c38f75051200cc4cb84850c2a18dc1378f870f4a1aac40d92c2834b02d418681a482a304547b580fd02a10f1e08a8f6b01fa07440a8c151052f3c5cb544187822a3dac033828901fa00cc14b830106060bfc7b88f791ee60744049818724b65ab47c084a708fa11fc2a386151fca0e4e3bf8ed8852f00940158997258106960158025132e036c08a8f6b01fa00cc0e981cb1f0a3db478b81a502363b5c315848508fe151c243940d2c5e0202146c4d71f0e19047bf41878efa1e7c0ac93171db105761b98268822b061c0ae8f87061e3dc4146830b1ee60c147ba83111ef2484c7bb836d022a3db41e396a705323dbc16e82b917aa1ea2146c18702ba3e1c1878f71022a3db41888f7906163dcc1e3821905123e920aec18702ba3dd417f83011ee63dc414b879d051a185492f428d852e1e740c3815d1eea0c047b882ff1ee6086495c818702ba3dd41808f7100d20a3408a8f6d01220a2414b863f0ed25ab47c080d90066129c23f4297822a3db40c3815d1eea0c0c7bc82ff1ee60f1c1808f7104320a24472415d8cde3df414b8f711e2e3b5c03281151eda061c1868f79060e3dcc1e396a701b2031407e8033132e09ec31f8485200e05740d58393081e081a337c2971ee23c5c76b8065022a3db40c3830d1ef20c1c7b983c72d4e031407e899709ce401c0d58393081e4d747bb4393ad4e1ea4b454297ad4e0a340c380d9022a3db4048803307263e14274866f1dae1a5c7be82970c2a1d9e255847e852f5a9c14b4697ad4e186c14bd4a5052d19be1468069022a3db4048828924b649643b7921b132e19bc7be861b020e21e400b800706da11d4905854702e205b2337c28d022a3db40488289030e036408c8117006611bc31dc48710dd11be3b38a2b0c2a00fcb52439380660e4c26e84e71f023df42b3968687275a9cb51828d00d204547b680910512496c0c380d900660e4c7be96592ce10e4e2b3848508fa18542438766851b061c06c80c5022a3db408c8117051200cc012802b016a073c0e68f851ef2465c78b830d1f0e3b5c7b8828d1efa067eb2c8f0a830f04547b68119022e00cc0cf863b1efa061c0e78f85051b159c8ce8484830f00ac0128997033e036ca0483931f0e5a547ba86ab09ba03740c38f79051a3dc408a8f6d0122483c31d8f7d08de3dfc0cf81151eda024408b8289006618548db847f2376121c9b684a709563e0c7c28f7b1f025adc76b463b87263e1c0158025132e067c06d828d1ee20a2406e8f172812146eb3e8f0b1dad11be4cb81871ef211bc0b1840c88df11bc7be83931f0e138c0158025132e067c06d80dd030e3de41468f71022a3db41448033090a185431d85cf1f0911be1c98f87051a3dc430d8696872700ac0128997033e036c06e81871ef20a347b88069022a3db40488119022e0a24019866f1efe20441c9851b0dc219c42068f7306da058c10c92130f3a1e7c930880d24b60ab40cc846e8727265c0c383931ef120464cb81170232061c7bc866f1efe185431b86971ef919be33783930dc11a5e0158025132e067c06d80dd051a3dc414484df1e2e5024b3e87391dad18ee04881cf257a21e2237c5f5097e5a5c21b8f7c87270e4c206419f833e3c5c76b80e504e1067e0c38f79033e3ddc1c19214833f13541468f7100d204547b6809105121dbc92d877124364964408819f1f0e18ec27984eb1efa3e0430d966f09aa59f4237463b822a3db4048828909aa0a347b880690ee220440cf81871ef23dfc7c384d501220a2403487711022496c3a992590ede)) (q (ReplayFast.packedGroup 6 0x3dac9b58099013a3db47bf843704be1eac40782ad033212fa1bec311132e072c0e98f6d1f0a02649a380db0d6a1acc7a3871c860f59847b882190126136478b8ed7092209c417696a700ca000c4cb880b24b61dac3a7879f0a8e02041348171029e0c1a181d6611ee2086404984d91e2e3b5c248827105da5a9c0328003132e0c0c405925b0ed61d3c3cf8547010209a40b88373060f05a47b5430389b23c5c76b849104e259847b882ed2d4e000c4cb81d11ed60c0c13487a524621d3c2e38081001205c40b4854727010c0e0e88f6b06da5992180d5bf25990a5e14b8f7685eb0adc1904297ad7a074c7b54293892259fa146c4ff092e4044219967f0e9e1fc425d4289ac4e00f491041e982e2059a0abd6911ed505567be8f7102aa3dbc0ab8f872cda5a8a0aac2ed00d65ab426a8003132e59cc7c384f709fa3dfc7c28095086e59f40f4876f1016496c90d874f24b211b4b41836d02aa599a0f4c003132e074c7b58f172cf23b5c3f18803100a486c3ac808102aa05c40f4415786263f74b4240b7800602dc4218f6a816f1d3c1448f79247a031c0e880b706da0e1c1be81570a8e153ca8440b781ba031405b827f2aee5022144c0c505063dbc06e89970702455c97f8f7284cf00f406e807c84bf0bb4b538003132e1d4c3cf8081034a05c4a0681e986da059a0c9c4392d4e1444355913d1f0d05667bd803f09360f1c14b411d9ed6074495f411b892612647be85c91ef504562f7861281f718bc9b6883d0cd6111434086128027004c7ba8f771f0603e4b5384f1022a04747b9874f24f2046c07d8f70823b3c5c76b84f10006265c08e808102e250349e08168823b12642498f7b1efa18bc9b6411b8006265c918921306da4be47b583731ef20c4420f931e822b3c5c76b80f909e2265c04d830b25021b1403980051ed63df47c1940d0a9e020496887e32d5503ee4cb8071111e0a1c7b993f51edd02ee21c913c816f01948ab85bd1ee63dbc04982f5007a482a008c003005a0074017809d1efe137c7be862f094e4232001c03300063df400884d509be046a008c0250056265c0088f8501f602dc7c384fd01b6502407d80b71f0e064c0088f8503d20a3405d8f7100063df408a8f6b00ce0a24012802b1e2e5794b3e8ed71eea1dac08e8803100a486c3ac81a50296020208ec0031efa59f405b8f8700223e1414684fd00661f8c08dc4c31efd02de07d80111f0a009405b8f6d02363dd49738f8100063df405d8f7103d20a2478b851a8237000c7be80bb1ee200447c280fb004a00ac78b91a31dae59b47c040fb851a02ec7b880031efa04547b5828901f6046c7c3861b001a3de418183091eea3dcc8d7925f1f021e9440294330c5a097a07dc0d9051a02ec7b880111f0a000c7be81151ed603f405a96ad2d4e3e047ba80fb060a0bfc0ac8f871ee61e0430d96b082370a3405d8f71022a3dac14480fd06220c2c7bc8f7303a20dcc96940bb822a3dac0018f7d243a3c5c76b811b06023dd4b5381151ed60c347bc81d1060e3dcc04982890175046e0088f85016e3db408e811b022a3dac14480fd004a00ac018899703d20a341338f870c72064c27e827f01b60db493b81d11ef25a4c2e682050811099e13382911dae000c9448f7c851b000c7be8115243a3daa133c0111f0a009401591a31f01097e7bf917d1ef507a6012802b132e0374b5680db09de3e02008c01101eb59847b8401181ea3dd40018f7d04ce3e1c30d828d022a3dac4cb801104be07a2146c0031efa04547b580fd05fe0c0c7b98f7906e60e4c3c2401180063df41338f870c3604547b581d30aaa0a24008426781ea3dd408a8f6b03a6000c7be8555051203f44cb83050b7e064c93b825f86da0a4a07ad6a32d4e04547b581d300063df42aa82890022186c7c380f50327024c04a96ab1ee503d608a8f6b0512074c0018f7d0aaa02ee07e940d0ffd00469ce801108e902de05b80bb1f0e00940158997060a16fc96080bb1f0e04547b581cb0122000c7be80670512135427b84fd09e21dc47bf8f851f02201421b85552cfa11b205bc1151ed659847b880b706e63de41b68f75032603d205bcf750326000c7be80250056265c12f8f752d4e02da12fc4d509b2190a0c9d6a701763e1cb308f71022a064cae98f6b00063df44cb80d906223de41b980b709ca3e1480a85ce817759847b881151ed6072c0018f7d0512186c273825f051a3dd4b53826706e602ec7bc428d84be000c7be96611ee2186c08a8f6b05fe3dcc90e906884bf000c7be96611ee2186c08a8f6b132e097c14696a703d23dd4149c373083a3de2146c0031efa139cb308f710c3604547b581cb0122019c144876f0ee2486c4028267051a3dd434b81071dae005c0038475029e482a146c1151ed659847b88f7700063df427381cb05120244033876f2436186c14992691edd099e0018f7d09ce04547b581cb05120244b308f710c3621e212fc0031efa139cb308f710c3604547b581cb01220a241b6887903d3000c7be81151ed603f4012802b132e0374b5680db1f0213bc2758f8510aa3dfa0a8c6311f0d02de0018f7d022a3dac04881cb01fa0a2490e92768007000c1338f171dae000c30a815106da04547b5803306e602dc7bc8f77016a074c0e5814b1f0a3db427c841f023604749f78f7324be48c43a7863b0101) (q (ReplayFast.packedGroup 6 0x5914a6385b71a49047638086831a6a1b5c08e813d0a8104763808d03016e4a2c4388747023a1a2c35685051a210476095961127220ac491240f58e0203d437f86e30dae34042a08121027e3184ab591fa81eb1b5c8ea40b78c9a3ae437f8e8d0dae02dc435884101e902de05b82c681eb1b5c36c86ff0e0234e407a8ccd07b2046e09f83690466150c224860881eb150419a8e8d016e04841a887cb206102de2c091d91605020626d81d5101501f61889422802f0f549d8401195362ad41f583f31551003e07f83730f4500361e88fd4800f1a9c27b867a800703d47bb800305da0a747ba40038006001c20f8f76800f000c00380c5132e1022001c0031ef2001c06e8f171dae598408e8f708007001c07b8f831e2e3b5c003800309365022001c00d00063df42b38f851f063c5c76b8f75001e3dc400380dd04be20640088f8109b6175c2868193282e0b32008c0f9000d000e7ba800f1ee20bb4006854700221d3c3fd923100fa000c0cc826b002e11c2001c00d0a8e00443a787fb00fa3dd40078f7105da48c40018f8109b211b400b826906da4be47bb407d9e2e596a008cf171dae001c06e8003132e00440b381712cbe0202008cf171dae3dd40078f71001a151c00380dd018202fc001836d0e0600447c285611f06124c133807d01023dbc01f8301044a4fdc7bd401185da3c5c76b800709ca5024b3e8293034a00249c087a4801f000c4cb800f070a059a007c00d000e03140b0800f1efa158c2b582290c6a09fa007c171000e037478b8ed7001e1d3c927968a801f00340b88f750a8e001c06e8f171dae1fec7bb965d05063e0c7b7924f016e185423984e702a100360018997030a05a2003c1551efa003c00384f9052e3e12003cf171dae001ca0681551efa09c4b308f71001e001c7b581d11ef2265c0e58f6d013201cc0e98f85232e3e1c0068f810d564fec7b982ed2d4e055c3ab87c12cf63ddc14c8f6e800f046c0068f81002205547be82712cc23dc41768f171dae000c4cb816f02d20db40b881570e9e48c4134826f000e18548db93211efe0a347bd4157823600347c081551efa3c5c76b82712d4e004c0408f7b090e10e423e411b801a3e040aa8f7d00e63c5c76b82712cc23dc4b53899702363de49fd8f7302ae185492f92310e9e3e0c90b932882af046c7bc800f001a3e040aa8f7d1e2e3b5c13881571ed6074c7c28f8326da05620abc00d1f0200440aa8f7d2cc23dc413896a71e2e3b5c2b38f831f0a126c2eb857504be3dfc40c850d0326505a08dc00f02aa3df40e881d502ad003e0068f81002205547be807304e259847b882ed1e2e3b5cb538003132e061c7b9811b1ef600fc24b801314561d3c04a800f24623dfc13484f306da4fec7bc83731eee4be47b5411b802205547be82712cc23dc41768f171dae5a9c03284390236496c04a8f7f033e18549e088db090e46620cfc1551efa02547bf84f326d9046e0aa8f7d02365acc08d800d1f0200440aa8f7d04e259847b896a709f613cc7c38f7f0d5602540cf84810c2a07a49078f78833f3c5c76b806504e25a9cb308f7105da05547be84f31efe13e47c2942f0f7600347c084fb1f0e1aac191840f030e3dcc4cb8547033e4ecc7bc419f84e259847b882ed2d4e3c5c76b8065002205547be84f31efe02543b887e509f23e140068f8109f63e1c38f8fe31f05061e0068f81002205547be82712cc23dc41768f171dae5a9c032899701260864a68943924b618543d7882b0ea6004c7bd84390236422423f8f8701b21aac05e82ad0d32103c1f3931d1ef1046e78b8ed704e259847b8848704bd004e01f84972cfd0036009819f02aa3df42768997001a000c29093310d7a17747c281cf1eda3cbc8c2400d801a3dfc04a81551efa13b4008807304e259847b882ed2d4e265c08d94d103d2061a08dc2712cc23dc417696a7001a3dfc04a8f171dae00440aa8f7d09da11bc30a811b1f0507a600882712cc23dc41768f171dae5a9c0328003132e21ec43c800706da0dcc90581e91ed5067e0aa84a71ef900360aa8f7d060605547be8615094e3e1c0cf8f7902aa3df48cc801104e25a9cb308f7105da151c0068f6b0ac611042768f171dae21bc18095f1104a1492180c003132e05c40b3837f1eed067e0aa8f7d09da01cc78b8ed704e259847b8899727f63dcc25393db0c2a0c0492f8f7b246200fc3a785c709323e0a008c19f00223e02181c4a727b5067e1818f8504e259847b882ed2d4e3c5c76b819f023a3de40aa8f7d00e6137426b8f871efe02748cb401182aa3df40088f8709c63dfc9e08307894e4662008c3031f0a09c4b308f7105da5a9c78b8ed7033e04747bc81551efa01cc0089196860709c4b308f7105da5a9c78b8ed7033e04747bc81551efa01cc4cb84db09d213847c08f871efe0c44925419f82aa3df40018997030a05a42b38f8509b613a40cf8f808333186c0cf415582aa3e040cc819f80263e1a0cccf171dae09c4b308f7105da5a9c0cf415588c209c4b308f7105da3c5c76b96a7132e59b40aa849109b23e1c39c861503323dcc04d830b01b601bc7b58303060e0254b55430780ca202c92d8a2b0ed61d3c3cf80070102053c134430383a20df47bc4199acc23dc478b8ed704e20bb426c96a709221ce430a966d1f0e11840aa821906063de4188830706fa) (ReplayFast.packedGroup 6 0x4bec9b085729fbb57a45b0427fa2ae09fc187874a99cb3394b2948b187ce22c22abc52b0b6e155a7ebc3f325213f561f991e49f9b1bac3728d229f4b16847044f8d8dd21b947414f8b9d463ad21c0c50b07013e260978139006d2e5e07c8b9687f707541fd415d85f205727c3c0e128bd3e163738f8c9f0707749b44a4789ba291a7c0c4c52c053dfe26c94ba9efb17440414f7b82fe46c27bcc0df27e10cae19590809eef00e4a21420f8306083a50cc175143126fe2a589be8de71c1c3794f758a6657f27b9c3472b313dc633f95909edf1ba49ac4cd38dde334a379c6e50de53db61a2946a9ed7385471685b31c453d6e07693949eaf1284998446381da118a7aac05b23d53d4e1e18f3285eb072ca55418d831a590a021c05b006e098422b94248013010c0048fb68087085408392310e9e010c1498f4311ca0a7c8704009842a041c3cf87bf05f608cc131800921c20a8c07486ab05ea4b7a3d2c0590876117a004c61b24d248c43a787a500120a4c7a947a58c3649a43d28805109a3d4e14f8f4287f70bf41fd4ee38dae3b8a0ccc1991eae124c247848b1ea906660cc8f53093212547ad4f53a26e126c7a94199833244e27a3d491221d3cbe39585e29e2f10e491c46b5aa324a5c35a4f1583024bea781c68722f117361f08ed889df463427780c30b9908a60ee82289df71a2c8284eeb8e561c5276cc33d13591ef63de81689daf4d949a485409b17115429f4d358d1a1f4a680c4b709a533c613e91f686fb11dc37f837c99c31a34376886697ab05340a4922c972f13c403e4acb8b02550a55ad3c10a66213c29f4aa98bce3e6a54dd5f7108a4562520c6b322c906660cc9142833f0f4c398819e934323f429085e284231b9c10881ba932f142c8a8421188924c6c435821110d125ee11b914e92e3180c450835292a73acc0cb8bbc922f3ad40cb8bbe91cb1e743ae95f523c1236e37f8572913b491c0b3488f8bce420c5cb83aa90f719ec33a886f86161a9a433c9530d59061e346818690ab024c93e463b8c763e247c5484fa9ce178a421c573021a5562415d1ef18010d4e19b8352904b30542d28c0e90234cec9f3430d85460c3413f48038e5a200a013c219004d200e1e883b70fcb0d8c36c87148bb31b5c48b871483cf416c41f41818a664f0429f805d08be00cc21f84390ada15cc0f3818102ce17647e347a9867e54023c2d1dd06ed045634081148f030fcc5fe416187be05823bfc33d10c91dc62f388811106210441d96308edf0114228929301491dae11b876790821f14b1286028df31794364889d0ced1b168f686b38d6621d235ac58723d91ace3f795188d43419c8f6469987624bea34bd1d9078623c2337c00522ea1f4c4f44643959616845634641866e530a31fc07329a918ee04f8f89203e0afc81a4639a70611f231bc0c5264d02c607680b08c5b588c2c5462b87c20fcc6e0462589d6130a2e3c29309b252122dfc275240116f608990ec8ad70eb413c83ff2b01158e1dc813b0a821b7c29a853727bd149634191ca82ab17c412d81548a37049c0bd951123a514469c184808a1f1cbc9ee44bf99ba33c2242c67b09ee41c223ac67f0d060cc2239cea31d8511c69f5860888df0f84abc446b8d424d2a20ec3d127a10e961e888eb00b63f5209bc33f074a04dc1b343c7875a56020b0c2a50791020e37486e70dd61b943718a411d4a3a0c6978eaf148a0f1c57c816104fa45bc1d693b50ae648041ca85c108f65634041846b1f860a8a1e3c41d0dca0f1c75586e91d061b24a8994ac88d7016c0288190883f1944757441d8dca1b9c75785890cae38b21e3c6e50dce1934757439387ae4f4a1c3d5170d5d0e161eb824d26e10e062828e5285030f4419f88eb07420a04216437f974216a4729437d8a6615b2181c0330046050a180c7170e3610b2166d0411ffa05cc7a042978b5e3a62146ce7d0b663a7a141cea12a363aca138c59f0b46218a135c1e90a81099e22d806084bf578c12f8fcd02f23c0a12fc17702ea3baa114d1a70b9907a636b86df073106962338624833f0cac21641999eae125c7ae41938bea17bc33541878bce25c20c2c67f1e6a504c33a4159a5e20d3a0aac6890c2503d6345874a816f03d405b81ab02561bfc37186d50db21b5c0aa8a1b1b020cf41f981591e2a048409f813d195e4954433853f08aa3aec0c291ad04ee08cc3e1823124e63f5a0c2d28f24ea1f0c082916723fe1c8c2748593105d05660ac818523da21ac3e2928f23c632ba0c2d1d9159105661198157195e47642a08ac9024247f20abc3d92749055607a80b70dc60554a8f8ab30b02459443491cd19a6362a0aac0f5016e1bfc36b811b23b20fcc57391e511021f142a08121027e46b454a415186f215348f2411dabf24a1c155878f0339046e1f9833d029e1604a2740f5816e1c04945886b108203d4698811d17be4cac63083d90db21b5c08d411d8e021bfc68e86d723b22a8c2c0811d0892055208ec7010dfe347436b811d23b22a8c2c080f51a6202dc94588710e8e21ac3eb884102a205562a18121027e31842358ce082a31a0c8bc83db0e02116c22a86010d9e182411981510e6234d40aa86832c220b7c34589a082ab25ec09582b11d75054638086f919ea1cd4adf82a519c259141e4411d8e0202dc37f8d1d0d0645e408e873119ea)))) (q (q (ReplayFast.packedGroup 6 0x1ba403789bb03f249dc090807300e225bc1ca8efb1fa63b84aee4fd380e601bc81f90430a96411277dc6e900e601b47b084b5089211648fc870b0d9e0cd44358fd312f93b863298efb00e22594039806d0a9e153479f90b122263d8488780e71dc13bee039806f206a48cc81e496f8ca60f7caf548cd919a16a44b74a39a4ee1dc409d895d0242194cab38a73212226124f5c0e521d5271650685a1147125964f587710ca601bc036896512ba29cc12f81211dba26aa205c65301a2033c1b683eb081627124b2c0d1019e01c4037896506da102c77d904b8da6410a77dc0d1019e25941b6840b00da194c0388efb02ee3cec1b98f2492cb01bc036825f0242194c4f595671272262476e8964a04701bc036825e9df701bca23903d07d626ba4f5c171019e0304037806d040e04fc12f49cf827e0f642a186df06c926ee3298771137601bc038839507be45d400280cf018201cc4e794e3040e27ac090813f128640d42c089d70e06503a4f5c06f00e20e541ef8005278254a44eb49cfa4ee001409a90230b52274a4ddc005137625ac06880cf080600144eb8653138a0fac4f449cd938a01cc03892a506e627262a790b6938b01bc4e2903d0a9e43fa4ddc00512d61dc48ba865313d20faca0589b98b5a531a3b8d5670cca197c4dc86690ca601b44dd86f1000a278c4ef89c921d222143a386af062619543b889e0939301cc038868b0d1a4a844f049c580e601c403786c6937719a48bd49b98cd24c2a4d9c5e708ce18049f183aa8d8f4a9482445178e5e145c36346538ca6273a46ac07300de2712329c9eb1392194c4dd89b88ca7194c4e486a901a60344039806f11aa26cc30a868d0d4e27168a4855520c526ce4e28657136526d691c904a91ab194c4e489b5139a1b94386886922ce26cc84188d4936b19a44d948d58cae2712329c9c9137626e432988d50b5226d24ddc9b300e601bca0586190b5a26ec33489cc9377228c85089c4914701cc0388efb24d5194e4e489b32502194c4e6858103f2228a329c72b0ca6178c4e284ff28e216dc4dd52818a8e52224e4d281139127ae4f5812aa503199c4d9527d80ba53d293cc6e90dd625ca93bc06d00de06421dac13b27ae0ed293ac6750cf60c2ca4651618b4a357a65cc6fd22c132be263884a995b32b46578cb8817b137405e4faba4ea3ed40748faaa4eb038407190dea4d313d4ad35261a2da043a911c0ff2445497e38185730c321b7c92750efa2861aac8774fcd8dd23f3292ac3f31ab1493ea7d95daa47348e42aa854d225948e6897854f2269114e0248452888f111cae352338a9e43ea918c041035a5012911c1d128ad48860ee85e2a20717bc881887a90c716942d48862912b160444a4a9794822a5a90eceb71d2216cc765521b808e494a90bc21905e60aaa90ac6830bfa0ac433b4bb1a2ae19da467c3d7119d27d65d88b8f0b4e398a0aec1d106e627d40ae520f8a9a0bd2905c1e12719436e06f8f0aa023340c69984671a392d7686d901116b932be66685b7195d3ae6a008eb8a40316c42d78e20a0cf419c3844b7b9c1616a45bd51fd81c24b728f5c54f0fc5478e0ba911a95a7151c5648e330af62b4a004d123212a446c8888009216d478636f85350a6e54bc0ab51dda54e413a8ddcac915da387c2c28e8aa363152c2a69048a3470ac42fe95caa2df16845d4484f856208c234cc5fd04610f1e1ed83c7109e1a649e447858f0a104a7f1c3af16851a661ed871907ae468c8dd86990df614cc9bc8fe322de4b2c8d851bb8a664f049bc8fe322de0c0c8d8c4a32b4146be33186591e2945be37d853322dd3c5637d8f14a347213c1e383db0caa4f228b7d2fb26c215c259dc3e10faa407a50ac5330a7e58048b795fe909f0f6c42789178b4e2852427cb3b109e0cdc5d783c707b647e404185a3122d46762d18e22a2df10e4ad0513d8a664f04b00939b1f1131eeace8d6e96770f1c1ed83d726ed2cdeac680370bfa3f1a593c3e7230d28562cf85a5170d245e2d08b88909f0f6c5aa83c7975e0f1a27bc4f709850f1e593913d078e0f8419e919d07b60f5c4278b3706a21f0c93993351dba245a427cb27227a11bc1e3cb270e320f1c8ce913d07b60f5c5d78b3b22de4f042999379109e16b450a4b3b9b5e424463d4b27a27a0f5c1e383db16762c9c5a54b499692168c6964b27975e3b74593519d878e3ccc37d83db07ae1c642999379156a4d842b985c10caa4db2593cc5f0b462c9a834c5c32c9d3f3e77681771f9d0b7604b82dc880f1c642768406878f41a4a1e90692c024de421c93c1025e1c0ca3b8f750a6607c41e98f6d006e032c204827d078d465e20495d8a30f104c94b928aa0d30f6c1eb9068966f33042d18b36a0d31c0c2998f7527824de40a1810d284e503c2b885c120d1460e7ba8142a2df36542d18b5ca27b0f4c1ed9137a26e2d942d08b60a26f168c2d48dc4969b2d342d18d50a2071a949c850ed819656348764b3b99be168c59d4b4b9a5e168c5a550dba0224b5a270c0910b361384a925011a022436c5b850ed8e0648cc9e750db87e62cf282dd18120b542062d18de691fb23f410350698c524db282dc533230614fa81ac4130fd21fac3e2886d275540c63739582976316942d48bb0a03f0f8499a501187ce0f845a54ff9a1fa436c35591029fcb0ebc97d4fe38df6) (ReplayFast.packedGroup 6 0x21ac3e288a70e72228a453c68300c63ea43bc48a394ba235452d4739a62606ec49446198bd61de22a4c40d00e601b42a484b514c2195c53585e700c603441d389850a3625742249497107e21243e589ab235a183e9a781210a5215022a4c6610819034606980d100e201bc03682a30cce198432b823314de298453593e7107e459c307898514e61a9c2a4904e8c1f018c038806f0c1d146e33386610cae146c530460fa3ee0f7c8168a728a3729ac28d8a6e8a931a34ac384688a37018c1e883b30a9201c403682a30466018c3998a1114e51036a6d860f22ea033e9e080630406033c426806300e201b400294e31286275c206896b074e0a8c4f4898f04661a82206c005029e146a067c0630e66034406783d1001a0ecc206842c8c1f45d4a6d80630e6601c403680250036186410181ff0286228c9df82a30c1e1ce4426c84d0b1215f4456484d914e16044eb47399fee4de4a51866a8c33536c426823300e601c403680250036001444488a30bd6050c30c8255247e277c87091111e86446c85b8fab26a60bb426c87389147018c012801b133522260ff8062909b018c038806d004a006c15183bd076607fc0a14797a7ae0d923b8c39f06d1055e09f93d702ad052e0a581d528991a269eb83688cdf23842d189ee8ca717ac0318733004a006c9e5845902864efc29f86df0c1e46d230cc06300e201b419387708a37018c0ff851b11b117ae10180628a4701c477f8fec88171cbc49243cf89b211b21cfc6df0a850a26344917880c7001406980c1073e148c2f5828913c2053429080628513194c2058005073e148c2f58889018219a414c8657116e29ac03184ff079e287c37491650b020dec4388317063a1d1c35682891f061862144c07300de01b41448f5d0aaa3c3a144c07300e201bc33790c520aa42740a782888cdf01c40378f0b0aaa40ba30cc07300e201b47b390cb1e16451a1e7d40b0b5a29b41e786528bd7278c32b8a68829b195432b89e480c700141cf814d00c617ac33786190cae27a2337c65713ad1866039806f281618642d688a28bd7194c50f940b0b5a29b41e7d4c707ce269a0a6c64d0cc22782031c6530e0e00141e780630cde55cc4f44063879e01cc03684b50892195c374870b10e21d1c4358841073e2224002807300e201bc03688b71406296c49c85810c021abc35685eb0bd203a40318f5d1e5a3c3c26c814d2949018e039806f00c600f4b3f93f90e9e05243fd884d20a90f3e20586e90e1621d43f7829d073e2224039806d0d161e5c25a84490cae22dc2c0897321de1a2c329870b10d61f5c420839f000a01c4037806d00c6195c5018a5b125224e430086830bca1b3c2f585e90cee269c4ee82a5079e3cb481789eb020a00f49fc47978e0e148c444800500e601c4a71866b0bea27a43228701131e046c4b54523873e0014328866713c10e7e291839f0ca601cc036891312fa298433385e714de1e5c49694b712e91e5e1cf897d1226199c537840b05320a7430a80d301a225bc4b286a7111222f4039806f00da1e5c090817502f23bfca458f088f2f22240d5840b00e201bc4d189bb135e3f6481490332076070401e87971f2926ee037806d135e3c4a4d1c88907b622f40368177135e3be40e089898d060b9a4b2c88914de22f430a898912ca268c4d7c68d14e5268e0d58889081601c403790a321ee418c8668173007a1e5c80b81c11f89262606980d10d4d25f6334891292eb25cc96787e909fe21049d784b49227148c1cf840b000a45d44ef83bb075e250c4b58335229e08dc489947d033648644b7c889019e03041034523873e198432f9174873f0e7c4b7852312ea001437386530e1621a48b3898f2ad227a24bac661073e25bc46a852292e73bd432948d58c2a034c0688a650d4e428434688d50b5a502c50e496f873e0014333865b13bd148e00289e30cc229721cfc39f0a4524ce1f095c522b1148e00285231266199c4ed49338b4228da291c00513a6199c503439f8ca6102c98d88710e8e21ac42085e70bfe1c1c30a888900e601b435493e70c0208cc224839f078a148c18c866b096a13fca58893292cb01c40368f691e5924ce43a87ef10d61f5c329898912660f5c3419303135d148e98d88710e8e1b9c00286af06de51fa1cfd31b10d621042f3860108920e7a204c0d30182148a1cfc0d1019e01c4037853f0dae1b7c204839e9113102c1d6888891ab01cc037905111aa152c2a690589113001444489db13a5252e91c904c9273506452d48e18b521684470488992722224205818b27961514224840b0786195c4e286532af20f844a581bb1345252e47985a9140124e649c840b0786271249cc6610cae24e44fd81f90b4a04aa49cc94b127228024a5c9390b4228ca49cc1bb125f1124a40477980e601bc3bc819a86df01cc03681bb06de0dea44cc0b500f5222646681f90256167c4ba4771849a0a8a205c965111226ec3b888bd125e22b445f840b2ace2262497d3791fee5114224892f116d222644480cf018249dc09a820c911301cc0fc893912965804444494b947224e44a589bb24ee0484329896f12e64244512496f80e601bca229379281e3fdc22486e323f20cd44b0c97d037625fa4a5c9bb24ee04ec4a5944526f23fdc4aa844912b306ec4ac493992de49dc09d89610816559c49c496f9472)) (q (ReplayFast.packedGroup 6 0x7fc4aa49d383fe2372492c1ff129d174e0d581510c5624944eb886b10d21f5c3e685d313a61bac19e933507920de41bb82f30396041410c89eb135f531c99a85931926526408e45d38c563364abc8d4a82a327a447089e313f605441f98a0082a32dec5008a070dd6174c39989af067a1bac94594c710d621a42d687d722ce1f342f1933502a2489c82d85931c2926be1e88545135e1a22503c6eb0e1221f443587d7266a164c0bd8b7694032e0c2d18e2c93f727a4470862b13f5174ea6385d3233a48124fdd57912e927be5bf81971c5127aeabc8dc093d3238459f49e392fe336437589e31acd2796193917320c9278e09f81570a8a26be11989ae93c30a9437c49df908a53a24eec31923a1276e9178e2493af1c2c94586eb1a15274e6858d09230e33b24e6c6a30d4a036a315c9cd19da27343158d4a939b31ec1f0959d1a1510362069390938b16a4702499b82f6266a108c5e7042126ee2c08d608c7718ec0bb8eda92fb25f45bf49af889250624d5c5331155269e20e8540934738e45678e2e93372ddc2d08b72931f26142d485a71c1126165bc85a516e509661eb85430ee214dc29a8259048e00da4bfcb4f0b52357a4bec5a91c1d25e670885a9170125d65af85a91b6125ce0ec816c92df031c06b8206838f519c0e349398a82151429b853528ce24e24b5cc9b151a160464849659c22168471549619c1a1684713495d9c52168470749598b0238120cdc19b1c15255668185a519fd253e8b08d64928f36c42d28db692870f849728ed8927349f422f40f581ea38c2496ce110b4a38ca494cc950b4a323a0f5c19103d605ba476c8ed193524966b38e391b7211bc682491385aa0a8a47dd1cf23e123ce9a98c9891db08dc60d48e1919604fc45cc8b90a812376a878e2e800b001485248d9800a497a46ac005249d2336002913c917f001459b48bd800a3d5245cc00523c122de0028f889167001487648ad800a2e5a021c0050085158e002856282ab00140aa45bd800a16f2455c00511b911ae002846a914f001492548a3800a4fda44bc00514a101f6002807c91230014ac445f1800a17c2444c005284921ce0028a4a909b0014af247a9800a56aa3c6c0050f511de60028eba8e930014ac74739800a5612369c0052b1919be002952e8ca70014912463d800a3e5a30cc005258917ae00294208a4700147e1451b800a4e6228cc005274d092e002824a81b7001406d4427800a146201bc005006d1076002915c881b4664322440987b24f721b7c127291d097e02c8ee683371684712417b8b52168c703414d90b253c2095c0d30dc103d62d28e0c81a7001431e40cf800a471a060cef52a0a53c2055cad32375028615280f480df1a0c38e406387b62fb2014d4590e11009608681688037565c0b440058052018c0028803000a018c1df806f01421b5c00d80250bd6018c0ff897881430014a1f806280df001433494da8053018c00283bf000a19a403180050e5a1c5436b853f0c2200a400d845e80db123485f4005800a0a74036806300de07fc3bc406f800a018c03683d5027e033a036c06300da0ecc1e8806f000a51dc36c829506c501b600d802500da050c9e0806f8156006c012806d00de050c81180ab014201b4037800500c60c9c060889081a33b8c2a040c1912e066ca718653265622ca055c063084e0012050c01b004a01b40378143018200140318327015622f449688fb12ba049c050800280df001403183d1076601bc067c29506d501be031800500de0a54475407185f6436a037c06d0036018c1d980c1000a0c9c055806f00e222f449688fb144626140a78f8f01430284506407388621142038c06d00c60ecc002832f062649e4038884d00e622e445685790256194c459836f0cae22da039c06d109a49e40028063065e0c4c2c38581025628843298a1d06de195c50f4071a4f21c344398749119a01b403183b3000a01c4456806300de410c21089cc80e3048403183b3000a018c03884210da605ea036c5eb00da0014031829500e6107430c40738276066a036c06304061e32002c005081a01b43338889081101b6031800507aa51d420640058a36103427f806300e601bc03680250036033c47d895d01a2050c45e825f024e0e9c00291750a4626140a6866714c629ac53787c90e8e1ab430d8ef1201a05dc7e840d180c60ef40689174819f146c20680250036034c0a193c10336033c2a4c4ad0a89034e20680d3018217ac4a394648a3710342a4806307a21ccc2ee932d01a626842a48063076607fc0368071054608cc12a851b0cae228c337870a8a93018c1d9840d0256519425689cf129d103645587390a921034031807100da0ecc33082a3114608cc45f466f90d6210433788a6917f018c0ff807300da12d4224941913f616a447648ab8e721524206806300e601c4036812b096a11241d986610cce195c151823311460ed446a8587117222cc45b88ab0a0e061c45f48d58e1221ac42086090b4a27ea451c6e326fa228a453c8ed27ce23ca451c6eb0dce195c4bf47398a92103439c807300da12d422486610cae25644aa47398a92103439c806300e201bc03688a3074e47dc151866707be198432b8233127629745328d3514b5228e039806d096a1124330865712c11ce62a4840d0cc201b403986570cce12d422486eb0e16) (q (ReplayFast.packedGroup 6 0x52d47a04aed960216142bb8aec96032c042bf8e8a8c3b18747a0848f1e7d1876249861c8bf33b6c7ac8e570a7d0a5e10a88e52c3d0a0e14b82828bef1b742fb85f91da327bc1b24ec19da24422739c5031ce53a2628e911a85073a2476085b705050a5ea8d829705053f46a4384891e793f1606c92709da33d0c24691109caf184470391b4876f55748da42818dfa0cfc475872d076e0f441408401050e0e0a2f8c5f10da63f1a722ce3d1da231347aa8e70971b4d9c3854b859c8a168c5c2424b8496395c2cf8e6096d32da45c64e5397422c5658a85a70b46394a574c5890afa2ba27e1cabd0b02374a796cf2d0b52532a796cb170b463082484cf2d0b522422796cd730b462d426dbc23305893606119893a985b0fcc82742e58136025c17242e38d0e026c04b964105c52e862d485a10b4a2e8212dc25b1b6d24262d08b52872735c42d28d8084b716a479641559212096c0aa83932b8611743a44b758242417a572c6430afa2b5c2d08ae4938b27145ba4b19985a168c58c4f9795ae15f45634a93952616845474ab1955a16845584b89a78204848fc4b3d97122cf27cad4c929393e261778a548b8f10c42e34e5f8a16397a7c1cd9725652d8e5b185a91b85183e30791d297ab433c24041a182d605b408b81a0971316a46774b1597122e1a3b8c68707ae4f120aac3d714a605540a08770939f442c240487381b221ca3c8c0df0f21232e07192308aaf1bbc2ab47a39196273a2e1cb150b85055e46581568def019c5ea4485890a19da007c069001d13ee03487a281f713ec07d455b8dee156a439c0cd10e51e460228790905f073c41745c78922171a785c2fb1e151ae634186b882ab24240aa4f73824224e61ed89389ed3112c2f486009eab14148ad4f2d8b46327a789d03902d60d0c9dd4abb8b122aea786c17300213c2622b87489dff1b7c29b85350cde0d9a77dcebb0a7d2aee2be8aba96e342045b84ef992de4a62778c0bf0192081a773c25300ba0daa770c9ef0cde0daa712c03308f6389276dc3b307a21b7c29b80cf8a6a033a75dc45b08aa27bc4d34eb9a8f650b24ddc9bb15f539f6a9b95389c8714b443249eb93d638be2d496569a0b39d42d48bbc9713167c5c44ca39a0a328a5acd03d02ee3cea39cc5a916b1096612c845b08aa093439c4da99c5e1de2002c41d1b52050c01b8455000936a66d485409c5f11544444da99b1622da536d20314d930366068da8851b0a342d890729c57476c23b49cf827e0f644e783651c53116c22a874883d704d48ec853703d5311661585a518892d166cd85a51afd11de37f84770a662d122e6cae31ca217346bf4e278066389629c95589acb1b7c1a19558968335945a04b4590864f025a0cb410b4a2d12125c5a10b4a3a7a0abc13f2b86055c2a08537049538569e0830313f505ee383817a9c1737342d08de2971f382c5c785a1174d382e2d485a31cb138266e685a916d9254e4a98dac9c0f115c1a089ee8b87170c55a4e05916e4f026dbcb2d0b422cba6cbc5a90b46343a6b2c5a70b523442689c6ff0a664f044fd847b108533de68985a11a4d1ad667b8d311a7a2a9435a8ce29a0b168465d4d03951a365a5a3cb470b52344a676c6e50e45333608692a8998b115c3bc4c9b88ba115c3698fc70a662aac2f84c7b8b4230da29dc53b155517b622b85ec9837392c2d08e7c96fb16a45be4b9784ae09144444b8b8e6645da5c0c25526e12dfe12b8245006d294620e8a5096ef0ffc1ca45ed8bda117452e4b7387b24f125b4c5a30b52395a59bcc8f165716a45954b158a6641a2569c5ef284d26be4d78b8295571c0caf0420d818e035c10646a1a3da21d43f7886b0fae0f9c35095bd25392a362d28d7694e711543bc4a6f8b4a392a536ceb91d3929ae7de839494d314cc9bc93c10b923ba2117c22f0cf10e0e1c1839a94cb030ca834a61995616946664a5d883a224252dc04f0a850b9e02a82e687070cfc1c18169021a0d924f7c14113dd294645b854094971b6c2fb8f0d147357ec2a04a37a75247b2519c5410a7e0c0c9f44a258b123882511c68b20d928862768638943f54d46624a1d840a036a508c5b7294128367de8540940f116c9d649fb9eea117c9bc49ef826600da4f5cba30b422e2a4f4cb690b46377a4f3d28f27da4a724edceab13af168473649bb8b4a2b724dcc5a51c9125e6086839a925b3dccad2413784a604da476c5b30af20ff2455c5391155060637f818090ef2c542d48c0e90bb05ec4bc817b125a07fc0a8c17b125a05ec4bc885d02f6326c0a8872f1c8636fc6b68d09067a38e41f98f0311da568a42ec17b12f205ec43b45d383b62174104417b82f6174a4c2c9bb1555174e0a885d313ae276c4f38b4f130a0fcc39889b9040629e408d8ab516e9279e2e98a0093b7174c59f49d78ba62804315918712e926be2d38e348ba7174c0a889558e620f549ee4925804214fa45ccf6b0b6216dc70b421d829e08720a8c1511c560544aad4877827e279c45c4151924a05444bf8877167e28041f989d710d61f5c99a89ef07e6275c43587d7266a1f1419e89af0b4606bc1a88c9290ef38ec6828c9707e6276c43b4925835605442e9892513a625544f1895d135f0fcc19e86eb13ae3fbca63886b10d21a4c3eb87cd2bf24a1c1bc8377039e041410c89ae93c7384c2d08e2c92ab) (ReplayFast.packedGroup 6 0x3b121b4d15306d11e5e08a86810f5249d2059c0b302761e5a3f2cb0d16162c44584463f96b243fa067c41d1df502ce05980cf04a6090c10f86570c7e3bc475d463f8a7e187636d88c708390d8e536937a819f0d8c1a086df0166087c7788efa816702cc06743d1921244dc1f08f82819f033c10f8ef0819f087c20283d1019e4f8412688cf0dbe1b640a088d50a7e18fc42189730fca05444b78f5b13124d5414588f50022187247ac4050c3a55942c4904b1f051f9639587e4819f1e5c1e8821f02660504067853f11ea117c010843f087625bc31b82b5139a4a644ffc50f0cf61c5c4d049cd9e66344c287866a8c3b1874480d1331e9e124489648f59c0e4e8a067c6df019d235636f8e070a7d19163228f4e91a711fc84493db01b208ba461cb09159e2bea455c67f1ee219d20c2c7a91ee20612451cf4f091a44b2401c3312c3114ee79182a287a3082c10fc3b5043d0ece73b85a9177d0d6e15a8f2a843f087c3338070843f0d6c0ff835b07a2087c1d9873304aa090c29d8295085a0f7c4018233171e27fc53b8901205a23d2401c65700e11af65c885a31cb518d653e85a915c118c60e990788a7701c475d8aec86b70ecc1ad83d10f2d0d6e09f835a88f7171429d4473918e23521ccc5fb0cf2466c353435b80e204cc23d8473043e094c121835b0dae14fc22a89f9006d0d6e1d9821f06b60e642008169158d0e667de839888e711ec10f82430c62100423946318766087c1ad870304860e640ec847388e602fc104460b8bf619f229dc343224111ee469821f04860ecc03883d11db604cc6c58ee088e70ecc03883d102663b8422a9378888b0a3475785af1d2d0e3e1468ebc86873a8c2398f8b0b5e3a6a10fc3b3236a23ac46980711c525572038c3b3076a01c41e880b280e3087c8f38070864b4de495b89fa843f0c9447580710e060ecc19f83430736087c00683a504fa0d921b5c0330a750d969bc8133281e4adc846434380e223ac381833f02c614cc9bc8fc7044a228c305939e864b0f441d9838f0686080c0f98803064a18d4038836b04aa090c129844506ca16f431886bd07a20e3c1d9873300e210b47998fc510ba22ac9b68ada888b01c41d9838f06860dac1ad93c086870cbc192c445049a11141c783b300e20f44461820303e6200c19283650dbe1b641a18573076601c479982550cde11ec3354325871e0c94461844500b60f441d9820303e6200c0388f3304aa090c2de866b0c631bfc318432591860c941c782050e6601c40f980db0b822ad223cd379087227ea222c38f076601c423c836b91a646d436c86df07a20dac3998445244e18c6318857288f30c941d983d106d646d41a0838f040a234c1a186d90dbe01c491381f30ae6036c23c8ee08c6b0f4478f88c28c6318d402d835b048618a431846358c6a0a8a222c3d11e510e3e1d98071288211141e88b81071e19ac19f850700e117e682090fd06e642d2222c3b3088a510403845f7ab4211fc1dbc3b70ae11116222838f0766234c2fc866a888b234c1d9807107a2111423d85f726860d0c1a08ee0888b0f444698071076617dc9a186ff076a35921c7c32f076a0f4439883b3085a076c10480bf234e01c44e688eb001a0cfc3818ad102c60e3c29981e5117a1114ad74ad18e062b1e143839a939b0f4439883b31fb122ae9bc80709007489caf681668c8b44cc24b91288c6341dc45580368ba741c443d45078bea4d0a1dbc0d705c10e0e82e94031e1d01c6470807086d338fc70885071c6501c61d98070865b2b445638507159909ee36f853513de0da2038c3b507a201c4059c0f31cad01c61e88f6b076a0f441db8ee700e2064c059963d11d646d41b58f1311a61b7c36c83410c7e381c76887a90cd60e0c93a8717065a0a8c180827b0ba50cb6335819305160cb432286a3139a4d5491080ab0842412c5a043838d060c9c9c882818c620a8a059c071076a09541c188d31db615041e883b71dce093403883b504aa0e0c46982431da210ec76d866b052a064c1ad8627272219f48e2830080e3200c1e883b71dce197c976939f01a600843d486552a8a1cb41da824d050e0a5414080b3085a3c4c03882051f8a3e3a038cf27234e08a435380710a3a2b6e30e8f5894f32b7c57f850515b50ede53c83b684f7081414581f304f529e653c83b504aa0e0c4698aec94f3200c126825304860a04461888880e322e453c80711e892a068cc941f1e6929e65408ac726ea29e2140c3b505013d1e7a38f24870719ac14383829fb3174c2164aed9db614fa055caed01553b463a48ed095bf140c2858ade95db2b245764fd385060e0428595229f1f471403e867c80e33b047e98177207e3e3c03890469fa73edc888807122453b0685b817720550b461688ec09fa31a0c83244c1ad3228ac06f8fb484f709ec26080db1f8a0c027b5c73127b913064e6827b2722130406d4f59a22243c47a14f47a162124485a4f2b800e19da33cc6770cf2027406946bd8d7a46149634f29a36a0d0418642bda10a3e8c15e90a69d1744048228373217101b60368e8a9e4f031406a820887070f4419f8701072e100419f8701070518e63199383233618e2745ce8b1e5522e645c8f6b240238d2745cf2709123ca2036c06d092e124485e406d80da430a186c30d0859395ea0d808b02820daa580cf471fa2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c2025cc4b0d1a012a08dd5651b7e37ec346904f110a1d1c4828dce8217042c10f80870776001c32694e10e1621d43f796390bde1a043308a7d077211743a480b302aa1b1a059c5d906ba04cc059410b843e001c0ab9136816714f431286e10e3a1c1439a856f0b82174a025c04b01822f9a025c3eb23b9001e31c80b3043e021c1dd811b000e121c1a5804b021623845dd410b8b463ac2025d565009636bc7698a751d9a314c5388e031a92179c18c84150dea1b4420882a70fd221043eb877f27ce525c99a84350472132c08591c08097559412c824d06ae0f2c376868d209e179c816888111062214433884110761d1ca4b86210c3e53c402584cb042a01cc11e87990fed0f2e6a08c4b067a0c6494e945d0fd21f5c1e585931d590d5e6d38bfd0d1a413c29394f0849b233c6d0824d188d09666fd8df519fa302c6ad868d209e40b419e8881110a1f5c3a394a7079109364ee8886823718e405980870236001e12683d70d06294c517825906ae050447880d3242a0ac4003411b8c72538410f86890c8a046c352cdad1c0211bc6a3411b843e021c31c94e107721a24322811b0cdb19b48c3411b99f635645618df3023606eca898dd88c8b087c385886b10e221a443a88410e8e459c3f786a50c8a179c300844929b22dc4363c4131dea2f5a322cce50c891a9610f94b1209e33940dd84cb16151a26a708c0d0d12369469f846f1bf11a26344870b10ea1fbc208831917c611bc5fc468991c244da336c3e707d6339a322cdf7298a3122067c243019d18e632b80b28c6f2d6c2d48d7c8c1711544f740b3810e0eec059866a8bb34f6c988867484f71a0cb1b40b3810e0a8447080b2832739ac75440b3810e0a3c14c80b327821a242a085450e360f5c36b86db0042103435286a3056a41c49a840b3810e0a3c14c80b307720eec10f835706ba292c6898151080a182c13d8035004208c429f82a50dae1764ab281930c5e5a1c23e840d018e1c5c56f45d98bb23e0c4848a31226d182e04d809d019203342e789fe84f709ec4f785630c4e10ec30586750d0618dc15a45d99f9a1c2c43587d70afa16245778aa12bf22aba059c087077619ac04382a1010e0ee410f866d01650d9639a806e8167021c14c821f07760ee447080b283032d142d28dd107c23462059ca530a3a10140a880b300424e7c13d818101562b842a08a3912020d5c31c40b382a2101428e8ac715c21912043c0870d8e02ca1accb230b4630fa13bd3db11a603ee01a88d4810f021c059813b0cb609dc09d85448167021c33380fb0166021c32d8277a73e09da07dc5450167021c33380870cca02cc38c808701f6176432d887b06b20f5c010813300ba1ea41b287052a190d962e182e106ca1b5445545d9810e199c8d280fb0166176410f871b07b2021c333865b02a210141eb83d10a7e064c29a88d2958f4de405548f580a6022a07dc651010f03ec04386c7811204ec9e081910a27076476b4341912e228c47a40878a2603ec22d86c70166021c1b08243060b18742a040878a2603ec22d86c7043e02cc38c83d910f6021c1eb871b068204cc4518ac70609021e043917f15bd0d0628980fb09620d0243dc21f016619b61ec820a8c4b514417080d301ae174a289c0b30d8e144c1b0839e8a271b1c33680fb01660f6438c821f0a260d042598089010e2b7a289c6c70cda087c07d80b30e360f6438c8ad10112021c29f86db0a6a2b7c289862510f52b7e910820695a302cc36383d70e36087c0a081330a7e0c1436d8535044e130c43d48f18282033a336c6c715a20e7a1a0c0b307ae1c6c10f8340873f0e7c2a1824304a61872182c66d0609228e2fe866c8d8f195c07d4563828222221a0c3670dba0d04182c35b2b6a0c12203c4070905064e3638563114503ee0c9825501660d8407d87190cd614ee478854083272b7c0c980fb01660f5c1ec87190e36087c09d91a50e2a1b5431b8f2b231614ea584c46715db15fc88846c7a24e3d242499128860b0c145d882a28bb31c6438d85d90a7d064e0c986c68e9311747844007800e09cc118419381f602cc1eb871b043e064c33588c708ba115c3a48367234a2b1c4f746c781f629f4335439f873e0d9a07dc64d01f5158e24c848b1e9503ee05980fb0e36285c13bceff0a8103ee059871b07ae0d641b0821f142e158c0a08b09080a03ec13b802121f109de059871b142e158c10f865515da0f645ae85a9161903ee059871b142e158c1b0814107ae0d645848277043e1954576815107b227ac81c85f5080a113458692650dae10347c180fb0d8e122c8254b0daaca1114008916510d21f345858b4b0b9a2dc2585cb0b07e60fac6a64b0b99b60f9c6774b098bea285c20e86270cee3c8c15a95b3018a552257fc61d0a852bee22f92ed0f5217ec47a4aed86b2141a336c0d30cda026c33c4ae196ba4edc9c485a72c892b7e9eb836695a3087c05983d90276082a563c5d3044f03640638f2b0662089c1514803958e071a182c671060a200c18782a2959f071c9808ac7a482030c8b44ab581b2483253ec255022927366cd8def07c234e247ac87b01b20d6a338c0c5018e1a9a336c0d30ce219b406583988167238405948d58bf622aa182c305066111162228d88897f0a6c0cc4445897e0fcc66e8d4e871f11141c748cf9b423b246fa8ecd2ad2) (ReplayFast.packedGroup 6 0x55c333811b010e079409d81410266087c11e80d302ae033c09d81330236021c1c28181067e087c9b8871b035d079608d8087277a090c1298304830b0d6c06c85d282af046c043821f067e055c099813b028208f4069818503ca1b8413a861c830b046c0438385030209dc0ab8141043e04ec099823d01a61b5c49281850a7d09de0ab8141043e046c043813b026608f4069838503020cfc13d82430c3a09dc370427b810e0cfc1c293710e36096449682778dfa19aa12cc27504f20d6a0abc11b010e0e140c091f3277a1c6c1218253073e055c57d42558d7a16a48b74227806e16f40868570800f001c1c28002836329e41964007800e19340038003030309541d193bd027609541d193bd170229f433085ef00ba196cb1c871b043e115c4f785d3018e022c113403d807a0a4a09bcf831212456489b4007800e194409b824304a6000c08d8bad04f60a7412c80070cfe0cfc10f82a704ee055c57f836102664f14564899b030212fc3459503036219e2153c0030236087c09b824304a6187413d829d04b20c14099823d0c1614fa14ec25304860cfc10f870308e60e6c1cb85fb02c658fc337427b850e04da12cc13704a6090c09d830482af117c97687a911a904de09b800302364ef419f937f043e09640a0813302ad0966001811b277a04cc0a0821f026e08f4069833f000e096401a827503ca1b5c29f866708bd0966001811b277a04cc0a0821f026e08f406980070c3a00dc2ed88aa83031bcc383870910d2459c5aa9463226e0f9c39341378236000c09d93bc800f046c001833f01aa1c1c08d8003026e001c29985410266050410f8bad067e3f1c45180d30e2e02fc4fc818115be16b427f8a7711f1078629985410266050419f93710e36228c7e34007826e000c19f811b043e0784003802b019258fc1439246800f07841298243000e04dc001811b175a10742a0853f0c1609364cd858915c908f6064963f118e05a4ae641e180064dc438d811b277a04cc0a08137067e087c45181af835e09d40f282310dae14fc2e980d703634ecc92341af828204cc45188c70ac6182c57d41378006046c19f8137027647cc1b3871b048615142a086db0a6e3bfc3d4809b0cf5065e8168f2108d106561f394ea830323f40b2962c800f000c19f811b000e0356380827d0bea1b840f2813b23e63bfc38d8a16800f046c00181810486087c1298233175a0cfc06a81950266001c0abcfc71de2034a003d1370de61c24434916710e21d1c4358841000e055c5db40078c124f9c5c78f2d000e2da20cac0d504662eb457f844927821bcc384886b10e221a4420874722ce18245db815713d1035630e8bad067e04ec8f9871b15fe0d040ad927b034e03540f095cd06b5055e0ca81570d8a367a0cacd9d160a2904747418180064dc438d811b277a04cc0a08bad067e087c4518fc70de61c24438874711462e3c89b8f2d29e2456c34584ff0cf219d479191b70011055eab4868d29e22fda0a8c68d29e1046e1d1800281670164401404b867a0f84a2640078996456a001c0070cb6087c0018007023619fc5b983d08007012c003811b0e5e000c20480b28007238404383bb00962d240a88003010e012c003811b077619fc31b815722de2e420abc33d0de217442098b3b1f2258d43f487eb0fce477c0ca819709d221043eb87d122ce57e476c82a50b761be44188ea90c021dfc21a853082a3046c003815107b2143a0a8c08707720eec31a804b800e000c328804b2af2350c9d4931a8097461c001c11b000e19fc5b98003043e021c1dd804a8007046c003821f0cfe2dcc5b8800702361dc4003811b043e19fc5b98b3d043e001c08d867f16e605440ab933500062d942c994c68007087c0438007023619fc0a88b7302ae4cd40d781b10a1e0d74058800282af1b94941415196e62d3208dc21f0302001c08d9655054a021c1dd821f02ae05446cc8d3704f637b20a8c157000e046cb2a82a5043e08f40a88d9b04f634e20a8c21f010e0ee41dd8007023659541528157047a28dc126815104b109ee3ea915884b31b94551928322b10936003808707720eec10f8ab302a316243338150847b37bc6a98cf50dca4a0cafc4157810e0eec0ab80870776087c11e858302a2199c003423d9b8e28dca0894348303060411cc9cd2c8a40820c0c1810b4a2c2a0abc5a50b3e396a08dc8e102350556082882e829754846ee411b810e0eec10f80070772199c32893c929c2046c385886b10ea4edc4848b4104963cb43eb87ef12664d4a08dc11b19ca1ad4a0889e88237268c2c488c2821714fc51c92fc817b1ea429f40b3810e0eec1d9404b9b9e16a45b74007800e087c04383bb0c9a012c0598ecf1bfe351476a8dab0dda5464b1a87e90d161f5c87a874a8167012c10f86a5043e021c003864d29c2012c202866114fa17bc34085d9053a11241dc866d0e1621a43e6916710e2201c6de8df919f635644e38ac313963fbc1f991e5067a16240a583770c36127405e90e48097087c20280070cc2193453e85ef0d02176404382a1051e0a741dd810b2aca012c6d78e031a920cf40ab8c5304f60a943ea83c88097087c04383bb0216559420280070cc2193453e85ef0d021764150828f053a58e41dc811b08ba1d2405981550096055e18c8415082242ac79b90e50fda039c24887471e16)) (q (ReplayFast.packedGroup 6 0xe143bc85a129a60a940f0896b130a431c7e141e18b122aec2be839a82af196c08a8459002e0614224813700061bcc38588750fde21a48b388710e8e201c0f08157052643ac1538ef5053a2fb20f0c1e11c8a555c77a8c35185655f460e41578d8a382c1b383b30d1a055a1b3c5a11b6a374cabe8de0853b2fe4149829d0d5624141dd42938526356214ec29d0d6253b4149831917f10a766c38da522a235aa126c1f903010616b1c811515a60d820c0c0170bde58e408a845708ba1b4c7e386f3026e196c38588710e8e11640c081852abe0e14528839f1c8228042be8e510afa14148ad8c34830b060400b85ef2c72045422b845d0da63f1c22c824d026e000c0c080170bde58e408a845708ba1b4c7e386f30cb61c2c438874708b2294413a94d3054a096c0c290c7121106164ba857d072d060600b85ef2c72045422b845d0da63f1c379865b0e1621c440384590892000c0c08185053a0e7c5288367074616a46bf95e915c50e8e6558c9d19a255f465b436799aa2c3caf48dac853b04dc08a844908b2005c2f7963908ae11743698fc70cb60604379870b10e2201c0f0818510ea1fbc68285a91dea30aa0f0c29d1c01060600b85ef2c72045422b845d0da63f1c37981370cb61c2c43a87ef10d2459c22c8449000607841cf8a5103020d9c1d183a91abe55a470643a98e1621a48b385a916fa55a45a743a3aa3235aa1b3cab718fe352caf48b5e83030d9c38588750fde21a48b38871106a201c0c083a307520ee4a8c8d788773119cab483ab18de2d4455686cf2bcd0ea6a8c8d7a874735341d18fdd157106061b3870b10e2201c43587d707520ee42d48b5703022cca1dcd57d07721ce40c0c33703010ee654b8c7887530e8c1d4957d05262b04af48b6a87532db456195e91ab10d9e385886922ce21c43a383a906ce25d46b095691c350d9e1cb83670a0a16a4a768b9a8753361c5ce8cb52bd22baa1cfc275109d078600b85ef2c72045422b845d0da63f1c37981370cb61c2c434916710e21d1c40384590892000c1cf81e107520ecc1dc83cb07761a840a88d7a8777309cab48bee87731c2c43491cd0766119c2ab8dc4876730946bc8ca50d42372a1d4c13700060ea41d983b907761a842d48b56877355f41dc86a10e71078638588710e8e0f440f08e0f181e054470641e18e1621c43a3897d03c21a345be43d19b7a36c46dd868d03c10f2e5e48ca702a232921ddc5a9163d0ee62d48b20876716a459a957d16650ea670485a92afa2daa1d1cc89190255f4643439f8de61c2c4388747073e304470e8e1b02a236ca1cfc6f30e1621c43a38397073e393460f81511c950e7e58c85a91eaa2e721cdcaeb15063d5456b43979bb2375c4c38dc2870b0e142c0857d15a90e165128aee86cf392cab48d70830355ec1f382a503010d8622e84570be107d61d481f484e709cc2bc85831c4109ce1398e3486bb007c09e81c684ff4f047ba853306062aac0a141f586ba0a8a09bc0170bde04dc08a845708ba58e436981f508b23f1c564868104fe0f548ec8779026a14dc0a08ace84ff04dc00b85ef022a115c22e96390da607d422c8fc7174209fa1aec18323ed09ce2be8e8c83eb193400b85ef022a115cb1c845d0da63f1c22c81370d02196c0fa831304e610ac8bb42738de61c24438874713ea1ac41ae827b135d07d600b83a70bde0454b1c868106c20f5413986810cb617bc08a85d301b23cac06b80c7227609640fa891286c3005c2f7811508ae58e422e86d31f8e196c09b845927120d761ae89f50d1a092a1aec6f30e1221c43a383fd050622e435680291fa50d5e2e291212222446c7a18491117104de09b8016864b3e5c2c48958830b2ee45de8b83173e2e4c2828467021104de1d386810c9a196c08a845d2c72115c36987330e3a3ea42f782590ba6061409b80d7006210641019246826f0e9c12c85d30546031c10182d4802f005c1928f94802f045409b80172c720d5a139c1410681087ea99949e802f005c19286eb0e1621d43f78dc72b9e518a00bc137002e0f5408a85ef0d02193413985d3043e061406c80c701ae534c89d917703ea10ac16a842905450c9619281372c7204541abc5ef035f06bc1a0d05319890cb660e858915110c9609b8681171617bc08a865b00061c1c32682730ba60364063833103f20f1448943058dd62dd2153cd910b4235ea14ecdfd1ba23704abe8dda852735346a58d4f2afa355a00bc681002d09fe5c2857d133509ee285827a84e71a042f7915704fe09cc795427b9c6a141473341379ca6196c08a81370c9a1a0422b85ef0ba609dc79a917d16ce4f1a13bc4f109fa4f1a129d1a50a81090eaca90d5212a438410b87a6847b0ac490a93450d46130a116c4450c56119c60641378c9a196c09b416f832207640b7421f8ba6061406c822d1e5504de08a85ef0d025384385886b0fae174c06c8f2b054a04da0f2c21511ca041a0f0c90510ee53c44ba41af85621ae20afc15f276506067c9874a82af3714a598dc282830ac424241338dd2156208dd21324c6485a06ac5f50819001e375833d2895000e00183a3067e035400340b3838e02cca7b40cf817e022a003c8e1000d021e2828e5e800f046c0678007026619a4a2d9379010e14cc2a0860b0486199c0f041338236021c0678703070a0cfc0c08324819f) (q (ReplayFast.packedGroup 6 0x1f603383a700fa07a413a854103da04f46d441ed8cd20a1c0c093c880fb07643de406780fa09f40f6840100ce0e9c102822903da019c21081ff074e01f413e82a304324cbc77191b90a81086620087bc80fb07b42008067074e081410c807d045346940458053003e05a4771854280fb019c0f6840107fe081406d91ef074e0864335851500fa10841d382a3080207fc1cb8545146600947714219850e019c8f781ff030209520f6c067074e07cc0f6870104fa33c4ab6816883db019c0f98205074e07b48d2808b003e05a413541ed80ce07cc8f781ed065e19aa0f6c733074e3c74102830103da0e5415181690062007c13041ed84f2036c13b866b0a2a222a033d1ef074e02ac03381ab07aa08640f6866b0c2a1c0413e83d1074e42dc1ff840f06da108487082ed04de1e7c3df822901d658cc9284229a16e43841768f430546039418f82b7283a3c64adc41ed874e0cbc3988f030e6207b210cc3a704324cf43354067a3de0b7403384012c15019e1d380ab01d63edc10c866b0d520cbc87080e1232208a4033904285bb47bc05583a71e86019416e866b0d520cbc87080e50452100405591a70412120c07c835684534384207836d21fe0bbc8d382290646120c89087bb0f8244440ea87df285e13941fd91192872448c33990d485bb0e9c380827d07a2086416e90d5238a1a0c06a862f115a0d5a16ec21908020e9c13e90b7081e0db4909879f0f7e492410480ed21c23e1c7db4219874e0b7208fc11f025501a603482188c63022c16a8a5a86ef438c1bb90e321ae4b7484b42f3850614147e9421984320bcc42a46258a7e115c45b461f8db6414c20e422f845e50f230ec2510309158e38185628c270a6c309460b8dfa3baa2f8c65f04a917b63408b8a8bb752c42ea90828b9709645bb835a8b8308bc50a45bf8a0639a22deca6d176d16ee2d393188b6345b43ca4587a2c6033406580c90b96465a117c5331eda23320f6c1ed07aa10b40fd83ff045d15e618190ce8ac70d1caef4559a60a4f9a117c67f01b611ac957822e84830d141204557827a49f42a14419aae2537a113c003044e4f047ba841902850fd61fa83f714a914c61a28275044a50ec34c4527a9723afa113c1ff044e09fa270c6fd097f1b6c36f892c83cf079ca4b449d947236a2242c163117d10661a3810d083111de00f8a390dbe5692239c5052a2911a62f3897088bb307411b8c9c886b499ca4b436986d23afc7398e3e848309048d1442ba97a3b0a20cc27d265d103602d826088130d142df43fd8dca4ad2039d61d00e50d76341948123b2116c36d8141083902a6054835c85bb09f43808cf12ada592a127c09b05b90186054824f010a116c09e806087a300c41a282752b490b7e00182de87971cc4781437b86f618c480d437b8396073c822437781d203947a042df8796518c20482b707520b7c1bd858703ee16945478a9f06ee2ab21bdc40906f60adc16f85a50b3e343c1bb8d7286f70b7c2d28c5b18de10348054377a51621a43e6886b0fae10aa16fc40907960ddc1bd86e5075217fc16f817b12721624090813521822aca1bdc3a903ee0ff21bbc3cb251621a43e6886b0fae102415b837706f634442158d7486f70f441e5840906f61062215c3f30422277c99f437ba51621c43a3886b10262104372840f075206ac2ff868305be05ec2268f9b0a0a241423885e506f61a2c349887f1a0219d216fc35f07520b7c119824f04825064224842a85bf0ea4341835f064e0f547e882df01520ac4539842b883a1c1c2a193790262034c1a486e1016e1c1220cd4c11cc50dde1e583d108120adc6648c61251621a43e6886b0fae1b9463983f3067a0dda206c5b10b4a327a204c3cb043d0ff62ff8a91152a14cc2c4853f02f611dc2248cc6843f3284995821e87a325541d443cb83fe0ea21ddd1711f950ee62f38f6e87674c345e34377abf22cc442283768753000c1d4419f87d653aa03ec93f206e067c34f820500f90ea60d7825a872f00845d941af9b0206060ab89eb000606040d78b930b4639720d7c181035e168c94588750fde0d9c89b95191ae506be945886922ce21ac42086e506ce2d8459683970d062d440d7960f0c010e5e1cb8b2c8303000c0c043a3824e22520c0c25b074606042d485a1121208445d58ba5218e0f9c15287d30d16584214ec5f5112106be86383e713c106060c0932b0b520a74592418187460d9c1ee83a9035e1b942d483e726ee0604a75850f16690ea62d48b2887470d9c89b439f8d1624121cdc2a52af50d9e1b3840f10c62c521cbd32b162d0df62f3949a844f1ccc38193790b863dd49e08455028600c4015810d044e22cc2e08a1c86cf055c4f582a72ac24cac79642a78006096a14ed28b10d63cb43b5825a847b1a0411e429380064c52144c1cf09c1003e023800e849b0df4534423d81b2440a118c5331dd10556274815483c32284a4a41af8b522ce20c0cb130b522f220afc457047a17b20abc64d002d04de49b890f07ce244200bc13702ae196c34081150bde005cab785d2802f045422e9639002e115c36981370e0e055c0c0865b0e6a0a242f7868104b20eb48ec87792afe3b8c0af823082af04542f79639030206bc00b81810e0e17bc32d811508b204dc0c286f30e1621c43a3963908ae1174369824d0d02000c12c8157064a) (ReplayFast.packedGroup 6 0x41aa130d449057619cc85342598aea42ca11ed17d2165089e369839c83eb3ab42d08e6e83d314cc2428f9c836316e40fc80ea834f0c3c8ab8f2a830b09ac4da416b86da05c40b4c14f019f03244b990548193121c0d89545090247a4019816b0705010e65485a5199500be021861d005d010e017865b0cc21934128865f003a0e9c28e80ce805f1984b1c8003008601f4569802e8087197c00e83a70086196c32680c90d020d142f982b329ba09140b481e9019f171406741698b8a3cd48be80cf802e0d0a064c043074e196c32686810bde172c12c835b02b60ffc11e95b503ea29ac44b854480871a042f783a70cb615ac204864d06b500beb1c8661000601f40c28b7f000658e403e864d15a61a042f796390e060e9c0018035004614e4a7d802f071a069c3cb86110086150a017c0230cb658e41b58703074e032401a802f11b20e5421c8278819300dc3699546805f0ffc34085ef074e00d4a7d835b0712069a00ec3a70006080c00e822700f9007610180c900060074015802f03fe58e40a1922b12ce033c333915f08be3bba067c0c903fe58e400e8003040600ac0a1922b013a026c01683ff04c2033c4c0867c819f03341d386a70cae033c14040c98802080c1d3800300fa00ac06481692b9a33c4463440184060e9c113c1ff044d0d0e1a1836922390fee97289ac87771fac20943918a661bec9bc854108ae17dc421416182c20eea195c39b24dd05860b08e190cb6058470c865f138a38747108e1f0722386c945886922ce21c43a3832b1b66176c0ff8e1686570cac71043f584a2055a195cd610722514c1f3953d02c238641c88e1b0d161a3470e874b054a19648638e1e82c30e4470d8e211ac205841ee832b1c390f761f391dc865738846b08161164e199470f41619ac20cdc1c885ff1c42514c70d89d913aa36cc1ee8e1f10ba1c2cab1949910d621c41198c11074e1f5c3a383d307ea387499e816106550fd6850868d0d5a1f4c1fa941487bb358419b83911c36453c11b852518210f4611b928f0f9220cc9f3414d8ed605321c8c65507210eee0018c90872338841ee8e1d07760adc1c8868b13b2275470f86e5282a1f4c828870b05de075443887470d5a0f4452a43dd8d3a0e421e8c3e71ac10eee60880031922193470c8e212932195470f43918caa387c0018c9107223044326932b1c310e6e119815687231a0c32686551c3e05ec380827d01a9033e00e80ce86f7070c1ee43778e164a2c3738e3c86cf574463f425d84ba092401b43598f022f9a1abc06b012a137c92d432f85da16d2059c5410a8a14dc05942218442000c1304323886a420a18fc6cf07361be2179d345047a507216ed1d110c10a1611b8284851708dc30342858006319a13dd057109108962b2855f044909e6143811484ef135c262885e84eb1fc425c426fa47a1fec2aa84e5153a08fa135d1b11295099e4b78482848740147e7817902ea3c12114c0c526ad086653f8a8b157e526456241b18906120406396ae823f15e4240406785da019a055c11f0caa02aa08fc11f036202ac08f807d0dfa199427083d10dfa1c5438b84770a7e08643bc8653087e174c33d80d72766106210cc30302861b4c4bc41b1815613842a0411f823e2b24148827d04ea01f40d88229027a086444442298a8a0866aa283572a064f620d8c2870301047e08f8665015702ac23d411f823e01f4148828b050e082c0d883db015a26220d8c3db11f614742e281b1059a400445c828305e609ea08fc27d0cd61bf4148827500fa047c36f841d0a22394c09e81b10a3a171436d86fd04fa16c410c8b0111720964800871b11f50866a7b87190e2906c62e2851d03622b9c88e41e989e21a9a08fce5304fa19ac37e8541027a04c406982590e2e1c5203ec3a7000a01f410291d5074e001408f807d040a193400b86110a7d069e12889e480fb0014330800504fa01f408fc005023e07fc2f88004823f197c1d380ab0cb60da4744407d850e005a033c8e50b6900161d3807d00ce07fc002811f040a28e40a18031021a0e54210925705465584206411f80ce01f40ff8669023e0a140d3411f874e01f4033827d0cce09e413a81ff000a19a4207821907be10047d88427084202b47d581e9050e47141b38243023e18ec1ac411f823e1f9210cc3a703fe00143998f1d04ea103433481a786ce0952002c5410a8a1b5c29b845b07a2001203ec3a700ce01f40d3820524ad069e148807c810b02144d3827501b708142a0407d80ce195c03e80db074e08142a08421074e29aa08fca99150d036e145807d80ce19a41d3811f0cce0a8c119807d08020ffc24382050a82069c012938703f6070406d85c509aa0dec10c8343071e32b437993531cfa29b48338da284333d1485c90e31f720bb4072808f2c0d069e11981a6840b1b5c25f41a787be469c10481a7261203e49e485c50de61c2c4358841040a438c88e912520f2531c3558952840b0e3c10293e71cf908161dd85bc83db4cac530411f80fa0e441c482750802019c33483a7023e07b405681e883db103c791840d03da04f4098841d025507b610480f90b8a0ddc0c08342823f01f420d8391071209d420083ff00ce047c13a83a70a8216c420e927d0a89047e8d3851b023d07a61438fd0823f3ec41438267034e107408f407d874e01f4abf8a0d0729)))) (q (q (ReplayFast.packedGroup 6 0x3f9c7de92270e06021404c853310e6493204cc00b216a00f47928ec1216e05e47f38fbd244e1c0c042802502e207640868099038617842ee853310e615b44d0840b0215026610380712305021601e8f25216e05e47f38ec11f7a002c85a9181049900f600590b502e200f47f384b32c8501560a18051822614fa01ec00b216a05c48bf83708017021400580b102e20094042809900a2081c07780b501721ccc207800b0b72015485882b705520b6416b90a9255600f2028c085001616e402840ef810a002c058802502e2002c042809903e616e479280e70e66103c02a90b109b201ac16c82a9210a0b3c16b80ee8133021402a90b100d6002c0b880250412082c0e481d703ba076c207906b217242b404880990f364b8c15b8f89215102660128171010a0824028c1d92056002c792817300a1021600581c11fce021404c40efa15248448534085801607047f38085205605d485b40ed81de1092042c00b03824f0404240a380d6009416a829b215e421421880491efe1ff43fa87750e76114c11a812c810b002c0b880eb03b2070404b808502d90156005817100aa03ac25280ad0a890156005809900a302b47f3401380aa07043a680712365002e0058013215e05c40128ec105aa3c92005c00b02e207640b682051419002e0ec8013215e05c4012800b02ce0b8400f8fe700a242dc0bc8f25094a022a028cfa303b205c400582e11fce0104ad6906b035a01440b3802b01ba007c2a380e309fe0094858806b014642cc9c9848701163d1a051c1d902e20b847f380412b5a41ac0d6816701fa00c407690ad039a401c85382ff014503b60ec81670056108455a85228017004c857800b1fce05c401282d5013303b4792400b8ac6151c0ec8051002642bc7d18171004a017416a81cf022e026404d809d20d6429c859800b0356081c0a18421067e2272005cf250072038c27f940700161d7c85d9259017642c47a387e2839f3c9401c805d0a8e13fc21e843f087610e47d690b321623d1cb1591b2822f01740ec9229044d03de2a3942b087242cc9c990b0814f027402e812a80a3004c8578171004a0b5400990af00a2000c7d180e31e4a0a8c01c967f00be18443a8875d216e3b040bc8fe71f7a489c8d9853d0e0606ac2a9829280a305c401282d5007f3c94011c49b216d004e7d180e302e200942668013090e122424b90b11e4a0a6c045829f210a008c85482bf014e20f43b190bb0f820bc4b4640139f461334022805101ee00fc009809d216610cc22840139e4a133402280dd002640743a8875d0b4e3f2201fc0511e4a3e8c3fc803e81ef014479290a91f460e0c266875f101e20644258a47057642ec85386732c0642ca028cfa3039e008c0289085099a045c14f90a9014e1d9440d8a47217620f407b41cf9f4605c4012808b022f12ac07bd0b7084642c206ec4dd09b642ec42690b8818b13343b740c38a7e4de410294fe8147023c15a8673056e42ec05182fd24b900fe3ac8f76804b009406380c3018a146c07b8fa32152037401f875f01860314063851b1f4603cc79280f9216a4e1465790af20e242ca01fc03f1fce030c06280c70a363e8c0798f25061e1d4c7bc80ed82f242da01fc03f21724e1c83581cf004a03b411180c3018a031c28d8fa3011e03cc792803901ee42a407c90b5007e42e426d830f1eee13043a882f105d61d7485d90a7056a19cc15b8caf216503b606180c5018e146c7d1808f01e63c9401c80f7215203e485a803f2172136c18790851eee130415f875105e20bac3ae90bb214e32bc33990b2807f00fca9d40dd856e0afc15d9085214e088c15a403f81f242d42a380dd215e00fc0798f252c2a1d3c3fd923d1efe42c42b3902b01da0bd4856906b2c2e0d0a01fc0f30a8e037485780f9216a3c9408b90b1007e171a08bc5671d81037607c90b501ba137426c82792175037685b80dd004a07ec79281171d8205e41c592271fcd07ee01286d90dbe02fc02981fb0ae610e4369920683f700941c59206822f037479280ed8a8e009418780c70186031428d8fa31ef21d3c91e80ed20560bd4835920b03f644fa076c0250716045c9af82012a9503762a3830f01f242d406380c5017e42b40768fa301e617ac79290a905de42dc06e81cd03a241ac815856721620dac7bc874f0ff60f3c3f1842f16ce42ca1b5c17906874e1c7f340dd9e4a00e4047830f01ba28aa012c36b01e63c9485b834301f242d40618389215e0e740b88ec102f2108c7f390b10ace00921cec389215e0ffc05f80c7068603142f590a901e63c9485b830f01f242d47bc94490e9e1d6415d87f11036429c94d90bb0ce63e04859438987fe02fc0638343018a17ac85480f31e4a0c3c1ce9449056e0afc15d9085214e017c1c4439d87fe02fc0638343018a17ac0798f25216e03e485a80c302e23b040bc8fe7004a04342b485670ac24adc45e839d21610ffe07c84cf21690e768549085007a4a8c05343958a8e1f8a1a1c0f9216a42e41a185d7216d0d0e85c80ed1f4603cc1ca834321650e560798f25007203e485a84db061e407407c90b5018e133483890ae871b152c85b43898c22088201ecf25007a42121c1c7531eed0dae0768fa286873c9401c80f9216a136cb09830f81f242d485b849b01e63c92159c4c704b10a0611090a684f302ec858426b83c6) (ReplayFast.packedGroup 6 0x2caa990a8814f121c8cc809980264f02039c575216101960098fe70202002c8be90af00a326fca7c93fc809f3e8c15b92f6803710e4251847d09f242e426a80d7233242ccaa290b51e4a039c0098fe7007617440058025216e126c03d81610eb2153440d902b0c6618a4286801b098e07e40534039ac2a4ac413b401380ca004c04c902a8027004c0328050802702b48588065215e42dc0098495216a4de429f85352d0d004e03290af0072004c01280df2172177485a80af009e3c9406e8072809f013c0c480030285037e9c3906b216e004c2e8800b0a9a209c90740ad80ca42bc85b803900261744005848b0a7e044c056902b0a9e4ffc411923d04de0bd413590b8815b019404cd3791f79019685b80390026002c03290b1013242d49cb8fa3015a42cc06f8f25007a152c07b40df813242d425791a4815b02648be90b48133019485890b7091e136401c80130ba2009404c843b21664e547d180e3098e03742868f251032037c92c8394813342c404c80df1e4a42dc24780ac81bf42c485b848f01fa02c62588160813314f485890b7091e004c2e8800b0a8e162c41187fb0fc642cc5b38ee880cb017485b80390026174400580250872019479284a5011605fc815811701be42d4058858b104607c491e810f0131019603290b501bf12842e484ed00ba009478b86470a4101960328fa30566037600590b709363de43ac881b01be004c2e8850d09ba135c85d90b3013a098406e90a880cb00949778039807207047d14045892642da01cc10d1e4a00e402290af00ba06ac009800b036e07bc0ff906b020a40ac9138fbd0a8e019485a81cf007e03bc26390b3013a51b40f4403f807e42d2032c1f901be01942e8800b0bba45f485c90b7216600f4144859b21620ba445784ed0a31041600581cb020a177485c90b7241e1dec3c594930b3608f2082c10503963c9406f8065011e002c85a813b247a04b40a984d909ae151c85890b30946466209dd0b51e4a002c3a780231ef104b60e5800b247a1e24405923525c20ba41f8836d080642b2086c045215e004c01281f905a9030e85d82f121510116009804501c6037c85a8f25009e07e441b4045a16e11240d5804520560434792817f01850436009800b1f821e4485a90b309d617749138fbd0e06569c2ba856c808b04342a790b1036e41ac08281cb008a06ac26880a50eb61e240ce85750b2e42ca086c013008a06ac09688010ec2043405290b109920962096c00b23420bd40db906a821b267c4df90b501ef177485c40ef9ef2037c9b140b98ff648f4236801502a502be01284cd00e74bbc7d140138242002c05790b5216e03bc00990b100e640ac05880f71e4a039c05c8439021a2b3409d8135192a2de408b858b1046207491e875505ea3de4a9690270369045e2a3854d08fa13e485c410d802642c405c8439015e42d407b8f2501ce42dc0778073205602c400580250bae42e427c81dd08fa151c0b3906b05ea46843aa8f792a5a3e8c8428097038208947028208817303dc79280af216a42dc0778013216201cc81580b1001642bcb0a874f247a02e40b98547035902e600596150eb2206c3aa881d0b1609dc2a380b881ef03bc8d240b1893602c2053d3951f4501ce07790b7015e42d40128073092a126c8578f250a7a05fc3184073a16e02bc85a80ef002642c48d590b90bae002c566813502fe029c79280732331029e85990b91c464e3c5264073a16e02bc85a849b002642c4077800b0ace42e42eb817d1599004e07790b7015e42d40058025091e045c2a385330392043409685d7217246940ee801302fa489c2b48f251f4622a41048073007200f40d5813d215e03dc85986d3014d072608b8547015e42d4077902b0162002c7fa91a1035b0bd49c3906a82cf06dc48c412d822e151c85b80af216a123c077800b159a162c0bf881d1fea3c9208bd0b7015e42d424780ef025a0582077d0b7015e42d424380ef022e42bc0d690b1096a03f403981671f4503f62a780fd02fe40aa0d6c00b09563c94b0a8759103605cc13b825882cf045c85780ef090e42dc05790b50016059c85884ab1e4a58543aa881d0b1605ce2eb90b909f2464a0b3c117215e121c85b80af216a002c2308f7f096a200440e858b0bae42e40c481dd0382582a08bc0ef090e42dc05790b508aa12c42518f25216202b608b80ad1f45045e08b812d8a9e3ef48154117801604b2077d0b7001600942a38533022e42c40b391d9027a04c49bc82d508aa3c940568fa3007a42cc04e80ee82cf02bc08b90b10a8e121c85b90b5001600949778fa300e642bc22a84b11e4a04b67fa803d103a42cc2c585d716ce42e2039cf7f008a1334039411789464de207ec54b0a9e42e4666902a81df130c5b380d7117e0b842b740b9a33242ca057c025015e42bc05c93312b1642e485890b70916152c1188160817302bc85780b9216610cc0058025090e42dc077813b026a4bbc7d18045099211443f987f90ff61d647bc8f2509523dec85891eb205503be05793790016171457390b8817313ac05795a70a7d02be25680ae816b588c2c740af804a3d5c85890b700ba002ca8182290a3a562c45390b92166152c99680af1f4600f4058d1a51e4900f6249803c81330bd483540858926153c01ed6211ef1002e00590b5007a3c9485b8ec102f2)) (q (ReplayFast.packedGroup 6 0x42cc00f90b1007a1f8c400881d002a1744005858b216d00f60008487015a3d1a00ac03d035600547d181b9038a42d4000804901ce03a479290a90e8603b410740498002002c0098fe700a242cc00f90b10fc620143ac959b1e4a060c01e81ab002a3e8c0dc906b020242d404a80a2807b007c00090b100a242cc0098fe7001600f485a804923223c947a3803b01ce013a024c03d216a007c00090b100a242cc2e880490b723e8c07184c72312121c0564049807a42d402890b32162137c7928f4700b100f600f800121620144859800b0092174485b803d009a060c79284930c5a1f8a026c1d900264f040b6403d807a0264035403d8092177485c90b7003e000485880512166002c01281831e4a00f42498fa300ae02d2024c01f0002014485990b1001600948c88f25216e00f42498fa30fc6200440e858f00ae060200fd0b10a8e42dc2a590b9003e465485a401fa16242dc000801f00be4644792849300263f9c01d854700a242cc005804901ce42bc03d87510eba01e49f9906b1196013203cd0b1216e000400f805f23223c94249800b00263f9c01d80e700f61d443ae8049215e00940ec820902b6013400081d900a242cc0098fe71196068c835405fa16242dc2a590b9003e151c00081d900a242cc26f85d10bba42d4247805900be3c92035c205015d016602890b300263f9c005803b01ce00e403d90af0eb2206c28684c7009b3d6c7d1401f80f23c940d58547000242c485b854b2172013400f92a903f200040ec80852b6e3e8c85a8059009242ba026d0b1216e152c85c80791e4a151c00081d90026013485890b7092602bc000811900263f9c01d81ab03b2014485990b1086e01ac04a800b010a3e8c04b81b92b6e41ac85a810101ce012403d90af0e9e10f439b8213006d021600081d92b6e0052026c1f9009901e62a3800103b2017e0098183009b036c0b64001a16240ac4e4800100a242cc858843709be01343bd880d0975013602890b3216240ac000843709be01340098fe701fe01ac04a800b2c520bd4b0b836d20d642b414d9085008e12ec407873d042e4a34853404da05642c402890b300263f9c0058f250076013402f80850fc5017e7928045808a42c2026d02b139242c2024c0512166002cb0a874f0fe23e02000c0131fce40ac07f8051216642c426f800b000242d403c90af09923e8c0268f2512ee017c85c81dd0bba01242a395b6809301249a68085900220148d08759113256a2026c0131fce03fc02890b309be002c02685b908c606ac83590b70396122c2a793fd01721dca03cd02b000242d48588025014e3e8c0428f25095e02c485c81d3013e038403c40b18bba562a04fc0851e4a42dc2a784af00263f9c07f80512166137c035809500160094ad487ff0efa0a7c04f90a90a423fc427890ba810b0144859800b010a42da053d02b000242d402890b32162137c0098fe700164e5c0dc906b0396029c85480b11e4a00ec07290b70926153c03d80b90e9d02c69cb81c5095e06c4996851c814f4e5c0e280591e72109435f91850a3a53f425781908003004c7f380ff00a242cc858843700d602540058025098e13147d190af00b23d6c97b8463035641ac0e580a701d242a416482d3216e429c842854f0002085c99940a78396004c7f380ff2162014485980a70ef61df43c58357033a0ba42cd90b903ba146c27e90bb05e20bdc85482c9214d029e0e580131fce42c400589c92b51027e36186b7018501ce009953080cb004c2a2405f847e15543c18805269901462ba809f1f46017c0268025246e035c85c90b72162152c02f80131fce01cc8358101001606ac02890af013245f485a80a70161017e06b90b900e641ac04f8fa3216e12dc792805f018a039485a90a90aea4b6c8588493016a06ac03240b58a96002c9cb8181215e02d44df40d7a4d202be009854080e7027c7d1802501ae42e403981ab03c6007c91b4073815e42d485b80d7217213d483890af00263f9c00581a9205603fc9fe87730ff6267c03940d7813e3e8c0dc809f1f4612dc05790b50b72031679280e700bd02be04f8fa3037203c2056c013004a07640c1808b003e014cad8409f8026027c8be8544813f004c7f381b3002901e614f90a880bf42dc85980131fce3c9401d800b00be42d424d807b0e9e1d543fd881d013e41c403c409f8bae42cc00584f32162152c2c5405f80263f9c792803b00160094275805f0a3e121c03d874f0ff612b485b8079a15e26fc039405f8ba242dc0098fe71e4a00ec00580790e9e1d543fd881d22fa42bc24c89bf0b1642c42a38306809f588403d403f9e4a00fc842800b004a1aa436186b7215242ec07282f12c1a1d5c3e09243009e0c8201fc61100be004c256939f0042269a00ac0ad2152027c79280c5002a017c0058611007e214c15b82bb050102b614a8015802a027e0098fe701ae03fc81580c5004a060c16a4015802a3c940058816802b02b479280131fce035c07f902b020241ac0ef8015216a038c020809f0016009415e861900f21d3c3a887fb0eba501c85980af09e613d485890b9071a0f3a06bd0b5099e42d407180131fce010400584bc814f123c05390b0818b42d485780c5092a42da062d0b5215e002c0098fe71f921d7c3bb80e327fa005406240af890e00940538f470d86487a056cf25210a) (q (ReplayFast.packedGroup 6 0xed4087c2031941021e039872d25f6000c65a407380e6043a03ac66912b901ce332807500e60414396865525f619a432f954503363a442338aed160e021c1018eb7243a451c532918d0b7e450a043c72d25f63a442bb82031d6d01d6224807301e247bc03a8665010e53345f2408780e601d48f78665020a179c2ff844901e2021c119860510921f2c1a98ce6810f0c9c39683d30cd21c5436b865523de0084129830c80eb0cd408285e7089203c4942835080e70414078810f08920454039827b292d01ce39692fb022e197c03983631cf607fc2d18b9880e71cb497d810f010e045c334865f0d5201cc32a954500ea04142db846715da2bca08bc117020a01d484188850e8e1a34354872d25f619a432f8073120a392208bc10500ea420c441883b10420454346810f0d521cb438a86e30caa4bec334865f2a8a01cc0d2846704c60eac366855d254a44549a39112822b19a403a810f0892041408a8117064603dc0c341178e5a4bec32a810f2a8a021c08291ef00f2197c5528b091a3d045632f8075021e1124082872d0caa4bec8f78114810f021c03a810f08920414396865525f647bc334865f0406045608a85e7292e0c8c0c3883f105a0eac2ea9010822b022c68f91bf1a61021e39687150dae19a4129865f0cd201d408780870e5a4bec10186552a8a0414346831308921aa428e86af10b22b6c420949700e5021e396810f0cbe19a4101810500ea1a3422487150dc604541ef8723110221046709497010e066a08ac72d25f647bc087865f0cd24bb40b781f704060cd403a810501e21c5436a8655081e10b41808f1d04be3ef42e2811504660a1c2ac83631d15045634686a90546455c0d38b5507e642647dd90d923fa439a03ac66900ea043c08280f10caa1cb497d91ef2a8a045408b8119025a3a345848b02825b47bc39692fb0caa03c43548075021e551408a811702320414285812d15de1614744412d88ce15dc888411982c2190c71a814f0af6410c81c8ffe822f07dc9c4811584061cb438a86d70696197c089c1ff146501d632f872d25f647bc691810f0892041469e85e70c02211c40486691a1601d469c8577132d01d608291ef1a7a179c08784490e5a180441f882d0e2a1b8c97d8d230cd2342c233862304c6211c4048113020a1cb497d91ef1a46119c03a8203093e15fc5534113a3de34f40898233046e0a8c1938be8822747bc0828d3d0bce03c44b88cea821f1cb477b4105820a1954125410584061cb438a86d703fe04141a586690cbe28ca082c0030caa041432f80e1090e1cb438a86d703fe080c519410d800632ca082c669193103f62bb912081ef16b427f93c681e30484396853a81df197c63140ed8e020352073c5370a6a09740ab40e5a35a5702071c2331942558cae040e18006328206fc29902290376299884281b74a3cae040d78ed61fa477a40ab8e0e19a41d7865f015501be1ed806e818b000c1e240c38dd63bf205cc44d08e502d6035904e816319944ae40af88ce450a050c65d26f202841c840a987b602a2056c3b10b0d029e0e59492814717d41cc40a188b2326a04fc683028102662fa88a2812f0f9c18f408b833601e432f8965005e055c128864d0cb625741bb886b0f8a02146b78d4b17da0c64027864d1ad102161cd928e80ff055c1658257048a194a03dc65b12b901e60cd8d0b19fe197c684928b10e21d1c32d895d0c9a341c34687d3214207544b6896902ae013ca58823304a20bbc28485012ac62f643b694f1233d01ce5bd807313a636e2039cd6711ba257471d83e700e6305c18c929d070e1fac346886d1c6e4a2c32a8e3880e738ec1f3895d056e01cc71c80030fa6325c3499563218e486c8604073a4322dea035c5e70d1a22044418885108220ec3a394970756122435640658dea1a341f5953e80bf1c2c43588710f661d1c02dd155014253c202cc5330939015e06c84c280ab0f6c1b2401b8a66055c9e0853f025e006a028c6e90e1221c441a880710d621042f384671ede45443028f8526e6127a027c68d282900960128be6809b08cc0c0404995ae2ae454f947915c5011696593e8807f1a341be94ef0d5900f639491ae807711649e5805b00a900e687f90fb09263cea012c2851a75008e0ea83f8803f40e4a7f81a08037115c5bf40158b6e377a009c6e7171a1882005c4a32a890006005800100e6128c857400b8016006c00993cc80170004005847d088602ba005c01b215e0054792800100a242cc00584ed09f242d485c84972c2a00e40b0874f0b5e09d200dc0131fce0054792803b0002002c0128439003e151c446954508fa52a485a80d909aa13e485d90b9216e006c24d85d700b2591c56686a90d5607dc85483310c9a24e200fc023007a007c85a80512166000405d90bb09c60054792800b216e126c01f90b90bae2b348ed8058807f008c00080132cd1008e00f90b5002a3c940118160807b007c000801500264f0400d401f802a000401284ed007e148200ad0b7000201942528439004a014c04581832056045c0098fe701fe01448598015216a135c04a800b01760a6c14f90bb210a42a417880e90d561ffc93681d303a2429c85c90ad09f218f200ac001002601949e0888c8003004c0008015003e060c992401f9e4a01140098fe70076007c02890b32162002c03f401580a2) (ReplayFast.packedGroup 6 0x45a0a9c0b70e5601244718091012a167402c88de822f1f7408b41438092169c2cf88e28283000c4b1413b80062322097c665016d045e02480bd0122024c46883cd11ad029e2d489b68093012451d80a70093045c0244115811e024c08a40499e360122095c04b0a81045e90c80bd000619a408b8941128a240c4a4812b0cca256a095c08f01261414161831927aa1ac208bc11721e604ac097860d26f104be095812d8e563c52095c117025e43cc0958991131a04b43da87b710721fb477a89a90d0a282432789a51552280a096c08f01263c044d282c30cb626a208bc1f9022e0dec9e04117822e04bc095812d133215fc4c8412f8122025448d890d1e0e1f74414891f0b3a24d2096c12b0caa26444cc8091011e280c20384671f7e06fc83f412b8122023c0498f0704561f6c11b87b702320b0c32f89c08233199432f8a5e822f023c04988a51126227c78387db0f6e3c0416188b50cb622ea08ac2c32a563bd205ec073016f28ec053c5a1141d01569dc8f06809328b42d089f6803f24fc04d4007803e16942ff870705be01241d4809f07b6567c025853f089206ec34194bf2b821c2c435887510821f5c3f786090466001c6f593031a65001e00f85ff000e1c1c16f80490752027c1ed959f009614fc01092ed10ba52fc385886b10823e6c2f280b7017a1b82024c01f02260b7c0038049180e2f7c60a86eb089a1c2c0dd886b10d21f5c3e68a9b2b8101262d2801f82260b7c00f8007181e2f6c6118583180646a45f7401f800e17fc383885d07520b7c1ed959f009628e41d48707000e0b7c2ff809f07b6567c025853f0892007c2c1802125da1a0c3d480d30cea19ec34582a500aa23b41dc8dd1009235e45188d1480930ea403782df0e0e012202acdc31ae228c4686404b8a6e14d401a80a9006d007e0dd82df07521c1c03780491cc1001e16f8dc7022a007c1c980070b4a007c08a83a905be044c3838c2f14361a0c8bc835d018a1e8c650821100923a1a00fc007022657042d28f95003e31ec1d482df0e0e0f6c34191792b3e0d7406287a31942084457e80498ca21cd200fc581029e012a003c3a9022a0b7c0898707009201540038cdb132a2fbc1ae80c5003e2b2c5564007a63621a43e6886b0bce1b9c1d481ab0226001c001821118b5001e3eb83e122b2407cafb877f000e485c295878f014d012608a83a90226012402ace4713da343460f8d7106ba0f8480c8ad68093044c374870b10d621a43eb87cd00922f6c54d8bee80931c1c16f83a900aa1ba4385886922ce04541d482df022619446128d791a2a3984502835d1286012208ac1150752044c01c91e726f238ac9e08449024206ec6268be321222f3a08ac2df0752044c01c93791c5611240dd8c088227000c0f6800329323282072d5ef0a8902760728ca08137026c04e80cb019a3b7a051c50f0d060174098809901463cc446340a380ba00d43bc409fa78200b40188533244e4de402288db013e00c49e0922726f200b402280390ade3d848d2820b03162b6c4c7409f8cd60f1c2ef404588724fa201cc5330a82028c1e38031005a476c050813f0a66155c8d2853f02261a0c0988099007201141af8035068219aa022c13f0a6614fc09880310a0e027c1a4403980720fd433586ff008900e620280c50d06559408a8643007201d42ec4115880a5594913863e822714cc29f83c7005a476c0518557234a04fc09880a10062196c1e58f03018a0f1c171868701a621749f4843b087219d435d8ada81434de48ed93c100621bec03991e7005a016439594d7008a192405040a3836e4f0204fc5fd013d01661e3802d29063c52016c059006219a4051802d05be095202cc6690062028c01682df00b23992016c0a326f2116c22a83c70a66044c2a081311ed600b2089d37908b2044c9c540a381460454089c059022504560518669022a01661e385df27824de422d8455026200b60168058822b0ea412a4113a6f211644f540a3a6f21164089811527164de422c8003078e0b8c22a80598146016208ac669022639949bc845900060f1c17183a9006a0162089c669078e0d9201ac03501471a0c2fe8112805b1a0c016809b0196028c0194113856200ca05ec003069100ae0158142806314cc0188345068e3dd405e800300621b741a2834727823dd434187030a6619d433d809b055e00dc9bc84392b9229642b9814309fa059428c86830dba49fc33a40338cee13dc33d4031a7821c0c0018fc70bfa17ec01980310d060ca47ba809880630f1c299895f116e04ac09e8030806714cc098802b0a7d00c6341895f060622f41738142805700ac0b1870309464052015c02b000609fc32692ec805700c40158033116d043e37f8e2480a7151402989a6820b128c9a040f783c24c4a039c3bf00e5021e04380dc81df2284a4b4087860611fcad08533076d01d62fa862f0aea19d2039c665000601cc8f7808701de01d403991ef010e31a4082872d25f63174650866918b2119c01f80f7111d021e0398087152601cc08740f1a28e47a48a640878cd2021c0398ca10bfe05c439687150dae044a043c66902e201cc08280f10e5a195497d91ef0cbe32c4043819a819305c4043c14f019101d60018115010e01cc08280f10caa1cb497d91ef18ca2a4c0a780750193119c2bf80c920aa40e4806411580e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3443c4063814e028c397800300c611740188f031ade05841d18b8280c719fc9e280a3014e08dc00e80b70e5e06040378063164e3002053c65106ee21a48b3801d0006326463f81bb08924de40b08c93193a284463640a39276000c0538651014502de32882330006028c49d80a782e21c1c0018c9d178e55840188c7f12d60d9c7ef40a3a65623ca015cf750055005600a8df68143187c3128540812b4954700409395e2169456c408f8caa32f2046c57f1e1e3d740a784671a5101665a985a91ae501565d185a91ca9014664f85a9165d006e0288eb5003619a4716405180aa0144620805926563aaa02cc01b1c5a11641b8839b003638b41aa87cb10ea1c2c373864b1d5d014602c801b1c5a291449d823303020184014c0351b51006e0478eb50036197c755401b811e3ad432a801b011e3ad40148d2f22c63a940018cc300a21124a40809480373abc014808f1d6a0f0c001801b011a024c7418f53014258ea04ac5a71755024e243854708ce4444048c00b139d023e0478eb3083e023c759801b0e1e21ac420865b1d562aa472e408f8052023c1b68003198602443268eab00a2113472e409180361c3c43887470122379c0498c4122b6141472e409387ea1aa438384870cd5023e0018cc30e0e00a4697808f24de0e6c75540918052080ca31405987ea3aaa014c09100b23ad4001801b1efa1c3443587c5198600a4755815704664a3c6ca4029801a000c6618af90126048c09480591d6a006c7be870d10d6210451f8e5d12762aa42268f69046a3abc39e865110a23acc28280291dca042417884e70d35024e02c8eb50006006c7be870d10d621046618fe123f608cc36781571d563e6c72e40598122016432a954d1d063abc2338af9003605a469740598006330c32f8eab01261cac7f286551a5e3abc19a897b00b23102049cea500e6379c3328eb30a164b3c18c8c4100724e22048d4611d49006e0488eab00362be42c4809280370244755801b0127197c75a401b81223aac522857d00363a0a048c4870bfe024457c85890b0a15fc75a8ea5025a3a0a048c093012234ba049ca45012a3ad48b18ea50aee024a04aca450afa024e1178e8281230db404780031986195475785e70122525c224853f0a8a14a4090909e81233abc41f88490f96183a046ccc306da023c620823726261f2441993e70119023e75a800703f20ea2028c00d090e05c451f8d2f011e3ad49958c4100623a0c7c6857d00a20b1c757886b10e221043a3868308e218047b48235047619441d6827d0d9e3acc076800123f21a2c13686ad00521e743d0850b0e7604942d5408f890e291465c916307621ca42e08ea51d663a0c28585771d11023632a8eae80ab000c6614037800600da024c12101650036048808f0092003443580550e161b9c50185f50dd21b2c945808d144e055c119878d022205644b14091811e0124006886b2516299c9958140811f0124006886b251624d4024800d10d6015438586e9251600c4513405580aa262c024800d10d6432202ac00d10d64a2c024400d80aa1f5c00680910126000c49e83cd12c501563eb8f0700920d2c02a890d011e24ec1fa80b6811f1f5c783899300aa2434024834b1026023404a808f0466055c0c080b700960f6c29f84490376134c50186512b8226a4282899108aa028c2a0405586961f5c3d98049011e024c7808111073602da006c049001a1c2c02486e50282015402486e51361015602486e50dd201545d78a26801b029c00680bd00920b7c08a9561149216944fe411580920fd405e4111811e024c16240bd817a241c43587d7012624d4afc890c817b044400180bc822321ac3d98093011e0b1411987d71e0e012416f8157134902f602482df10d61ecc047809312ae36dc0ab8048801b012405380bd001a0074089400d90d6029c05e87d7022a21ac3eb800d1e0e5584ae0400d90d6210405e800d2ac2254201bc031000900360468091012a023c1d283a1067e23ac006824704664f9c3018a030bca1c04370803720ea3ecc0de9260806f1c040888447006d04562ff8091011e024c4868f0712060e941d088eb001a08847d3906f1fe606f490440bd90d600bc3eb8003016f3c444ab40a78092029c435928b13a1029e3eb80030285012605e80b7014e012205bc117022a02dc0018902816f045408b8049016e169c49140b7822a045c05b812f125502de08a8049022e02dc048808f0232224c09381b50f264724531954d120d046608a8117016e458c48386690caa24d432f891514060fac05a8926822b012405b808f0126045408c82c30f7221842d386551406054452b41198092045405b85a70cca293a08ac0b70276045408c815302b6553444d415b816e023c09d8093022a046416181530caa280c3d8916706ea23020a9c08f01260b0c3dc886122c6195432f8a0329e21a344c5815b14cd04660a9811902b7023c04992f282a7054c332898282a719948b188ba822b04ec02480b7011e024c093811520fa046209dc003016e199408a895a8093012409d804902b6054c47b415b8092023c05e88d7022e231404982c30f6249cc78388d082a7045c02488c5016e023c049865b0c9e23bc5018f01046e179c77987b4822f012408b8a430b4623fa0a1c9411e0e263208bc1170b4616a44f841178092050c47481531052) (ReplayFast.packedGroup 6 0x5340ad872b090e000c0b88655010e3ef408f808daa9a1cac046801b28e6346c694857f08ce1c44888408d824e1c5433282a10cbe032400d94731a3634a4695808d1366125c01f40c99a4e39ec0648ea6810f1bec7f2808682bf016489b415b82b655340a6415b8cca000c62f8059190a32fc32f8655197632f400d806b80d60dd20acc65f15e5054e2d48e5882a319a4017405980a201cc12a801b030208ccab1805880a3000c028414d922e0dfa097c32b168501561d48054823739ec32c8e7e81eb143c75840b18a1e3642045c003199d01ee1d489ea808f1b943e990c12ac61d1434980470572494a031c495005d010637783f30f0d00be017804112c100be32a802e8083278c03d8063008200bc0018bc70cca25748e58c7f06ce477203dc02f0cca01ec045895d185a220442087c5235a048401785450cbe1124a4b819a8117018c5f6897f129e4864017407b80f602c44ae407b80c600bc03d8bd91056018c03d83dd17d901ee03d806f167e3e84017407b805e1cb4395894f07ba251a031c07b01622574031802f011625ec11b8333066e336437e83af032d01ee00180b112ba1a3403186ed005e3164636807923de31fa03cc31928a9018e03d80790336000c017950b00c502c6332802e80f700bc03280b080f3197c017406380e631fa020c68300c600bc0018c6d178e3274332804100c6000c63f83e7005e257418c84110fce459cab486551931018e03186810335018e01780b10d06018c60e804101ae3702031c04100c636c401780b100c61a0c607814d00c61a3401786551c19018e01780b100c61694341802f00f20ebc32a807b01ea0406346814c81eb00bc3058e3080f700bc3058c1480f31a0c6098319046e279c99b8cd880c71a0c0208717005e300411b86551f4236ec315902c808301cc017c965005e066c020800300c6044c494893b046601e439a818100de209203cd4f302f60e9c0cd895d000601b44358929127608cc11a81130fae1f141b680130302253c07a81ab235a09f4000811b04da4cfc9d0879d07ee04043c5819d0b763e92031c965005e05ec00e89e312ca018c6d885a11b69018e5938d5f0b42358a020c02f12ca05ec4cd8965005e1944031807900da21ac3e28003008224e4090809c8083000c0cd8965178e3064108804080c7066c03181f90c8501e6036886b0006066c089876b00c62a4c0fc8b36805f2594001807902a201ec03688710e8e21ac3d9812f02ae08cc02d802e82a301e41b685ff0116259400183f5178d00be0178c7e80f3196c001896512ba054c03c86eb02a2055c119805e80f317fc03c415392ca000c2ff807902a621ac3e2815902ae08cc986892882b317fc03c815704664c3463f8c8f0bda2caa0a9c965000617fc864807882a325942ff800300f21bac38585ff000601e443587c502a208cc12883b282a3055c4b2414384ae055a0a0cec92aaa36ac627846882771a043094111ab823b64742410da7822ba2073c003143d036e06d8ca080f301e462c40a587d64aea00bc10d002e3a3c6198237014a375c0738e9506323a5c4f38d8481cf199400b8e8f186607d4001932b1965005e32f8016814b01cc0fa80171d1e0b7c537801d1d0d005e0fa800319660cac690806d10d61f1400b928f1b09005e119801680271a342f3836d00da004c850804f26a61f4c438832f106a1d1c3cf83ab29621364074811080db000c03680a525161c2c37486e70cae3a5a036c0a525161c2c3748cb700da30d40738e930e1e0e1413981f9035d039e38586e725161ba40528e971452057c073853e80db0294036928b0e161ba474c932b1d2604be0118156814b4de422493c1024200c438586cb0d924a2c052812f1892180442487cb000600c41a88bd2825f4a2c052801b0006554499589d6814b4a2ca22801b014a168470940a58e1e4a2c2c485a30b422e4c8ed8ae280db1c2c37386e9251601b43288e9680db194432d870b0dce4a2c763870b0dce4a2c00194e5265600c4626404197da000c6b6819b1ade52646364023846604bc3da885b00b658e499586a9056e008c15282c1058a0c5418d80a509fe01045bf813b05e501060178233025e220c56983fd0e1621ac3e2834f06aa1b3c19c81b3008201b2052c02f048a58e4119812f10b61ab4345864d1e6a02945bf889728510296097885b15a60ff4385886b0f8a4a3c6ab94b11ab901b60178ad307fa1c2c438883506da1aac26780a50ebe1d6c3cf82690c4219346fe89c319da02048284023846604bc3da885b00b600bcb1c932b06da1d2c9a2868b0d5e1ab418a831b09fe04ec5bf8ad307fa1c2c43587c5069e0d5419c8023058a133c0d98041014a1d7c3cf82690c2201b2011c233025e1ed442d805b26564d143a5868b0d5a13fc09d86af062a008a036c661011620f414d828700d904ee1b684410876198414c829b1602022a011c02f04ae09142f79639046604bc441836d16fe2b4c1fe870b10d621c43e28835251e0d3c3678339055a1eac3d6879f0fc2484c310813b19da008c828413b94ba37f2097d1c910da3e641a7412d817a0fb2006c00d2c9104a600686f6801f00340074081801a0202092c00d2d71046600684fa822f00349164115801a4912088c00d1fd50426006873e817b003439d40b7801a1da200cc00d0031029e006873c8147)) (q (ReplayFast.packedGroup 6 0x16411b801b00463a8418c89e72b81024e02f8d2680b3024c01d803900b2103c1a594d7000a02ac02c80a11cf201d42078d2502960cd41fd40a180360284a3785b31f225322050c059081e0d2ca6b80ab0009024e02c801b069600144908c3701264ba47c880ab17b9024e00d93c102423b745f9406f8caa30ea02cc05900de30e4002801b010e30ec0118c3d02a21a342f38b1d1841021e32a8004810719a4002406f800a1cac037803a80eb020c03a8a85046e2b64002802315ea0c6405c81508107056400240758076001490c809280bf015475c80598cbe001202ad54d0009008e33280058036008c00280550cb601d494540558046001402a80590076001c360808300be3012041c0830076008c002805500b219fc0038b73010e32143288cbd0d664c6a043d32b0009020e002805500b2008c01d80070cfe2dcc66f8d5118e201e6035931280b301e402c802300aa001401d867f01063014a4c811316e63212041c00500b2017c011867f000a00ec03c949902262dcc5938c7080f301e4002807500d901e632d802280eb01546ef86b31b19016602c8005004600ec1ed86a900ea2c9c058407580b2001402dcb272b810166011803b07b601542878dc6804701540118de3000a006c5938d9080470154002803b0046006c945886b10d21f5c3e680592656016c602807519e601e469a94c729d2211401c933f2ae901e602a92ad19e501d601d8055000a008c02c932b00b630144de801b0482354486081210152269a02dc00500460164995801b00b6017e5938bf280b7008c002801b251621c43a3803b0d062c9c02d80131ae6363c13e87010072195c017839f01a9016e002801b25162c9c43a80a519bd0166002801b251621d43f7886b0fae016400180550076321402d83db0d06017c62f930318e1017e011801b00b61a0c0018055190a00140098c71197a0f9c2fa827d0e0201d48b5405b80aa000c6428005251621d43f78bcb06324a7463840238036008c0018cbb00aa377c0028d8d008f0f9c02390c680b308cc02c8005004649bc49d8d2700da21ac3e2928f1b190166119801b0006008c65d800500aa3214372928b283221c43a38449193e253401d84cb22b614fc0258bca8047000c02a800507ea01646f18c85180a01e4119802324de33ca02cc00502ae001402c805b1a5601b443587c5000632fc119928f1b21016e03c8233000a016402d801b0dca017c00283f52ac62fca03cc1570009016e1fa800318be2f2c036886b10e21ecc3a3839b00b5016600d800500af0facabc40338bde1a04019865b283a015c179405580aa016401d807903fe3a7203cc05528f6016601d81ff000a044c02c951d186d016601d8059000a0b7c02a803680b30014001801b007607fc4a6899d0226558c4908233123900de0fb803680ab001400d800300aa038c0ab405583fe00ea002ce65007600140fc8af6800b01546968d93003600ec00280391d02000c66083371cca01043e887eb03fe54646f240558036001402c802f007600e403c882d00aa020c0fa4055807600e474083db1cca0154754837d01e9020e6c98005007600e402c807922ce3a043778e650e0209f4341801d01aa288c6f24079805e396c02a8ea9107e215c55481f50ca209f475885050d5a1a2c34180ec80b300ec00280a9147a00a2028c52908922ed2002c0031982364c19b8e5b0b4a399402a8ea9007606ac61f8237003607e457b834f0f86459c3e6927300a2001469640518de20fcc7ea8041250e1c8c0aa8378800b016400d8e65005e00ec0fc8003198201547548c3f046e364c51e80790892199c9bc8eb1000a014203cc003198201547548c3f046e364c19b8e65069e1f24419801b051607d400e865100a23ac202cce5b00aa3aa42268003198230fc11b86411b2501566c9864d03ea196c75880551cca55846f283dd003501566c9801b007639942f68de5187e196c7588e5b00aa1414017864b03ea1a34376807880ab30fc32d8eb1007639942f68de50632006c6c982dd22b501466608de50632279a01dc05504aa00ec0a6916300a22d0c2d48d0e80a3053401d805102be006c02c806b87d61f1a02cd1d3024215041e186d71dd500ee01d8a7b0b522b6202ac3a90006096c0a685d1010601545d181570cb608cc5d3870b10d621c43e2880706aa04849e093cb0a8a2e54326802f089215f45d2957d170d01567178055030209242d4803b15b227cc05040558cb6016402a806d10ea1fbc0a985a91e5a3bd46e240558656365a01dc00302e201ac0178087030200ec02a40c9846e2042046cd270cb234aa043c25502a201ae0358255010e0a9c093814d0ba2020c2c4804d1fc1021e043806b1752000c597864d035e2e8a043c06b175216240438b9517522e94046836d08ce05342e880830e1a21ac3e2884100062cbc0648ba30bce3e6c1dc903105f6086c13487410f3903260468003165e196c5d3815704a2008c58d408d80062cbc0978054810f05342e8806b1752020c00185890e1a21ac3e28b2f090e05c49e0827f0242474c5a1406b829a01640438b650caa2e940468f330cbe2e8c00d8665075e2e9c0358b42811b021c5ca857f00b2121c0b8865504ce2e94233911102d63f8a043c15b029a057c043872b0a821b5c38a93c1090e05c432a83af17aa53fc046408782be) (q (ReplayFast.packedGroup 6 0x54c4300405b824607e4544405980ae01b443a87ef082e010402b806d10d61f14434916712762c9c11a8bfb1216004c5fc827d0dca08ec420836d063a0c5c02d91ff0e420fbc34880a3016e195c000802f075a3da4558811700b24f9202dc05700da21d43f78413008201542e8805700da21ac3e2893b164e2fec18b831d00262fe413e890b0dca08d411d88710e8e21041b683ef0e3e1ab404084db102a028c05b8001075a2ac402c83510d9e0cec30080bd09963da42864059921608d411d8121069a048c05e93c10bd2390c5f8405780ae2f5caf540578dca1bac5f4405580b63112020c3a90082044c5fa80410226015c02c806d00d60382020c065005e19fc5b9805900da017c42080410ed601540358bef155219445fc406b8d6608443288c4c80cb19fc5b9805900da21d43f7805f00821dac02a867f03de07f420b8413062604dc235851680b317fc02c405f8bfe21ac03680598cce001a02ac05526562fac32882111811015e08995ba80ab000c020c1f90ca22a4caa8804100aa199c2ff802f000e1624226806d03764b64435886918ee19fc3eb9167012d01565938c6e80470ea40019551004601b4aaa88710e8e004c02a802f00ae010403688750fde0f9ca62803d1791015e5e18c6b1eaa31ba02ac041006a00f46374041807a320201ac06d10ea1fbc1f394c50cae2f3a011c1f911c2555454980550dca008c5e08c55032a315a011c6e52aaa008c5e1819f18d5008e94588690f9a0cf40288041178a00d4011405598fa32342378c68806b00142d085ff000e479c9bc8e2b089206ec01a405187d6001406187d91106575c99a403f833212d40174033807a370a011cb63056e4cac64183d9027e02ca00dc4570065005600d80070c22005200dc0072c722e5c00ac157000f000c00a8007075207e400a8023251621d43f7886b003600f401f8a3518b61dac5ed403f807a0054011801b075200e4192914b164e336a01ec5a1000900d6612932b1949008e00d800500460e1438788690f9a16842e68d188047005438383a900724f047ba813100ad006e0028015005e0ea400d870700a204fc09e8131026a00d402a8057299e40e4384886b10821f140118aa91f361b3c02c803f0a7a011401e4059a99e1c2443487cd0ca2306c5608cf9181a26b202bd37908f227ec71380210f5217ec37f88ab0cd501562c48218807b005400d87070cd6236ca67803c807f0ea409a813f26f200fa01ac0150752014438380070d061b0404d804b027a04c404c8039006a04fc1a486e10e0a14fc3d486270ce9014600a8007075207e4001802f0036005400280070752014434186c1013604aa028d3c1007f533c55d803d8e1221ac3e285a1004733bc64093131805005600d8023005e01ec383840519ca00546ea91db018a00f455f40159bee15f400a887c8047276c02b8022807b162487f4023805e000c0118d3d17c21b946318ce3066e1a842be8b891a3d008e03d80391f9a008caf5403b8b6e0012011cce50037008c00d82df005e00ec2c4810d060a2a9201dc2df000a275c00d802305be47b401d900f0242001443491cd278216847248cd315b900ee16f8cf6804707dc00d82df030208cc9378b46803701c416f8ca2802f167c002c0050cbe0154041802f002e001401d801b004607e46ee850b0cca378a011c01b00aa005c041802f007a378c2828dc48037015400b801b0046378a01ec03f007a001201fc051002e01546798abd1ba6053c041802f0afe001432a80cf08ce378200dc055002e377c00d80871bc1006e00d8055010600bc00b803f030e544c6e9405580e60012028c00500e6005c0288dd3000a0ebc3328de3010e3784041802f0c1637748df801a80a3005c00283af0cca378c0438de1010600bc7998ddd0a16197c00d8ddf2a26061a00bc003002e0014028865f197501460018017000a023c00b80050cca32fc00d8051016a0542028c01707ce31c200bc00500a2005c34b803a80a3001402a801b00b21bc419a801700761cac02f805100c9017e002872900d6015400d8059002e00ec8eb8237187a017c037406b800a005c207803b07b61a5c39591d92b3e012a032c03b23b6001432a838e80a3179c8ec8051290101660028665000a19a4002801700b2458c03283b1007600bc8ed8ea10b8a39fc14180fc80cb005c02c8055000a0ec48b1801b0076476ca4085c5089219a432a802f00ca017c0c389b30baa39e2032cc1b1d3e0a3407e405980aa005c00280590cca34aa02cc00500b21954694405980b2349400d803b00be16cc8ed8d1a80bf24bc191405983f200ea02ac03b002e0014a4091db00be015468d8093011a196432e81f90c9200bc1c0851d1a4a34a4aa28577015d015600d80170076476c00281f900aa3e441b186590505015601d801723b601541b18f9080ab0fac002865d005e0e043248ce10495005e002865500b2005c00d82372baa01540118d9080ab016406b801780ea015402c82b700360014032833507d6424451a821d02421f9c9e09167002e413c08d406580be016400d800500d6023202ac0590036001402a805f00ca024c046864900d734a434680c080cb015402c82b7003601d4002833507d6021c03583fb23a604849e0801700ca046a02ac0a10046006c02c800500f2015432a8059003634ac0808d288143) (ReplayFast.packedGroup 6 0xa6333802d0056004c29993c10242010ca2280070cae0194052800300ae01c403f80288087195ca2280030a664994015800700ca4f04090802d0026010c030806d03ce0324035402ba782197c37d80130cd200ac06e804526f100ae009865f0df64de409c866900064b52009c013005500c68ed805a8057000c054937900ba00acaa0807329ad00ae9e080a926f20174018802a80bb020405740318262017438180310a6622fc069942b08aa49d438b8f14815f580425185c0815b00d4a668ca0815300c49e0800702424de422480050b420134a66804a806f00dc1f58040805300a400c401b80360d42014c0c9005102960ff807300b5028e7da90df057e424a017c465005d0286247802e813b1234017409b892200ba04cc493005d025e24b802e80ef01dc0174093893200ba047c44b005d0236227802e8117122c0174089893600ba043c57f005d0216233802e810710e40824081878202b203fd26503cd01f600e804b07a20132011c0f7004501ee226802e80370cdc19a801a80f3012c11b804c80eb140c0174007800e064a038c007028101be0038af68087001c0214025800e0092036c0070a4d01ae003835880cb001c0fa4061800e10aa02fc007189d016e003825480b3001c1b44057800e559202ac0071cc90146003858c809f001c68b404d800e30a2025c007195101260038e4e808f001c6e74041800e322a01bc00718cd00d60038c428053001c6294023800e34da00fc0071ced00760038d7c8037001c6744019800e335a00acbd1000f001c00c80410029006600c800700f50066036886b0f8a001c001825b010a2422003c01f002a001c01c85330e0614c400c93791eea27ec97687a901f6007200cc007003e0054009d63915a60d849bc4007803e00bc00383f502ae17bc326801b1502037c09d82d0800f001c0098004800f001c01180190a1e007c00a806d10d61f140458da300523dcc8d640198046001c1ed807f003a276c00f80150ca200bc0fc800715d20f6c0368869239a011c01b80350032001c5938df0806f00640018007196200dc6184047803e0054328802f03f2001c574806d10d247346c18d9d006b47d4002401d800e006400f801500da21c43a3802f005200d400e8d5517ee3d546cf401d964e007201ac019000e37245938d768027006400380130b422c9c6e44023803e005403680350e360f6c01181572c7217bc32d864d028609141ad841d01b2174c29f4035806a007c00a802300d900d600c87070cb61a0497a402390d2459c43587d7000e4dec01a8d030046011a014c01500da21c43a3802f0032001c7658e6d18923d546fb401f803e199c0308683013600a2023c019000e37a201ac00701cd007e33380070006198400e801f18ea5554045800700062f3418c804f006a0144631401f800a1984003801d0b4235dc73480471cd9007600c8007007a372200cc019003e007402583d500da21ac3e2800300920272025c005003a103c138401d803a007a020c66100f5007e00a801f0cc207fc03d401f802a19840038eb88033001c00f801507ea00b47e68041009607fc73e870d10d2459c3e689bb009a006402a937b1fae50da02ac0071371013600388e7022234c2025c00707ea27aa020c01f002a00b41fa800704060ef404481eb2715007e00f81f7009a007c101806d10d61f1400180da803f00c40018683003e01f201bc0071baa1a846c14019800e2a32009c0070b4235da003c03d002600640038683003e0b7c2ff803680270604119893b0006001c00c956126ed001e1d485ff0e0e006404f80410d520f6c00980070d06026c7e6804b0e16281c29f88711b5211243a392150562506434582330d5e0c4c983401380321c1c020868300aa0cfc1a386dd0dbe01b4434916710d61f141ed85ff013e001402b8dc31ba232046a694b3002646b43458dcb024219d432b85430f4a071a02bc0410d520064341809b00aa02a4369842f000a1b7c38391d9067e01b443a87ef10d2459c43587c50bfe027c02b8b271ae231bc55894b30b6e14ac49d823b046a16048e186910d2604a4099405780b232aa02ac06d10d2459c2ff87070032027c02086a900aa004c341809b0096001405480571af2392c5088dca80af4a7c14e405580da21ac00c83db000632ac49d823300ae1f1402a4059a52a35fa02bc0bf01960b9423a824e80ab35fc02592948083010400c83a907b6015434383cb278a371a02ac019075201042ff8a0b1b9a00dc16f404180aa01046bf40558082015473a8651042239c202ac041000632aa020d28b10ea1fbca8c928b10d600646bd95c10bbe1b041eb818118de08cc3b3401980320b7c001801d043d008e45894a10b26001200cc05500820064011811280ab4cac00cc019007a300a00cc04100aa008c02b806d10ea1fbc020805918a2470c020805700da21ac3eb88750fde01645ff806b00aa0ea43e291ad00b60db4420805f127608ec11a893118a2019409680a710e21d1c08b806f00e2006435685011855006602083a900da21ac3e28bff235a016c498893b047608d4420805f00321ebc084923b024231443eb81ab09d21a3c2738c4d27ea09f49d080010cae06741d6832d0b2a207c9e08c3480e31abc09286b080df0194498833700321ebc15583c880d70f942094065862e0f8a02fc1210bd2)))) (q (q (ReplayFast.packedGroup 6 0xee15080008073015c0004035809e0002018c2990001007e0c580008033007c00c80310386000402b860d0e3900c6000818b00d64bac0038045006a01a200dc01b228100961478000803f000402b8003009e4fa402c92ca801f00e40004009806200060008009005a007400f807300b601b48ec851d001e0094148805f1dc50096050809b1e85007e0008007001200b40118fc5003e00a4012402180b604d4036401f801200b4066802b234a014c010854480030154016801f007602240318023006e002426a80c7220a3cfc47a91a5053e0a440b881831ff6150486e80011dc640fc07f80e905da3f1408a81d121f50156016801f00760224011803700120db47e2800d207e3cfc14892a4807700b4011803700120074007918f09d6001488985912219007e0168023006e444200dc0f10b3641fa006c0070a250026016801d25d6015400d8171005a008c007801f0306062414f829b0522000400690e1212a410c7ff80e9042a0024241854702ba012487f4009a086003c011801d00124444984886f09b243fc825922321a90036007802d0142008c00f82910002006c0c4818302e20074006930910de00ec04590d1207e3f6c7fd400d805a0284011801f0522000414f801b0312060c02a8171009200dc04582f9001900ee016803a801b022c81f91151ff643741b981d109ba003202ac01b005a008c00e805d2136003c00f805f03120a44068401f803e3d0c04b809b22124c3c888401f80c602240508f3d261e3cfa00dc007011a007c02a801b00d1007e001801f00c201e200fc07523260234011802d09060204079801f0009020603a9193000a007c47a80e4803f020c00f808100dd0236016801d25d50036074800c811743ec05090fe8107022c041808901423d2a045cf4d2256026489940839e9e026c896401f803e020c7af80a11ecd020e044809b228d02062d785b7286101fe27c807d800e5932014c0290459006632c801880f700a404a40798156006203ac02905b501ce305801880e300a411c406f80521112036c029041901ae014896e80d33cbc00c406780523392032c02918190046014801080c300a4a6b405f8052083a02ed1630031016e014956e80b33e8400c40578e26006202ac72b0031013e3888018809b1bec00c404b8cc60062019c029006501260148404808f00a46f940458052082a021c029158501060148c88807b00a46ac403987860062017c02920263d8c8998f0d20b9003e00c86690032195401b8019223600f4887809901163d04883829f21be00bc32f829105361e940009093222e00e400790fd06220c2488f90d30c3659aa01cc029223602647a0803d00720db40c1935b0bf100e688d80991e820a7c86f8001007a0cbc3d091a10072060c0c490411ffa153cb14400f886e060c0c49041001e3ff2017c019223602647a08665053e3eac7da90df007a0a6c84980a3052200041768215052e23942da8107005e447c020830b0622434c87e806907d24b72020c02906da1a9c55a81830bf100f600c911b004600ec887809901163d0488380eb11ea0a7c7da866505220a6c33890df0002424c0f2911e8077008c01b4039807200b401d805d059900ee00380391e823ef40388ffc8073006401c836d02e219a4b1980eb05220a7c8498fb50002019c86f4039803203cc0b880391e6619a44b995ef2082478c7fe4039805200641079041223605d47fe866900b900de0038090806b00a477c4031875e0062016c669003100ae32f8018805301cc00c4027804e00a47a58093225900a6045809d1e9d009e8948f490132449a012cf3b21fe026404990fb2a8a43e2011c6550031007e8a2914d01323d9200ec6650031006e91085ce8033007c00e8019000e00142d08049008e0f9c00d401d807a007200fc03d003d006e3778a1300761c9200cc0a500a9005604d8097201a020c8044013866a1bc43c24007805601fc003806100524de40018396800f000c0158029002a006400380a500b1001e015803100c200ac04f93c1002600ac062937900c2006400a84ff000e00a42998057080a19ac84790ff0dfe017c04488431e760a7c05d8ff8803300ac018801912aa00b200cc01300560314030800300de0054003802900ae101484780810072009400c93c10e5e170c170806a803301e403d8075194203dc01a4015800600ac02a802300560184003801326f2029404f954f003600640208037002a016c8ed80c5080a10547d7908f0d86017a00dc02b00c24de422493c1024200a44fd80070026016c8ed810f003603bc0324023800600ac022806f00c200a40098533005a008c9e0810b1dd204c40ff935f00d9008e054802b00c2001c0098533004e04842a184490086169465080230069009e030802b0152001c0098027015a1694021c04f009603dc026402780c200ac016804500de27e405480070052004c2998449011e01ec0468545009e01e403e8131027a424c032804313560a3c37f90250692421c0a3943b004e422a054c02b00fd020603080291c2901fe01c805a80e305e488d406180c24f02036c0c500b90186015805b008600a401591db0cb601bc340806d0bda45dc214806080db00ac037802900260314202805700d7469431f40618a3a016402ed041223605dc8d28f40808b476c01640438026489a016c02b00b5) (ReplayFast.packedGroup 4 0x2884013401d800e0104024888d001e25cc00e84ef030901060248040804f0004013404180461774006818509da01f2009c049002600f601180390bc601fc02940138092008c003800d002600b401b818501062994010c04511e9004e01180070a8a00842e2807d0309002e04280871eb9000e001801300161a3400e80408027001c0058003001e2a4c01683eb0d1a007465a814f010e02142ad83ba80171bb419a80470bce00d400583eb25ca4f0c0a28f91082616b43f488650a5215442b880128017011c2f3833506da1a34376800b2c3621943e187cf003a01ec1bc803b008605148e980490242090a005c04d008e0cd41b6868d0c2a14a400380330a8214fc296852f0242013c224800b1f3e04842f386ed0c0a00b411d8235010a00ec8e996050f921f0c053883524e61eac31192172bf2007401e4043801e0074021404daa16011e346804d00560074023404d8d1a015c02a804d07d60cd437692e5237a4f0c30b81451f2216b420987e910ca14a42b84057866a1a3400e802b001e0fac1fd8b0680ab00740158e90802700cc37686950d1a0faca85801325ca4f0c13285e7066a104c7c887e903a61f143eb886506a2040c00e800f1b0e2bac2cc836f0239004e1f5801280a700b401d808280030634000404fa0c20002022c18f0001)) (q (ReplayFast.packedGroup 3 0x1c014806f000a15142a0917d0066006c043800f0021004e011800300e200dc003802900ca003401c85e32442004c2a285cf018e0084007806f00920044043800b005e52bc00a4013804600dc01d8019007d000e0248007002600b40118c1b0006008c0068037007a03e42ee801d000a15142a0917d006600d40108243004d00d689891350b3641ea019c1d70f29009e0288823247a009c04c912f2092286480140279ea23c1450c8eec803b008c01b8019004d000e01995c11a3a3a34a9380032c69004e02480070026010400e8035009e152201ac007094e012c7f48184803b004c0248007006a007429f85450dbe) (q (ReplayFast.packedGroup 1 0xa4032800d00de0014000801f0032004401280310056021c005807700ce415489c909d218a0dcc0a4808f0231001600180710026177427f8023006e) (ReplayFast.packedGroup 0 0x2400b802d0026008c0018037000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34194 : (runProg 6 (evenMask 217) (s34194,get4 s34194 0) p34194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34194 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R Z7134 u28 28),(R u1 Z3 1)⟩,⟨(R u80 Z801 80),(R Z4534 u102 102),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1585,Z5235,Z1585,Z1585⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5651 u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z166 u20 20),Z3882,(R Z7392 u108 108),(R Z166 u20 20)⟩,⟨(R u84 Z997 84),Z4772,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1815,(R Z5341 u102 102),Z1815,Z1815⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z5794 u109 109),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4120 u127 127),(R Z7738 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),Z4887,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2033,Z5445,Z2033,Z2033⟩,⟨(R u121 Z3059 121),Z6753,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z575,Z4358,Z575,Z575⟩,⟨Z1372,Z5000,Z1372,Z1372⟩,⟨Z2252,(R Z5552 u93 93),Z2252,Z2252⟩,⟨Z3428,Z6896,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3719,Z7204,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z4610,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u80 Z1640 80),(R (R Z5260 u102 102) u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2635 u52 52),(R Z5679 u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z267,(R Z3996 u93 93),(R Z7561 u108 108),Z267⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4804,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1845,(R Z5366 u102 102),Z1845,Z1845⟩,⟨(R u117 Z2855 117),(R Z5820 u109 109),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z440,(R Z4224 u109 109),(R (R Z7763 u28 28) u108 108),Z440⟩,⟨(R Z1205 u20 20),Z4934,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2079 u102 102),Z5476,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6799,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z626,(R Z4396 u93 93),Z626,Z626⟩,⟨Z1421,(R Z5029 u109 109),Z1421,Z1421⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5575 u93 93),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3503,Z6959,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R Z7252 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),(R (R Z4646 u109 109) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),(R (R Z5291 u109 109) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,(R Z5706 u127 127),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),(R Z4047 u127 127),(R Z7608 u108 108),(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4833,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u117 Z1909 117),(R Z5395 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 Z2921 116),(R Z5851 u127 127),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u106 Z486 106),Z4263,(R Z7819 u108 108),(R u106 Z486 106)⟩,⟨(R u121 Z1270 121),(R Z4955 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5501,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3325,(R Z6843 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z689 80),Z4447,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1439,Z5193,Z1439,Z1439⟩,⟨Z2432,(R Z5597 u127 127),Z2432,Z2432⟩,⟨Z3550,(R Z7027 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z87,Z3832,(R Z7287 u108 108),Z87⟩,⟨Z915,Z4686,Z915,Z915⟩,⟨Z1765,Z5320,Z1765,Z1765⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5733 u102 102),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4090 u109 109),(R (R Z7693 u28 28) u108 108),(R u7 Z337 7)⟩,⟨Z1125,(R Z4857 u102 102),Z1125,Z1125⟩,⟨(R u7 Z1992 7),(R Z5424 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6724,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z529,(R Z4310 u127 127),Z529,Z529⟩,⟨Z1331,(R Z4980 u102 102),Z1331,Z1331⟩,⟨Z2228,(R Z5523 u93 93),Z2228,Z2228⟩,⟨Z3376,(R Z6870 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z745 71),Z4494,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1554,Z5216,Z1554,Z1554⟩,⟨(R u80 Z2500 80),(R Z5627 u109 109),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3610,Z7090,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3658,(R Z7148 u108 108),(R u1 Z7 1)⟩,⟨(R u80 Z806 80),(R Z4543 u102 102),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5242,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5656 u102 102),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u84 Z187 84),Z3895,Z7503,(R u84 Z187 84)⟩,⟨(R u84 Z1001 84),(R Z4783 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1819,Z5349,Z1819,Z1819⟩,⟨(R u126 Z2816 126),Z5799,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4196,(R (R Z7744 u28 28) u108 108),(R u1 Z402 1)⟩,⟨(R u71 Z1169 71),Z4892,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2046,Z5452,Z2046,Z2046⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6757,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4366 u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1378,(R Z5005 u102 102),Z1378,Z1378⟩,⟨Z2262,(R (R Z5558 u93 93) u127 127),Z2262,Z2262⟩,⟨Z3441,Z6903,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,Z7214,(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4620 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u80 Z1651 80),(R Z5266 u102 102),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2642 116),(R Z5684 u109 109),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z290,Z4004,(R Z7578 u28 28),Z290⟩,⟨Z1044,(R Z4813 u93 93),Z1044,Z1044⟩,⟨Z1851,(R Z5371 u102 102),Z1851,Z1851⟩,⟨Z2878,(R Z5826 u109 109),Z2878,Z2878⟩⟩,⟨⟨Z454,Z4234,(R Z7772 u108 108),Z454⟩,⟨(R u84 Z1221 84),(R Z4938 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2083,(R Z5483 u109 109),Z2083,Z2083⟩,⟨(R u126 Z3301 126),Z6811,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4411 u93 93),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1426,(R Z5034 u109 109),Z1426,Z1426⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5580 u93 93) u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3519,Z6973,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,Z7258,(R u1 Z44 1)⟩,⟨Z897,Z4651,Z897,Z897⟩,⟨Z1712,(R Z5302 u127 127),Z1712,Z1712⟩,⟨(R u116 Z2694 116),(R Z5719 u102 102),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4059,(R Z7623 u108 108),(R u71 Z324 71)⟩,⟨Z1105,Z4840,Z1105,Z1105⟩,⟨Z1931,Z5400,Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z5860,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z497,(R Z4271 u102 102),(R Z7829 u108 108),Z497⟩,⟨(R Z1282 u93 93),Z4964,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2191,(R Z5508 u127 127),Z2191,Z2191⟩,⟨Z3337,Z6848,Z3337,Z3337⟩⟩,⟨⟨Z705,Z4458,Z705,Z705⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5197 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5602 u102 102),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3568,Z7040,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,Z7320,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),Z4698,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,(R Z5326 u127 127),Z1779,Z1779⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5740 u102 102),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4095,Z7705,(R u7 Z344 7)⟩,⟨Z1129,Z4870,Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z5429 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z6735,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z541,Z4321,Z541,Z541⟩,⟨(R Z1339 u122 122),Z4985,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2234,(R Z5527 u93 93),Z2234,Z2234⟩,⟨Z3384,(R Z6880 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),(R Z4510 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1559,(R Z5221 u127 127),Z1559,Z1559⟩,⟨(R u57 Z2515 57),Z5632,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3615,Z7100,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,Z7158,(R u1 Z14 1)⟩,⟨(R u80 Z810 80),(R Z4548 u102 102),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5249,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),(R Z5661 u102 102),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3982,(R Z7524 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4790,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1825,Z5354,Z1825,Z1825⟩,⟨Z2833,Z5804,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z421 65),Z4204,(R (R Z7750 u28 28) u108 108),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),(R Z4903 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2055,(R Z5457 u102 102),Z2055,Z2055⟩,⟨(R u116 Z3106 116),Z6761,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4375 u93 93),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1385,(R Z5010 u102 102),Z1385,Z1385⟩,⟨(R u46 Z2297 46),(R (R Z5563 u93 93) u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3447,Z6910,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3753,Z7224,(R u65 Z31 65)⟩,⟨Z859,(R Z4628 u109 109),Z859,Z859⟩,⟨(R u1 Z1663 1),Z5279,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2646 116),Z5688,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z297 u102 102),Z4022,(R Z7590 u28 28),(R Z297 u102 102)⟩,⟨(R u117 Z1056 117),(R (R Z4818 u93 93) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u116 Z1860 116),Z5384,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5835 u109 109),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4249 u127 127),(R Z7783 u108 108),(R u106 Z473 106)⟩,⟨Z1232,Z4945,Z1232,Z1232⟩,⟨(R Z2105 u42 42),Z5488,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u126 Z3305 126),Z6818,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4419 u93 93) u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1430,Z5039,Z1430,Z1430⟩,⟨Z2404,(R Z5587 u102 102),Z2404,Z2404⟩,⟨Z3527,(R Z6994 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,(R Z7268 u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),Z4666,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1734 u42 42),(R Z5311 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z5724 u102 102) u127 127),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4067 u93 93),(R Z7645 u28 28),(R u71 Z328 71)⟩,⟨Z1113,Z4846,Z1113,Z1113⟩,⟨(R u46 Z1942 46),(R Z5411 u127 127),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z2947 57),(R Z5867 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z514,Z4287,Z514,Z514⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4968 u93 93) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2202,(R (R Z5513 u93 93) u109 109),Z2202,Z2202⟩,⟨Z3352,Z6853,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),(R Z4467 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1539 126),Z5206,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2454,(R (R Z5607 u102 102) u127 127),Z2454,Z2454⟩,⟨Z3575,Z7046,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,Z7334,(R u71 (R u65 Z126 65) 71)⟩,⟨Z943,(R Z4729 u127 127),Z943,Z943⟩,⟨Z1789,(R (R Z5332 u93 93) u109 109),Z1789,Z1789⟩,⟨(R u117 Z2758 117),(R (R Z5746 u102 102) u127 127),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4100,Z7715,(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R Z4876 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z5434,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3031 57),Z6741,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z546,(R Z4328 u102 102),Z546,Z546⟩,⟨Z1355,(R Z4990 u127 127),Z1355,Z1355⟩,⟨(R Z2238 u108 108),(R (R Z5533 u93 93) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3390,Z6888,Z3390,Z3390⟩⟩,⟨⟨(R u80 Z791 80),(R (R Z4523 u102 102) u109 109),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1564,(R Z5226 u93 93),Z1564,Z1564⟩,⟨(R u121 Z2541 121),Z5638,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7109,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,Z7176,(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4594,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1634,Z5253,Z1634,Z1634⟩,⟨Z2629,Z5674,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3990,Z7538,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4797,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1833,Z5358,Z1833,Z1833⟩,⟨(R Z2849 u53 53),(R Z5815 u127 127),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4218,(R (R Z7755 u28 28) u108 108),(R u65 Z428 65)⟩,⟨Z1197,Z4928,Z1197,Z1197⟩,⟨Z2074,(R (R Z5463 u102 102) u127 127),Z2074,Z2074⟩,⟨(R u126 Z3203 126),Z6774,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z615,(R Z4387 u93 93),Z615,Z615⟩,⟨Z1390,Z5023,Z1390,Z1390⟩,⟨Z2308,(R Z5570 u93 93),Z2308,Z2308⟩,⟨Z3495,Z6920,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R Z7244 u108 108),(R u1 Z36 1)⟩,⟨Z883,(R Z4642 u109 109),Z883,Z883⟩,⟨(R u65 Z1689 65),(R Z5286 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z5696,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z314 7),Z4038,(R Z7594 u28 28),(R u7 Z314 7)⟩,⟨Z1077,(R Z4827 u102 102),Z1077,Z1077⟩,⟨Z1893,(R Z5390 u109 109),Z1893,Z1893⟩,⟨(R u116 Z2911 116),(R Z5842 u127 127),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u106 Z481 106),Z4254,(R Z7799 u108 108),(R u106 Z481 106)⟩,⟨(R u57 Z1244 57),(R Z4951 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),(R Z5493 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3318,(R Z6835 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z680 80),Z4434,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u84 Z1434 84),(R Z5050 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2415,Z5592,Z2415,Z2415⟩,⟨Z3534,(R Z6998 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,Z7277,(R u65 Z68 65)⟩,⟨Z907,(R Z4672 u127 127),Z907,Z907⟩,⟨(R u106 Z1752 106),Z5315,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u116 Z2703 116),(R (R Z5729 u102 102) u109 109),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4074,Z7659,(R u71 Z332 71)⟩,⟨Z1119,(R (R Z4851 u102 102) u109 109),Z1119,Z1119⟩,⟨(R u7 Z1984 7),(R Z5419 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z6714,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,Z4294,Z519,Z519⟩,⟨Z1320,(R Z4976 u93 93),Z1320,Z1320⟩,⟨Z2212,(R Z5518 u93 93),Z2212,Z2212⟩,⟨Z3359,Z6863,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4479,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u126 Z1545 126),Z5210,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5622,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3593,Z7052,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,(R Z7359 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z948 84),Z4739,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1802,(R Z5337 u93 93),Z1802,Z1802⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z5789 u109 109),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4112,(R Z7733 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u7 Z1146 7),(R (R Z4882 u109 109) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5438,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),Z6747,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z561,Z4342,Z561,Z561⟩,⟨(R Z1364 u28 28),Z4995,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,(R (R Z5537 u93 93) u102 102),Z2248,Z2248⟩,⟨Z3422,Z6892,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z797 80),(R Z4528 u102 102),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1574,(R Z5230 u93 93),Z1574,Z1574⟩,⟨(R u121 Z2548 121),Z5644,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,(R Z7124 u108 108),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z7138,(R u1 Z4 1)⟩,⟨(R u80 Z803 80),(R Z4535 u102 102),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1600 u93 93),(R Z5236 u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5652 u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u84 Z181 84),Z3883,Z7489,(R u84 Z181 84)⟩,⟨(R u84 Z998 84),Z4775,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1816,Z5343,Z1816,Z1816⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z5795 u109 109) u127 127),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4191,(R Z7740 u28 28),(R u1 Z396 1)⟩,⟨(R u71 Z1163 71),(R Z4888 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,Z5447,Z2041,Z2041⟩,⟨(R u121 Z3060 121),(R Z6754 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 Z577 80),Z4359,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1373,(R Z5001 u127 127),Z1373,Z1373⟩,⟨Z2259,(R Z5553 u93 93),Z2259,Z2259⟩,⟨Z3430,(R Z6897 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3725,Z7208,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z4614,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u80 Z1644 80),(R Z5261 u102 102),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2637 u52 52),(R Z5680 u109 109),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z268,Z3998,(R Z7563 u108 108),Z268⟩,⟨(R u84 Z1017 84),Z4806,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1847 116),(R Z5367 u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u117 Z2863 117),(R Z5821 u109 109),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z443,Z4227,(R (R Z7765 u28 28) u108 108),Z443⟩,⟨(R Z1207 u20 20),Z4935,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2080 u102 102),(R Z5480 u127 127),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6802 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4398 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1422 84),(R Z5030 u109 109),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5576 u93 93) u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3505,(R Z6961 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R (R Z7253 u28 28) u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),(R (R Z4647 u109 109) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1700 65),Z5296,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,(R Z5707 u127 127),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),(R Z4048 u127 127),Z7613,(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4835,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5396 u109 109) u127 127),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u116 Z2923 116),(R Z5852 u127 127),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z487,Z4266,(R Z7823 u108 108),Z487⟩,⟨(R u121 Z1271 121),(R Z4958 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5502 u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3326,(R (R Z6844 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z690 80),Z4449,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u84 Z1440 84),(R Z5194 u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2434,(R Z5599 u102 102),Z2434,Z2434⟩,⟨Z3563,(R Z7031 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3833,(R Z7289 u108 108),Z88⟩,⟨Z917,Z4688,Z917,Z917⟩,⟨Z1768,Z5321,Z1768,Z1768⟩,⟨(R u116 Z2709 116),(R Z5735 u102 102),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4091 u109 109),(R Z7694 u28 28),(R u7 Z338 7)⟩,⟨Z1126,(R (R Z4858 u102 102) u127 127),Z1126,Z1126⟩,⟨(R u7 Z1993 7),(R Z5425 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6726,Z3018,Z3018⟩⟩,⟨⟨Z535,(R Z4311 u127 127),Z535,Z535⟩,⟨(R Z1336 u122 122),Z4982,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2230,(R (R Z5524 u93 93) u109 109),Z2230,Z2230⟩,⟨Z3378,(R Z6874 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z746 71),Z4502,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1555,Z5217,Z1555,Z1555⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5629 u109 109),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3611,(R Z7091 u108 108),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,Z7153,(R u1 Z11 1)⟩,⟨(R u80 Z807 80),(R Z4544 u102 102),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1604 u127 127),Z5245,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2596,(R Z5657 u102 102),Z2596,Z2596⟩⟩,⟨⟨Z189,Z3915,Z7507,Z189⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4786,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1820,Z5350,Z1820,Z1820⟩,⟨Z2825,Z5800,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z405 1),(R Z4197 u93 93),(R Z7747 u28 28),(R u1 Z405 1)⟩,⟨(R u71 Z1171 71),Z4896,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,(R Z5453 u127 127),Z2047,Z2047⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6758,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4367 u127 127),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1379,(R Z5006 u102 102),Z1379,Z1379⟩,⟨(R Z2264 u42 42),(R (R Z5559 u93 93) u109 109),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3443,Z6905,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3743,(R Z7217 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R Z4622 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u80 Z1652 80),(R (R Z5267 u102 102) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2643 116),(R Z5685 u109 109),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z294,(R Z4006 u102 102),Z7579,Z294⟩,⟨(R Z1046 u53 53),(R Z4814 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u116 Z1854 116),(R (R Z5372 u102 102) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2888,(R (R Z5827 u109 109) u127 127),Z2888,Z2888⟩⟩,⟨⟨(R Z462 u42 42),Z4243,Z7777,(R Z462 u42 42)⟩,⟨Z1223,Z4940,Z1223,Z1223⟩,⟨(R u57 Z2095 57),(R Z5485 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3302 126),Z6813,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z652,(R Z4414 u93 93),Z652,Z652⟩,⟨Z1427,(R (R Z5035 u109 109) u127 127),Z1427,Z1427⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5584 u93 93),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3521,(R Z6982 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,(R Z7261 u108 108),(R u1 Z45 1)⟩,⟨Z899,Z4654,Z899,Z899⟩,⟨Z1715,Z5305,Z1715,Z1715⟩,⟨(R u116 Z2695 116),(R Z5720 u102 102),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4060,(R Z7627 u108 108),(R u71 Z325 71)⟩,⟨Z1107,(R Z4841 u109 109),Z1107,Z1107⟩,⟨(R u46 Z1935 46),Z5401,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2941 57),(R Z5861 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z499,Z4278,(R Z7837 u108 108),Z499⟩,⟨Z1288,(R Z4965 u127 127),Z1288,Z1288⟩,⟨Z2194,(R Z5509 u93 93),Z2194,Z2194⟩,⟨Z3339,Z6849,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z716 7),Z4459,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5200 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5603 u102 102),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3570,Z7041,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R Z7322 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z4702,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,(R Z5327 u93 93),Z1782,Z1782⟩,⟨(R u116 Z2713 116),(R Z5741 u102 102),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4096,(R Z7708 u108 108),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z4873,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R (R Z5430 u93 93) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3022 57),(R Z6738 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z543,Z4322,Z543,Z543⟩,⟨(R Z1340 u122 122),Z4986,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2235,(R Z5529 u93 93),Z2235,Z2235⟩,⟨Z3385,Z6884,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z785 80),(R Z4518 u102 102),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1560,(R Z5222 u93 93),Z1560,Z1560⟩,⟨(R u57 Z2516 57),Z5633,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3616,Z7102,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3672,(R Z7163 u108 108),(R u1 Z15 1)⟩,⟨Z811,(R (R Z4550 u102 102) u127 127),Z811,Z811⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5250 u109 109),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u122 122),(R (R Z5662 u102 102) u127 127),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3983,(R Z7526 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4791 u109 109),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1827,(R Z5355 u109 109),Z1827,Z1827⟩,⟨Z2834,(R Z5806 u127 127),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z422 65),Z4206,(R Z7751 u28 28),(R u65 Z422 65)⟩,⟨Z1182,Z4921,Z1182,Z1182⟩,⟨Z2061,(R Z5458 u102 102),Z2061,Z2061⟩,⟨(R u116 Z3115 116),Z6763,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z599,(R (R Z4379 u93 93) u102 102),Z599,Z599⟩,⟨Z1386,(R (R Z5011 u102 102) u127 127),Z1386,Z1386⟩,⟨(R u46 Z2299 46),(R (R Z5564 u93 93) u109 109),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3454,(R Z6913 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,Z7226,(R u65 Z32 65)⟩,⟨Z864,(R Z4630 u109 109),Z864,Z864⟩,⟨(R u1 Z1666 1),Z5280,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2647 116),Z5691,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z298 u102 102),Z4026,(R Z7591 u28 28),(R Z298 u102 102)⟩,⟨(R u117 Z1062 117),(R Z4819 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u116 Z1863 116),Z5385,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2905 116),(R (R Z5836 u109 109) u127 127),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4250 u127 127),(R Z7787 u108 108),(R u106 Z476 106)⟩,⟨Z1235,Z4947,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5489,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 Z3306 126),Z6822,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u46 Z670 46),Z4422,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u84 Z1431 84),Z5040,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2407,Z5589,Z2407,Z2407⟩,⟨Z3528,(R Z6995 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,Z7273,(R u65 Z65 65)⟩,⟨(R u84 Z904 84),Z4668,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1736 u42 42),(R Z5312 u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 Z2700 116),(R (R Z5725 u102 102) u109 109),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4068 u93 93),(R Z7647 u28 28),(R u71 Z329 71)⟩,⟨Z1114,Z4847,Z1114,Z1114⟩,⟨(R Z1947 u54 54),Z5415,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5868 u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z515,Z4288,Z515,Z515⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4971 u93 93) u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2204,(R Z5514 u93 93),Z2204,Z2204⟩,⟨Z3353,Z6856,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R Z4470 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1541 126),(R Z5207 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u46 Z2455 46),(R Z5617 u109 109),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3579,Z7047,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R Z7355 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z944 84),(R Z4730 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1790,(R Z5333 u93 93),Z1790,Z1790⟩,⟨(R u117 Z2761 117),(R Z5750 u102 102),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4102,(R Z7723 u108 108),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1141 7),(R Z4877 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z5435 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z6743,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z548,Z4334,Z548,Z548⟩,⟨Z1358,(R Z4991 u102 102),Z1358,Z1358⟩,⟨(R Z2239 u108 108),(R (R (R Z5534 u93 93) u102 102) u109 109),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3412,Z6889,Z3412,Z3412⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4524 u102 102) u109 109),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1566,(R (R Z5227 u93 93) u109 109),Z1566,Z1566⟩,⟨(R u121 Z2542 121),Z5640,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,Z7119,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R Z7178 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z4596,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u80 Z1635 80),Z5256,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2632,Z5675,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3991,Z7547,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4799 u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1836,Z5361,Z1836,Z1836⟩,⟨(R Z2851 u53 53),(R Z5816 u127 127),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4219,(R (R Z7759 u28 28) u108 108),(R u65 Z430 65)⟩,⟨Z1198,(R Z4929 u109 109),Z1198,Z1198⟩,⟨Z2076,(R Z5473 u109 109),Z2076,Z2076⟩,⟨(R u126 Z3208 126),(R Z6775 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z620,(R Z4388 u93 93),Z620,Z620⟩,⟨Z1391,Z5024,Z1391,Z1391⟩,⟨Z2310,(R (R Z5571 u93 93) u127 127),Z2310,Z2310⟩,⟨Z3498,Z6921,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z7247,(R u1 Z37 1)⟩,⟨Z884,(R Z4643 u109 109),Z884,Z884⟩,⟨(R u65 Z1692 65),(R Z5287 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R Z5697 u127 127),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z315 7),Z4039,(R Z7596 u28 28),(R u7 Z315 7)⟩,⟨Z1079,Z4829,Z1079,Z1079⟩,⟨(R Z1894 u53 53),(R Z5391 u109 109),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2912,Z5845,Z2912,Z2912⟩⟩,⟨⟨(R u106 Z482 106),Z4256,Z7800,(R u106 Z482 106)⟩,⟨(R u57 Z1245 57),(R Z4952 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),Z5497,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,(R Z6839 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z681 80),(R Z4438 u109 109),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R u84 Z1435 84),Z5054,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2423,Z5593,Z2423,Z2423⟩,⟨Z3545,Z7008,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R Z7279 u108 108),(R u65 Z69 65)⟩,⟨Z908,Z4674,Z908,Z908⟩,⟨(R u106 Z1753 106),(R Z5316 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z5730 u102 102) u109 109),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4080 u102 102),(R Z7688 u28 28),(R u71 Z333 71)⟩,⟨Z1121,(R Z4852 u102 102),Z1121,Z1121⟩,⟨(R u7 Z1986 7),(R (R Z5420 u93 93) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z6717,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z522,Z4303,Z522,Z522⟩,⟨Z1322,(R Z4977 u93 93),Z1322,Z1322⟩,⟨Z2213,(R Z5519 u93 93),Z2213,Z2213⟩,⟨Z3372,Z6864,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4482 u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u126 Z1546 126),(R Z5211 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2488,(R Z5624 u127 127),Z2488,Z2488⟩,⟨Z3594,Z7054,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z163,Z3875,(R Z7366 u108 108),Z163⟩,⟨(R u84 Z950 84),(R Z4743 u109 109),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1805,(R Z5338 u93 93),Z1805,Z1805⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z5790 u109 109),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4114,(R Z7734 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1148 7),Z4883,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z5440,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3047 121),Z6748,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4344,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1365 u28 28),Z4996,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2249,(R (R Z5539 u93 93) u102 102),Z2249,Z2249⟩,⟨Z3424,Z6893,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z798 80),(R Z4530 u102 102),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1578,(R Z5232 u93 93),Z1578,Z1578⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5645,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3642,(R Z7130 u28 28),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7141 u108 108),(R u1 Z5 1)⟩,⟨(R u80 Z804 80),(R Z4536 u102 102),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5239 u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5654 u102 102),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u84 Z183 84),Z3884,(R Z7491 u28 28),(R u84 Z183 84)⟩,⟨(R u84 Z999 84),(R Z4776 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1817,(R Z5344 u109 109),Z1817,Z1817⟩,⟨(R u126 Z2809 126),Z5796,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4192,(R Z7741 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),Z4889,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2042,Z5448,Z2042,Z2042⟩,⟨(R Z3069 u127 127),Z6755,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u80 Z578 80),Z4362,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1375,(R Z5003 u102 102),Z1375,Z1375⟩,⟨Z2260,(R Z5554 u93 93),Z2260,Z2260⟩,⟨Z3433,Z6898,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3729,Z7210,(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z4618 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u80 Z1646 80),(R Z5263 u102 102),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2638 u52 52),(R Z5681 u109 109),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z269,Z3999,Z7567,Z269⟩,⟨Z1023,Z4807,Z1023,Z1023⟩,⟨Z1848,(R Z5368 u102 102),Z1848,Z1848⟩,⟨(R u117 Z2864 117),(R (R Z5822 u109 109) u127 127),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z446,Z4228,(R Z7767 u28 28),Z446⟩,⟨(R u84 Z1213 84),(R Z4936 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2081,(R Z5481 u109 109),Z2081,Z2081⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6808 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4399 u93 93),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1423,(R Z5031 u109 109),Z1423,Z1423⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5578 u93 93),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3506,Z6971,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R Z7254 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),(R (R Z4648 u109 109) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1701 65),(R Z5297 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,(R (R Z5717 u102 102) u109 109),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z4055,(R Z7614 u108 108),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4837 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1925,Z5397,Z1925,Z1925⟩,⟨Z2924,Z5855,Z2924,Z2924⟩⟩,⟨⟨Z493,Z4267,Z7824,Z493⟩,⟨(R u121 Z1276 121),Z4959,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5506,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3333,(R Z6845 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z692 80),Z4450,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1443,Z5195,Z1443,Z1443⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z5600 u102 102) u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3564,(R Z7033 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,Z7308,(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,(R Z4690 u127 127),Z932,Z932⟩,⟨Z1771,Z5324,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5736 u102 102),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4092 u109 109),Z7698,(R u7 Z340 7)⟩,⟨Z1127,(R Z4868 u109 109),Z1127,Z1127⟩,⟨(R u7 Z1995 7),(R Z5426 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),(R Z6727 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z538,(R Z4314 u93 93),Z538,Z538⟩,⟨(R Z1337 u122 122),(R Z4983 u109 109),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2232,(R Z5525 u93 93),Z2232,Z2232⟩,⟨Z3380,Z6875,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z748 71),Z4506,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1556,Z5219,Z1556,Z1556⟩,⟨Z2507,(R Z5630 u109 109),Z2507,Z2507⟩,⟨Z3613,Z7095,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R Z7154 u108 108),(R u1 Z12 1)⟩,⟨(R u80 Z808 80),(R Z4546 u102 102),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5246 u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2598 116),(R Z5658 u102 102),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z194,Z3939,Z7513,Z194⟩,⟨(R u84 Z1004 84),Z4787,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1822,(R Z5351 u127 127),Z1822,Z1822⟩,⟨Z2830,(R Z5801 u127 127),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z415 65),(R Z4199 u93 93),(R Z7748 u28 28),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),Z4901,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,(R Z5455 u102 102),Z2052,Z2052⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6759,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z586,(R Z4371 u93 93),Z586,Z586⟩,⟨Z1381,(R Z5007 u102 102),Z1381,Z1381⟩,⟨(R Z2265 u42 42),(R (R Z5560 u93 93) u109 109),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3445,Z6906,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,Z7220,(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z4623 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1654,(R Z5277 u109 109),Z1654,Z1654⟩,⟨(R u116 Z2644 116),(R (R Z5686 u109 109) u127 127),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R Z295 u102 102),Z4014,(R Z7588 u28 28),(R Z295 u102 102)⟩,⟨(R Z1049 u53 53),(R (R Z4815 u93 93) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u116 Z1856 116),(R Z5382 u109 109),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5830 u109 109),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z465 u42 42),Z4246,(R Z7778 u108 108),(R Z465 u42 42)⟩,⟨(R u84 Z1225 84),(R Z4941 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2097 57),(R Z5486 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3303 126),(R Z6814 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z657,(R Z4416 u93 93),Z657,Z657⟩,⟨(R u84 Z1428 84),Z5036,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2401,(R (R Z5585 u93 93) u127 127),Z2401,Z2401⟩,⟨Z3522,Z6983,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,Z7262,(R u65 Z62 65)⟩,⟨(R u84 Z901 84),Z4662,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1724,(R Z5306 u127 127),Z1724,Z1724⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5722 u102 102),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4062,(R Z7629 u108 108),(R u71 Z326 71)⟩,⟨Z1110,Z4842,Z1110,Z1110⟩,⟨Z1937,(R Z5402 u127 127),Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z5862 u127 127),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z500,(R Z4284 u109 109),(R Z7843 u108 108),Z500⟩,⟨Z1296,(R Z4966 u93 93),Z1296,Z1296⟩,⟨Z2196,(R (R Z5510 u93 93) u102 102),Z2196,Z2196⟩,⟨Z3341,Z6851,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),Z4462,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5202,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2452 u127 127),(R Z5605 u102 102),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3572,(R Z7043 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,Z7332,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z941 u20 20),(R Z4706 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,(R Z5328 u93 93),Z1787,Z1787⟩,⟨(R u117 Z2746 117),(R (R Z5742 u102 102) u127 127),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4098,Z7713,(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1135 7),Z4874,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z5431,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),Z6739,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z544,Z4323,Z544,Z544⟩,⟨Z1341,Z4988,Z1341,Z1341⟩,⟨(R Z2236 u108 108),(R Z5530 u93 93),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3386,Z6885,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z787 80),(R Z4520 u102 102),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1562,(R Z5223 u93 93),Z1562,Z1562⟩,⟨(R u121 Z2535 121),Z5636,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3617,(R Z7103 u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R Z7167 u108 108),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z4590 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5251,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2613,(R Z5672 u109 109),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3984,(R (R Z7527 u28 28) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4792,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1829,Z5356,Z1829,Z1829⟩,⟨Z2843,Z5808,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z424 65),Z4207,(R Z7753 u28 28),(R u65 Z424 65)⟩,⟨Z1186,Z4925,Z1186,Z1186⟩,⟨Z2064,(R Z5459 u102 102),Z2064,Z2064⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6769 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z605,(R (R Z4380 u93 93) u102 102),Z605,Z605⟩,⟨Z1388,(R Z5021 u109 109),Z1388,Z1388⟩,⟨(R u46 Z2302 46),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3489,Z6916,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,Z7227,(R u65 Z33 65)⟩,⟨Z873,(R Z4631 u109 109),Z873,Z873⟩,⟨(R u1 Z1668 1),(R Z5284 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2649 116),(R Z5692 u127 127),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4027,(R Z7592 u28 28),(R u7 Z304 7)⟩,⟨(R Z1070 u93 93),(R (R Z4825 u93 93) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1866 u108 108),Z5387,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u116 Z2909 116),(R (R Z5837 u109 109) u127 127),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4251 u127 127),(R Z7791 u108 108),(R u106 Z479 106)⟩,⟨(R u57 Z1239 57),Z4949,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5491,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z3315 u127 127),(R Z6825 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4426 u102 102),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1432,(R Z5041 u127 127),Z1432,Z1432⟩,⟨Z2412,(R Z5590 u109 109),Z2412,Z2412⟩,⟨Z3530,(R Z6996 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R Z7274 u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R Z4670 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 Z1740 106),(R Z5313 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z5726 u102 102) u109 109),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4070,(R (R Z7648 u28 28) u108 108),(R u71 Z330 71)⟩,⟨Z1116,(R Z4848 u127 127),Z1116,Z1116⟩,⟨Z1977,(R Z5416 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R Z5872 u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z517,Z4290,Z517,Z517⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4972 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z5515 u93 93),Z2207,Z2207⟩,⟨Z3355,Z6858,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),Z4477,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1542 126),(R Z5208 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u46 Z2456 46),Z5619,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3589,(R Z7049 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3864,(R Z7356 u28 28),Z141⟩,⟨(R u84 Z945 84),(R Z4731 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1791,(R Z5334 u93 93),Z1791,Z1791⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z5751 u102 102) u127 127),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4104,(R Z7727 u108 108),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),(R Z4880 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z5436,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3033 57),(R Z6744 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z550,(R Z4338 u109 109),Z550,Z550⟩,⟨Z1361,Z4993,Z1361,Z1361⟩,⟨(R Z2240 u108 108),(R (R Z5535 u93 93) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3413,Z6890,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z795 80),(R Z4526 u102 102),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1568,(R Z5228 u93 93),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5641,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3633,Z7121,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3701,(R Z7184 u108 108),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z4598,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1637,(R Z5257 u127 127),Z1637,Z1637⟩,⟨Z2633,Z5677,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3992,(R Z7548 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4800,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1839 u52 52),(R Z5362 u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u117 Z2852 117),(R Z5817 u109 109),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4220,(R Z7760 u28 28),(R u65 Z431 65)⟩,⟨Z1202,Z4930,Z1202,Z1202⟩,⟨(R Z2077 u102 102),Z5474,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z6794,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z621,(R (R Z4392 u93 93) u109 109),Z621,Z621⟩,⟨Z1392,Z5026,Z1392,Z1392⟩,⟨(R Z2321 u61 61),(R Z5572 u93 93),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3500,(R Z6922 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R Z7248 u28 28),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),(R Z4644 u109 109),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5289 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,(R Z5701 u127 127),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),Z4042,Z7605,(R u7 Z317 7)⟩,⟨Z1082,(R Z4830 u109 109),Z1082,Z1082⟩,⟨(R Z1895 u53 53),(R Z5392 u109 109),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u116 Z2916 116),(R Z5846 u127 127),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4259 u93 93),(R Z7808 u108 108),(R u106 Z484 106)⟩,⟨(R u57 Z1248 57),Z4953,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2171 106),(R Z5498 u127 127),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3321,(R Z6840 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z683,(R Z4440 u109 109),Z683,Z683⟩,⟨(R u84 Z1437 84),(R Z5055 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2426,Z5595,Z2426,Z2426⟩,⟨Z3546,Z7017,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R Z7283 u108 108),(R u65 Z70 65)⟩,⟨Z909,Z4682,Z909,Z909⟩,⟨(R u106 Z1758 106),Z5318,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u116 Z2706 116),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z334,Z4086,(R Z7690 u28 28),Z334⟩,⟨Z1123,(R Z4853 u102 102),Z1123,Z1123⟩,⟨(R u7 Z1987 7),(R Z5422 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6719,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z523,Z4306,Z523,Z523⟩,⟨Z1326,(R (R Z4978 u93 93) u127 127),Z1326,Z1326⟩,⟨Z2215,(R (R Z5520 u93 93) u127 127),Z2215,Z2215⟩,⟨Z3373,(R Z6865 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4486,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1547 u93 93),(R Z5214 u109 109),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u80 Z2489 80),(R Z5625 u109 109),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3595,Z7057,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3880,Z7370,(R Z164 u20 20)⟩,⟨(R u84 Z952 84),Z4749,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1813,(R (R Z5339 u93 93) u127 127),Z1813,Z1813⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z5791 u109 109),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z387,Z4116,(R Z7736 u28 28),Z387⟩,⟨(R u7 Z1149 7),Z4884,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z5441,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z6750,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 Z573 80),Z4346,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1369,Z4997,Z1369,Z1369⟩,⟨Z2250,(R (R Z5540 u93 93) u102 102),Z2250,Z2250⟩,⟨Z3425,Z6894,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z799 80),(R Z4531 u102 102),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1579,(R Z5233 u93 93),Z1579,Z1579⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5646 u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3644,(R Z7132 u28 28),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,Z7147,(R u1 Z6 1)⟩,⟨(R u80 Z805 80),(R Z4542 u102 102),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5240,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5655 u102 102) u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u84 Z186 84),Z3886,Z7496,(R u84 Z186 84)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4782,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1818,Z5347,Z1818,Z1818⟩,⟨(R u126 Z2813 126),Z5797,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4195,(R Z7743 u28 28),(R u1 Z401 1)⟩,⟨(R u71 Z1167 71),Z4891,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2044,Z5449,Z2044,Z2044⟩,⟨Z3071,Z6756,Z3071,Z3071⟩⟩,⟨⟨Z580,Z4364,Z580,Z580⟩,⟨Z1376,(R (R Z5004 u102 102) u109 109),Z1376,Z1376⟩,⟨Z2261,(R Z5556 u93 93),Z2261,Z2261⟩,⟨Z3437,Z6900,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3732,(R Z7211 u108 108),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4619 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u80 Z1649 80),(R Z5265 u102 102),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2640 116),(R Z5682 u109 109),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z270,Z4002,(R Z7568 u28 28),Z270⟩,⟨Z1028,(R Z4812 u127 127),Z1028,Z1028⟩,⟨(R u116 Z1850 116),(R Z5370 u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2876 u127 127),(R Z5823 u109 109),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z452,Z4231,Z7769,Z452⟩,⟨(R u84 Z1219 84),Z4937,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2082 u102 102),(R Z5482 u109 109),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6810,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4402 u93 93),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u84 Z1425 84),(R Z5033 u109 109),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5579 u93 93),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3517,(R Z6972 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,(R Z7256 u28 28),(R u1 Z43 1)⟩,⟨Z895,Z4650,Z895,Z895⟩,⟨(R u65 Z1703 65),Z5301,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2693 116),(R Z5718 u102 102),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4056,Z7615,(R u71 Z322 71)⟩,⟨Z1104,(R Z4838 u102 102),Z1104,Z1104⟩,⟨Z1928,Z5398,Z1928,Z1928⟩,⟨Z2928,(R Z5856 u127 127),Z2928,Z2928⟩⟩,⟨⟨Z496,(R Z4270 u102 102),(R Z7827 u108 108),Z496⟩,⟨(R u121 Z1277 121),Z4960,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R Z5507 u127 127),Z2189,Z2189⟩,⟨Z3335,(R Z6847 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z703 u110 110),Z4457,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1461,Z5196,Z1461,Z1461⟩,⟨(R Z2449 u109 109),(R Z5601 u102 102),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3566,Z7037,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,Z7309,(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R Z4691 u127 127),Z935,Z935⟩,⟨Z1773,Z5325,Z1773,Z1773⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z5737 u102 102) u127 127),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4093,Z7704,(R u7 Z341 7)⟩,⟨Z1128,Z4869,Z1128,Z1128⟩,⟨(R u7 Z1996 7),(R Z5428 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z6731,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z540,(R Z4316 u93 93),Z540,Z540⟩,⟨(R Z1338 u122 122),Z4984,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2233,(R Z5526 u93 93),Z2233,Z2233⟩,⟨Z3382,(R Z6878 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),Z4508,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1557,Z5220,Z1557,Z1557⟩,⟨(R u57 Z2509 57),(R (R Z5631 u109 109) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R Z7097 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,Z7155,(R u1 Z13 1)⟩,⟨(R u80 Z809 80),(R Z4547 u102 102),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1606,(R Z5247 u102 102),Z1606,Z1606⟩,⟨(R u116 Z2599 116),(R Z5660 u102 102),(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3947,(R Z7522 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4788 u102 102),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1823,(R Z5352 u102 102),Z1823,Z1823⟩,⟨Z2831,Z5802,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z418 65),(R Z4200 u93 93),(R Z7749 u28 28),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R Z4902 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,(R (R Z5456 u102 102) u109 109),Z2053,Z2053⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6760 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z589 80),(R Z4374 u93 93),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1384,(R Z5009 u102 102),Z1384,Z1384⟩,⟨(R Z2266 u42 42),(R (R Z5561 u93 93) u109 109),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3446,(R Z6907 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3752,(R Z7223 u108 108),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z4624 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,Z5278,Z1659,Z1659⟩,⟨(R u116 Z2645 116),Z5687,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4020 u109 109),(R Z7589 u28 28),(R Z296 u102 102)⟩,⟨(R u117 Z1053 117),(R Z4817 u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1857,Z5383,Z1857,Z1857⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5831 u109 109) u127 127),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z470 106),Z4248,Z7779,(R u106 Z470 106)⟩,⟨(R u84 Z1226 84),(R Z4944 u109 109),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2099 57),(R (R Z5487 u109 109) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3304 126),Z6815,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4418 u93 93) u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u84 Z1429 84),Z5037,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2402,(R (R Z5586 u93 93) u127 127),Z2402,Z2402⟩,⟨Z3524,(R Z6992 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,Z7265,(R u65 Z63 65)⟩,⟨(R u84 Z902 84),Z4663,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1728,Z5310,Z1728,Z1728⟩,⟨(R u116 Z2697 116),(R Z5723 u102 102),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4064,Z7634,(R u71 Z327 71)⟩,⟨Z1112,Z4843,Z1112,Z1112⟩,⟨(R u46 Z1939 46),(R Z5407 u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z2946 57),Z5866,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z503,Z4286,(R Z7845 u108 108),Z503⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4967 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2198,(R Z5512 u93 93),Z2198,Z2198⟩,⟨Z3351,(R Z6852 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),(R Z4466 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5203,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5606 u102 102),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3574,Z7044,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R Z7333 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z942 u20 20),Z4722,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,(R (R Z5329 u93 93) u102 102),Z1788,Z1788⟩,⟨(R u117 Z2757 117),(R Z5745 u102 102),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4099,(R Z7714 u108 108),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z4875 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z5432 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),Z6740,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z545,(R Z4326 u102 102),Z545,Z545⟩,⟨Z1352,Z4989,Z1352,Z1352⟩,⟨(R Z2237 u108 108),(R (R Z5531 u93 93) u127 127),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3388,Z6887,Z3388,Z3388⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4522 u102 102) u109 109),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1563,(R (R Z5224 u93 93) u102 102),Z1563,Z1563⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5637 u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3619,Z7107,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R Z7169 u108 108),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z4592 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5252,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2626,Z5673,Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3986,(R Z7528 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1010 84),Z4796,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1831,Z5357,Z1831,Z1831⟩,⟨(R Z2848 u53 53),(R Z5810 u127 127),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4210 u102 102),(R Z7754 u28 28),(R u65 Z427 65)⟩,⟨Z1191,(R Z4926 u102 102),Z1191,Z1191⟩,⟨Z2073,(R Z5462 u102 102),Z2073,Z2073⟩,⟨(R u126 Z3201 126),Z6772,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z609,(R Z4386 u93 93),Z609,Z609⟩,⟨Z1389,Z5022,Z1389,Z1389⟩,⟨(R u46 Z2304 46),(R Z5566 u93 93),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3491,Z6918,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,Z7235,(R u65 Z34 65)⟩,⟨Z882,(R Z4638 u109 109),Z882,Z882⟩,⟨(R u1 Z1672 1),(R Z5285 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z5693,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z306 7),Z4030,(R (R Z7593 u28 28) u108 108),(R u7 Z306 7)⟩,⟨Z1076,Z4826,Z1076,Z1076⟩,⟨Z1871,(R Z5389 u127 127),Z1871,Z1871⟩,⟨(R u116 Z2910 116),Z5840,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z480,(R Z4252 u127 127),Z7798,Z480⟩,⟨(R u57 Z1242 57),Z4950,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5492,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3317,Z6830,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z679 80),(R Z4427 u102 102),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1433,(R Z5046 u127 127),Z1433,Z1433⟩,⟨Z2413,Z5591,Z2413,Z2413⟩,⟨Z3531,(R (R Z6997 u28 28) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,Z7275,(R u65 Z67 65)⟩,⟨(R u84 Z906 84),(R Z4671 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 Z1746 106),Z5314,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z5727 u102 102) u109 109),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4071,(R Z7649 u28 28),(R u71 Z331 71)⟩,⟨Z1118,(R Z4850 u102 102),Z1118,Z1118⟩,⟨(R u7 Z1981 7),(R Z5417 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z518,Z4291,Z518,Z518⟩,⟨Z1317,(R Z4974 u93 93),Z1317,Z1317⟩,⟨Z2210,(R Z5516 u93 93),Z2210,Z2210⟩,⟨Z3357,(R Z6859 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4478,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u126 Z1544 126),Z5209,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2459,Z5620,Z2459,Z2459⟩,⟨Z3591,Z7050,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z156,Z3866,(R (R Z7358 u28 28) u108 108),Z156⟩,⟨(R u84 Z947 84),(R Z4732 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1799,(R Z5335 u93 93),Z1799,Z1799⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z5752 u102 102) u127 127),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4111,(R Z7729 u108 108),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u7 Z1145 7),(R Z4881 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z5437,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3034 57),Z6745,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z555,(R Z4340 u109 109),Z555,Z555⟩,⟨(R Z1363 u28 28),(R Z4994 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2247,(R (R Z5536 u93 93) u102 102),Z2247,Z2247⟩,⟨Z3415,(R Z6891 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u80 Z796 80),(R Z4527 u102 102),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1569,(R Z5229 u93 93),Z1569,Z1569⟩,⟨(R u121 Z2547 121),(R Z5642 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3639,Z7123,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z7203,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4602,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u80 Z1638 80),(R Z5259 u102 102),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2634 u52 52),Z5678,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z247,(R Z3995 u93 93),(R Z7557 u108 108),Z247⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4802 u102 102),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1842 u52 52),(R (R Z5365 u102 102) u109 109),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u117 Z2854 117),(R Z5818 u109 109),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z436,(R Z4223 u109 109),(R Z7762 u28 28),Z436⟩,⟨(R Z1203 u20 20),Z4932,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2078 u102 102),Z5475,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3231,Z6795,Z3231,Z3231⟩⟩,⟨⟨Z625,(R Z4394 u93 93),Z625,Z625⟩,⟨Z1393,(R Z5028 u127 127),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5574 u93 93),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3501,Z6950,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R Z7250 u28 28),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R (R Z4645 u109 109) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5290 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2657,Z5705,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),(R Z4046 u127 127),Z7607,(R u71 Z318 71)⟩,⟨Z1088,Z4832,Z1088,Z1088⟩,⟨(R Z1897 u53 53),(R Z5394 u109 109),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2920,Z5850,Z2920,Z2920⟩⟩,⟨⟨(R u106 Z485 106),(R Z4260 u93 93),(R Z7812 u108 108),(R u106 Z485 106)⟩,⟨(R u121 Z1265 121),Z4954,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5500,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3323,(R Z6841 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z686,Z4442,Z686,Z686⟩,⟨(R u84 Z1438 84),(R Z5056 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2427,Z5596,Z2427,Z2427⟩,⟨Z3547,(R Z7018 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,Z7284,(R u65 Z71 65)⟩,⟨Z910,Z4683,Z910,Z910⟩,⟨(R Z1761 u102 102),(R Z5319 u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5732 u102 102),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4087,(R Z7692 u28 28),(R u7 Z335 7)⟩,⟨Z1124,(R Z4856 u102 102),Z1124,Z1124⟩,⟨(R u7 Z1990 7),(R (R Z5423 u93 93) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z6720,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z525,Z4308,Z525,Z525⟩,⟨Z1328,Z4979,Z1328,Z1328⟩,⟨Z2226,(R (R Z5521 u93 93) u102 102),Z2226,Z2226⟩,⟨Z3375,Z6866,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),Z4490,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1553,Z5215,Z1553,Z1553⟩,⟨(R u80 Z2490 80),(R Z5626 u109 109),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3606,Z7083,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3881,(R Z7379 u108 108),(R Z165 u20 20)⟩,⟨Z969,Z4771,Z969,Z969⟩,⟨Z1814,Z5340,Z1814,Z1814⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z5793 u109 109),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4119 u127 127),(R (R Z7737 u28 28) u108 108),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z4886,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,(R Z5443 u102 102),Z2030,Z2030⟩,⟨(R u121 Z3058 121),Z6751,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z574,Z4350,Z574,Z574⟩,⟨Z1370,Z4999,Z1370,Z1370⟩,⟨Z2251,(R (R (R Z5541 u93 93) u102 102) u127 127),Z2251,Z2251⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z800 80),(R Z4532 u102 102),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1584,(R (R Z5234 u93 93) u127 127),Z1584,Z1584⟩,⟨Z2560,Z5650,Z2560,Z2560⟩,⟨Z3645,(R (R Z7133 u28 28) u108 108),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34194 ok34194)
