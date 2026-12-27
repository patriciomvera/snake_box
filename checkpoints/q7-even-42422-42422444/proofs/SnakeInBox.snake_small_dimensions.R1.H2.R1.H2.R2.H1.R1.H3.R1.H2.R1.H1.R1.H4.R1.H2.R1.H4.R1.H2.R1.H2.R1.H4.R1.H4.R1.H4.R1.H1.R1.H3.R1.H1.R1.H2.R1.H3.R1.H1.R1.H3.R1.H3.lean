import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s32116 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900819990092513334) (lf 90117) (lf 90117)) (node (lf 88255274414891845003001860) (lf 7822257255745224917044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575462789254) (lf 134701583761450) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906676941) (lf 7674638258362913259556) (lf 15906676941) (lf 15906676941))) (node (node (lf 221195) (lf 954848888546983964) (lf 221195) (lf 221195)) (node (lf 129205167055019) (lf 1053942375477149750) (lf 129205167055019) (lf 129205167055019)) (node (lf 8117504253868195217548) (lf 6789149491433807593480) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3326221)) (node (node (lf 14161240211) (lf 954857684640038952) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 109958679756872) (lf 12282388643) (lf 12282388643)) (node (lf 1761491) (lf 765688909446594572) (lf 1761491) (lf 1761491)) (lf 3309887)) (node (node (lf 981871590655615122) (lf 136347495694376) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416589985) (lf 1053959968065929302) (lf 12416589985) (lf 12416589985)) (node (lf 57731139264581) (lf 6125057705276382412822) (lf 57731139264581) (lf 57731139264581)) (lf 3391859))) (node (node (node (lf 1597575) (lf 954873077803057163) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 8412670159695316156468) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027399367) (lf 5682227753418909384712) (lf 14027399367) (lf 14027399367)) (node (lf 811059) (lf 7231952430489609371686) (lf 811059) (lf 811059))) (node (node (lf 774704907479523460) (lf 8486313007608072929308) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 97318390292645) (lf 9150485882748046737466) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750363153) (lf 891787497708175368) (lf 53331750363153) (lf 53331750363153)) (lf 3277083)) (node (node (lf 117110136348821) (lf 1035926877187244072) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296319124) (lf 981896875395989580) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16644751572) (lf 675621314945531924) (lf 16644751572) (lf 16644751572)) (lf 3457357)) (node (node (lf 121506572230797) (lf 819749696624312364) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235342531) (lf 126451354222688) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820014244) (lf 7674611229068567592982) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 810733703893778460))) (node (node (node (lf 10000343173) (lf 1026937272333533268) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 1116991671688233012) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314768067) (lf 6789068426640514777096) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986798679) (lf 936842187961401386) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 8486403079600620503068) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 1053944574500405306) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 6272559594774731063308) (lf 6107586579) (lf 6107586579)) (lf 3457321)) (node (node (lf 118209782210711) (lf 1116994970222805032) (lf 118209782210711) (lf 118209782210711)) (node (lf 101167352037526) (lf 963886874932985940) (lf 101167352037526) (lf 101167352037526)) (node (lf 990912328639266970) (lf 7674584206371291693076) (lf 990912328639266970) (lf 990912328639266970)) (lf 3539287)) (node (node (lf 10805829783) (lf 918828888426643500) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 1103489669972656136) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243881) (lf 6272640667264605274138) (lf 62129454243881) (lf 62129454243881)) (lf 117656804573224))) (node (node (node (lf 1237127) (lf 128649974775819) (lf 1237127) (lf 1237127)) (node (lf 31339370061833) (lf 918834387058524214) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912724082885) (lf 6051252706886319079432) (lf 114912724082885) (lf 114912724082885)) (node (lf 3195139) (lf 108858631045182) (lf 3195139) (lf 3195139))) (node (node (lf 14026940553) (lf 9150566931048665137180) (lf 14026940553) (lf 14026940553)) (node (lf 62125695672361) (lf 954873078608461896) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832804051) (lf 7674521151578461880332) (lf 14832804051) (lf 14832804051)) (lf 3473717)) (node (node (lf 1261038684136980500) (lf 981901273039798312) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 136351858475188) (lf 9150621005030519259220) (lf 136351858475188) (lf 136351858475188)) (node (lf 7181475939) (lf 909808493555859476) (lf 7181475939) (lf 7181475939)) (lf 3539301)) (node (node (lf 12013838499) (lf 94565516967980) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 134700241584150) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 108807751488355205487591464) (lf 7674674284960909033504) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 819754091852234763)))) (node (node (node (node (lf 155659) (lf 963870384875814966) (lf 155659) (lf 155659)) (node (lf 99517413499013) (lf 7822320306140008218676) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 134701986414640) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 7674728330355460833316) (lf 1925351) (lf 1925351))) (node (node (lf 42334217805837) (lf 1116978477548240924) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944579064430763) (lf 1026920778115612726) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8707854109071898083468) (lf 747672311913824264) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3260687)) (node (node (lf 1946329093) (lf 1026915279751708712) (lf 1946329093) (lf 1946329093)) (node (lf 6863008549520194945170) (lf 1026930673720262728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761431) (lf 7453313345080875483148) (lf 1761431) (lf 1761431)) (lf 3195205)) (node (node (lf 1286173) (lf 1053968763756265512) (lf 1286173) (lf 1286173)) (node (lf 12349472928) (lf 119854284406874) (lf 12349472928) (lf 12349472928)) (node (lf 1603338648727339044) (lf 7231862349700968775702) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3252619))) (node (node (node (lf 873787397950718084) (lf 1026930675263766600) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 9150539922645040398388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490495625) (lf 6272523563778688778248) (lf 13490495625) (lf 13490495625)) (node (lf 2007219) (lf 828753597881057318) (lf 2007219) (lf 2007219))) (node (node (lf 918828892453707908) (lf 6863008536317934354460) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130303739125925) (lf 9150503897146556252218) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724066449) (lf 7453367386077380771848) (lf 114912724066449) (lf 114912724066449)) (lf 3490077)) (node (node (lf 954862087519248530) (lf 918834384642424872) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499191) (lf 1035940071327137868) (lf 1499191) (lf 1499191)) (node (lf 50033349713947) (lf 6125039689778361270292) (lf 50033349713947) (lf 50033349713947)) (lf 3293521)) (node (node (lf 990879889489084564) (lf 7379535393577343860780) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 136347495825504) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 828744801788035094) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 954848888546885643))) (node (node (node (lf 11074117765) (lf 1117009263874179083) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061863) (lf 1053941276368257076) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173263995074) (lf 666607518621007880) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8121032761) (lf 7674737344151785357360) (lf 8121032761) (lf 8121032761))) (node (node (lf 5435957261) (lf 9150503880653881835548) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 1035930176393625658) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 7231790286609372577804) (lf 14295916691) (lf 14295916691)) (lf 3375405)) (node (node (lf 963870386419851398) (lf 109957605818408) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825655861) (lf 8412697198885266473044) (lf 3825655861) (lf 3825655861)) (node (lf 14832804045) (lf 7674593213570546450452) (lf 14832804045) (lf 14832804045)) (lf 3473755)) (node (node (lf 1302679) (lf 954857685445673004) (lf 1302679) (lf 1302679)) (node (lf 125908377215173) (lf 1103463281961631756) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642341) (lf 792718203792261146) (lf 66528037642341) (lf 66528037642341)) (lf 126452897726504))) (node (node (node (lf 2751537157) (lf 136347495694347) (lf 2751537157) (lf 2751537157)) (node (lf 89464347826477860678582308) (lf 954863184077553718) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 121509793849541) (lf 7305631303900850290696) (lf 121509793849541) (lf 121509793849541)) (node (lf 3547567) (lf 891820485338775620) (lf 3547567) (lf 3547567))) (node (node (lf 7674638256168252833928) (lf 1116978477548699676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 954873079682203720) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 693631315408535564) (lf 117112149942421) (lf 117112149942421)) (lf 3408183)) (node (node (lf 1269787) (lf 1117009263874179112) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 981902372954128470) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181459491) (lf 7674728321559367811092) (lf 7181459491) (lf 7181459491)) (lf 3457383)) (node (node (lf 15235080355) (lf 9150620983040286703660) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 1103478676735262756) (lf 56630687883331) (lf 56630687883331)) (node (lf 199018785882154) (lf 7674737335355692335136) (lf 199018785882154) (lf 199018785882154)) (lf 918833285130780683)))) (node (node (node (node (lf 548899) (lf 1035927978913873974) (lf 548899) (lf 548899)) (node (lf 810742502000967812) (lf 900818889037381684) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259986953) (lf 1103496271069052996) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161873) (lf 936838889426518052) (lf 7584161873) (lf 7584161873))) (node (node (lf 95117487743109) (lf 774704905331245084) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131685) (lf 1116992771199991862) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 6789194527430081380360) (lf 1712209) (lf 1712209)) (lf 3162391)) (node (node (lf 5704687637) (lf 837768490630152232) (lf 5704687637) (lf 5704687637)) (node (lf 11363446580124630417428) (lf 1053952271484534856) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 118211661586583) (lf 909804097522712588) (lf 118211661586583) (lf 118211661586583)) (lf 3227975)) (node (node (lf 18143888187405) (lf 1117021358502264872) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 1035947768579670106) (lf 5033730115) (lf 5033730115)) (node (lf 130307497681093) (lf 6272640665065582018582) (lf 130307497681093) (lf 130307497681093)) (lf 3473785))) (node (node (node (lf 2483101701) (lf 981896874993221643) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 9150548929844295155764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50032947060803) (lf 7674476113383164837896) (lf 50032947060803) (lf 50032947060803)) (node (lf 134155586912434) (lf 909818391173873702) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 81605370723245044590002182) (lf 9150404801462079504412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 963872581281824826) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027423888) (lf 891787499989942280) (lf 14027423888) (lf 14027423888)) (lf 3309861)) (node (node (lf 1237015) (lf 1035927976698888232) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 8486529206778466173004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558295504352788506) (lf 7231844334202947633172) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424597)) (node (node (lf 1302559) (lf 8412553061706957799468) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 1117019159479058534) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 7674737329858134196246) (lf 15503777959) (lf 15503777959)) (lf 1116978477548142603))) (node (node (node (lf 13221798021) (lf 117655261069323) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 8043618185729653817398) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388921869) (lf 6272568599774962565128) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007261) (lf 7453367412465659838520) (lf 2007261) (lf 2007261))) (node (node (lf 5436088337) (lf 8634031075386093895708) (lf 5436088337) (lf 5436088337)) (node (lf 1450159) (lf 7822338331533634011208) (lf 1450159) (lf 1450159)) (node (lf 14698569923) (lf 666609717644263436) (lf 14698569923) (lf 14698569923)) (lf 3522861)) (node (node (lf 3825393685) (lf 109958679560232) (lf 3825393685) (lf 3825393685)) (node (lf 8120639543) (lf 1026937269984690260) (lf 8120639543) (lf 8120639543)) (node (lf 1794263) (lf 792714902438805524) (lf 1794263) (lf 1794263)) (lf 3440993)) (node (node (lf 10805829789) (lf 963864884700430380) (lf 10805829789) (lf 10805829789)) (node (lf 117111747289221) (lf 134699570495500) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738601) (lf 6493992592248802672672) (lf 66527500738601) (lf 66527500738601)) (lf 918828887084204043))) (node (node (node (lf 79791760605864921497911300) (lf 126451354222603) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 8486466144289054965814) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 6272631650169745866760) (lf 121510062301381) (lf 121510062301381)) (lf 3227913)) (node (node (lf 10134659219) (lf 1035913683719208988) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 8412697192288196706376) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 738667311682322444) (lf 121510330671253) (lf 121510330671253)) (lf 3391803)) (node (node (lf 85232590957989897410068490) (lf 1117010363385823272) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816283967642) (lf 1035945568885276758) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789603) (lf 936830093333495828) (lf 15369789603) (lf 15369789603)) (lf 3391851)) (node (node (lf 1351717) (lf 7379517383576880857140) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 134701181108260) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307900137643) (lf 6494001601647080685604) (lf 130307900137643) (lf 130307900137643)) (lf 963869282075574283)))) (node (node (node (node (lf 1335429) (lf 954865381221548043) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 918833287546896436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 1103496271471706186) (lf 57729796874249) (lf 57729796874249)) (node (lf 974947) (lf 792724798043455526) (lf 974947) (lf 974947))) (node (node (lf 95118293049477) (lf 7527082315773431414812) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351106279510458404) (lf 8412616119798322495546) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62127843418185) (lf 7231952413996934955016) (lf 62127843418185) (lf 62127843418185)) (lf 3408153)) (node (node (lf 117108525670547) (lf 963869282075574312) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740181) (lf 9150539935839179931724) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711868617) (lf 6124994653782087483412) (lf 16711868617) (lf 16711868617)) (lf 3162443)) (node (node (lf 1279039888305586188) (lf 7896017206044386557996) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 1117012562409291866) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260036) (lf 7674593214670058078230) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 963886874261880843) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1026919677798645812) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 5903624711100845686792) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007221) (lf 792726999885283370) (lf 2007221) (lf 2007221))) (node (node (lf 1302663) (lf 837755300114546716) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907596) (lf 981886980865081402) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 5682263784414951669772) (lf 6107603027) (lf 6107603027)) (lf 3260711)) (node (node (lf 47832446984211) (lf 981886979388424232) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107859607) (lf 9150621000632472748108) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569931) (lf 6272631656766815633428) (lf 14698569931) (lf 14698569931)) (lf 3359063)) (node (node (lf 2080595991) (lf 7527172396562072010796) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 1103472077786349576) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498697) (lf 936831192845123606) (lf 57731273498697) (lf 57731273498697)) (lf 100059182333963))) (node (node (node (lf 188423) (lf 1117012562409111563) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 7822320307239519846454) (lf 57727649128485) (lf 57727649128485)) (node (lf 12248998395249496195084) (lf 7305586267904576503816) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 991329) (lf 891813888269008952) (lf 991329) (lf 991329))) (node (node (lf 11879456909) (lf 963856088607408156) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 8486421118188385828936) (lf 1450033) (lf 1450033)) (node (lf 186922681647172) (lf 6272568601973985820684) (lf 186922681647172) (lf 186922681647172)) (lf 3326257)) (node (node (lf 2214764553) (lf 112156629106728) (lf 2214764553) (lf 2214764553)) (node (lf 12416639157) (lf 1117009263874277460) (lf 12416639157) (lf 12416639157)) (node (lf 6510223393) (lf 792714905257377812) (lf 6510223393) (lf 6510223393)) (lf 3391845)) (node (node (lf 2617548835) (lf 981879284283686956) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 1103489670777962516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129453998121) (lf 7674593220167616217120) (lf 62129453998121) (lf 62129453998121)) (lf 1053936877918584843))) (node (node (node (lf 900799099506311300) (lf 136347495825419) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129204361732267) (lf 981884781841825846) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323533) (lf 7305649318299359805448) (lf 130306155323533) (lf 130306155323533)) (lf 3195149)) (node (node (lf 10403111059) (lf 810742494416699432) (lf 10403111059) (lf 10403111059)) (node (lf 12550840499) (lf 9150566955237920948296) (lf 12550840499) (lf 12550840499)) (node (lf 1540295949585891398) (lf 747674510937079820) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3522875)) (node (node (lf 120407060603027) (lf 1117012562409111592) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732412989545260630046) (lf 1026938370301657174) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442819) (lf 6789122477532624715798) (lf 15772442819) (lf 15772442819)) (lf 3539307)) (node (node (lf 55528894308389) (lf 8486322028001467220020) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 1103489671985922086) (lf 127008023044291) (lf 127008023044291)) (node (lf 1062978719843958954) (lf 6789167521225479897124) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1026919680147488820))))) (node (node (node (node (node (lf 155653) (lf 900819985864507403) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 837768493180338228) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575395639430) (lf 1103483075587145776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676909) (lf 792723701350400036) (lf 15906676909) (lf 15906676909))) (node (node (lf 352267) (lf 85768349745180) (lf 352267) (lf 352267)) (node (lf 129205167022243) (lf 100063075106870) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707800064226900869260) (lf 747672309095251976) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3162383)) (node (node (lf 7748434236364146507923) (lf 963864884028997672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 1117002666804510792) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 7674638245168773726220) (lf 14430134471) (lf 14430134471)) (lf 3350935)) (node (node (lf 981886983952629915) (lf 1035953265466703912) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1507504) (lf 1117010363386036310) (lf 1507504) (lf 1507504)) (node (lf 55531981545509) (lf 6272631657866327261206) (lf 55531981545509) (lf 55531981545509)) (lf 3424627))) (node (node (node (lf 1335443) (lf 963880280480464968) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 8486457135990288580660) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614601) (lf 5903588682303826657288) (lf 114912455614601) (lf 114912455614601)) (node (lf 679987) (lf 7305739406784581795878) (lf 679987) (lf 679987))) (node (node (lf 918820095555379332) (lf 8633886960198017777692) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318390292621) (lf 7822338323837052616762) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 936823494652968968) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3293467)) (node (node (lf 117110136283269) (lf 98963563118632) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 981896876469731404) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16644751560) (lf 6051225691885624573972) (lf 16644751560) (lf 16644751560)) (lf 3490125)) (node (node (lf 88521223348365) (lf 8412535047308448284716) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 1117019159478976608) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 765694407004733462) (lf 1892455) (lf 1892455)) (lf 810733698323546123))) (node (node (node (lf 11074084997) (lf 1026937269984591883) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174565) (lf 1026919678603984948) (lf 31338833174565) (lf 31338833174565)) (node (lf 119860459299010) (lf 666607515802435592) (lf 119860459299010) (lf 119860459299010)) (node (lf 7986798647) (lf 828759095439196208) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 900805694897848348) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 102262098362426) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 6493920523659648335884) (lf 14430150867) (lf 14430150867)) (lf 3522857)) (node (node (lf 819742003734659206) (lf 918844280247222312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617260679318) (lf 963886876006727764) (lf 100617260679318) (lf 100617260679318)) (node (lf 14832853205) (lf 738671709728833556) (lf 14832853205) (lf 14832853205)) (lf 3359067)) (node (node (lf 1319071) (lf 918828889500385324) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 1103490769484300296) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755017) (lf 6789149501329412243482) (lf 66527500755017) (lf 66527500755017)) (lf 9060483112))) (node (node (node (lf 1368199) (lf 9060614240) (lf 1368199) (lf 1368199)) (node (lf 57728186064937) (lf 9150503894947532996662) (lf 57728186064937) (lf 57728186064937)) (node (lf 121510062301387) (lf 6125039683181291503624) (lf 121510062301387) (lf 121510062301387)) (node (lf 3252619) (lf 936859778536783934) (lf 3252619) (lf 3252619))) (node (node (lf 11879587985) (lf 1026906483659112476) (lf 11879587985) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 8412670170690432434248) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916741) (lf 675616916899020812) (lf 14295916741) (lf 14295916741)) (lf 3506485)) (node (node (lf 1261038683465875464) (lf 116554675683368) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1531963) (lf 1053958868554301524) (lf 1531963) (lf 1531963)) (node (lf 6778806307) (lf 936830091722735636) (lf 6778806307) (lf 6778806307)) (lf 3359079)) (node (node (lf 15235063971) (lf 1116987273641721900) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1103472079396962336) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 828750299346173984) (lf 1925227) (lf 1925227)) (lf 837768495797583924)))) (node (node (node (node (lf 286731) (lf 981884780365135883) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 8043681235024925491252) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 134702523285560) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925295) (lf 882795693897973796) (lf 1925295) (lf 1925295))) (node (node (lf 80999653353768227677749252) (lf 6641602571436743295004) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053944578930204834) (lf 9150611981338590085174) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5436465227) (lf 6494019600652427411464) (lf 5436465227) (lf 5436465227)) (lf 3293455)) (node (node (lf 3557007381) (lf 94565516541992) (lf 3557007381) (lf 3557007381)) (node (lf 1482805) (lf 9150611991234194735176) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 7674674273965792755724) (lf 14430036119) (lf 14430036119)) (lf 3227973)) (node (node (lf 18143888236565) (lf 126451354222632) (lf 18143888236565) (lf 18143888236565)) (node (lf 12349472928) (lf 1117012562409160794) (lf 12349472928) (lf 12349472928)) (node (lf 13134550210374361710628) (lf 7453223278585886048278) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3375481))) (node (node (node (lf 1089541) (lf 1035937874518523976) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 8043744285419708792884) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399305) (lf 6493884492663606050824) (lf 14027399305) (lf 14027399305)) (node (lf 1859795) (lf 91266444935206) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 7822239228152575868956) (lf 647185) (lf 647185)) (node (lf 130303739125901) (lf 954865382027067450) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027423944) (lf 7674728314962298044424) (lf 14027423944) (lf 14027423944)) (lf 3522845)) (node (node (lf 954862087049461892) (lf 981884780365135912) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772698647) (lf 1053954470105055308) (lf 31339772698647) (lf 31339772698647)) (node (lf 190221619183690) (lf 6493974571253223391252) (lf 190221619183690) (lf 190221619183690)) (lf 3342673)) (node (node (lf 990879889489084556) (lf 7822257251347178405932) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412161093) (lf 1035953266137808996) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007367) (lf 7453367393773962166294) (lf 15504007367) (lf 15504007367)) (lf 963856087935844363))) (node (node (node (lf 13221601413) (lf 981902372551442443) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 1116991671688364084) (lf 26940786663433) (lf 26940786663433)) (node (lf 128657491845314) (lf 5903633718300100444168) (lf 128657491845314) (lf 128657491845314)) (node (lf 1693419988264484920) (lf 7674755358550294872112) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 3288473609) (lf 954848889352650780) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 9150620990736868098106) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 7305577262904345001996) (lf 14698602707) (lf 14698602707)) (lf 3440941)) (node (node (lf 7896026205551422750854) (lf 1026930672914726952) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524279136309) (lf 8486484175180238897236) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832803997) (lf 747678908983590932) (lf 14832803997) (lf 14832803997)) (lf 3490139)) (node (node (lf 1318945) (lf 8412670155297269645356) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 1103472078054785036) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454227529) (lf 828747000811290650) (lf 62129454227529) (lf 62129454227529)) (lf 9060614184))) (node (node (node (lf 4899020805) (lf 125351842578443) (lf 4899020805) (lf 4899020805)) (node (lf 89464347826474012186542088) (lf 9150539923744552026166) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 130305886871749) (lf 7674566185375712411656) (lf 130305886871749) (lf 130305886871749)) (node (lf 3383707) (lf 936856481612562500) (lf 3383707) (lf 3383707))) (node (node (lf 1204243) (lf 8486529180390187106332) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 963880277863219272) (lf 11879686289) (lf 11879686289)) (node (lf 14832804037) (lf 7674566187574735667212) (lf 14832804037) (lf 14832804037)) (lf 3473719)) (node (node (lf 50031738724379) (lf 981902372551442472) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550815914) (lf 981902374027870294) (lf 12550815914) (lf 12550815914)) (node (lf 15504023779) (lf 7674737328758622568468) (lf 15504023779) (lf 15504023779)) (lf 3178857)) (node (node (lf 12013887651) (lf 9150638997438796218412) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1103483074781839396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630361895557480490) (lf 891800694129475616) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 954862086109429812)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100063074762763) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 9150485879449511854132) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874309) (lf 134703328591940) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161841) (lf 6494019617145101828134) (lf 7584161841) (lf 7584161841))) (node (node (lf 95118293082253) (lf 9150359765465805717532) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 7527172404258653405242) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 792708305369038856) (lf 53331750412365) (lf 53331750412365)) (lf 3227927)) (node (node (lf 46732801187861) (lf 900818886352863272) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 1117002666804641864) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430036119) (lf 936825695286984716) (lf 14430036119) (lf 14430036119)) (lf 3293511)) (node (node (lf 1279039888305635348) (lf 136347495825448) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 9150621008329054142554) (lf 5033746499) (lf 5033746499)) (node (lf 130307497681061) (lf 6494001593950499291158) (lf 130307497681061) (lf 130307497681061)) (lf 3506553))) (node (node (node (lf 4630585349) (lf 1053954470104891403) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 981883681256456244) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979623499) (lf 630578721601978376) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 936839988938145830) (lf 2040053) (lf 2040053))) (node (node (lf 1187975) (lf 7379535384781250838556) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 963872582355566650) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027391120) (lf 7674755336560062316552) (lf 14027391120) (lf 14027391120)) (lf 3162407)) (node (node (lf 5838659603) (lf 100063074762792) (lf 5838659603) (lf 5838659603)) (node (lf 93696104703966975552176150) (lf 1026932872743518284) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832853195) (lf 7674566191972782178324) (lf 14832853195) (lf 14832853195)) (lf 3473749)) (node (node (lf 2214846491) (lf 8633913990591875072044) (lf 2214846491) (lf 2214846491)) (node (lf 97926090784102505085681668) (lf 1117021358502314090) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008761233574) (lf 891795196571336726) (lf 127008761233574) (lf 127008761233574)) (lf 94560953106443))) (node (node (node (lf 7231862348606289805445) (lf 1117010363385823243) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 837769592691966006) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 6493929528659879837704) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941725) (lf 7674728341350577111096) (lf 1941725) (lf 1941725))) (node (node (lf 5436219409) (lf 954848890426392604) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 8043699260418551283784) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 5682272791614206427148) (lf 14698569875) (lf 14698569875)) (lf 3178801)) (node (node (lf 2214780937) (lf 1117002666804314152) (lf 2214780937) (lf 2214780937)) (node (lf 3825639465) (lf 1035944469373648980) (lf 3825639465) (lf 3825639465)) (node (lf 1794207) (lf 7305703368091958116372) (lf 1794207) (lf 1794207)) (lf 3490145)) (node (node (lf 10805813393) (lf 963864885774172204) (lf 10805813393) (lf 10805813393)) (node (lf 125907840311429) (lf 1103464382010146836) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139051561) (lf 738678306798600224) (lf 57731139051561) (lf 57731139051561)) (lf 954857688062918700))) (node (node (node (lf 110510650499205) (lf 128650377510923) (lf 110510650499205) (lf 110510650499205)) (node (lf 90067113590792198824411146) (lf 963870383332311094) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323589) (lf 6493992579054663139336) (lf 130306155323589) (lf 130306155323589)) (lf 3260681)) (node (node (lf 10403094675) (lf 9150620974244193681436) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 8486484168583169130568) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 6272640659568023879692) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440955)) (node (node (lf 87421711769747) (lf 119853210615848) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816283967642) (lf 1053959967663194198) (lf 102816283967642) (lf 102816283967642)) (node (lf 15772475619) (lf 693636812966674454) (lf 15772475619) (lf 15772475619)) (lf 3441003)) (node (node (lf 55528088969251) (lf 7822239241346715402292) (lf 55528088969251) (lf 55528088969251)) (node (lf 118210990497987) (lf 1103475378334548006) (lf 118210990497987) (lf 118210990497987)) (node (lf 15772442827) (lf 6789149506826970382372) (lf 15772442827) (lf 15772442827)) (lf 981883680853491723)))) (node (node (node (node (lf 1597573) (lf 102262098051083) (lf 1597573) (lf 1597573)) (node (lf 1026919682631049348) (lf 9150503893848021368884) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12101532530700077006856) (lf 134703731245130) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 974931) (lf 7674638259462424887334) (lf 974931) (lf 974931))) (node (node (lf 112710479093893) (lf 8043591149838238384156) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510458380) (lf 8486403096093294919738) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192781) (lf 7305739390291907379208) (lf 62128917192781) (lf 62128917192781)) (lf 3490073)) (node (node (lf 117110136283283) (lf 981883680853491752) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 963882476886474828) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711852233) (lf 6493929535256949604372) (lf 16711852233) (lf 16711852233)) (lf 3195211)) (node (node (lf 88521223397525) (lf 810742497369554988) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1035953265466703968) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260004) (lf 747680008495218710) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 981901273039798283) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1035926877187604532) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 6051198663690790535176) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147495) (lf 828755796904312874) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 9150422815860589019164) (lf 1433735) (lf 1433735)) (node (lf 1062944631225090188) (lf 9150566947541339553850) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107619411) (lf 5903624713299868942348) (lf 6107619411) (lf 6107619411)) (lf 3309863)) (node (node (lf 84023517546408279781031942) (lf 102261024309288) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617327796375) (lf 1053954470507790412) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569883) (lf 6493992585651732906004) (lf 14698569883) (lf 14698569883)) (lf 3408215)) (node (node (lf 4228112411) (lf 8043681230626878980140) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 1103473177297993736) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498665) (lf 7674566195271317061658) (lf 57731273498665) (lf 57731273498665)) (lf 109960223064104))) (node (node (node (lf 319495) (lf 125351037239307) (lf 319495) (lf 319495)) (node (lf 31338833158153) (lf 900819987475267638) (lf 31338833158153) (lf 31338833158153)) (node (lf 1495239061920104460) (lf 7674521149379438624776) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 925793) (lf 7674755362948341383224) (lf 925793) (lf 925793))) (node (node (lf 14026940557) (lf 963856089681149980) (lf 14026940557) (lf 14026940557)) (node (lf 26941189365801) (lf 8633995070778330677320) (lf 26941189365801) (lf 26941189365801)) (node (lf 186922681647124) (lf 6493929530858903093260) (lf 186922681647124) (lf 186922681647124)) (lf 3375413)) (node (node (lf 3825475605) (lf 1026932871938015272) (lf 3825475605) (lf 3825475605)) (node (lf 136901614297269) (lf 1026937270790029396) (lf 136901614297269) (lf 136901614297269)) (node (lf 193520556703776) (lf 7674674278363839266836) (lf 193520556703776) (lf 193520556703776)) (lf 3424613)) (node (node (lf 2886000675) (lf 9150566939844758159404) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 1103490770289606676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500509225) (lf 747685506053357600) (lf 66527500509225) (lf 66527500509225)) (lf 94565516541963))) (node (node (node (lf 109960357789828) (lf 774704900767809564) (lf 109960357789828) (lf 109960357789828)) (node (lf 102815948431523) (lf 9150566945342316298294) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793800333) (lf 7674584199774221926408) (lf 121509793800333) (lf 121509793800333)) (lf 3244301)) (node (node (lf 12013723795) (lf 819749693805658152) (lf 12013723795) (lf 12013723795)) (node (lf 12148170915) (lf 1026930672914923592) (lf 12148170915) (lf 12148170915)) (node (lf 1540295949585891350) (lf 6789167508031340363788) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3162431)) (node (node (lf 120409073885339) (lf 125351037239336) (lf 120409073885339) (lf 120409073885339)) (node (lf 1432179320012849198) (lf 9150611998930776129622) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15772442787) (lf 7231844335302459260950) (lf 15772442787) (lf 15772442787)) (lf 3285391)) (node (node (lf 55528088969221) (lf 819754095744565300) (lf 55528088969221) (lf 55528088969221)) (node (lf 963880284776317062) (lf 1103496269055787046) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726117) (lf 7453250307880231714852) (lf 15906726117) (lf 15906726117)) (lf 1035926879402246196))))) (node (node (node (node (node (lf 286725) (lf 954863185621057590) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 837768494254080052) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 1103489672657010736) (lf 1646665) (lf 1646665)) (node (lf 15906480301) (lf 7674674287159932289060) (lf 15906480301) (lf 15906480301))) (node (node (lf 614411) (lf 1026906483658653724) (lf 614411) (lf 614411)) (node (lf 837765199746654370) (lf 1116992771199860790) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8707854109071898132620) (lf 7305658325498614562824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3211535)) (node (node (lf 1220629) (lf 981879282806915112) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 8486529204579442917448) (lf 12550824099) (lf 12550824099)) (node (lf 14430134423) (lf 792710507210866700) (lf 14430134423) (lf 14430134423)) (lf 3547567)) (node (node (lf 981886983818403986) (lf 125351842578472) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1507488) (lf 1026940568519573594) (lf 1507488) (lf 1507488)) (node (lf 57731139018789) (lf 6493992586751244533782) (lf 57731139018789) (lf 57731139018789)) (lf 3506547))) (node (node (node (lf 1597587) (lf 981894675969933323) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 8634031088580233429044) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512009) (lf 6051162634893771505672) (lf 13490512009) (lf 13490512009)) (node (lf 1666396739890462770) (lf 7453313359374526644262) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 918828891648401540) (lf 810733702350274588) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577771) (lf 918836585008037946) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901283135817486237712) (lf 74773770518536) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3375389)) (node (node (lf 810733704834072708) (lf 1116991671687872552) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098977826827436180) (lf 9150566957436944203852) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16644735176) (lf 7674539170375017906196) (lf 16644735176) (lf 16644735176)) (lf 3178833)) (node (node (lf 121506840682637) (lf 819749697698054188) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 128650377511008) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 792716004769005590) (lf 57731273252903) (lf 57731273252903)) (lf 819740897712504843))) (node (node (node (lf 13221568645) (lf 116555749425159) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 9150611980239078457396) (lf 22542605918217) (lf 22542605918217)) (node (lf 128656552321218) (lf 7305577260705321746440) (lf 128656552321218) (lf 128656552321218)) (node (lf 7986667575) (lf 96764003074096) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 9150485866255372320796) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 1116994970223116346) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 6789068428839538032652) (lf 14698586323) (lf 14698586323)) (lf 3195179)) (node (node (lf 963857191810515078) (lf 954873077803057192) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515577) (lf 9150548947436481200212) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 6494001592850987663380) (lf 14832853197) (lf 14832853197)) (lf 3391835)) (node (node (lf 10671579287) (lf 9150503889449974857772) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 1103496267042521096) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500754985) (lf 747682207518474266) (lf 66527500754985) (lf 66527500754985)) (lf 6442778635))) (node (node (node (lf 1630343) (lf 7516979211) (lf 1630343) (lf 1630343)) (node (lf 57727649128457) (lf 8043735279319965663286) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 6789122469836043321352) (lf 130306155323595) (lf 130306155323595)) (node (lf 3318163) (lf 114356189265982) (lf 3318163) (lf 3318163))) (node (node (lf 14027071633) (lf 1035913683048071196) (lf 14027071633) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 8486457146985404858440) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916693) (lf 6272586616372495335436) (lf 14295916693) (lf 14295916693)) (lf 3522869)) (node (node (lf 1261038684136980488) (lf 1026937269984591912) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 34638576050203) (lf 9150639019429028773972) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 81370840285204) (lf 7181492323) (lf 7181492323)) (lf 3408231)) (node (node (lf 11476983971) (lf 1026915280557473836) (lf 11476983971) (lf 11476983971)) (node (lf 47833655337027) (lf 134700912672800) (lf 47833655337027) (lf 47833655337027)) (node (lf 199018786078794) (lf 7674728328156437577760) (lf 199018786078794) (lf 199018786078794)) (lf 900818890580885556)))) (node (node (node (node (lf 548875) (lf 100064618610742) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 900818887963639860) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 16442523710) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892527) (lf 891802893152731172) (lf 1892527) (lf 1892527))) (node (node (lf 81000833945388945089052676) (lf 7822194192156302082076) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1053944579064422562) (lf 9150620988537844842550) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5436465223) (lf 7674611221371986198536) (lf 5436465223) (lf 5436465223)) (lf 3326223)) (node (node (lf 5704491029) (lf 1116987273641295912) (lf 5704491029) (lf 5704491029)) (node (lf 1387139475112869924) (lf 1035937872975020104) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134471) (lf 828739304229896204) (lf 14430134471) (lf 14430134471)) (lf 3162439)) (node (node (lf 18143888236557) (lf 1117019159478976552) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 1026940569324912730) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 7674584207470803320854) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408249))) (node (node (node (lf 872488965) (lf 109958679560203) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 963869282746941492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 936859236700815496) (lf 7231754255613330292744) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1859763) (lf 891803992664358950) (lf 1859763) (lf 1859763))) (node (node (lf 385035) (lf 819740900531290140) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 954865383100809274) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912656949392) (lf 882780300735184904) (lf 114912656949392) (lf 114912656949392)) (lf 3195173)) (node (node (lf 7822230220957683957892) (lf 100062001020968) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 112157703012428) (lf 34638307581975) (lf 34638307581975)) (node (lf 190221619183642) (lf 6789122476433113088020) (lf 190221619183642) (lf 190221619183642)) (lf 3375445)) (node (node (lf 990878240020267148) (lf 8043618180232095678508) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505183301) (lf 9150621013826612281444) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007335) (lf 7674728322658879438870) (lf 15504007335) (lf 15504007335)) (lf 981870486713761803))) (node (node (node (lf 11074183301) (lf 117654187327499) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 7379535399074901999670) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 6051207670890045292552) (lf 1679437) (lf 1679437)) (node (lf 16712106168) (lf 936845486496284720) (lf 16712106168) (lf 16712106168))) (node (node (lf 5435957257) (lf 8412670146501176623132) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 9150639005135377612858) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 7453151215494289850380) (lf 14430134467) (lf 14430134467)) (lf 3457325)) (node (node (lf 2214780949) (lf 1035937872303685672) (lf 2214780949) (lf 2214780949)) (node (lf 3825655849) (lf 981901274516242516) (lf 3825655849) (lf 3825655849)) (node (lf 14832738461) (lf 6494019607249497178132) (lf 14832738461) (lf 14832738461)) (lf 3539291)) (node (node (lf 6509830175) (lf 954857686519414828) (lf 6509830175) (lf 6509830175)) (node (lf 125907571875973) (lf 1103478675124649996) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129454227497) (lf 936833391868379162) (lf 62129454227497) (lf 62129454227497)) (lf 7516520459))) (node (node (node (lf 2751602697) (lf 1117018059967332363) (lf 2751602697) (lf 2751602697)) (node (lf 89464347826477860678565896) (lf 8043744286519220420662) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 112713566560397) (lf 720650714149552136) (lf 112713566560397) (lf 112713566560397)) (node (lf 3178761) (lf 936857581124190278) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 1026906484464451612) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409680) (lf 963880278936961096) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832803989) (lf 720652913172807692) (lf 14832803989) (lf 14832803989)) (lf 3522871)) (node (node (lf 85231410240267290920763402) (lf 117654187327528) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550815898) (lf 9150566962934502342742) (lf 12550815898) (lf 12550815898)) (node (lf 15772459235) (lf 891794097059708948) (lf 15772459235) (lf 15772459235)) (lf 3309929)) (node (node (lf 15235113123) (lf 1116987273641852972) (lf 15235113123) (lf 15235113123)) (node (lf 98531217785703672605851654) (lf 1103489671851704356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 909815092638990368) (lf 15906726091) (lf 15906726091)) (lf 954862082686615563)))) (node (node (node (node (lf 1106053) (lf 1116992771199516683) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 7822338320538517733428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 1103496271203270726) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454063665) (lf 6789167522324991524902) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112710479126669) (lf 6715425576528734748700) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 7822320309438543102010) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 7674638242969750470664) (lf 62128917192783) (lf 62128917192783)) (lf 3277079)) (node (node (lf 83418980840616371454885892) (lf 918833285130780712) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1387139475112755220) (lf 954875277631717452) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14430150857) (lf 5903633724897170210836) (lf 14430150857) (lf 14430150857)) (lf 3342663)) (node (node (lf 1279039888305635340) (lf 6715425585324827770924) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 1053962167089184858) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 6789149499130388987926) (lf 125909316706469) (lf 125909316706469)) (lf 3539321))) (node (node (node (lf 1409392645) (lf 112157702848523) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 981883682330198068) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 5534689829625983565832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 6789194546121779052586) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 7527109337371195686940) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 9150548933142830039098) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 936823496263729160) (lf 1728595) (lf 1728595)) (lf 3211559)) (node (node (lf 5838725143) (lf 1116992771199516712) (lf 5838725143) (lf 5838725143)) (node (lf 101717107957927) (lf 9150611993433217990732) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853147) (lf 720657311219318804) (lf 14832853147) (lf 14832853147)) (lf 3490133)) (node (node (lf 2214846487) (lf 837764096207568940) (lf 2214846487) (lf 2214846487)) (node (lf 97926681079912863791333380) (lf 1103458883646619656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 7674755344256643710998) (lf 62129454243941) (lf 62129454243941)) (lf 98965106622504))) (node (node (node (lf 1105927) (lf 119853210615819) (lf 1105927) (lf 1105927)) (node (lf 31339370061861) (lf 837769593765707830) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388872717) (lf 6789077433839769534472) (lf 44535388872717) (lf 44535388872717)) (node (lf 16376496348) (lf 882806689014251576) (lf 16376496348) (lf 16376496348))) (node (node (lf 9731940489) (lf 9150539909450900865052) (lf 9731940489) (lf 9731940489)) (node (lf 1433771) (lf 918844281589432392) (lf 1433771) (lf 1433771)) (node (lf 8043744303020015894674) (lf 6051207673089068548108) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244337)) (node (node (lf 3825475607) (lf 954875276826345512) (lf 3825475607) (lf 3825475607)) (node (lf 8120639541) (lf 1053958868151566420) (lf 8120639541) (lf 8120639541)) (node (lf 1761439) (lf 7453277320681902964756) (lf 1761439) (lf 1761439)) (lf 3514795)) (node (node (lf 88521290514576) (lf 9150548925446248644652) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377182341) (lf 1103478675661520916) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642313) (lf 6494001599448057430048) (lf 66528037642313) (lf 66528037642313)) (lf 94564442800139))) (node (node (node (lf 79174032212100) (lf 1117021358502264843) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 9150548930943806783542) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 6789140484234552836104) (lf 114912724033677) (lf 114912724033677)) (lf 3293449)) (node (node (lf 12013707411) (lf 9150638988642703196188) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 8634058121173113978952) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 6494001588452941152268) (lf 1761367) (lf 1761367)) (lf 3473723)) (node (node (lf 102815008792731) (lf 1026940568519524392) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 117655261151318) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007363) (lf 6125039690877872898070) (lf 15504007363) (lf 15504007363)) (lf 3457387)) (node (node (lf 29140078370853) (lf 819754094670823476) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520195) (lf 1103478676869480486) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772442795) (lf 7674593222366639472676) (lf 15772442795) (lf 15772442795)) (lf 98965106982964)))) (node (node (node (node (lf 1204359) (lf 1116994970222805003) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 8043735278220454035508) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 134704133898320) (lf 114912455614661) (lf 114912455614661)) (node (lf 974899) (lf 792724800862027814) (lf 974899) (lf 974899))) (node (node (lf 112711552835717) (lf 810733701276532764) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351104630041640972) (lf 8633977048683239768122) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750395921) (lf 7674674271766769500168) (lf 53331750395921) (lf 53331750395921)) (lf 3522841)) (node (node (lf 99516339626117) (lf 98962489376808) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 963882477960216652) (lf 101716973625493) (lf 101716973625493)) (node (lf 136353804878024) (lf 6789077440436839301140) (lf 136353804878024) (lf 136353804878024)) (lf 3244363)) (node (node (lf 88521223397517) (lf 810742498443296812) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 125351842578528) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 6494019608349008805910) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 116557293027412) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 1053941275965521972) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206375243971) (lf 6124985639985762959368) (lf 129206375243971) (lf 129206375243971)) (node (lf 8121147479) (lf 7674755355251759988778) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433759) (lf 7822320292945868685340) (lf 1433759) (lf 1433759)) (node (lf 1062946280693858444) (lf 1026922976333529146) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839151123) (lf 6051198665889813790732) (lf 5839151123) (lf 5839151123)) (lf 3326247)) (node (node (lf 100615985488019) (lf 1035930175722176552) (lf 100615985488019) (lf 100615985488019)) (node (lf 101167352135846) (lf 9150639015030982262860) (lf 101167352135846) (lf 101167352135846)) (node (lf 14698504347) (lf 6789140490831622602772) (lf 14698504347) (lf 14698504347)) (lf 3424599)) (node (node (lf 4228112407) (lf 900814489917128748) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 1103478674856214536) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642343) (lf 720660609754202138) (lf 66528037642343) (lf 66528037642343)) (lf 112155286634507))) (node (node (node (lf 581639) (lf 126452897726560) (lf 581639) (lf 581639)) (node (lf 57728185999397) (lf 900819988549009462) (lf 57728185999397) (lf 57728185999397)) (node (lf 1495237412451287052) (lf 675614717875765256) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3162371) (lf 936849884542795832) (lf 3162371) (lf 3162371))) (node (node (lf 10805715081) (lf 981870487116922908) (lf 10805715081) (lf 10805715081)) (node (lf 62125695688745) (lf 918844282663174216) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531270608053633044) (lf 7231799293808627335180) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3391797)) (node (node (lf 3825377289) (lf 112157702848552) (lf 3825377289) (lf 3825377289)) (node (lf 16711622839) (lf 9150611997831264501844) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 828743702276407316) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 11208532131) (lf 1026915279752134700) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 134700107366420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807456308923179341512744) (lf 765699904562872352) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1116987273641295883))) (node (node (node (lf 109960827576454) (lf 810733698323644444) (lf 109960827576454) (lf 109960827576454)) (node (lf 129204227498147) (lf 1026920777310273590) (lf 129204227498147) (lf 129204227498147)) (node (lf 130305886822541) (lf 738665112659066888) (lf 130305886822541) (lf 130305886822541)) (lf 3260685)) (node (node (lf 14161207443) (lf 837764092583575592) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1035937872303882312) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 7453250294686092181516) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244351)) (node (node (lf 120409073868947) (lf 126450683084840) (lf 120409073868947) (lf 120409073868947)) (node (lf 1432179320012783646) (lf 1035945569556414550) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 8634112179769926238370) (lf 7674566193072293806102) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3482023)) (node (node (lf 55528894341157) (lf 9150404814656219037748) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 134701315325990) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726093) (lf 765702103586127908) (lf 15906726093) (lf 15906726093)) (lf 98963563118603))))) (node (node (node (node (node (lf 548869) (lf 954863182198259723) (lf 548869) (lf 548869)) (node (lf 125906229436579) (lf 7527172400960118521908) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453701) (lf 1103496269726875696) (lf 44535120453701) (lf 44535120453701)) (node (lf 1067481769849749676) (lf 828752498369429540) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1155085) (lf 85769423487004) (lf 1155085) (lf 1155085)) (node (lf 1053937981860438178) (lf 8486529194683838267446) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 8707854107422429315212) (lf 7674593206973476683784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3244303)) (node (node (lf 3556941843) (lf 94564442800168) (lf 3556941843) (lf 3556941843)) (node (lf 12550824083) (lf 8634103157169387765832) (lf 12550824083) (lf 12550824083)) (node (lf 1761479) (lf 7231952416195958210572) (lf 1761479) (lf 1761479)) (lf 3178821)) (node (node (lf 981886983952621714) (lf 1117018059967332392) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1441952) (lf 1035947767908532314) (lf 1441952) (lf 1441952)) (node (lf 1603338648727339076) (lf 6789140491931134230550) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3539315))) (node (node (node (lf 1597603) (lf 109957605818379) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 954862084565925940) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399365) (lf 6124949611188743929864) (lf 14027399365) (lf 14027399365)) (node (lf 2007267) (lf 7674674288259443916838) (lf 2007267) (lf 2007267))) (node (node (lf 918828892453732493) (lf 9150395794262824747036) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 95119232770189) (lf 918836586081779770) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 7305793433487435923464) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3440925)) (node (node (lf 954848892909928580) (lf 837769590141796392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1098979476296204436) (lf 1026932871938179148) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1794139) (lf 6051252713483388846100) (lf 1794139) (lf 1794139)) (lf 3244369)) (node (node (lf 720662262378037388) (lf 9150404810258172526636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 1117021358502264928) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400238713586335782) (lf 7674674279463350894614) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 954848891969896476))) (node (node (node (lf 10000375941) (lf 116555749425163) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 1035926877858742324) (lf 57727112241189) (lf 57727112241189)) (node (lf 128657491853515) (lf 7674512142180183867400) (lf 128657491853515) (lf 128657491853515)) (node (lf 2039929) (lf 882802290967740464) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 918820093407363100) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 9150611983537613340730) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 666609714825691148) (lf 14295916739) (lf 14295916739)) (lf 3309867)) (node (node (lf 963870385950048390) (lf 981894675969933352) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772813353) (lf 981901273442500692) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832853149) (lf 6789149498030877360148) (lf 14832853149) (lf 14832853149)) (lf 3440987)) (node (node (lf 1302683) (lf 8043735273822407524396) (lf 1302683) (lf 1302683)) (node (lf 112713432342661) (lf 134699302060040) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273269289) (lf 7453250302382673575962) (lf 57731273269289) (lf 57731273269289)) (lf 125353386082344))) (node (node (node (lf 1122313) (lf 136348502524000) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 954863183003811894) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724082829) (lf 7231844327605877866504) (lf 114912724082829) (lf 114912724082829)) (node (lf 3514795) (lf 7674737355146901635140) (lf 3514795) (lf 3514795))) (node (node (lf 14027202705) (lf 85769423945756) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 8634031099575349706824) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510330785989) (lf 7674539165976971395084) (lf 121510330785989) (lf 121510330785989)) (lf 3359031)) (node (node (lf 1261038684136964104) (lf 116555749425192) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 1414162721943142426) (lf 1117009263874408532) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181459523) (lf 7453367392674450538516) (lf 7181459523) (lf 7181459523)) (lf 3424615)) (node (node (lf 12013854883) (lf 9150611975841031946284) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 1103473179177041956) (lf 56630687899719) (lf 56630687899719)) (node (lf 199018786078762) (lf 882793494874718240) (lf 199018786078762) (lf 199018786078762)) (lf 900818886352863243)))) (node (node (node (node (lf 286739) (lf 100062001020939) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 8412616116499787612212) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 1103490773510832196) (lf 44535120453641) (lf 44535120453641)) (node (lf 15705358510) (lf 909817291662245924) (lf 15705358510) (lf 15705358510))) (node (node (lf 81000834017446539126980612) (lf 8412490002516081475612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 9150639002936354357302) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 765686710423339016) (lf 5302214727) (lf 5302214727)) (lf 3227925)) (node (node (lf 3556941829) (lf 819754091852234792) (lf 3556941829) (lf 3556941829)) (node (lf 1387139475112869908) (lf 9150620998433449492552) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134423) (lf 7674728317161321299980) (lf 14430134423) (lf 14430134423)) (lf 3211591)) (node (node (lf 15944730714125) (lf 128650377510952) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 9150612001129799385178) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727093284) (lf 738672809240461334) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 954875276826345483) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952419553286) (lf 963869283820683316) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663051) (lf 7453115184498247565320) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 7674755353052736733222) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 819740901605031964) (lf 647199) (lf 647199)) (node (lf 130304007577765) (lf 9150539925943575281722) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912656949392) (lf 7674737322161552801800) (lf 114912656949392) (lf 114912656949392)) (lf 3227941)) (node (node (lf 954862087519248516) (lf 1026920777309929512) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93696104730989123407855654) (lf 1117004865827766348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 190221619118106) (lf 720657308400746516) (lf 190221619118106) (lf 190221619118106)) (lf 3391829)) (node (node (lf 990879889489035404) (lf 837764095133827116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042054213) (lf 1117018059967430756) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 882787997316579350) (lf 127008828350631) (lf 127008828350631)) (lf 85768349646859))) (node (node (node (lf 13221666949) (lf 1035945571099918422) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 7822257256844736544822) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388921925) (lf 6124994647185017716744) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007277) (lf 101162049585208) (lf 2007277) (lf 2007277))) (node (node (lf 3288604689) (lf 8486457122796149047324) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 1116994970223247418) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 7674512144379207122956) (lf 14430134419) (lf 14430134419)) (lf 3506477)) (node (node (lf 1543675913) (lf 1053952271081603112) (lf 1543675913) (lf 1543675913)) (node (lf 66524279136297) (lf 9150566961834990714964) (lf 66524279136297) (lf 66524279136297)) (node (lf 995415378645057692) (lf 6789194534027151147028) (lf 995415378645057692) (lf 995415378645057692)) (lf 3318163)) (node (node (lf 6509830173) (lf 9150539918246993887276) (lf 6509830173) (lf 6509830173)) (node (lf 125908377247941) (lf 1103496267310956556) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738633) (lf 6125057710773940551712) (lf 66527500738633) (lf 66527500738633)) (lf 810742499986800684))) (node (node (node (lf 4899282953) (lf 126452897808486) (lf 4899282953) (lf 4899282953)) (node (lf 1400875) (lf 963870382258569270) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 6125057697579801018376) (lf 130305886871693) (lf 130305886871693)) (node (lf 3211529) (lf 936859780147445834) (lf 3211529) (lf 3211529))) (node (node (lf 1812127763) (lf 9150611967044938924060) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 981894676372734024) (lf 1466419) (lf 1466419)) (node (lf 14295802005) (lf 6125057699778824273932) (lf 14295802005) (lf 14295802005)) (lf 3359035)) (node (node (lf 85232590831888008332066826) (lf 117655261069352) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550750362) (lf 1026938369496318038) (lf 12550750362) (lf 12550750362)) (node (lf 15369789635) (lf 7674755343157132083220) (lf 15369789635) (lf 15369789635)) (lf 3359083)) (node (node (lf 8338730055520019054755) (lf 6863008549512073887796) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 1103496268921569316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 936836690403262496) (lf 15906726059) (lf 15906726059)) (lf 963869285364187188)))) (node (node (node (node (lf 1204357) (lf 954865384644313146) (lf 1204357) (lf 1204357)) (node (lf 1026919682161262724) (lf 918833286473154612) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 134703462809670) (lf 57729259970569) (lf 57729259970569)) (node (lf 7583965233) (lf 6789194543922755797030) (lf 7583965233) (lf 7583965233))) (node (node (lf 112711552868493) (lf 7379508363183486566428) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 900822186498523194) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 792708308187611144) (lf 53331750395977) (lf 53331750395977)) (lf 3293463)) (node (node (lf 99516339626131) (lf 954862082686615592) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740197) (lf 954875278705459276) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711868629) (lf 6051207677487115059220) (lf 16711868629) (lf 16711868629)) (lf 3457353)) (node (node (lf 1279038238836817932) (lf 7822230229749414133804) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 9150639022727563657306) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 7231871356900223533078) (lf 130307497435301) (lf 130307497435301)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 1117004865827602443) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 9150566944242804670516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 5682263782215928414216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007253) (lf 7453277332776530870314) (lf 2007253) (lf 2007253))) (node (node (lf 1433745) (lf 837755299040804892) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907620) (lf 8486484160886587736122) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839167571) (lf 5534689831825006821388) (lf 5839167571) (lf 5839167571)) (lf 3227943)) (node (node (lf 5838921751) (lf 900822184887795752) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 1035940071998275660) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 6125057704176870785044) (lf 121510733439179) (lf 121510733439179)) (lf 3539285)) (node (node (lf 4228128799) (lf 9150422824656682041388) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 1103463281693196296) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500755045) (lf 909809595080851478) (lf 66527500755045) (lf 66527500755045)) (lf 100064618266664))) (node (node (node (lf 73735) (lf 119854284357643) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 9150422830154240180278) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495239061920104516) (lf 7231799291609604079624) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 991345) (lf 7674737348549831868472) (lf 991345) (lf 991345))) (node (node (lf 10805715085) (lf 8043744272225569259548) (lf 10805715085) (lf 10805715085)) (node (lf 1433767) (lf 8412634141893413404744) (lf 1433767) (lf 1433767)) (node (lf 1744981) (lf 6124994649384040972300) (lf 1744981) (lf 1744981)) (lf 3309873)) (node (node (lf 3825393673) (lf 963882476215304232) (lf 3825393673) (lf 3825393673)) (node (lf 8120639529) (lf 116555749523540) (lf 8120639529) (lf 8120639529)) (node (lf 14631485598) (lf 7674638249566820237332) (lf 14631485598) (lf 14631485598)) (lf 3375461)) (node (node (lf 1335331) (lf 981879283209945132) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 1103483073708097556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642281) (lf 6789149504627947126816) (lf 66528037642281) (lf 66528037642281)) (lf 1026915282100977708))) (node (node (node (lf 900799099506311300) (lf 136348502524016) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816082665643) (lf 981884780768084022) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510062301325) (lf 7231862342004387381256) (lf 121510062301325) (lf 121510062301325)) (lf 3178765)) (node (node (lf 14161191059) (lf 1116978477548830748) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 981894677446475848) (lf 12282405043) (lf 12282405043)) (node (lf 47834326425623) (lf 6789149493632830849036) (lf 47834326425623) (lf 47834326425623)) (lf 3506491)) (node (node (lf 102814874558611) (lf 119854284357672) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576148511) (lf 1117010363385905238) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504007331) (lf 6272613643467817746454) (lf 15504007331) (lf 15504007331)) (lf 3506539)) (node (node (lf 55528357437477) (lf 8412535051706494795828) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023060679) (lf 1103483074916057126) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 747687705076613156) (lf 15772246187) (lf 15772246187)) (lf 98962489376779)))) (node (node (node (node (lf 1335431) (lf 954873081225707592) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 954862083492184116) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490512069) (lf 5460866824533992112136) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 828753595062485030) (lf 811091) (lf 811091))) (node (node (lf 112711552966797) (lf 8412526031313100505116) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 900822187572265018) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192777) (lf 828737105206640648) (lf 62128917192777) (lf 62128917192777)) (lf 3195163)) (node (node (lf 117108525670533) (lf 1026919677798285352) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098979476296319140) (lf 9150548943038434689100) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14363033800) (lf 7674521155976508391444) (lf 14363033800) (lf 14363033800)) (lf 3375437)) (node (node (lf 86322065875085) (lf 9150395803058917769260) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 1117018059967332448) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 7453250300183650320406) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 100064618266635))) (node (node (node (lf 9463472261) (lf 116554675683339) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 98963563479092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314784459) (lf 6493920521460625080328) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121147447) (lf 909820590197129258) (lf 8121147447) (lf 8121147447))) (node (node (lf 95668115996806) (lf 900805693824106524) (lf 95668115996806) (lf 95668115996806)) (node (lf 1433647) (lf 1035930175722487866) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 6124985642184786214924) (lf 6107586627) (lf 6107586627)) (lf 3408169)) (node (node (lf 118209782145171) (lf 102262098051112) (lf 118209782145171) (lf 118209782145171)) (node (lf 101167352135830) (lf 1117004865827897420) (lf 101167352135830) (lf 101167352135830)) (node (lf 120410684874907) (lf 7231862348601457147924) (lf 120410684874907) (lf 120410684874907)) (lf 3490135)) (node (node (lf 10805829787) (lf 900814490990870572) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 1103483072902791176) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 6272631660065350516762) (lf 62129454243913) (lf 62129454243913)) (lf 116557292929064))) (node (node (node (lf 1122439) (lf 126450683084811) (lf 1122439) (lf 1122439)) (node (lf 57727112224777) (lf 918834385984782390) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495239061920055308) (lf 5903651732698609958920) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3187075) (lf 936857579513495614) (lf 3187075) (lf 3187075))) (node (node (lf 11879456905) (lf 981870488190664732) (lf 11879456905) (lf 11879456905)) (node (lf 26941055115281) (lf 9150503904843137646664) (lf 26941055115281) (lf 26941055115281)) (node (lf 186922681532436) (lf 7453160222693544607756) (lf 186922681532436) (lf 186922681532436)) (lf 3424565)) (node (node (lf 3825475593) (lf 1117004865827602472) (lf 3825475593) (lf 3825475593)) (node (lf 16711622837) (lf 1035944470044786772) (lf 16711622837) (lf 16711622837)) (node (lf 6913040483) (lf 891794094777942036) (lf 6913040483) (lf 6913040483)) (lf 3506533)) (node (node (lf 11476967587) (lf 1053936877919010860) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 1103472078725873686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751456828358694338600) (lf 792721502327144480) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 819754097288069172))) (node (node (node (lf 106507) (lf 918820090991149084) (lf 106507) (lf 106507)) (node (lf 129205167038635) (lf 1035927976699232310) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132676) (lf 6494001586253917896712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3293453)) (node (node (lf 12013756563) (lf 900814488306286632) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 1053952271081799752) (lf 12550856883) (lf 12550856883)) (node (lf 1540295949585793046) (lf 7674611223571009454092) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3277119)) (node (node (lf 837756402579759250) (lf 7516979240) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11732412989545260630046) (lf 9150621006130030886998) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1876069) (lf 720658410730946582) (lf 1876069) (lf 1876069)) (lf 3359091)) (node (node (lf 88255274378863047984037892) (lf 7379535397975390371892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 1103478677137915946) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726061) (lf 6789194542823244169252) (lf 15906726061) (lf 15906726061)) (lf 1116991671687872523))))))
set_option maxRecDepth 524288 in
private def p32116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10d2046c07f011909d604182748873021421c47678f1e1e0a3adc78f0ecd1cf63c7873c8eab1e3c3ad46af8f121aba347c7890d1d1c663cb8f328e0b1e5c38c46f98e0a1be2372c7050dc91b4638286d08d871c1436146ab8e0a1aaa34ec7050d391d4e3aa87528e971d543a5473f8eaa1cfa39ac7550e691c8e3aa87228d531d54354476d8efa1dd23b4c77d0ed11c863be87208e2f1df438b475d8efa1d72330c79d0cc11d8e3ce876e8e571e743b147038e061caa3a7c74f0ed91ac63a786b080271e6400947098f321c22356c7990d5918963c386248eff1e1431246618efe1892009c66100250de61b281bb05920de2779c05b1de53c8e0318f229d5301347544f6381ca12ca2cdc6350b350c8e31c8322864b18e4192423780c608da11fc063047d08ee031823a8473018c11c423d80c608f21fec06507f9050e0308142829301840a4414b80c2052a03ec05f00f9051e0308146828b01840a245998c6a16622d0c6350b41167631a859c8b3f18d42cf44f38c6e13ca03cc05f00f10c8631c8320864f18e4193431f8c720c7a1ffc06507fd100603284009d3b18e474e4f61873a0fea746c0431d193a3e0228e8e9eaf068c7ab4efd8382018477e4f5f8af200a27aec5fd0ca93d6e37086cd8efa1b327acc18903a93d5e06b81d49eab01840e081429ea70b1406782e29ea3181423f477b8ef60dfa201c06508053cb607284ae8e031d3c38046bb9e5a1aea7a7c07f018e0a5c01b808a9e9b00941ef46c58d8a09d2344c05f008601e2058c68901613bfe01f805f1dfd3d2e0218e929d57010c7554f4981ce02fa03ac01f003201d233bc677011d3d1e386866c9e8b1e043b24f0b9e1602c2779c2c71de51c6e3cc871a8d07015c05886830f2e19b4038800504353d0e07181d49e83036479fc063059e02fa077c1bb010203bc1968eee9e733ce42254f3d805a023a331c0cb091e198a79dc48b00ae0e4c20783ec8d0f1a1c05847258e4a129279cc021017d1a1e343867100e11a3634680b09e6f13bc2924f358ce21c9a331c2650822015c3314f338d0602c23cdc36506f9086e10d822a8ef71dec05847818f361e043124f0b9e1608ba3bdc6890dff1dec37f4f01802602c478086608d8f1d3c3634f3180c2072428481448e171e243854f2f83be0ae238ac7030e293cb63a786a29e573b8478c46778cee02c2794c049054e3c9e0ef82108d0b1a140584f258ce219ea139c36504e53c6e25d852c9dd7018c7754f15810609ca378c79b0de11bb602f80410dd9289602f8f1a8d031cac38186808cff1b1c3a7867e91a303641568f1491472344512810d11452346085811111a13c8e16782369e431b84360c77d0d813c4e05a80b91e25199e33387349dd70b3c7754f1f855a06ba3a2c79b0e891a2e34580b08e5f1e6c3974f1d85e60c3a78dc0df1e253c66179830c9e1f0e2c784c0d71e111b160588f010d891ade3c486b68ce31e243384eef80b202c4787813a8ddf1e7437746798f3219e2172ceef05c93be63128ef90ead3c5602480a09e1b1e643624f0b9e1a1ada359c05b1e2919de34187970ced199601f80410359197e35986bb0cbe199433687131e151c4634380b08cc702c434186870cbe198c33687111e173c2c0384f178f121c4278ac1db04553c4e02080749e23010403b46938f121a4a787c6931e1b1e2434346d78cca1b5a785c00707d93c260d18eec8d231e5c34846a18ef61a8277dcefb0d653c1e359865f0da60b8a782c7970d651a7e3cc869e9e07077c146470d8f2e1c32780c7990d093bfe06a80749dfb03c40a146958d2a1dec35c4efb8f2e19b277cc79d0efd3bde33286ba8ee31e6c3b8421b8d7602c4332868a8427084c00c821a9deb10a403d4ef383b608a2778c0f9030d3bbe05886d30f2e1a0a776c04701413bae0ee823680f7017c03d4ee98036009c10846ed81ba01d2334c6690dd93b9e0f381e90c613ae62a68eb88ccf199c3c94ee5812a1222771c16b03253b863c686dd8f361b7276ec6391db93b7e32083e709f13b7617b83209db73a6c01446e78f3a1b9a76cc4b909b53b5e2a286549dab12dc75b4331826e0cc23c1c7830c491d0e35387318f1e1cc2352c7430f3a1a92326c6330c993b4e072838a8d37199c34d466b8cd61d0c2954ed18e961d5437b4ecf8e5a3b363ce87429d9714b431287470f1e1e0a764c72d0e731e7439c4ec786da0dbc18282869d8b3afc3184ec3861e3b0635386df8f1e1b7a75fc023004a15f275ec1ed1d770b541434eb983a602540d54eb78c8a04dc27d4eb58c4e3a0a383c2d3050d19762a48601079e11fa260c4b909820ecc00987070f2e1972759c5fd0a8a10fc23f4eb1896e1362757c017004a0f62756c1e103be0dc2755c05f01be01d2754c31b01ea0492753c39d08853a962838e949d47049401182169d431acc3cb86d28df71e5c37d407780be037403b4e9f8ef61a5274ec2f9063d3a6e0f08e9983c618c21fdc06507f53a5e07b84d49d2b070c2ab4e9381ba3a4602f80749d1f037402f842900ed3a3602f80df00f13a2e0e181d49d13019420e839507f93a1e02f842307f93a16107820700513a0e2a686549d0317bc73fc2d5051139f621985e88eb31e6c3ac4e7b886614c273cc101030139de31585b305ae08da73ac4c7099200a2739c4bb0a5539c624c849f165d) (ReplayFast.packedGroup 6 0xf7a867c0fd0a22052a097c19f025d43360de813aa197035403c50c987aa01342cf50c7874a1112862ce7d21871db43a447f98ec61b6a3a5c1450685186e31d863d0c7e186c30c86590cae1fe43bb874b10c62e845418b750aa215545c4860d0c1214b429580bf174a05a42198b2d1d72239c0b58ac3119b0bfc1b647f990c62e845418b750aa215545c4860d0c1202fc5d285e50bce10cc1378b2d204a2784138901915851e9e3d3810b022223323d3c89f021a28823d0c7f90f4204443d347f9821a042c3f547c7a1861f1c0fa87f8a18707f40fb87b4a1830bd40b58eca966315842b28b308d4b14b43528194a17f130c31850bd808201ea85dc3af09be1ccc39b875d0dca16343108310a1730ebc85bc5610b0d42d630d861d20d142ce0fc83110dc21b8c3ae87350b12187c26d50b1887e121a857c56b0b31402e2b0900b0bc942b617e811b064942ae2b285e4a153181404f82b8a14f0eec1e680289e9b005c7a650a5809602a2851c5610b1240268048760a14304141884f9f9f3e01c284fc73909f542760869010a13718b418f509983ee163a7a2c64319c3089c7a24cdda13233842278cdca13311442298daca12f0e4c78050958762424e3bf90918e6a1362847c7350efd42362a68484a1171624844c75d0dc1421e178810b061d4216178830e9c2736741968e12a1071b7478c508183ee41fe2b08588a0fb18b4192507b8c06085a83cc4330bc941de2e68588a0eb158413885e6a0e710cc2955071886609c42f44d2f9a5234541968d2e86631914198506f9a5230e41298d34a0db191409b810d09f63b2426d506b89720444834c4db20cf0c3c832c6e50e6d418e2628540a0c3194c0d54dc184e2370282fc4bb1cf541760ea8386a0b71d742c3505983ee404a7e3c48f1f8d415e31c865499cf06440c58ce6a0ab0b4c0f28238a0a7012c052505192ca25541d6894489f3186430f84f883d707ac0f68630a09f077411c504d81ce12c2825c265207a38a2824c04701b20a8c052504789d61492822c0e32087070c05f5041859a0a8481fc1df050940f681e8c97049e387281ec26304920984644503b8b9e172458650398b7a170c2db8b08a06f15842c6503588a2113c66450338e621dca818c0e501ae333a817c02d08a2023233fc2930cfd3c56026812a8cff022c33f8f14847f16c411f502d8d4219f40464f359e6a129223cc479096140ae07f8186a053014401450278aea18c2812c2eb0c0a025c15c5023838a03e40a550218a0e100280fc2cf05d94076158901b81b202920d2c2b9034a1e5a80cc2ff06d5405e2a6809f035d405680a9017124a173452250178bae172448f50159496248c2e88a42a027157c2c45011896e136a097c0f302fd04a609780170251403e06d84b0a01b0e741fe500b8b0e1d543b943e18ae208142cd43d787ae006c1f050098dca0c32803c62d0b3d401639787590b0e187c26c5003898a13ca800c20b06493ffe0bd81ac9ffb0f3c2794ffb8c56166c2cc805107320f62191c2f706453fe61e7859e9fef15c40144ff5810202147ee84b90e8e1cc426d4ff3823e13ca7f8c5710ade00a2438c1210649217e438885e9fdf044c0cb4fed839606527f5c6d105393fa639087489fcf0bcc1b348718cb621c27f2c1df050d3f86042807f1fc13f7e04280831fbd3f8e1b582d50c1d3f8624d845a9fbf15842f54fdd897214c27edc05b0e263c5c77b8711001608aa7ecc0d7017d3f5e1848fd5802e08427e9ceb9017d3f462a285409f9f0e5420f83fa9e8b3d142d34fcd8096028a7e5c31d009a085a681c0cd0186032c6814fc984ca3f1e1c984111f8b0fb47e1cf4700e13f060e18fbf81ca02fa7dec6390c6a085a7ddc0330196099420b80709f73071407c817e9f6f18142434fb58a7639e27d9c1c502853ec6064803908aa023a7c3c5fb1f0d3ebe215807c9f5b00c40384f5f8af63d7a7d5c5ab0c613ea62be86309f1f0e040718f090346011c15882ad01463e3c7d3c5490c6e19527d2c54b0ca93e8e201842c9f430cb41bc43a187420e7c31846c581060b241b286c49f3f3bec1154f9d897214aa7cdcefb04513e6617b831e9f2f008c0924f958bfa17e27c9c0171d213e462b685989f1f049c09780f5063d3e361c783ea9f1713d40a24f8980a20f627c3c56d0bf13e1622a808c9f07165c32a4f81872a0f627bfc02707b53dee38c868d0cda1c547bd4f7d9d3608527bdc071000e0faa7bcc6330ca91c9638c87249eef008c10c4f75872a100a7b9c4f50b46100a7b8ce9b04313dbe0388efb1de53db633880709ed70e541fe4f698cc21b6a7b3c5a5071e0fb27b2c5fd131d3ad61e286011d6a166239fc73f0efd3cf61ca83dc9e6717fc15c4f0b8cea1b5c1714ea381ca07523cec1a50ca91e661cd83990c611e5e15986548f1f1b9c36d478980823a423c3c3ab09b11e160218e908cef01fc33b421b80b6086a260c05b1e1512fe25f84c08cc70214331465f80ba197a139c08304e51e0e16282e681df0b2c077477d809a3a8a3bac0651e911dbe03f8f3c80e3015c038416d810205b2114c05b0451023e03f808e82df02040b74171810205c21f7c05d07dd0fb602e83ec811701fc0454437810a10da1f5c05d07d50fc602e83f0845b016c116423180b608c2115c05b045508be02d822e8277016409d4435810a)) (q (ReplayFast.packedGroup 6 0x30da1f4c3e91846063c62f43e98322062c610422583fa163a110c011000a3f1205cc6df061901562af8586803f151482b401588f2124431980b900ca018c030805f003a00543dd87b50a32146c216864d06be04ac11082250aae007c1f4826500aa366a1f4c06300c20fa468c8d9302b20e046ba43e980c6054c0a7906f0702351200fc06300be007400a812b00c2007c6448c3d189e05343d08c630a8e0e0432a8c7f04b231bc2cb8216844b1eec3da85190a3611e4326835f044218cc11283e9049a0884123801d002a04ac032805f003e1e7c3db8c451876169410b8c4321d20cb440847b78f3e02e402f8015003e05343d087b718e6155c10882170a8e20a23dbc0b900be005400f838118c2155c108854721e11e7e00e8015025602e4030805f003e30d46298c4d0f42155c1c082110a8e3c7a1f4c06100be015462e4225803a0054095806104a6092c02a8da51a420e040ac8d7e84431edc3e087eb0f7d015600e80150256019402f822100aa35b40a78cb08443018c02f80699a96053c6444055a1de007400a812b00be007c02a90e9042e01a46248c7d029a09046368381192d01a60a782451a85015624690ef003a0054095805f00aa213c3ef8137026a04cc3cf880510220444112822107d2312406680691e011eee1ae864c8f6b11e4030805f003a00543dd87e50c9a1f3c207840d18ba20043da90ef0a2e04ac3e987be900301843e7840f00be103462e8407195a018c6448021002a007c40090e9042e0f7463e84ef0482312464b814d070231b2400c05f0f9e1034031840f1912007400a880d0fbe127c437822707ce202428b812b0fa620123e7c06500c6017c00a801f0f9e321465888010bb2171c1238c79042e43a4437480180be01940308c59003a00543da90ef0a2e04ac3df811118891f3e032806300c210640378e2d0f9e36ca3ddc7bb0fcb0d7c32647bb9002207c28f806100be208c31980bb017202cc0318015003e1eec3f28d9b189e155c132825f0a86364c6c082ed042e20a630186548fcb1f94030805f002a007c3dd8227105643a4414821703f2363c1298c4c903f208c0318061003a005428b864d103e0d7c3f2812b0222347468c482380c6018402f801d002a04dc41185170c9a207c3dd835f0fca04ac0888d1d1a9630f413281531a8a0e046974d1d8fca1eec02f8015003e089c41590e91052085c0fc8c3b04a6350a63dc11109bd1fee7b4830c8fbf1f7c11387fa98ab4024809485d8c863be2406c80d044e2172427c84f1012089c3e0415582aa30d2420c14d18a920f641e815f02a6056468e483d907a34b40ab8d14907b053c0ae8d78902f08c434a813a8feb316c0a68c468fdf13b432a47eb9dae1ed23f1c241192d1f5e36e830e8f87054c0ac8d1e88f31934032806108f20d741af87c30f761f5c3f187eb0a2e43bc6d884111b711fae3da8065003a00543df812b022235ac2088d708fc71eec032806300c2017c0108015195e32d462d8c87081243bc2d28cab0a2e1f2487483dc8faf11e405984b28fa7044462447cf86ba1edc1af801d002a053c877832d0a2e04ac6b247c38c9a11e41af835d016612cc032806300be005400f8c7b042e43a43e18caf196a321c2d2882b0bb221ba3e1c06300c201bc400882b044e38cc6cc826502a6386c1c08dd88ea311c432a46ad849a31ca23cc64d0a3637d421387c306be37d428c8633017202cc00e801502561ab43e38751070e155c0ea80b30a8e05ec32a847903591f1e0e583868d5b02e435685568ea314646fa835d003a005409583450f8e1f8c3a887eb107a1f3c78c86e30ea6156a3e7c1f103ea07e43e990eb10811f1e28c8633017202cc02f8015003e41bc1c081d50aae151c32a84b11d6a181410b87ef0f8e1f5c3e747ef9a76350c1328c3a8faf07d40fc87d68ea31d4408887f48ea3156c3a8873d02221f7c76a87ee8fc7205c08887e2a1fb151c32a506f80c6017c83750fb82223c7487cc6e30e6a404287bcd59187e094c6a250f3a0ca3c72764c06300c20bfc1a14df58a32019402f842d06ba37d26ecc06300be31ac6ec82531bdd37d61d48df50f821efc3db90ef0c8a12dc27d8ec909b137d663d806300c2017c00e80151bea165c8798cb51c6636e41258e4d06be0e0409590f59bde05346b850f3a1d20194031806100be43cc6578c5b190e16944278137102143ce8748c7b0c6602ec05c80b300c609941298e1b0aae0bb415086550c1e14cc7c34df598f6005400f835f042d31ee031805f21e643d46fa825318f543d6031805f048e097c64350f380c6017c65a8e33048a3842878c2af0ca943be3e081370f6d43b612582451bfd43ae30185a0a1d3019403190e78ad616ca872cdb11b72104462d4ed7896e08b43e5cec91d6d1f0e3e1865b0f951ab631980bb01660bb482686051dad08b608890108403076438787130d5a3bdc3a78201045a0d2c2ef50e39d22006411b50e18586086a32fc65f0455437e315862f03dd43760e290db8a160512865c547035d3db67b687269deb00fc86546c7808a3bd21d9c48b089e10d41d9870b0e3919fe1cb84428cfb14ec0c342739dce08da0b6c365052609cc0b68003001e19fa139c6a30d421b1c33e8273000a022a33fc2c10cfd436626690d7874a18c286ac0f500320bec09250d3858e08c2868c04f09de) (ReplayFast.packedGroup 6 0x13148b1c051009a13ca8b0d10504d1457e143836a92cb07d44b2515d897242e2848d091216d42e61d790b9212342443af515b8972456625b8b6c9dcb153477251578222136a8aac347061940161d89004a2a7041418a515180460a1a435c0df10d5453e842906509bd419e83384dea29b1d3c389504b868a412c39b512fa25e1d7a8a5c2ff20320d74383833ca293089c6fb4ff78b42166c1e98ff6a28f0bc41865145a1120c5283bc70720ed450e833822ca2831cdc34e8166a27f04dc39b869d02c144f60fa897aa2771b7c18683450c9944e602480a8a1af0e8c86b5137868e3eca89ac21d0b6544ce0fc8906a26312d426d512f8e6a137a896c1f9202544ae1d88eb0a2530bfc8135127873a1112892c74320213fce2a483d11fe53b467688366a247448432d865716b144865ab865916cd447e012801b0255447600d8216a23712a405f5119874a112a88bc7350ebd44561e290aea227071407c8180a2231e34887c6dd0e5e0c3c31184daa1b34364225510d8ac21ff2885c7730dbe0c52880c029060e3f7626786309d9f12e47ee8ecf09b143b636f8746a1c706fc1c350dd9586204c55f50b18ece1dcc2f5506d878a167a825c6e5210940ee1e9901f841a167a7f5c8f702262d9a7e4c6df061d3f160df80be9f6b195c5d24fb3901a137a7c2c5cb21713af632d8a269d5b0794169828c9bf70d841c24dc78b6a31520b6c2c502d936fe033904a99fb123c7e446c583761b12672c0dd00f90ece1c883b2984712447e24823806e208a439c24f21d9004e02d801290d70b3c87147bf88221efa432c5452161218631b90be90b716dc81d485781923e12428c4b720d91e0e0678782908f079c880483f838e314a41ac035184511e62a68478905b03e486e481b81be407a409c5b5202508fe16b823e8fb703e47d9476f81861dba3dec2f906d519f60e3867c8f67071c7da446f8bea3af222ec5f108de0aac409882d01490866042807f0106117410c87b30bde33f23d9c21908ba1ef42fd886b0fee1ecc03f8085010617fc3ed81fd053a1b24377882710363b342268081106a371c6fd8049015214bc0bd8856906b17bc22e421988ba1ef42fd886b0fee01fc04280830bfe1f6c0fe829d0d923b3404085f10432339429e852f10ad086622e85f10f7a17ec43587f700fe021404185ff0fb607f414e86c90dde209c40d8ecd010214bc42b853d1b7e3ab402482189067111c22284c5072e13ca416c01b0889209e04080831fcd204e05b8287004e111222ec7bd10e61fdc3de845c8e3f0b5405f445d8f660214041845d0e3e1d8c2f447d98a0e3f3a22ec7d110f2021403f845d08b61f6442383ab105a14644288ed70f76204a3ecc51b105a125c43247d18cb221923dec7f70f7a196c3e847d583fa0a723e8c7b30ca6021403f808310c217fc2fd87d510b607f414e86cb0d921b3c36f8ecd0e4611741d483ad076220fc3e884f30fb20414434835506291f460408085096a131429888548f7b021404187bd0bd11f160ee82368f7b1ecc3bb87231fc21ef43e887770e463f843b9875510b615843fe87c48fb3216c41383b10a3620fa3e8c6030fa91ef6042807f010617a43bc87770da21c8c885829a8f67021404187b30bf6180c3008833106a1f442f4807f01061de4368829b05c21ef23d9c7b310d6196c42d47b380fe020c3d987d9106a17f443987db1fbe07f47f587788fb3181441a47b38fb21ecc2ff860510663f7c2b087730eaa1ff43de47d980fe020c0fe829d0d961b2436f87631fbe4434310830d0cae0d1432687d8a21b020c03f81fd053a1b243b18fdf0d961d5436f87fd0b1217243ec864d068a0c3417887bb0f711f6643a85fd106d1ece3e885fd0fb23f7c2b087730eaa1ff43d9507785fe0cf23fec1f920ed1fde3fe87f6a217185c22d47fd8cb61ff2884c5bb20b1441e167823ca20b1d6435f51038046005c10b5101866a08ea87fc1dd047543c62218f86a1df18b42d950e18ada17ec2cd50d385f20db2837c38f07dd3d4e1488f528cbf0b542fb860e8443088432f503983b6434a804c04d02593da62e58f689ffb172c2df85d517593f1620787e2961f2c3c2de85d712992c3e4a985c1161d2c2e7b48b0b0bae252a7b4c5d90baa261a78fc3b1075e250a76acb6107622ce2733c5b50b9617245874df5961640e4582467d820219f26ecc6310f32227e2bb8028911f0e541fd470783ca1c1a442c885113e222c0fc888e913f07d40fb889e910b21ec44281fd10f9364e16782389af301ec00d83fa9aeb15340d746af8cf61abc0ff4d2f8c6e18cc2924d2d8a9213ca68ec4b909b132ce2758654900307644004c7988d2195262fc5270aad314e29e8180986f102c735482b8a9620aa3f1c7e3082a105c7364c35882e303a611c1911845004e04181db0025308e062808c98431664437c62b09e5218e2928523109f1524415c4c309e51efe20687be90470a5c04747e38fc6399a40fc1531b5d20460ec8228901b1cdc37283149013076c10d480583fa0c54359d0890b1d0b1e16386b29003090487047eb9966114c61847e3883239a23efc6350c023a0a3e9c65710c51f3e32586610f151f0637086c104d51efe2048caa8f6f15ac2cd47b58fc632223d0c1b5196d1e7e26185491ff911e6302809f091110d61c9843487d30fa461c8c1f031a))) (q (q (ReplayFast.packedGroup 6 0x299a85cd0b9147d492e91e89d68eff1914178877e9f933f24924c5172389491e8c980bea44f0ec41d78adc9f93469c8e2914b02d246bc3f2865b0a32489c7e4924723d347a48ed524796c627345348ae903fa0bc41a4830d0dc21d7483f85d312cd3f265a68a7913b23f2457b5227944e28d49138a10a48b12dc2b09092a38b469c0bd91c4a2ff12ec8bf52438ebe1cd468e5037a11240da920c2271b3545fe8bf852c9fd3445c81b44579fd2115a335c66b0ead460e187918309f548fe1228162a47b146491e522ba4562b8291eca3314ee2bbc7e48b46a177044485d50b9943e283425c85cb217148ee330875720fd48e6178834902220c3a8b4c2f1246e12d48b4523785e219143b350b38b9a42ca91ac30706d93dde0268f76a46704140f88324a4630ea42c6522f8ac2179a916cf5b062948ae2e582f1069248a60fe90a2a20b44141365227875e472a912c2271c65488e06e81aea4431b7434c521f8aca487632182270b4d486e00c8023025545fe8bf84faa417435c2255201a18617928ebc065017d135601384d4a3a30bc41a4906aa39748048ed50638a9605ec831518183fa451a7e4c3af02220d247e450ed83ee07b2848c79907b53f260fe8fb29cc712ec8c08f1a9c5f0e8420141ed8762347488b858e81770ec484840b9817618d405c8fc905f2469c0bd87bd24221c1c16a81ed0c1e18c4731850d0b6502e671787df017618d48e880b916aa2c5453391a70fca05a40bd8a1f168e0bc4219852f0e8e0d2436f91ca817318d48e88e2f0fbe469c3f2816902f6471428c80b9142e2c8452f878782220d2417884b90a5a43b418740b9a3ae12e429687470e6212e432683450f0e02e28ebca7714660d2490540b995fe26f44a48a5b141a475c0fa82f1017141a617884b920d1482e53b8a3315de477e17881110756419a8d0c1a90356011c0954e63804e4682717d20b1f92196c3ef80bb0c6a47448ef91a702f605dc0ba8447238a14640a184ab15d22d3458b8b6314d2125c2198e631b6a0cb42808e2f24330b5c13952178222419a90ac59900a20842909c4b72125477e8d7863524163f243ef91c50a32196c3268501068a467417791df149241ac5ca51df8cb6477c909906b1645484e32d906b13b22bdc4bb8111075607d47d9520b81761f7c8d791a702d2196c32c87e50f7a09bc5cc920b1765484675d87bca3bf28d450c91df1421483e2668e84a41b03f40a3520b967e10cc2f48b672186475a739d17f1ce5482626683f3074d481e2668630a40b3b342965203823a083c19252018e8e1cc468e515585e207d48aa51ffa3b2012c0d651fd89763ada8fdc4330a5d177e3a785dea3f3429c2cc51f7879a16728a1c1112285474617f91a32032461423791d0a3eb044418a4fc9a35e3f228f9c3ab1d613f267e491f32387470c52051f39f9247c632c91be9f933f248f5d1eb23df2e2c8f6c65b173147ae32c91e18cae2e227e4c0bb0fbe47847e4865b1766448c59f84b9086614ac8f4c7470e62474e0888ed89f93474c05d8b59165e47245d38a8508660bc42958747069204447e4516da2da0c3205cc0b90e8d478632c8657174a474c3ef91e109722cb4219852b0e8e1b7c54189e105e20d2c18681f512fd479e0ef91aca3cb15ac2ce51e386920c328f0c0bb2245472e8e5830ca3bf12e421983ab092e136422b91dd8e421cca8edc4b90a5947660d481ad01ae02928e9c8cd02ea05dc8e951d7897239ea8eac019004e0f628e9d0190e0e0bfc8d191910a1e0b548e7860ea3a3143c31851cf8c6a15ac31851cd85c20a628e5c96303ea27228e4cb8b09722d628d0c02309aa465a8cdd1b506d53e0e0a28340817702ec28b91a12336471205dd1a10a9618d405d82f902423e0c192519b8a96466a8e3c49b093e281a8d0d1af2342145c8e2d18b0aad46862a580bb024213cc26291a0817702ec8e0d1c10cb2470e32d8a4aa38329048dfc657147d46f62b285e6a3730dac1c382cd01b20bb23a5c5d70b8a291a05dc54b0e9602ec8cdc4c502f6466c2a040bb8e960f541e083cf0a9602ec27184ef0a2e465c74a91b8a3770f2429150e9a36a0db205dc74b07820f541e4854b0c6a19542c88523098618c48da80bb21d2183a8dcc1af0352414c0bb80b3005146d6182830700511d2e8d7854b06161d2c8da84c30a2e13cc8dbcdfb0336469a8dad1a702ea155a8b8c44b090d1d2e31a82ff06d646d4143857103d645c43a551b585fe46ce16a836aa36314242ab51af82f6469a8d6c2cd050d46ae30f85e4a317071c8c551a986922a028d0c4c32341469e76382d506dd469631e863f14dd468e17f917306854686317836d233f071c2ab474b899218bc466836b038e1c1c3a5519d86d611bc318519b879e46661cb8444a32f18d418285710c61465624d849715ed464e0e98386a3230bfc3a5518f83ea0c328c6c3fb0b65462e05e8ec6a22b180488a51899d3608428c3c1690a61461617f836b06da1c1c0ba81770e9541de83b9018a3071b7439d51818e8e1cf475b517f8e7a1d1a8bec1cf032544ce0fe9132a2f7009400d8124a2f315dc318517781b202828bac06f02cd45ce383836aa2e30bfc43051698dbe1d5418991690b1945be1d484f29d870bc408583491d86065a8b6c1f5130145ae8a29036a2d30ea408284f2a2cf0bbc18751658a86) (ReplayFast.packedGroup 6 0xf82100c25d04011206241865309014ae60218edaa56f0bac17480bea56b013c7578126a5670e1c17591a6a563010403c52af82263c72956c04f07b14aae17e83209dc73b8c7608f1ca5530b548d9836f01fe06023a1c4b9021a136c3a18ee2a54f0e141c192a585a24112951c2bd05760ba414652a19c8a3f7294fc0d501494a762b783c10b3105b6063816ca4f749ec2d0525b87aa496a94dc1bf030d4a660d781ab01e63c5294bc04f025549c61818186874f13341d34c65841e49c214cc2710531210641e8c651082310294ac27124da1fe63fc85e6a5271b943ca864aa5230f3c2444e35838e069a6fcc3c1098e13ca67dce351bf20a5c67d528f859a0a22946c4cb0c614a2e022807aa51307140a252638ada166c940926290af00e442b528783be0a2a90ac62d03c24852942c2f906414a0e46690d306c13f560118fd4a50301442cc527f872e00a293ec963044e2d4a93dc3d90ade166a93cc3a30885483e31a92790c6a3f7490751a58c5e18b48d250938972424a0b9c17303520704081527985ee18c293bc54709a605e493ac4450a8145660bb9159169d49c6742925f24e149ce7228630a4e3045c190526f8ec6179a648c39524bd21ce6488c7510e637ca134c1f504d149b60fa8f18a4d703f43184c9b881a106464d52698a023a6a84dd09b0b35499e2cd862d0ade15c41929265822e00a2931c56d0bf23c9c2cd525f85f60bf4014525b8782497a722c3011c89324692d8c909c8b0c0c0144e2b9c8a32941258e2aa4c30b5c11c525f82424976856832505f600a292dc2570482320220dc497083549660908326a4af327c721824b1c51495626783030c61423604f908c9923385c4398c90a07b40f4133826304a231fa929c0f501ee18c2928c5ff0ca9493e181833ca47b48f470b8253192149360e381aaa49715347db524985e60bc452946c583b61b1291ec24d04ca3202919ca19092e2842918c49f232a2b4a010c5ff2456008431a85ff1d0548ae31a90fc804309fc2b685ff0bf218d4221802104fe17fc915836f02ea02fc17482b903421952917c22704d548ae04982eb0571484616882eca3db174448551e988ca19528e2c6b306193b2e7658756a36f05ec2a051af83fa07e448651a5874e46d21ffc39507fd46162b085e4a2d316e45d850c38b9e17442e489509fd31e343254fb5897212dc5b5490183f22402765c4bb0cc139ee4f681fd149537ee7f48d1c93fb174c4bb47879df2204a365c17506d905de25c84bb168902e60bb80b90d961e1c7658b9e8ff7430c73d46cb8cb205dc3c380b90c4b196c5d741778f0e1fec3658dfb02ee152c3fd862505de18bc3c38fb50cae27f41aa84f3075240dc0fe89e0a06f40dc1864fb59bf61fec31282f9237d37ee31287870ff60be452089e303fa0bfc542886705de469c0ba8dfb03a62ea41a480bf1b8e18345d147fb8cb21fec3c38ec98cb62eca4fec2ff05f246da3fdc6590ac218943c38177238a46bc32d91a702d22e643fd85e5218614ba3fdc42f08662cfc18383050c5a18bc7f9887700520ef428383a685cb1854172462593fa18943c386cb9f6a2e9a312c1770c6e45a4312865713fa46144f08ec90c4a0d5431289fd234a3b240fe86570ac205dc2a5830b0f0e0dac13787fb15021b2c14c82d923c70d841c147fb896a1fec541462582ee18dc8b48624a3730d4c4c046259d9227f43c389e303fa3f245c5856116ee12ec8c28a850c8a0bc431251a98c62227e2ba889e9f0b0d444964ec982ee3e1432b89fd1d9228fa8d1c3bd09e53e164fe87871f0a290289dc05107b62a3e013821493fb19640bb863722d227f2540c7550dbe0c5418681050c4248c427949fda30a44ec3c38f8506da05a44fe865b02d22e0c78d87471502398c5474a818976158454049fd93fa398c518513b82ee18dc89d91698986467289dcf850f0e05dc7e48b970ac22db44ed854b227607f48c2836b14f609bc8b487730bcd44ee3c38a371f9305ec1b64f8582ee3b2609083252422077c1b546258c4a1b94186834713011436170826c82ef02e40bb850d1d923b2e32b8b9c8a1b05dc3c380b916ba143452291a702d205ec8f48b8e8a1b02e43c382f9234e05a40bd87bd171e48440ef8325020a3b643968ecd23b505de7c285511d923f2489d91a702d214340bb8fb50ac2195c5c4861b147e2a0c25c82f11d95452e34084a29f933e142a88ec90f0e2e9c4f18b8b2392469c7e48169148205dc29681fd150a1d1c17886df23c53b2632c913b1f0a3b2425c87870a1a469c0b4852d0e8e1cc432d91d314953b263c3855123d9143631c82f90f7a467416a846f0e0e14342d9860e82ef469c0ba817720323b2417f91a305aa11bc2878287017e18c400c81d30ca204ac8dc81aea2771e1c8914fc985f218e48d381690f7a467413784b5245e430c29647fb85e20d2c3fd4f858f0e1482540d2371521277e3ac872f20fe48cc26d4787a38a145c8e280b90fca277c8a591a70aa205a45408a7d16a228e43c38b849503196c5ad8a89148647445c649dfa49247143f28fc922963e144ef8b55147a2a048d491a70aa207f491e84b905e20c340b490b9a40a1b6a7c2d14b1f9247143f285512496469c0b48519217248ac25c852d0e8e1d243aa876d245e09bc1b582ef227607f44f08f85137948ae4e48b572456)) (q (ReplayFast.packedGroup 6 0xe545e48469219e11142f68654a19f11a45e4846b0ca9052e0a590cf01f63eaa96fc04d024d4ac628186308b53157c2d44bcb97de2fb422a8bcaa4af02d47484cdba4ae0a541488cdaa4af33541498d84a47b391419f488da47a2234088888aa47b042c0868996a06b40d46b44d6fa47a35bc2298ccea47b11542278ccc9edb03347b68cf4a1ef18d431c81dd042d3b5692585b1004e100a5d6ced517593cf602883de9bef012c31a86371bed04b6027812c9bef0e5c9b34cf5889e4b7a252c681094931d60258f3c98df31bc7038e29048a327a637cc6f04a6091c63a4c6f9be6097c64048cf919e37dc1338c6e919f096c12e8c889143233c08888a0985743dc67a8c2b049a309a67ac25304ca33d287bcd05264630ca81ed03d247a495a631c1c70a6a060a630d2150425312e7d786ac907b20f46e7825318c120f612f824718c51ed687b87b51892092c6a547b5a73a093461e46ad8f6a20f46f886ac90830384958483d8f6a096412f824718fd055641e884102aa30e40a88c4aa753103c2038caca74f037c03e446988d214cc33f53a58032009c1ee50798aca41e220ec41d0b314e8e044811303314e8625c810d09b54e7e179906aa40310cc900852aa73b094c1328d44a73730ec12c8c3ea7330a541498d3aa72f1814741526f853209c493786c88fc710443f14df184a6099412f8df0a12f123c84b4f5ba4da31ce7ad8298985330a46398c25052230aa639c293052a31ca645ccbd0b0a3322356c6ad18dd31c627783dc985330a4638829719153fde3008ff68f831f041885395804e009418453938c02166291bc4bb086648dc3b985e490df15241e7886f10c94e4601284d126023f421b8c02504fe0c1c7c3837102fa110a80fc60307aa407a9c7c2bb01b2028a9c6c571040a21929c5c63510510da61b48630a6bf3a74942804d26bd4e2632c93878cae2a0a9bfcbc726fe30729c2ceab07154e0e06e8688a6df103c20a936ea70319644fa536fa6de305a9bfc40f182d4df629e8e94a6f703340658c06a27b247451c81f713352776899913d13b94de6310830ca6ef05ec4665247a56e491a9bac27f20314dce2af93719df2161a9b7cc1300a23cf29b6c1d926d70b0c115536995c2044c45f536788da0f7a9b2c8e902262d6279ec6350c6e3cf2453c8d50222229a9b1c5cd16cd4d86179827106cd4d7e13f828304294d762a492d884d33c84134535b86d21ecc8ce45a785e2190c1138347231e169c395c72b0db53e9631b8fa4a6b3406413785e6a6af07e41a382f121454d562838f60a6a70e8c29c844a9eff00647bf5351808e02a29a7c6031dd14d3617d831ea697180c10587b6a693180c2cd534781ba0752950d2a100514d160e3836ca4f3132c93c53438c6a1e7423e860320a51ed69a087b518f94d069a0824b048a380a9a0cdf704ae387299fc05700b2017462c533d83ba3f2a99dc6370a86195294fc653057100fe01f929e8cd712e42b083b10b0e10cc3355073897641ca41fc5ff04fe0dbc1b5862d01fe20fc2fc5339852e031c78353378c02168299ac54b09e54cce16a8fbe845f0b2c1175331818601c26ffc2d5051909269988dff0492390c1208e289bff37fc12c82471c2d37fe6ff824d1be54cc6998826304ba09446f853318492090c12a8e1c90e740f443942499c0637dc1248e06a65f0eb42c3532d803601e2994c9a32652261c4c985b5131929164c3892503fa24324fbc1f503ee29124d1d32d265e26142de8982932b26544fb81f5134526560fc81f713294cbe2db85c913154cb62e285d10bae2eaa995c04323114ca69938baf0b822eb2993c5bb0b9a2ec2992c5d3175d1abe01b82970d5e208a991c24b19f14c867ea8124a63f3b9c11c531d805a022a98dd25302494c6674d8fcaa62f07ac142531582a63482989c52703014c4605e82ec895f195423980e7095d4c3e12985a504414c3620e888ea6170e4c24783eca61303f40a5530780de312297ec01725f94c1601280170bfa17ec1ed5303a0320d82980c1c702fd056e0e4814882ab056c0e5883d02aa210297fcb1f026e298a97ec02507b54bee013802506121e627d7c0e11f5d4be6021821704224bde3018598918323042e588f0910722b4441822711c94bd60f282d3046d4bce3e28043016e3a42944c0f925114bc6020812aa5df05240a380b5002e01e2976c39d080508062d2820107d94bae7ed83ed04370034008821aa5d3097c61e5199a18e15048cc859ca5cf016402d83328b5316dc2d452e581e2051a971c2d704791f5e08887d6a5c3044c84252df891612924e0c9c50cb2270296ec57507f216ca863c62b218e150296dc5471ef145068a084dea5b317f47bc52d786b23b727ccc3591f31403e028927e88cf119c80752d586da18a474185fd0c0a3b1a969c28104ee02e2968c1bf02fd1a1e02b8686a58f3b9c11d43eb891e0e4c1f550f9a1f2421243bc0cb00e11f4e3e992c70cb621da967c1f91b8d4b361e48603215d1c2e38583b4a59705ec317836ca59317dc2224f1b82d63c6a68ac1cf1a294b1e32c87d2a58b053c961c14d18d94b061798660a57f04dc6cd52bd80ca018c03088678b6618b41a147d38fa6005443352bb879242ba925c5b124c146de04f924aa077151c8db4ff98c0a40ea432c6011ff1208e0638822890717f443243e18c06) (ReplayFast.packedGroup 6 0x1a7c388827502e2123c2f186fe81fb02c416b8cbf05aa33040ed82d11986033c66380f9197203f407d82c91792168c7d58ccb19a209349aa86bb04551bfe293844b19991b1607c8cb90376331a058c0b1198d1a863cd8cd0816302c435093ab01f232e49968cbf01fa03ec0118bc90d8a168c7d58ccb19a21e6c9aa86ff19814d560dd82c901d600940ed836510120b1c0b8848f0d6a149c6668f0d0896178c13a479b80ea09341298cc3275a307a37fc60926a91b1601293ab01f232e416481bb265a32fc07d80fd275e02c437f80230d8a4d543cd8cc08d8b016c5e485e30c6217d43628cc0a75f2f242898ccb276e123c66645138a26100a058d3ab01f232e40dd932d197e016c04080fd01f60b245e480b1275e12342458ccb199a144c7d592eca75f009407d80fd01f232e40dd808105924cb465f805b275602c400e8075017e1ae40118bc9199e3d240708cc3183e092c9d78ccb091e33349db85a3058e33042fb9354a76f183c2f9c5f30c614ebe5e48fab275e0ff29d5c01d00ea030405f535586da0a32996c0fd01f6492e5e488010d053d9e345870106f13a1e66790311917038447ed3b919750b26164860927560afc341c02304710b2615f80230d060a3466082c9198d1a0e15f801d2756009400b8023179246d43418239100316b43184683804a007400b91b504bb04041b64231a75a4edc05f4201849621da0f3c07505a24eb20d8c2d1017d0346070807c80eb097460f8075080a322a056c41919a101d603a825d183d01d67438ccf00ea122c6668f67199610949aa40759d0e333c066924b01a2307c0568e87199e03347b38ccb00ea32fc0d880b5084a1a249d38cbd1002330a056ce87199e03347b38ccb00ea32fc0428081015a333465c839d038a32dc663823109ea10941fd40d181a232ec0f38081197207141b941e79d0e333c066924b00ea32fc0d88cd104a623f434140d19d0e333c066924b00ea32fc0d88201037e307c65c8cc701020b2c9de8682819b033406881e6a497168c7b38ccb2496307c2128f67199602d499683fca497168c7b38ccb00ea32fc0d893bf24960ff48068395199a33240428033277a1a1a9dfc075275723f465f524b8b463d9c6658075197e06c420f8cd11992094c0198687010a33342aa92ec9ecf01d465f93ab196e331c1658e87199e070465d80d11ece307c207848d249608849dec25319a13d9e7b38c8a9f1b101c7c64f679d0e333c24693ab196e071465c8081036201d465f805b038232ec0688cc705961c4478b8f66a7573a1c667848d00ea32fc02d81b1038632ec06881c7198e32e416580810e223c5c0a98c1f19163d9e202842919a23d9c664524b80ea453465f4e8784ba307c215825d183e322e05a807c91fb0b2c663432383d60a3212ec1c903860dcc65d40cf819e032c0f3ccbb102e307a03ac1c9196e097405a80bd03ce08e492585a319964ef46688e9100ea01f40218045198610146648c8b1f5e0e3c6678615091a0c8a0f3c0b500323a4465b8c1f03ce307c1b9c153196d079e0ee81e51982079c12e8cbb037e055c65c8373198e33141b28381198232f466182b5052223f212ed3ab196e02d405e8e87183e3a4400c8043046e32f419c825d19893a1e9d58cb7038232ec05e815f198a3a1c19c87c4a7574eac9decc1f02a6070c65d53ab816a04c46688075198609643c28cbca5930e0465d4e87997a097c6684709a5ea020c6604437865208da1dace91183d01d606f8e91196e205c65d93bb19a2006c0158043008a322c6638faf199233446678413102e32ec068805901be01f42128ccb091a0e3c03a870f1e2e1c249d583b5198211349648d6e8723122c1c8843690d70b5c307425d84ba334240bc86b19a23a1c662825d102d3a1e6688f4b197a09641c08cc28847108c9968e86a647108c6674201997e08046618cd1049a21ae66880dd1f5e01f47a58ccf084a32f44358cca8403334406e8faf00fa333c2128201199521ae4359322902f3d2c65e4231837a016419688170e223bbc35b800f0461205e004800b102d4eee0db8cc6a4d703ec9354efb9df601c29dcc153183d4ede60f93b581c64ece0a98cbaa763054c0a18cb6a75f108466745af8b5e18c29d6c05f01be02fa9d5c08305921c429cec0ab015e12342458ccb199a4bb49528469198540a63cc902880eb0fb42d185a5197e01d4930536781a6101c3938cf50c2a3342958c1c9028945362d28cd083d32f2401381e903ce109495883fa90d70e3c9b3848d0402161466186150646169465f82d701ba017c8214713819a01c22efc2c5198d0c8e8a683ec84033a3c664838f01ba4d9c2468eab197a322c01e8381198a09741008cbf10d63a44191801924c2168c8f283ed123e1c4c1aa85de894f034c30a84a6a6cf103c2038c1f26473a3c664514da29a1772404c08310113e7e2308cc88297333c2d182c31f3e2f24341848d199611a465d8cc702a632dc0e4851302963d827cfc00100163e7a234c5a3038601942d88cbf19a20b0c126860d1f8202fc66780dd183e10648678ccd08d24d52867c08509161a0a234ccd1199e037460f84190b6232fc12685a303862f24663814b196e11a41968cc9045e3bec7dd414b87ea0fdc12685ab0b4601940a58329045e3c1433680710056051407e9272905b06f44168cb688d3)))) (q (q (q (ReplayFast.packedGroup 6 0x333447e82e5198e092c196822f0d723c1474f866d219a000c10042e589ea3a549be8533035a3a2a09dc221199e057c1648cbf0586003460f824b19a216943318ccd0cbe33041638f050cda3eec09d422182be0b2465f82c3001a307c12580cf081e12348a68220800b015c38886871ef61adc002813704510b4e29a818085930b5c16442cd9e1601c2164c06300ea02fa0afccc302be334215fc033082a3db2115c40f0e2507fe9d88cba83d309140ec80310e2607fc358867482bf003460f81e902be32fa0f4c1e900ea169466582d123ad07a60068c1f03d2018c65f825304561f22131c0311df508ae0f4800d183e018465b801d00ea4af40ab93b1259233120edc6470a4506d62088220801b00340da822b198506d6166800d19a2017c03a86150592016e16b80be801b076c2d1805b1996334402f801d179202dc06f80e11986333c246840d057e32fc006825904c632f466280430f8a077419a8029100240a41c683a319920fb46668f1726cd00360068231196d003666880df19860384667861500b6332c206848d102e32ec00684a70e521b5c3c18cc6801b076c0708ccf01be330c06085a300b6332c66888171976177c0da840d091a0174169870d0e3200341f642d38c2a10343b586590bc10afe02d8ccb19a20384667840d091a037c66180c1016e076c2d1881719761e6c16182d283b7016c6658cd1102e32ec0ed8cbf0b4a0afc05b80c101be03843cd8cc3199e0b0c246840d05a708c43d092ea857f076c02f8075057e0b240d88cc2859332fc02f8075017e3344126805b1996169440b8cbb05aa330466382c71d421e0a15fccd10456330c30a82cc8457017c0f4c0750361079e0228e9083b7205c65d82d720aa498482793bb1982006465e8e910106016c665805d19a2030406f80e11986333c160829104b21234172405b83b6016c65f81e924c1016e66881e71986016c0708ccf0c2a0b0c126822b0e521b5c164422b83b633440f38cc300b603846678615019e0afc21283fc83b733440f38cc300b603846678615019e017c00e85a30b6232fc161824d03b61b5436c86b70e0608ac0eb81d9197a010c01482bf872a0e746648ccd082633d20edc1e7198633442d88cbf049a0b0c02d80e1199e1854164405b83ce330c66888171976017c03a80bf057e0b5c16a8cbf1982331c12681db00b6168c11586b70daa3d4c3c18cbd0c2a4c8c344405b902e32ec66381b705aa330404181e71986334416b8cbf049a016c15f80cf05a6333c30a87830daa1b4c35b87191de6122c1968ccd196e0e7428942d381c2108a166cfaf199d0b2606782e684630074798421b808601ea0afc0751e7e007403a80e319764ec40af8cc506720dca0a5c49104960b0c06785a3219e33340a58cd0837315b42cf413b9992118421384ac816317fc15e40ab81ce06c200ecbc9004a02ac665801d197203fc08080b1091e333429e85f3089502c605880cf27560b4466140b1816232dc10d8cc70156332c0588cb7037232fc19682310276453416481b9197e1a8426042318462020c16a8cc084630b4466180b7037232fc0588cb700b20b2400b87110d6e0b5466083b51de506e616b81b8843706f466341b9803a32e408080ff249504ee00e8cb9004a008c0418085198204ec66640fda29a03f209dc5f7051a05f422540fd9fb6086c1f8401d81fa02c465b801d00ea0b4411840fd816232dc1668cbf0276330c66380fd019e0b3465f80b1196e06e404080ab19960164164802300ea0b4c34280ef06fe10dc38d84f519820d8c14685e30bee33341c98c5f08710b4e0558ccb016232dc00e807506f105c681888fc81fb033c1668cbf016232dc0dc80ab199603ac01282d5198e3304196836501fa0dfc0b8848f0a4e3334305844a859b008c16682d3019e364c66142d3859a19cc011868305a6330466386a306fd1a0e16686828ce702ac66580b1196e007403a848d199e0b5c7df8c8b017d0b361668cd0886f02c465b808103720b2402c877a86ff02c465b808103720b2402c8f66859b331c0558ccb016232dc00e807505ae0b341bcc48d1d0e02fa166c0b101560b5c9d585a3196e06e40408ccb00b20b2400e80750d161a343808715086e02fc743840d07da0e4c666837906fe33041b185f71d5908fe07f81010b5d02ae0558329016232dc011823f197e04ee1968cc68157009405580cd8a0e0fea055c0cd1d3e19cc2128c1f015632fc09d8cc3083e09d613a8cc88277008c16786ba8157109460f80cd1d3e19cc34b8ef7080a0b2434a82cd198602ac09d42cd880a0b249de82cd00e11a561258201059b001411440cd998e10140588cb7059203ac00e81bd219a13d42128c1f02a63f3c2108cbb1992333c668939d0066033409d8cc30c2a09943e68686827702c465b8059059203ac01286c5059e0b3465f8cc7198206f4041813b0e220334667842107f60ff427a85a3219a1a5481c46c5816232dc00e807504611aee2d88238886f008c21b413b8d261adc09d8f7320711a8e194823a8d3f307c13acfbb19a103f635187011f4102c601280fd0162144c66540b181620b5c65f827505aa33040ed82c9002e02dc1688cc3076a453411543b584960ed213ac0b105ae32fc02d80f91972331c16a8cc106ca076c1688cc3019e1b1404082c901d6009435a86b71e1a) (ReplayFast.packedGroup 6 0x90499c479b8aa602fa3c1c1f503ee290a3bdc5730aee0a323b5c4ef0d091ca60278c708d071a0c66d8cd88e334e541d04715937a196c4df4709844e1c0e09b83328e0304dc1da46ff8b82487a36cc04f09de3abc09546c585e60c4a35ed14510251aee0fc91450ff91ae66eb8d9502a63202358c65b1379179621987fb0bc91a8e17b920e8d433b9c930469f8bfa3a0a0dcc5fb03711a5e17a878084a307f43ac86dd26f21622121c25104851a569138ae9075a2c5a349c50902b51a4617991c48d1b0f1499b45b78b6e3152032c06519211a1e6558451195117ce66e8daa8b9f173c2f9895a8d0b013c88f83dc8d07021c66d8d83052e367201bc02d006e00e463b467387420fea331c0190046049a2f9d0510b9e0eac4a545df863a3c522e7cf1f20a114ce450810d0216288a289c1131f6513c6972855502850fae20583ea898306ac02381a8895b013402481ac87d73f0c1f54469810a425a230c2712379115e2ff8f7888733fc410580ac886f03cc0c0442399da114c6f343f181e606fc0c043ef81ae0fb602380a2876b042c1a48161244242121d1c08904e2089c67940b38ca602cc1c9d00706490e36918919516450dfe1bf85b50b7e252a128cc6f04a2233a1bfc94d0b96260a001c0031ffa0dfc2e785c317550dfe7fe837f175d090e63788cf049e090c63e437f8afe3ff48b44379804e05be16a8284818b00e4062818d205a05ba1b9c023002e08521b2cff10b390b9e466901901f241541a142e5a4be0c92164d07d0b390a461d8858684eb0f4469642318ad647da117ce4f1c760d946e5422b83f2428a114c3f721cd088630282bc83ff1c1c1a141e5821a044444e41b5836a043408888a4836b234c0858a2682ff0434088889a80c727b44f1849b1389016e031805a801300246828cf1052234020b8c8f70216292a0afc15f1a3e369c0ae8c5a82bf057c62381571ab5057e0a8814f1939052e0e3818682770bfc93840ef8866115c83940cf81ce12ca059c3c107aa13c492e40af85fa045c80040ad8c06167a03ac427266901ae00b811723b1018610481230649015e0148e75077a4cd200ec5fd0c0a02e2007c0db01410036302908c801715949374009801238e414a8e0280130a5c1498dfc800737d442d8e67162500061188cb7001a307c9d980010006038c2ef8cc2800308c465b8003001a307c9da8001019e12440048ccb000602cc00680e90a0e4e72004c231196e000c006848d02e1001e17c8324800b02c47564001846232dc001800d183e04ec000800d183e001412b824b001232f40ee8cbe800b000c060800d183e015c1188cb7198e06f400287110d6e1a4c38c866d0002001c664800b197e0cb4260869500c2033c2d1806b001e08ac8668ccb09ea3dd2005c001001a307c0058031197a077400180b7046d002e0008231196e331c0de800d183e015c00180c1000a1c6433680b7003a01d49d88cbb20621f140568cbc800b00046638231196e000c05b80b3003a020c042800b198233340028cbd03be403c6648009000e19b478280610f8a32fa030c32d0451002600180b7001a307c1258237197d001e001800d183e007403a80fd206207fa002c001046232dc663800d183e095c0028cbf065a1ee2002c709000308c465b8cc70006003460f8005197e01840778cc9015e00740418cc103ca021466680030166403c65e8081197200240008329046232dc0068491000e330c07480ad0cda1a4486684f526f902b60068c1f04ae000c06080ad00e103be1188cb70006003460f80ef02774ed466140ef846232dc001800d183e02bc00180c1001a307c07786750dae3344132861505cd03be006869e80c308c465b81bd000603040068c1f00ae1c6433680cf000e018413a8cc2819f08c465b8e87000502be81893b280c308c465b81bd001a307c00180c1016600745e480071986055c662833500c232f40188257015a1a1a030c1dd2051001e001800d183e08c49da8cb6800b0ca41188cb7198e06f400180c1001a307c0a98cbb2062038c661824b000e01846648fcf1996103c002800100163e6c1004061806603f420a86870cda002c7828228800f003460f8003046232dc0a98cbb043a331c060801d00ea13d4077834319720bfc0e9817e800701840038cc10006332c03280750e3d001e0578ccf000e000c665815f059232fc161800d183e092c06780570106202438885a30ce203f4664839507fa003460f815f059232fc12580af199e19c407e8cc90006107c66540fd8066105438940af800e000c665806502be0b2465f82c3001a307c12580cf00ae01d466880bf05aa330404180610e22202433885a31f763a2466440618006332c66381bb105a32e2003c007196e02bc0018ccb02be033c00687d90a0e33240308ccf084223f4234840080c3003460f80af0006332c0af82c9197e122c20a8ccd02964bb2003c0031996007403a90da8007007403a8007015e000a003c00d183e057c06782c9197e0b0c125914d036a3342001c0031f16000c03080fd091e001c66640fd82be0b2465f82c3001a307c12580cf01f9001e1108ccf001a307c03a80bf000e10142058f9f0959001e0af82c9197e003460f824b19a20b542d28cc1058e1af478287150cda0fbc00382008007057c1648cbf0586003460f8cb70276168c66884110cc6)) (q (ReplayFast.packedGroup 6 0x282c4dd82f3022207f418986e10eba204c5798947221a182457a4587a44e161c32646bd82220d2451445878b0e489c90f8a9924422a741a2835d0426492c09488bf13e205ac32d8a0d2266079492186bd1a462a5457e524b86ba0d142a692d913e2196c921ca0d12922bfc8fbc5cd26ad27c69cf89f0953b47dc5784a9b8cb6296a54cca9913521f944ff9243153a044432681fd068a1af43048a9aa4871584088864d068a1aec49b521fa44e161c90f9221243218cc9cb865b141a4da46c948bf8cb622fa910c7e5244d487e32d8a969eeb3dd483f4c378cae30da805c639272d3dd67ba876095ab10cc80545878b0e2b7432d8ad495f712e4086816b15f63b62902c015254d161e90f8ad30b0e484c8fcc43307623474399876d2309161e2c38ea19622196c57f4b09802a3a8257dd2050e592b4e5848ad18cb62bea54ac6330ae619f40e3902b0c610156921805489ab008c26a45878c12489c2c38ad315262b44326835f21d2281a2c3d2270b0e2a545748ae315ca251432683450f760d7c52c8a0905ea4b3a2c3d1f90762161c9108af68b0f48648fc83b10b0d47e69138a9923f22bc2913d227246330dc58952278cb6195c5815221961a3474399875d00aa16ec8c1521f95ee486632d8aeea4272ba432d8ae090bb0a4417a885c8b0f3474399875d0b0e483e32d8afca3f31f948fbca0f21d304446c95063802a05ec831844121d143261ea90c909e5475e05490a5008e13ca8e2c0a9214a01240dc51a3a59640ea8cfc5ef06dd46560fe8dc69ebf00547af51918a8a3d728c1c37f12a145a694d81aea29b005408e92649e7f039c79f514581e20512616d26b02891a1e3438c2ca137082c301909aa27b0bc41884d11889e1154688512f9d9a3c6a879c4b70d2d413e8278324a1b70484438862f2669433e09b85f2a19b092c6cd50c384822eea1bac3a91d610cbe17a822306ea0cba68cc10d1a31425e2af92128fa7022414f4015802a1f4a846c13705e2460a83ec6350bf61952832c1212669400e2a19002a0b720f46e98c6d048a376a828c5270885413e31784f2a063180c7d2502d813e0882807c121266a402631783208b0f157c2da8586838b131473c40f99f7203e481181c5232130de32c8b009847308c65a8c371cd9401e32b897e9ffb195c7f2c65912fd3f6e316862f243216ca664c5f905aa4c5a611cc23199232c27e1c65b159d3e8617a82f313e9308630083cf0a9230827cfced903e220327cdc3c527253e4608091d89f1b33ac11d4f8b8f1e0cca675c57103ba166a002c0050569063e4ee913c8317062c0c7818d1a65062e000818b19d53dee68681911bc53dd6368829896173dd48618b0b1612176c4c24f759eea2c4c99289929eeb3da458585cd12a537b60d380b9030d372666e821a9a0b04ec1b581868d0319645ce44a39bbe34140c68dc88847108c6f6448b92be2cfc2e68b34811f122c22884a30d02023a7b9d07f0eba1e447b6c61b0c953d9e73a84f29ea7481c9504f2b85ae08da790c657154d36d63188cdf89a613440144cdd80863a4405b904f0852077466e82170ad64be266ed2f306b23c822f9ccdd0be6337c22a8db49e433aac7a5838a9e3f1594900412da01204b42cf4f1789de04a2786c27f1e653c2e0be84d3020529fe52d8a7f07ce29ba77dc0b509653bce795864a9de34ac41a14edd920e196c4854ce38112338a76dd39900013abe7578edd06420bf40a181c107093abe1938eaf1e96057a757cd5b1b4e05346f04ca9834e432c6544ea186b24a9a74fcf2104d9293e3018a4f07c2429a744c3b1225e0a42743d17b1065179625d816b0bc9399e0fc85cd0d21393e2dc855f265d38ee13e81ee9b27364c3264df1839e0d4c6f84dfda0ca3b623a1c1cf0e8537d60e381829be3042c78e922122e9372e1e28cb69b7f3914014857b10c119de0648676949f293c2cc4dab827e040a362c16b255e3b043624a4f9fe208342d049ef87c247e2454c9ef1152044c5274d9d9d5e04b233bc4510ced2806085810d140119de24586769b270d14514d0f31db1229e453810d021628a2696cac30b7a2afa695cd35187209946954d019a6a4b146bf422b85e608aa67ec62d060647e267acaad1172044c5024cf3a5fa13ca676d0650625336e32c865716e9336631781eb1bfd3346980854081ff03fc0c24ccf8cb62cfa666c49b01dd332e24f84991641288e34f8a2285cf0c0c17344f181e213c2664c40d2751331e21d93908b5318ec2d44cc59be24d02661c5d1264d05b60dd816c9923092c6484435891e10d2660c48d1f1932fe302801e997b16c44354cbb8a92468a65cc02d26610fbe0d183ee908310ac42043f183360fc265bc5fb1f2132a60e28ef080bf017c95c49fd8b9627f2648c2d91b7d322e0658cfc98ef0c048bc4c71872a0e7c2794c6f8a7a467a62ac04d1db5307e149931c88db012c1cb846d07b52f2629e844a94930b542fb8fe4947b157c89585b5222e0a42511d3970171260e317853b06d9256e16c8386929b28f432d8a4891fb077c6ff48cfa1ce1edc450c2d70f89226e366829e839b073433b485b846607ba416c2ef0f01205e17a8330901318147d241358c0a1952099c13502663c023fdc55f24391f36373872c8f930ec4895905b0e651ee626291651ef91b1608981928b13162484486c48f43) (ReplayFast.packedGroup 6 0x4c0a0cec2b105560e1c0ce836e837f074c0e88afc80ef06fc2c3854b0566145c03b84ef08461aec0d58c6f09021c5606783868d77161c0df82b3012a108c2a58a991b8d108e03b81bf0b0e152c1598a990c6e047c09084e51ee21c5427781d303a23d5c7888f630902484c82192050c1a0d74963865f00121ab48c140778566161c2a586370caa01dc6ba81a908fa19f427940778b0e06fc28b81d100ee13142ab4077a426161c0df854b03a60acc31b8655266a11f40d683a91fe601dc2118a991ee219341a28fc50c1a0b5c356894b1226254449b837f14b1108e1af9009141d0ace58383850b0e06fc2a58517160e2b540d5928909560acc27284ef0242041431b865506ba42f498c8c6f038e0e1c168921f04e6181c30486bb0be61a1c4a48153107a108a35dc34515ae2b74503894315b2157c35d4ad58b0e0acc583811f0a9618dc56a86549293254432d8948960f161c2a582b303a2074c31b865509ca2c1c9024d078c8a0d248464c2f8be61a1c0ab88ff91fe30bc228844f1a0d30be72884551a112c1e1f7838126321c7c05f82b50c16181a3f5ce9b042d1a1e34387eb089e115461748ff9a16396c2298e52856706fc2c3854b056623fc572c67d035123fe2c381bf0566131428b81d10aad0ace2a586370caa4cd415981af00962b52159d33525fa3dfc2a585170c6e074c15981ad1f8a4814306835d06be182c236d2fb06123ea2159c1d108da06742a08556837f161c0df8ae509ca2c1c2c3854b11fe06ac0df8ae502320acc29148ff8b0e06fc57285230aa218dc08f81210a9604d47b88f1103a2074c58386550bfa13bc7b184810896436479c920506f24e543069213066a000c00486ad11fd2c1e2c381bf160e2b926e3d211070d2c1e2a58637026a3c240cf85230aaa3f4c582c2d1070d2b962a586370caa17f457293350a4611f40d681af0aa2074c0e8929b205618c475f8afd8c1a02fa572c54b0c6e195426284c912a611f44314953a2d206b20dfc5870a9618dc32a81bf0c0e254c08c852315ca15444a781ab15e3074c0e88aef8c1602fa572c11f0a9618dc32a83ef15ab40741c349538a46152c31b865509864cd49828947a3fe0ace2a8894e837f25142c381bf09ca161c0df81190a960acc291894f0356484c4a3494f8aaa061a4a3c3870b0e18dc0e981d107061c7c98c82b48567161c0df854b0c6e19541f782b1070d06fe4a285870a9606fc57284f2837f161c2a581bf035a06bc97e929a837f0ea40df85870a9618dc32a85ff1dea026415982b107b64bec3cc920516160cd4356894b1286253c56a8946837f06fc4a2c5510a4506fe2c381210a96254c0d681af037e4a6c81589452159254e2c3812125ae152c31b86551dea026415982b1064a436c31780651fb64b1c35689510cae254a573c2f9024225140034ae58986148a571cafd259e2522569d2fb07b529663488e6703fa23fa507c1210c6e4e5c7f98cbb1efa43a2505d3950ce52516090854b0c6e4e5c1048203212200522d3c2271a95161e913920506ba0d143f2858715c628244a28a5915d217340fc82f11b8e4d5c572860915cd161e91392050fca161c3048ad314160d741a285a714ba3b5c1788aed20d61a162a88af68b4f196c57945878d0a161c913920506ba0d143f286330a3e14042aa85512552183c41f919d05de2b4c5058aef0cb6169a342c5870a3e155434286090c1a491c05c4685a44e48141ae868515a6283c57885a7961a254452e89bf0abe169a578c587244e48141a2851f0a0218cc342919d05de2b4c507865b15df2c044a481112165283e91387e51417283432d8a108d0b489c2c3920506ba4b8c342851f0aa21554923921f016e4b4c305838700fa0dbc505819b141e04443da895115de250a507cad715e22c1458384b91e3d282e91387e51416283a331c66306491a16511801d0c7218a41b586cb0e3e074c8c980e7012a3b943428d74a4971ecc0c0830723393d9e06c860b05d9169e2dd85a69417281c50591f91299005600a8f668e3f005438f4fc5802a3f126dac0151b69337e00a8cde9ea700547a94dbf802a36fa62ac01518a9293e00a8a4ea47b005491e49ef802a27ba67ec01519f91e6e00a879a86cb00541b242e5802a0b9221cc0150871410e00a9042913f005444f51a9802a46a2059c015016540a600a90288157005405541b1802a06c202bc01500ad491e00a9246a48700549394ff1802a3fc2880c015220148ee00a9332a33700548cd521f802a4ada7dfc0151f7d484e00a92a4a34b00548d251b5802a499a8c3c01524fd319600a8c648d4700543515133802a497a88dc01524b543a600a925c9c8b005472250a7802a446a847c0152369376600a8dd89fef00547fb5045802a429a819c01520893f6600a8fd89fa700547e94fc1802a3f027a4c0151e913a1600a8e84817f005405f4029802a00a273ac0151ce939de00a8e769fd31dc43b24affa0661372577c65b15fe47e45774d238c0a415a34fc1350d3e02e2579c35d06be2bca3c3c55f0c821e1a676c5612475161e2c38af58aa2147a579d24314b52bae32d8aea953b40147f44a998c0a3de254ac4b9022233b48ab49f18aca423a45fc09f236e06b421791868b0f484c9138587117d26ee2a692d8917f2bdc54f87e521d228422c3d21f244e2a649108a9d0b0e))) (q (q (ReplayFast.packedGroup 6 0x44543008f570cb90a7e14f8fe48de71bcc5d0429f8bb6174497083c900be4b348f281f10cb219247438a83174a2cb44f0914701121b8437186cd0d520a7414f827105b22b0c7f691a6883b195c20e8fe48de717144bf441d8cae10742ed9267222a4cc428a805f0d02183485381c70aa6469c743863d0cb2336c5418ba517122b0c2b086f29d0f195c74353318cae4b8602f86470cb219248918a83147e239c97081130dc61cd476c90111712154466d52a18226404220ec5db1dca180c1f0805f083a4a827f2cf090b8a3f92997c659147d174634085d11fc94a8695085d70b8a3c2220ec6350ad6107498e90e71cee2002996c2f1259518f631e863f14e54c9e1f08f2b9e5608a2992c2f114a93d5e24492ed1ead4c8e1e18488a63b18a47ed5319826e2dc271ace350aad48d6219894a94e318ec538417d82fa48d2785c3071e154c5e090900f06424c0e1e583b92265047618f8327023a44ca8a6d14d22660c8296fc31f06420dcc96f466385f6198a969c65911593fb61c381691fd9252e17a894a94e318f431f8a7091cb196447252cb8226419a95cc2071ce949be3028fa6a497071c92552658ad64ada41ec3c105f6399a3f1c63710791efe3f187bf194e104c6574c9b993632742088e56a42b180400f5199899e3a1267ec1f101722a0c4f08ba51586451c37086cd05320b6466ec60d0b870e1c8c9904283b74bec1ec405f9dca017c96581db0bf632dc1e485c283b74b2c02f8ee503b60f2466e860307c24aec2d0859919fa08347f891992006497409e8556a33303c492e4f1f81e24ac266ecee500be4b2c0ed8cdd23320f2431a8f1f05ee081c1078e750c6215bc73390030c1e3e8e05e85569e3f46641e486351faa3ba47d1859325a618bc78f4fa3a3323f541e48635242a1664932862b0a924cac7d18ef099bb3b9402f92cb03b6466493792bb222a46641e48fd526064ae48b2862f19b946661e491e52331170e98b85c2a4df0bdc103820f24dd076e02f81daa62f15ac94e8599231a08cc93552218c6a16549105305877e4e4a938d05524e13b56929812699bb15ac2cb8557016a072425883431daa3372981c6031faa3ba41088e4525f308cc77852f39f820e1a975c049009a06ba969c60f24ba02f461651998d1a43842ce85a10c5618b4329860f24ba02f494491990aad4b2e02f92c58c8e14823a5c56b21ce0e548c645bd83920d0a02fc05f258a2c243a585bca4b7318c081405f9dca0c2c2ed805f078a0f341dd8e4524b64b14964c50924bb183c16b8342a4b717ec92d405fa58a176c1858ee5196e183c16b92cb259218bc316830106064e4c92e8b0f0a0e017a965ccb70c1e0b5c2ce862d259314241a152c58bb63b9431a856b222a0fdc92a90e7046641149338cdca57b046408f8364a4d70f0493552b98ad647942cc934f1e3d4ade1e79392a54f491c2a745db8cae196458085db12fd2036406822ca54b3c5494b859c81ef03dc94b45bd924216f449152a19fca16f432c897ca5371674164927f8ade15c473349ef8c0627ba7d1c1dd24ba3e8c11c5279817a02d41764fa3961e3e8a92ec02500363ba4301925ca4e702dc7e6527184720b3c15b4b0f816e12c22e1c5c30c8e2c3c4a885c51619337666e859ca4df39d48e74f1f8c6a16643298f1ea4d715ac1ea8f70a4cf12c4072904d070d3b4e8268ed30961499694e86350b3218ac78f525f8c6a15b492a525da08a3fc42cc525b8c6a15b492a89ef0c6249e4931405f8c6a3a6c02f904508593e267c4859aa443138c31845c38cb2170a8d2c3d51fe1436631690d8a307086c94585a0a2d33a142b786a2a1b348542cd45c38bb6170c4be50d1804e006c10a50b983a20e12858c4c50a86423666880f30a8140ae73a8630a03b19640c741ff85fe02e40ff500985fe07fe4669019222607fa7dcc1d303513df631b84c50c613dc631b8e752485337666e842c9ecf43442164f579dfe10b2733c1231ccd3ce615b8ad705713c7e62a84f29e2303cc0c24f098cb22e82772cb071da317442e48fe49d0f19644734937926e3c72733c11b0051396e94483429ca308cc2d94d0983e23c62583c6570d012bce26691a895cf027c2a681aa917f153445f4ae39d0e111256cc2f504e2161a56bc049042d2b560f5828a95a30bfc9a24a9ba2260d0a379c4bb218117ae2b086f30dea1d54366876d0b1a1f5422985ea94b34d6c80c494b84e242c22c3c433097605ac768853080ef252c2c3922700ee29644618b0124422844380851715d91c060e7870094b3489c4a5922115a2196c9028345141a2bcc178860915c5283e0b58e629297252c91387bb14b9252e91387bb1535250e54d8a5c926f05ac85c4913844e37147dc8d9a907b130c8d4482b862e40a2264c4f3209e13242638209040600a20a8c15702a2312235dc1c102911a7e0d782b38096407203bc0770b0e152c31b86550566145c51183ef070e17b4168860705da467c05a817b0aad17b61c3819d0356108e0ba921e87df074c0e88e950e3e05ec1b742b380ee161c2a586370d3e01dc2c3854b0c6e1954159860707de2bc40d78119023e13bc2728f5f0c6218242f6902123490fbe1f78f67070d0fbe0e983ef0a46414c41542b380ee161c2a586370caa06741598385070e06bc152812126050ace2c3807703a607449028ae70e3e) (ReplayFast.packedGroup 6 0x16742b8856f1cce14927eecd231fba0f5c275905723320abc89d5199a2ee141c7ee83d709de348c1ac835f064a0e0497e931d00063cc4680cd0123314ebe1678272a62b0c5c2ca90909adf4ebc4c84d239ade4f5418e835f22ee348c3cf8524a58737bc2078dea9a033a64680519998ba4b0c6244e9982b24c52691d3d51ade0c7418b835f22ee18e4431852509d601442618d231d320852848c6390c62481c8cc5035a7e231726b7c35f0a4a40d41c393c71ade183a81ad3d5070e3cb48bb8317260a40d48488de6a06b4c14796913b1bcd3f769fc91769adf0d7c6b7852495e73f7457980289adf4f5418b91770c72130c9fd856d0c61359e6b790351acd4fee9ea9177062e4feca058579281a42441fe9408a81b44ec9fc540ba2ee4f5418b84c30c7218c2a04c4ab27ad4fee2b98860a7ab0d7c9ea93fb24ee14929fdd3fb064a0d7c9ea8fdb0a49501e23f900d0f7d4fee9fd835f1e6d4fee8bb83871ec6379a9eac35f06b24fec19282fd05f614940598077070e3d5479693d5280b2c2c3569403a7fa500665a8d7121d3053c6dc40b3816643a29ffccb51bde054c6dc53fda7fa125c24f895ca7fb25fc24c8958a7f70d7c29290ad22ee3cdc9f993f98956379e03b85070f7d207e6f3881f19594cce090933295bf2c4c56f849b16054fde2a5854d07ad4f569ea93d2a76b4ed449a4d7f9a4231746cd8159049635fc1c08da4a7eb0f4425553f38592048c1b253f19b7210546d753ef98ba0cb464453ed925e0eb44945289919a4a241a053eb950a4fa632d8a90a7b34f6464053e7865638ca9f2c8d11e1d30be6178928a7c7181c82b53e193b6269c4db89d5141e224a9efc05107b54f7632b8e76a76f44cc9db4d9182360c6c8154cd78a92121a14acd811b220a5466b53db9cba395422a8d0ca7b3388c2078e26a7af1efc03b53d5a78e08da9e9cf23070d0f7602783dca7a3196448353cf809a3a6c3188c550ade08529e6c6570cb22e92547ca8f07b9093e1278c889a1f12641d580891a1d4f2e7758382a7933ac44e945d18c72041418c85d0a78f02dc05e81d4a78b264c988c65b1301479e15091e69c5b4c440ea426793da196c4f1424f84ce093c716840f1c65308e017802d00011efe3df8c22a787013c0288326a2ef1f942914e538c0e45dc2404c9f92e224d4867895e9933394c64f84190826326264fcc9f082a39529e0c4ef26670ef499953bf879e12aa9dec6011f4d4eee2398fa6a1ab3bac791831f21aa0c9a64dcc9b193e39742078e58a77318b42ba8577276f399c19053b5826e25c29d9cb7b026e2a2a9d8cb45026e29aa9d7c95f086625e289fd09d021a44fa9d5c13715094ea624b8b3ea73f033c7b1838a93e30bd44f8539d81ca12c29ccc2d10c1d4e463f2938d97664df632d8ba69ca7397464e84171ca54de608693718b6a3a262af8e88a6df3fc47228860814321bc1e785490c0237e48b88049002a4e3405080db089619729b4c4c524ea0e5c2a050d3a1a6400a495c1f51255277e30f84dc8bb73b6468e81050bb50e4e76c8d1d020a0ea41c9482d8c961e342b0882d13bd48d62b284b9246948ae301922aa6cf0d3c54e50e99bf2413c1ea90e885cb080c17253558ac24dc29a7c3cf20054d0e2638e851fed4d063019056a673082c05790010c5a0bec82280aca66733f41905275898a49d2998c0b9155510e610583c908713f967f28320a65f07e48a3461d861a187432553058ad62182911d00f078231928c3c07d1dea42f49114479823e04647f8400d88f2461c006441b80de106a970c555017d49fe2058c9ea36b180c2cd862d2369480e0868111112d46d690191b4949f02bc5274173828e052407d8172a4ef219493f886e887342b421c80ad0c5a018267ec62f19f933663148cd8983f030c60f511b880a4b827fbc4c71fed13a688d8ed481ef13a407b50878692421a7ffc5471ffd32ee0129276898f15bc9824133898e32ea02cc05902651e8616187a088d3017423452a9817a4aa2987c411261d1ee631b87b887d700cc1f552e188324dba95cc2cf263d4a6e06b9342a4c717ec9314c6598ca0472933ce551cb2101c72e4fdb8c5e0c647ed51a9888a42c28b7c04f07bd424631c8061212137661e583b9215a18e498190e909d2376289ac4b7017544c604d8052a1a70f0c291502b913e40aa80dc4cb23513fb60f8831d22de163a7f2c62f1fb732ec67e4f9189761a5a7abc3511ee533f617d8e6704ea44ca45fc6390f7a4d6c86946f3a3fa2d0a324c6530c62494c7c845db875222fa2e8d1310c610f8e1f191348153195c05485d0873f196454140a981520e7c2ed83c91daa017c2a586590c9228fc9c586f319fa479276ac12121b64cd410792b8873f0e7c2e84e7786a23d5a156c2ad20350e7e054805f0c8e0e7c57fc36124090e7e32385db1fca445432c8b2d00be2e94891856b0c6a4d2c20e80b913c20fd4561863104e212d414f92c5099e132c7428b8923ca0c9473e83a9020a2bfa14fc027073e39da054c5db00be0a7c31c85d10cb202a41e4929b041e081c73a86f30ad60fd431840a99d0e196437985d10cb20a7c31c85db0c8e15ac88a934b083a02a489189e1165a04340448ed500013d5e1ab893287eb18e41fa441d841e08c21facfdb07ea44ca14fc657265e176c20e85d125c20a7c1e485150a92)) (q (ReplayFast.packedGroup 6 0xcfa805c8df11a6231c0f688ec99e7130c28a8cf29d8b133c7624ff38762190c2af90928feb157c25b90948f871f0c3fa4fe597662cfc5488b8313da23dc5cc8ad9159d33a60448ce89fbb3dfc3cc857c9f6f2e7c5d38b59239202ea7abc5f103dd3c3e4e289e9139e4dc44f34a8b971e2dec7318a8a9dfb0f2c8014ecb938a224c4f49379139d11fe68e8b16801f45c4023800f223211fa68bc1531a2d34e676d8d3886f33d7c1bc80288fc71f8c7334ea7966e2df48958b5e9d2f3d7c7538631004e3a5a753cf5f0052435c2fc860b05093a2625c83b126e539c6262854302424232730c04b09a11f3e25c87ce9ca70db421b8dfb817a457a343d303209d17ce6b38687029e17ca6fcc3b91ccd30a6341814f1851379e45c810d1559348e2a48f5c89a3254c05280b5030d11060bd854709a211042a04cd78af20de61bc832699a73294732840f1cc133469c782b695bf39c456f48338266150c617883319a132ce5488137170530be012854308823342547c8d5155e273c58c8b4f276202240b58cd28f27195c3c98b5f168629a45ad8aad169a157c80982f51d951e4e7da84db0e661cd43ae87931eda2a3c1a88a88951f163c80983b1166d251e32b93cd0cb22a0c7ab8b9c907b019434fc65b16ee2b145428b9f17162e8c17a869e8fc71104858469f89761e1a266c813173d0fe644889b5139a27843a189d8874b2d9c5cc8dfb175d0cae0999303209a10b2193c43d1f29090e5ad8ed91719085659f8baf17623a245b3420387622d9a0f1c8f716ce2e6456787431751047632d8b8a80cb23dc5c18a91159e283c5cc4057856a0af42ff8322800b001403e80df01ba0e1a006ce4d1c6609047084005961200140f1909b000a1934002806503c6015c10a800d0485015e08e820304124532006c00500ca074402b807703c645dc013802500360c9c854923b00190c9e2668b0b0c7212ac292812106420e6c963903d2805090e002838a842b078c03280050a4a49641578fa483c701940028215064204840f14215800a078c17c82fd00ca00148bb854b0242403c999894683c719342924065800a1934032415d8a9204d20a8cffd278901962928151000a45dc0ae81e3201a090c10a832100ca213a10ad17703c64034091811b26860ff42a483bd21a208547db80970965090e2a48327063e49dc0918065273e085623f84810c0a17f47298f0e83c70fe49dc8cfd10c105760a880051fca054408d9343000a05440ae80770636046c8bb863903c64f0426193cf0c62315430283a50966025c66b41e3a7821efa0aec00524ee01dc9e0939f0f7d05460a887bb22ee054496b8f9902ba149417b86390742130c08d8c5482bb149425581511f3245dc96b815d023645a403b4151800a19340a8415da4b61efa0abc3d727ad054629291770a0e00140a8832706420bf43a881570c7250240f182af1965054600291770246046c0a88ff102ba0c6c41e93f282bb424418f4151800a055c86a84ab22ee2c2c0a882fb063601dc73382430d3e0e549fe8c991c6632d4735850b27e20cac9f6415182a218e48cc925b28110546002917702ba0c9c19082fd263a1d4419084ab161601dc0328c990a16054481a415da2ee048c08d815d06361f8a0aec00522ee0c7c17d839b1ccd055e29284ab000a45dc0ab832706420bec10a820b1616082403b93b7073643fc81e93fd1d5e32d40ae8d70842b001419082fd064e44e410a875121a20ff40f147519d0a4a743298df8842b001419082fd064e45dc255931d07f201947429003161601dc9e5850b1d4e326481e9035185e4ff49f34157842a0c6c17d811b095600148bb8e67073608ec121869f072a4fcc585807719324ff465a850b02ae40d234fc11b09de4fcca04439b87f24c7210ac0050c720c7c10a820b0406399c27783a128110856002831f023645dc2618639279d078e89d940880cb4f0c03240b392be19644ac40579dfa4aac0a14005800a02cc3ef80b3000a0d7c8bb863903c6149479b8de709863fcc805837324d2015a002c0b3000a0e6c10a84e90b2e3e92235c20b23690e6e1af80b3000a3b542924005800a0e04059863903c64fdc1eb865502421a7a002c39b000a45dc98a800501660d7c2748524873702cc0028ed5042b0d7c292400581660d7c1ac863903c64bf47bf84ab042a11ac1cd8f55105601dc1eb8121064a50144238005263a0264032439b88d601dc05981e327ee0f5c8bb84ab02423dfc31c81af035202641ed839507361d4418b92068ea30d643ed835f01660484192931d04765012235c2150166078c9fb83d725fa45dc09091ff08d6164e2a8895288d74bf482980b50aa2061a10ac0b303c60f5c97e81211efe18e417c9029000d078e059835f22ee1494261906481670d7c31c80b30b261d4423581e30cba14920f1c0b306be348c31c859322ee3f7418b8051042a2a3c0f190be9fbb02cc2c9835f1bcf3cdc2928fdb064911ae2358c788ea311cc3a8459381660d7c2c993bd0a49348e3028fa70a49164e8bb8de7019e348a059c5931fba0d7c31c80b30b2e411c32a40b38b26496c7ee835f0166149292dc4ef2569164e7ee8593041643aa8ccc3a107f9164e6918fdd196e466410391ad0f7a45dc2849177062e083c18e925b20ae164c848525b8ca61664315925b1fe146667ee835f0592) (q (ReplayFast.packedGroup 6 0x366c27b8cda88cb056c11e80a90cb24e1c343893a82ef24ec9b38aa481ff1bc434f8177003e119407f82fd27d632fc17a91230c4a1d445d88b830406425a3a8c65b16da2e8c3fa8b768c4b18945cf46f18e7e1a7e9c486f106ce29c400f80ff08ca0bf49949123197e192c3c6872f0cae2c1c8028ea7163a157c87945838cae2d5a232c0ff003e0bf423282430e7e1d448ac8ccf27d605dc8f7816b2182472c2af85830d3e2ec23a8c17722b22d8446a8a6b19d22d3a39fcfc31589119600f80ff05fa4ca41b38b0727ba1192378c34f1ff91196538864b0f1a448c23288e50abe1bc434b92d28de312e425b88d688cb29c4325878d0e8a195c7da84650d2e29e478d8a7288cb157c78443678cae196456142fd8416438207fc01f0bfe18e419583670c5e4b1c99d932908ca0d9c17e801f028e18e431792c7065617fc99d932901fe1964803938723c21a1c378816b11064afc46c46f19b8a35cc11393188d0f2afc55885f1844e4afa1b3c01f0bfe4cec00f832b06ce08f4994846580ca10e432d846489471cfc8fe4465971626044748a85174640d40b589128873196c5624367803e0cac31c85ff08721954994938924de19648f0810314e20184325878d0f161d6437886e708ca0bd41b388830e0623621b3c16b0cae0d9c5d0826f202607c46684465a1ba07c427683248873007c583832b887245da0bbc17714ea190454641778c8619145bf401f803e05dc2908cfd1fb6128c66382fb816a155a0bbc1770a410a5625b935482ef05dc17d82950be105de2328ad908ca0a5431c801f0c5e4b1c195817724090cae902801f08ca019414a8243000a4c0c994862d0c5e18e418c831709e6194c50793e119920b840fb92ed0886182c70182ed01be0caa2f8c60726750bee0028295003e148417d87b90a861f8c3434465a40a0a5478743a3934e27a43218792863f16ec3354177a6520bf40c28319062e051c3a8883d168a4ca418f817703ee3b2a0bbc1770f0e363c0f692fe863f257c4c6896926f2222214ac01f052a0c5c9024295803e0bf400282fb208a18b42ce40a1a69e0282081c3571f09007e00f85f125be0e8c2f88103003e0c7c0f88105242a0a542329123271a456c85884db17322b3c5c188f7225e1cb2232ca710cb2195c9e6912327122a3c5618ba11f6a27c214ad215063e013431c856d24a60a521d1c5f1003e4b7c2f8801f02060c7c9f2804d03e24f2c2328ce315164a1c9e28b6d271a42c44f68acf17622a441d188f699c7153c82b85fb15b33f9456c937c88cb17c4081801f063e01340828465151629c49ee80a90c961e343978a8f99b640448914a8b9a320c7a232c5f10a9e415c2fd84648be3007c18f8005020617c454593bd078643442518403095210b2545c103003e0c7c2f880051da62a2c86884031ecd2a2e00f8103063e046c0268639040e39d49e745f18dda4e12251c3831c5a0e12232cffd06ae417a190c5fb1f190a5630086391d2d090e5458b8f158e05ac477401f8a42090c08182950642331c201801f000a0f0c7388465085a1bb45128386864314847889329047a0c7497286391a464e6419093e1168a20f450782e1151d0c867fe86ad1e26155a121c29502060c7411e82430a4242b40918e712676181c3f18f5f1ead090e0819351052a4ca497281051e22128c1218a3d0642085211ed1071bce08f2251c1031e220a5418e935126524b9427784ed20ae181c7878ce3168a4f8417090950dda289442080091c9a391c25185f11a22232284ad32919c62eb441e81f71ba6363c0a98c7c9e1f0d149949094975b0e049e3823d0d592a3e0fb8e028f27269c4f489b70d2e1d9437f43219e1e2a3c8ad84db0e661d7441e909922122eb2121c10326a20a549948345020a3c443c98f6d0f1a1cbc8af865704860c840fb8ed91399457e32b83211db2259a41ec8ef171e2b1c9d9883c99c74ed44af890d19c6222214ac2950a4144ee32d8ba2852b040c18e8005215a048c9de83c91fe206e414a93911efa2b667f28ad90aca44665b6865b11d22ddc56285e517150a569a8831d25ca0d147fe905f2352009c11d828b0cae196466d89e115062e8409b8227052928f64b4899312be26344c38a3d12e133a62af90c08207040c1928ce90a4142c632d90b113c5435681a865b1965402e9cc8de7a78e0e1a68cc2070c7215b46da4ce9800a400c1e487b8999f23dc631c65b11d12db66678b2e8207040c2904b45959e2e6447b8cb3107b05ac6b94787955e29ac5b08b450f0e2d723c9ca710c96195c3c9878d2016379c3978321021a05ac58b8ce913991d465a7897914f62e4c5b688e1044e04dc68c432196d62d3484e88de82070c8419281f1068a040c994883c8207056c192801518c6081c1078e7502061d42507c97912e224d44448a0f128142c64c08ba3158a0b84005505f94e202a4325878d0e8a195c32c8e87279a336c5968b89158605ac82f483d907a425653886570c961e3432c875912fe2e745d0910913c140fe16a903e802b081c10791bb0029424e5ac83b1165d39864a98e6123fd42365b3820305ea19149225065a00637642914e678c72131486991791ccd413e544813716f140d69d58b7695b32b2c4798b7f17262a3459c8ad913d1080e1018b3e8f0f0bd43c350298bf2182c81f500fa352435c858433fa562) (ReplayFast.packedGroup 6 0x152c7d286090c0e13246ec87971d2a06ba10fc21f04163ff49ee93890c7e268c34f87910ed22c1c3fd865916a62a7459441778c7e05dc555421f8416087c00f43198092436a18bc3732159087e0028fa50a2a087c2ff8750843f268c53886570d3e1e343c587590e723ff410f89a513b247f44e9421f8cb22c1c82c8ba08417001400f863904164d2c2b581650c1210740548631053e31941a286571eda1e343c5872f0ee21ce410f826b85fa19649e68b2d20e22e2210fcab9155a29542e891fd064a4244559420b800a007c527820b003e005410f420b9ffa0d9c105865704d50bf632c89e084d73c2432c8b891506089c1a782f50b8a18ec2fd8f6d0f1a1e443c5872f0d821b9c1c98ed9066607c40a7826a8417007c00a9122815f15b4002909b015e082c99c81b9063238ec8224015800a0484274854b0a2a005211ec55f09722172107caa915962abc55d8ac7063e2b32103c565097210cc321894a83c7264c4af898112f225c4666899082cb13a49118ed5062e4882081cba9174e278c3dc8980803f007c002820702ca445428a85510206182405484bd03c5040e00f8005040e059428a85510206078c88a82fd073e183431c8609272208f4234820f0f72273c57d89da88d322243dc8892841f083c4b44103a712007c00285150aa218fc32c865722463a1c081864b0cce11a217ec01f000a14542a883670872078a11ec50125c20c8c8124215936626b44d889ab097220b2103c01f02ca15440028515042a4ca4346820703e2082c05481e321624e4210ac01f000a14542a882fd003e08f42a88df5000a145410a43f585ea338210ac65704290dde2b087ce842b13fc1fa863d18c6083c10a822706ee371231ec8d514d625a40848b4e89ff2b2c4a08a5711762b145578227039e04341a68e291a96376c18e86ed17590bf60f18e771eda1e3439782fd1d0e11a632c93a117110bf632c8b56848712e417a8f44842b11a4542420f93021d0c4bc4207800a05941e2801f0ada0bf40dc8cd7041e44cc8484165803e059410a82430aa2078c10384bd8d020e7c2e69310873f0e7c47742078486059410a82070cb62cbc3048fb6873f2e7c5c7874316b9090e10382430c1202a2121c165042a195c30d87f4842b048c00f420782ca4ca41038243073e2d9c47b810d04290e7e00f8165048608f4103932926221cfc2a88df507ea0e7c4588a8514d611a63a18a7a87eb2e4c5b088f30e862e8a1cfc2f50c86089c6e2837711c223544778e891191090e10381652652007c31c84c30aa24b1c6fa824317622e645488acf11ee264c084c2270211090e00f85511bea081c31c84c3258e059499482430e7e0e7c89d9329044e3714631837782d60472121cdf5128222244af898112f2073c24d816b1b7a37342aa8ea2840f059400f81230cae4e24994863f0fe90596002801f040e3cac11d812302ca15446ff854f1bea4d04121829506ee2ec45d98b9913da2a4456788f7044e05ac6e0437786ee0e7e32d8a8486ef0a54197c65b174e2e8c5978b8b065710cc27b4295931a24d44a0899112d225e46b7890d0c86159425c894a8487007c00282071e56048c0b285510a9e4d0410fc657073e18fc32c93cd224627845d08ac3171248d45964207840e048c33141658bf6415c2a8854e82471454002410982d63712032c42f1f0d007e31e810900ca048c00f934b197e18249e28165271a087c5d78a91211a2e0a10fd38d0c4a1734891865b150a2ddc84982f50c8a0a520b2cab5155e2b1c3408acd226a2aa2084c63d02460cac00f860900ca150c31c80050fc6415c09a81f1055e08249e293910d2618942b0873f02122a4447b8b83175232cc17a8645069a073c10f83f5201e400c1d4858d0eae1d7c373869b0666094c0b2421f869a41fc3ab875f0dce1a6c199816504963692084c5610d2607c42e6907f0cb61d5c4748a8516ee40d437387390ec60bd4322834d102e0cbc199866106ee087c25e9205070e3a2c18e918509fe0304690810908d1019600f81230c7a019439f91592696090c304938d0ac21e4c5cc8a9111ee1bc45c14793a2b218249c68561023a196c4748a8516ee1bc632290c080cb18f400f81230c120cac121926f272201942b091188d03250456785cd158d18f600f812326961bc43408cbf0f2602a432b863d0feb19647fe938922462e749b38b2c8d03007c091934b0f261bc432b86810c7a4e240548ffd279a448c1a78fb510591e4e091801f065618243c987e30c1207c405489468fc749bc31c9065201e0c6490247938c121d460548b070cae18f434f8659279a4e2466d878d15862e242b08f90883b10741fa41238a421e4c378801f000a1d44091824300ca283c9f093910f7317340fb82e11eea10e23c9c01f0de200143a893890c7e2c1c054869f0f1a1dc41b386590cae4f3483a89e08f0f195c56141238f724cec8328e710c0e048c21d91331ccd1d4631c841d07924aec8f28653002a081c6c846f18c12007a34fd3dd0c9513de8558fe90dfd007e00f852082b70ba430740ff8aca1a5c3c68f6c803f03fc00f832b265208f40ad93c527d613dc343cba30b53196c5d844f7844e43546cd4465847643fc9a640ff803e03fc195938914e211945838ffd047a056c32c84f70cae2e8227bc0a9069e192c3c887690f1a157c11386970b52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbd606f82bc85cb226c37042ad8c7e0ab2157c65903e646fa121c243234d0ab69499154855712648e38a0c854b180c15e429fa2f646a214ac38703863f62121c551249508f6178834b061e3b847b6421599a20fb405b828c841f2a6c1b64207a54649cc1464203a0aa0daa0fdd1ad06d507ce323800683df438405441ed816a12c2003cb09000d078e3df842d00ed05de090919c80d301a44a9804909a1059632d8906827b3fc46da41218a1e0d0a08ac1150c61045e05e860e822b07bc73a40ff827a0d0a030ceff1d560ae202acf31068500564f0865913d9001e02a8015000e0be4365863906d60b5492385012339001e02a8551002a1ef4003801500aa0be42aa843706d9001e0308015000e0a840f89285068a0be4800827704fe09bc02a8639000a0db41c3855502d2060473c92e101ba3f0476286311f5615742168515075203fc9c885e70ee61d542c68b8f23962d7207fc0a91eda1e343ac872f0b1619644718b5127422e1202ac01505f201547e486cb0aad02be9f78ca480ab005402a88bf197e02bc17c836b197e001c1508e95070d015600a82f906d6018402a82a905420e1c31c865505f20db407f85350a9d03fe0e1933b0aad015600a8061000e02bc74e82f906d609ec13b836d204600142908df92676015415282ab070e14f47e086ed175a3ff464f40af85f20db49a2843680eb22244af80891219018645f8014806f38446788e0b1c1e00dc1d9405585f218e4030811b2055005602a8551002901ae1df9336803f3a6c7d44015803e015400a806b02421482035d0d30a4101a625691d8802b01542a8801500d2007c02a854719760014035852080db04dc534406b824213241e583b905ca00a2034c01f00aa18e42ff90fc802b01542a88055003e01a400a854727c50056304801480d3007c0b28520802b01d400a806d003e015400285510a42151c03593290242400c981842910e243fc03493eb015e089c2d4406980d2366a057cba3206a490203ac06d12be260400a801f00aa151c00285512652264c0358a3d276a126c09084c500ea36e200ac01f00aa0054052c5510a4101b6036801f00aa0014994855114e2029432b87f4814b29c42a3806b0242131498b900326061a7c438878d21fe1d647f68ffd0cae2eac544904f248101b600f801500aa151c82b85fb0aa20d9c32b8e770cb229c40548b7515062d5c5d08ba5096e03fa02ac177003e18e402a854d0fbe4e5c7ae806d03e602948ac81170d02189408a81e30ac24f142e68a91015e2e0a08bd1590c4a1cfc9c68561278a045c84087b90eae2e645488b830e7247f208bc9a713b62754057c2f50175029630692e11d72074c04a894f022e35d2036c177003e18e402a93970a9a3d743ef9329055a189439f806d271a15849e280a513da2e645488bb1042a4202052c5610f72276c25c83a280db25a44e78b670f722d9202ac01f014a05dc02a846b00da0c7c05781030c4a078c0f6895f0b9a2cfa0f6d1f90229078e4c885cd176504565cc85cd12f1040e4b4936316b902be2359123015e2db205dc645094502be31291ef0cd63b247db406d803e05dc052805508d601b499480bb041e02bc59c8a63164a2c6459e8b31048502be3128207015e19ac9c640af94d62d9c5b0832b16c901b61478005031218e418584d70242152c28a8fa5262e13241a2932907524c0c1e583b903c621c4172862503e243fc1578797005210a42c787b5185603ac3b080350d860454347867b011601b4063826c80ab182400f80a50bfe3e940578177265202ec39f80551672298c5928b19166a157c17a864309721e04101405582ee007c05280af265247bc081862507620154343410382ee007c05285ff1f4a2d6432d8b66817724d44a0895f12d225e44c3823d131902be9a58321015d02960bb801f014a07b40fd8103121a27144e789db13d6279c25c80bb0b9a27b2081c1fb03da007c05281770205085632182f509723be2103cb8f14f62e4c5a7900504071d943fd4103a78a040c5d98baf040607dc1d241038c4a196c08141fb82ee099c00f800502ee02940f682070c7215ac20e8631053e319410a8bb316ce2cfc5678b9904e210cc2f487730a421cc42e881fa842b00140bb801f014a07b41038639083a482c10a8e7f26220b8421c865b165e2e2c5d3843304e238dc308904d1c79085673f8267052a2ecc59f8acf042a2e6214ac73f23de196c5978ba7042b10cc1388e3e840f4fac14a82670e7e47bc1978bb316ce2ec41038b3e83db007c0528177042a18240f64215800a32dc87083bb207e43c20fdd091064907b69f593c5265207ec17a91ef0c4a07b44e289cf1fe627a20f6c1f7224607b45b641fb95522abc55d8ac721da26da035d02300d6051a052c1210a96005418b8953014a02d40c38fb8814b0294829831882ef4f740bb938883e70ab400f4177869e18e400f81770a9a3d743ef9397089a00141568ffd042a4f342b082f50c7e02a42028f6d1ee61e343c581f703f607cc3ac87710d2e1b9c85b8fdf25ce12fc32c89d6842b3ff431f93cd015208540fb8f72869f007c0bb87df160d0ab62a68005024214541e184f30cfa087e74a81a8841701241564177a7ba19649c4821f0416007c18f8609160e18fc0548f6d02ee1e3417a9123200a2c841bb8b2a863f001431c81210a2a) (ReplayFast.packedGroup 6 0x4ca2e2d0d7089116de9278f82808b047c02245a9823e3bf22c4c55f0b1116467b0888f090d162e56f8ba927522c4a2c1c1eb19a10d5e1ab891c8af3084c21c410184e204049b0452b899e36aa27fc77b1d5a16ca21ec629272d0ede21e83b70af24822268c54d0c0a04d431484e9013e405c0d580f309a20e1a274c6cb2366491a273d0a911fa40b226ec64715fd13460e382d11e92061c29e8484899312f462a439f873e3c3225fd11f252e45c225ec027223912b63cb92988953084c01b44839d66120c2548eec8947181421f91910906189c04b85f904f21e6a23fd1f10c8e3a1c18b912288f300940c0446b85e64c9209ec13d254511a61d884dc887300dc211c345240901160229002883b16ec3fd441ba79a4e321f6c633240d0cbe2628c2e864f150c9b442ed8a8649d214ac347265d03fe18180fe84d715dc19741b38af20c9a09dc6530bd904060fe85ea818b06cc0624037814e3b9414a83a304d600dc080813b0a963e9415882ed03a24932176c0a71dca0a541d1826b006e487c080413b874609ac0538ee5052a00dc08082eb05a2191c09d41018c120b44323800705da181c93c80b903a6039c06c80df1f4a06c417d841b035e37b40d38ca90ca20c0c0808801068506c67d280a4806f09ac0538ee5052a191c9cc80370bfe3e9417582d102774b842904037874609ac32380a705a23b9414a82ed24f2074c07380d901be481401b83ed05f604ec20e8fa51d0206c209dc1af034e32a4328813b0cfa4ae41a1441d800e106e88f916f0a4a141c21643ed85fe0b9c1018054806f029c772829504d60b4417680df01b2039c0e986470a4e15442a390cb035614f429084d70c8e001c2778523080a407401b426b814e3b9414a83a323260e1c0e8871f15de02fc16b826b056a3bfc157426b9dca181c1358551197643f43148ef087b3191c1dfc00706c10ece1b082488747191c15642af8d5a3ff2156c00715fd0a561568ffc81f34dd480c82ff119a2b4413b87b3243e0a5430782bd0c9e200407c42ad877e0ab41d183d9055e07e432b865915860bcc2db90a307650f669ba901905fe2334568921f04ee1c7c3d98295070e183c06e82bd0c9e200435643bf9ffa0e8c1ec82af03f2195c32c938926ae49241df43d9855a0e8c3238007107e4e248f8935727990ab6323800707460ab48f88ffd03f2195c32c89e115860bcc91483bf8b6e0ece9e6860917410ab605382ad0c8e001c80c88cd26b640745f842ad855e3ff432b865927120ab44f043a585e20bcc49343a3814e2c1a1cfc27f08460dba1ccc3ab08350e4e1c985c923d90e4e48485d713c90dde0fc899c844b4224112437397e22ff41228bc686a34e5486b423d87820f547228cbb1fe23df210ac2fb0e3d07be17f8e5b06d9023e064808e827b011c10a41158372497c05640f7896e4b02053c23d03e643840538115027a15ac8f282310f6e4d2405c8653077615ac31a92431c8a03dc32491ff09a2411480d92f8827b029c0f78115079204f217ec62b08f24cd20f7c1ef21c2056c0f78603022a18d415e879d070d07be8709399022a438411e81f307060e1c0e1834503de155c65d92b124ba0bbc32c86570b062dd48a18a3e83df438408a81ef0aa209ae05c8f6d0f1a1dc432c865704d62b0a08ac0a7022a0f248f290e10577402c3074115814e438411e86350c8e0aec2b591e52692045473f832f0a42495482242bba1c207cc0f786472732183c9e38389068a195c32c8e8722460c5c51f40ad87aa0f049b740a7a1c208f432380a7015a0b4417e903105da49e405c8e7f01b248144a281b18a960e040d581af02323412056c0a721c208f41b9856b06ee180c17582e9015a3f3415d835123aa0a3456881b086a3180c15d856b015a18d480f83c106a24a8c0f584e70ca90dde1b9856b014e438411e8635022a4a3c19782fd24d64792096d25302590dce053834fa1c24e6207cc8cd0686083c2a880f8840f07041a040a7840e33740534207847a029c2b590e10c6a0d3c30182b7057a02b47e6804b040e0f047228f7d217e0bea1a8c27b1ee1081e8ea83d9040e0e64894434f870608f4053856b21c218d408a8e7f065e0bf40f981ef068a3db43c686dd24d6168414f8653070e3a54261886109e60bbc082830f23e10a7e14f9002865f0c0442d432b9a86356412b8c48822b0bfc80c88cd20121c1c94680f90685029e17e80a72062029c17e854b21c208f431a80b90c1e195473f82d7027a0f041ea8e45022904f62ce862b257a4cd208ac63507aa164408a40a7a1c208f409e90e103de183c05b82d705aa029c03e80090d5a4f4218fca59119904f630182b7057a04f418f4325919a080c72d431f8c0616841f0820685fb191c292413da03209ec30182e705fe18d4938820f027a012c2d0423d847a07cc17e835527010bf61a8823da7123ff411e831f055e07bc81882fc863f195c870831f0c060abc19281ef0c7e192c3c6872f06560cbc1d480ad0ae215ac6ff834b82b60ada197c6470cb2448c68e8b8886570cac1d480ad0c5a15ac7f1432b83de18fc325878d0ee21d14397832b18f62d8c5a68433235614aa195c47f16450c9618f922b04790c7e15781ef05fb0ab432b82fc86330f248f24317822642d4888864a85f3180c3db423d83e607bc32c865727123a1c51f810b0479)) (q (ReplayFast.packedGroup 6 0x115470f80dd1bae037c70b807f126a244c71380c1058a06dc4a387248a731b1c212c13919ee244c71380c51c46123405b8c81067a375c8198e17084a2542253c0b720660e0a212c0b702720cf46eb90331c2e320467b89351296244c71380b7067a375c8198e170e4e109424d903d0c9a19644c944259226389c0628e23091a24d4253433d839603a215fc0c1016a20d40468435124d04e606a80d701d3375c4848c80818b24d44898e270fb2141c7108e29018a33dc06a80d9190240f470b8fbb0c2a19d415f874f1c4a4bb42d185dd1da21782062cbf70fb2141c0748e1701c6375c7178e211226389c22a80871c5202d45fb8fab084a120417d864d0c12149c29d80a9067a370c58f930914c6031409c8d94884b14e417d40e98fb238844898e27010e2fdc714850705b218543398425190203a481e8e95057e389497685391f55254649a89131c4e030471489450c2a3cd24a7c9350ede19ec4a5c6711289251e30a8e28928b324465c44a7894e38a2493cd47124e389249ac9131c4e24d471484130fb2388249ac4051226389c9ec8e23080e4a2c7104927831206346e180f318a5244e0708c8101ca375c05a86b902b2351c284914492131ae40ac85091e3e351a479cbdd0ca91bf63198a228ba331cc78c41f785c207dc1a6822722c24422268c2f303fa3dd485182d9068a0e0a23dcaf109a10f1e01483c70901097630186350caa131c34788c3041a0f8412e856b0b3211ec37e85d1119d1bf61fd910115e6336494f84778aaa487a12ec105184222f430186350caa1bf4263918307c209742cc88f308ee0ff43df48f38c5a3f8c479425d8c0618d432a84c70d1e230c10683e10b2a11ec12e88f39bfe056c94f425da11e097431848819102042c48b48c3a66e180c3db90e10c6a056c46148ef9a8631241228d4a91cb3f4486f8cde91ab3fac52548c38caa11ec15e48bd8a9a18d409a463f8216421c0e7863e85cb0b848aa81f505c9225e1b08bea9023163439a89de80cb09bc03285308f730bfc27444ad895a084a3c8c3a3114d1bf637e8897021a282237ed203021622f235dc4ef252d1ade1948137080a10046d986bb25ca4bbc6f58d6d02b232c2351ca3f0b6a28e22f7cc290b6f16dc69c44dd80323e5a1bdc7b906f610442068c6a86f737a420c8c6886e7137454842819fe24e4a101c0b902ef406417f8609040605dc1ac86a326bd05de0bb907d0bde017c0bb93750846084c01b828117e23d72140c5ef08464dd4109803702ee3d742f7805f20320bfc304820305024dd44668329181a2ff445d82cb06f61bf435b88110f220dcc9d68c0886f7017c606836306520dea2f7c60926ea1eec2f786390c6a4ca445fc21317e222c64588a448bdf40642f781770ca912160738484916322c44fb91af133d05de45f93750ca63e94304865105fe1eec10181770a4122fe9ba8651063d22ee93c90e28d4715b41ac8f990d464a22458c98713ee279a44dc0371add220e03580a687370e6c579421d843a48c2438c2f1044e3e2c8aa485d8ad622848c6421d843a0014508421d843a2a7c03b87bb14ba0bc4902834512a2216c4df91550db61b9c42e8b0d0c86089c1998137105a145c2a88ae920d62bda42ec21d153e25443dd8a5d00ee216c4df91550db63b3430686091d8e2c440b4883d0c022b748fd8af702f6154458088c30e0220b242dc6330c061e7441ed0af0fb2233a3cec8170c06135c9cc80b705aa0e1c15c86858f3a3a2a26bc8170c1d08764a8800514220bcc1b180770c6619341a2835d14ba20f436d86e709ae2ba428b882d0c8a04dc199821d044e1cac8738b0c89af0014508864d068a0bcc26b906b0d0a147a41ec34924722ba49368f1d137e042c81888c2905b2bac576482b8216073c7714817804220fa134c5c105c2089c13491548ffb09c43fc8f1c864b0bfc19247fb85c21f8a3fac6210ff91f8e0fa8f5a8f9f083410280288f734b0c63647a1800a0d823cdce2b0f3609941298e188f37324c1268c828f270b5c98f8801066a4c72388c05d010a123c388479185860904408478b83b21e84120936a8e8706bc0d580f325e1050e3a1851900fa01ec05a801702851dc64e5896514411d96028804b25451d8e05c82888eaf02e4943439f873e20fa3aac60120d91cae50583fa8dff1bfc395908487db494c78a8e8506360fb23a8c02f1f8d1d0e0a38149002e495a231c46323d11bc620c840d19411b2e496813712d91b0e77f82f500f91b066998c6b029e35f234fc63910551a5e05383cf266d09ee43780a684d709ec13545ed8bda264a0c5c18b1b76062c6738d248c7b18f41c2468f87c200a41068ff68d0343d46dc45eb8c56407c73a435586aa17aa335c545153114ae319939686af0c0c295435586aa0d5a2f5c5eb1301199e262863722ca4622331d1a505f919260ee9260865f13142a185fb0ada3df419790c91c8913562cc859b00a23d4a130c6010259081e1038384847308e426a931e84ab095413041458382051231fcec1033118f67a183828c7731f49d38e028bdb0d4c52545eb86a629021bbc5eb06ee242a2f5c1f703fa248a2dbc0011db60a5c6a642619a76098461d425b8cb606d212ac25504b630fa103c2070b6d175e8bd8c708ba3008c00b802524aa3dc428f433f80460c0419f4145985a3afc0a245c9a2f6) (ReplayFast.packedGroup 6 0x9a43fd86e1010e2d4c555933101361d74366860d234e232c88681c70f661f4c5a88557233a09cc58a853521de180488a8590813718cc1478aab2662090a039c50f261101162a680451ef206c2022c64f0c0a0114511862f0996134c0978073013e49e404d8ef115fd026e90982cf0135027e1c38073028a18143ef85fd008a04bc10984d3099618bc0e981d1013e3bc41d9409f95fa21aa039c1b70c1a170c03981b70c1a0114302864f144649e4909809b9e7e3d047e9809f1ae901ce0db860d0a9a011426286050bfa193c511812f028a1f7c1098e7f0c5e18ac86f8db5013601cc89886ad24f202ac04f8fd280e7461c3a1866500e63f120dbc54d008a18142fe864f144604bc3dd81450fbe084c73f862f0c564b8c86f8db50a76199426092130d590516022853b1d72154c0a28afd036d05160228eb90c0a154c2fe93530c9e288c09784c50fbe084c73f84d30996153490280bf0f760d1416b91a111ca072c04d866500a612040828491028a08cc48e865b124508ce1d2830e828b1b8c34d875302c2156c365412f8fca001a04fc12f0a7e1202022c0451d72025404f80e70a7a120204fd193008b193c2a985fd017e18340a2804505ae4e64902835f013e0a4c2a687891dfe06b429e8c4b090108c620193951c5d0116003809f008908a680e88b0808b154c2fe80bf0c1a05142a882d727321ab474880450a4105162a980bf0c1a05140dbcffd036d05162a980bf0c1a17f4302864f0fbe1bf43dd85511d024e64902838706be051411489850cb625ea114c3450bfa18141148919129a243c47c89211246244413881370b6a368a114c605074a3b742fe81fd061a1b843ae876d045241d44c488131ec908a649f9195127906de2fe86050c9e1f7c0039329121a26444c38925144613444a0409f8fbe084c04f8605094610f42a984e9243e23f415c41558a321a3405393c50c6a0a148f282310ad608a416b83bb054a132c14282290f6e08c431a856b0a321a3405382d723ca0eec152862f15e608cc26790e10492194c18c81b7000e4b8412a80e30a0a1aec1b0815484ab133c35d836104aa229c05c8e6084ab095469e8d4f04ae3102152d24304e50a4e35086ac850b43840db834f10d61ab2124c5190d1a029c87081b707c243ac9a48603075215ac343927104920d2c043826f05461ab44c8899312be46f43bb872308be126c4c04249a69215ac870815b054906de21481b70b42194c28a868d21d600fc28c80a70b3a15c43168249068a43841428e910f12005c1648dc707020a4c1b58593114e0afa149c29305150afe0e5862d06d616dc968899f139e224c4db90c70d8a276a142c5710ade029c05b80e101be03741438445000e00fc3a18129114e359c2db89c4849306dc34690e1050a16742d090eb0ae2092432983851d22010400b803f0c5a0a4c2a8855512a64d1a149cdfb01724d1a142c1e70493037c06e838a836f372411480431d2202dc2148cb70c1d049e319859507d9031628385228187149c225408d83fa2402016c48d08aa101c1424011824e375c0628e8b0022389c06284b30022389c2028189024e375c1248cf7036e320401689450526385a016c24919ee06dc640802d0186004471380c50cde19e4046844d09610a4e0e880aa836f00440db4249824e375c14981a31a8e0afc0088e2708563bd2008c01104923bfc64042498492049c6eb80c503aa00440938dd7038236540a783831f1e351a124c011024e375c0d18d4704920afe640814f1b2a1424103869284933bfc008c1271bae484c06280111c42079c6408249083238a2124c293031233dc06280111c42079c640802d1c2e09246f988731e9e3c9438942498526062467b80c5002238840f38c81005a385c0648051049238941cb89450cde19e460f808b1c2a0a3c15f4249824e375c19e8d95038233dc06280111c42079c6408451207a092219ec293031233dc06280111c42079c640802d1c2e03240a78d47009e38a481e84190e2619bc33c8f4f205e307c0458df31c4a38541478397057f077c8a68f2681e303c435d4293824e375c0628e8a850b0324252808c849300b4389866f0cf203247ac808c802303140088405082a01f46404011857e00446408e1719ee252c22a867b0e3a1dbc411828f052637cc70a81df14920b541438e250bc60e42008ccf708aa00e414280431be638a42c282bf1c2e092441186af0cf6004438542bf824e484c6eb41398d32059a093c0c5024e320409c8d95029a1e246a34285818a3a420dbcfaf1c4d04e60938c81018a3e4c798412780ce0cf2074cf251f61035622a914b10ad031607480c51902037c1c440c580ce03a406a80c50c5a02d45fb8c2d0d7103a606a80c50c5a02d45fb80dd190203a47108c2d1b2a053c6a384ef0c9a1482074c0b5016e3f6467b80dd190240cc70b80d5018a18b43178bf7185a36540a78d4705f603d4074828f052e0a4c6f98e1503c23154754828508821d5a074c9131c4e11544a740d5824e03542838e2281ab03a471080d519ee00e44898e2708aa13d4660870f0e3619e409c41278a12129c35c40e98a12365436380c5190203a40a78d4701ea013c27781d3024d04e606a8cf701ba375c41a8d47018202d404682bf0312063429384371b8503164898e27018a388c02e848d027233dc21285391c42))) (q (q (ReplayFast.packedGroup 6 0x50e49d8a97158617641938517156201bc18c856b0f764adc5298aa5095604dc24c8cb5028636e218cca970a2e1eec18c432785620c9c0028a03157a2a5c56185cb084610dc4d781fd04a21afc49d806f0a1910de501843703f224ea21bca030b9618cc21b875f0e6a05740a283af18f510de83f858f15820ebc9ae8144864f24ec0028a030786294c54b8abd064e2a921e1c7870f762b12193c3ad0ba607e4359829485630ac4561409b85620c9c5298347044e190c2d19249156204dc19986e90fae026c28d8319152d0c9e52983470b82089c9248519152e01bc28b814502221f040f89067068e0ea40dc86ff15810c6618c8abf14a610dc5584319957e2b0c69685bf158a146c54b42df8a32146c55882dba2860512158c65715890ab615688c111d50ab62dc85bf11d903565e38c170816304a064c0c901a90a664cf8111139d078656d8a9313721fec5034199993601da02cc2b10a360ab432d8b990a360c9c13384c50a2a196c5c18007090618dc4c985ed03ea06642d480590d262a441b081370c8a361c43882110d0e07848bc40598a36264c0fa80070bda21e428a8b8326ee199c5678f190dc21b6c3ae86cd0eda1ce41e18bb3252a0a6413883190c32187c27c85690ace0b7c16d85e9021e13ec24780588787264c30490e10d0e44245d743198ffa41d42b28baf06321a1a0ccc51b04ce120c32d899303ea001c2f685430a2a2e0c31b88f702e2073c380831515221b84371831f0eda1aa43a98acf0332156c043808909222cfc99183c30c022ecc83a8bae864f150c262851b0cb614545c18007090618dc09a882924a22ebc5d98561132617b40fc8a810ee60c9c8018105062a1b843ae907f1986183425188f7053e1c049ac8a908947154c923432797660ea4193916b206e05c4179817b159d0ab628d82b1055a2e2a0b0c2f1069204dc18786e30d361f1c0b042ad8a360ab4262851b0a2a18dc211898109461b842688ac505fe07bc40083248947146c4c085431752120c31b875d0982494441484a28983146c4c0875d098223a436684231752120c31b8267063e07d41708ac50fc61f4c20d83c316d913062118ba909063e949bb8ac50982099c0fa87fb083618242fd84cd1745130681885ff09472e7c8868ba68563145428d852709462ddc25d84c1150a108c2ab89811d2a071c4668ac509a21b6c766852d02d623a42a58fa503560e1c158927889a3120c1798f191e3a463c0fc810b04ce2e7c81888e88983145428d84a316ee12ec24184cf0db6130484388e88983146c28a84a316ee12ec24184cf0db6152c7d284c104ce18149c585ff16da2e7c5d38561246d133e3228137213d130617883490a3645b2251c483000e18dc32d8b8309822cfc2518a91090247f41a4870108661cec47b841b0dba152c7d2914724a217ec73d8bae8947196c5c184bb0906001c29384230aae3a540e388cd159e12941c384a30a963e9415881aa8983149c31b8549026a155c253ce95094b49e41c344a391ee05c449b4483800e470a240ce7323f9119608588e88787145428d83c30906434a22fc865014d0cfe3269261108e4b8c19c8ceb0bf64972103c207067e4982228c1770745112e4548314888f0cdc0a34441829a316221bc3e70d6d109647a88e1086623221f6c04d26410ed6940859a8767091c61343a599e233e41228c32841f0bfc10743978aca4a521c8cee91e4e43c21c5ce491c96355c3a88c948713265448788fb03fa24ba1b8c8b117d50d3e32a862906d50d2e04487d3032e1aa43674173a5ca48340b9433d8cb24fa2164d2b7079e0bf215fc10d021627ca01fc03f0e850a9666986f11cbe104465142499b1e095c6d2419f808e03cc0cf8124848701441ed851b1e7906c625c85da828b051404dc96314ce090c50f834705e206c45a9809b16a24b3c5ab424394ce258c0d8927d22460d7c232809e8137448c04d87e5143d026e04d89c90c06299c4b181b124fa2d4c891824316aa09245a0851915c2171c03783e104760a4e644825584361b0a124c1b116a615944b18a67068e0bc4321927d224604dc19986e90dba1e0484384bb11964b6c5a3424392c6299c1a382f103622d4c321927d2246026c4e4856d048614644f78dcb21c22d041b881f1026e2aac199878f1e31090e4b18a67036249f41908b5315c2171c0378c892516086c0dc41b1848606c404d89c9049209545a88603050b42bc3db88cf00a23e0212ad1230fca287c5ab81b115c2258c2ec935714cd09262f18b5712c606c457085d922461f9450f8a6701362724302935716a242bc3db9123013627243028ae112c6147c037825d2306049c62441b196ae299c89187e5143e0bc404d89c912c614645a08645036244543358b51168e18242e681f9097633b45aa41b18362090e3048b5483632d5c8918a6712c61f9450f809b139206c430191f716a106c65ab8b150362178c8918a670a322d0409b863312c643f45a384330d26111c6db85cd16a242bc0dbc41f119d06c68918a670a322d0409b864512c61f9450f834705e2232c09483b50216421c36d86e30dce1a6c19981630d26094c74c41458f76448a04dd1230f76299c04d8b57028a287c4b1834704d218245a941458fca448a04fc34d0021026e89187bb14ce1f9450f863316aa2d5c147896305c20d1c8aa81f505ca) (ReplayFast.packedGroup 6 0x7dc48e81e5047742bc0db828483cb28ec0d88a3901de027c0fb83e1142e05144fa84f7044e170411d8433146648ac09481e51a9507de0778145013e19ac51984b9036228e448e860313ea07dc85785991476157432185c1049d07de04f81b1147203bc0a2866b146612e448e89f50bc60f1450685d903ee28ec2b28643049f0fd442d809a83ef0f1445e86350ad60984363825d260d03be04f81b11472180c0778fa7142d03be04f81b11472180c99d8a330a36283424c843303ee0ea428b80ee83ef027c0d88a390c0627d48578a3b09ee2472077c09f0c064cec51980ef145906c64fa83a3148218cc0fb8a2d069a06c41278a170d2604dc28d82ab095636e2127c15d013d06c61a68a2d049e06c450b434d8b9a24720d8ca2d028a12dc322809f0cd628cc09b81b10e7613ea0d8c145013e1cbc0d8909d1139093e89a814483ef0e8c520857f03ee28342e5824f142e0aac25583ad0a2e0a6e1eb8e6a849f28342e58633013e19ac519815d141a45740a241f78746146452041b18e5e1d140d8409f923a0a6c1278a0d03ee027c22991070705027e8f88a4106e607dc14d8a3b044e027a0fbca3f053628ec2e091f11482002c4cd835d13ea089c0fb8a390a320c848708a2d1faa04dc0a38d9a849f002c127848f21c2063a127c405147e0a6c51d85c123e2290477483fd0c920d340678e8d08c2093c1138372849f093c00844618536002c10985fb147647c4520835d08c227d21a6c405133628fc170829b147647c4520834d06ba27d410d822700de31fa1a6c29b133628fc1708a3b23e229043dd89f5044e0d3470b448f947e0a6c51d85c113360b8470191f114821eec51f829b147617044fa910722911186113843685371824005d1f11482247451f829b0bb2283428c800b0f761a4c3068a2d0a3605144fa813713362534428889d017206fc1c38763013649e4055861104e2368214dd1f11482002c4cd8a3f123a0b844a68633053602e43dd889d13ea469c902860d0f660d14139919d249618b42a88a2d10a2051428d8667141a01bc22e8a39031e4414840445d8e96167214dc00b23e229044cd8a3f123a0b844a6809b04e219343dd8e7f0c1a38e493c8381275a3774647869302a6368a005d1f11482266c51f891d05c2253451d85650b82117404d827108c2002c3b9877903e21d6c368921d053627d4043842306ba39fc9cc8cfa88bb02e48d3860f117602dc908905c88a747c421ec7bb148110de20285c700de460c64443738f7627d21a7c3bb215d0b4e87e91a302f63ffc22e836e832b07f42b082710ff23c620c9c2670cb62a14241834704d21a1c24191b91752099c003873f0c12106c3fd8980800f183424186090836001c5d4819511d2064c13391a703fe2a144c081f522aa0b9437080890eba1b34597910d239a2e7c13786350c02492c29a834e83ff182417f81ff22e613020c9c0070c1a18240ca88e9240a0d1424182d302d2071c90f83870396042c0c986a70dbe421418a8a8503e203e2169d2832409065620d80b9248e13a40ba85550aa610f41b78b7717162db413790c520e5001e304860d0cb606545d786350ad60b4c00382ef06d60db49a28373248e0da2169c65b090607c4169826703ea264a169c65b032a0be45d740078cb606545d786350c12106c902834509060c3437086e30eda1cd4169826f06e620a4003939724562db473e8b98800f182420d85e70c3e196c003843716da39f45cc85510a862e0c89188d5202110de32d85492246235426d43698f660da21b9c0b926b6469a169c65b032a2ebc31a86090c1a120c80c836b06de2a4418382d30172492c21b88f685a7071c31a8829248e0b4a0cac65b0c12106c90283450c1a120c2b0848f13da0dcc251830d206e1b84371876d0d5246142f3826f06de05a40e38afd248e487c81288f7070e2db40e584530329128e0fc899286e7182420d9205068a120c00382ef05e20dac274837304de03e42f381f102e2442a247c6090836158432d9205068a120c003828f03fa02e48d38169091e128c17782f106d60dcc38381ff098315440f744a3861a1b8436d876d1d9a19842f3852d04de2e6480c8551152219145c1448f8cb623dc0fe828f0ac20d14311830d0dc21db42f3826f20320dac5488629249610de2a8870117050c9e32d809a8633369464b814f1ab10b7e263868e85630b840a1c1f51d3e463a093c6350ad6479485786030c623a6c7eb409b813604bc50183c314a64924561893b068e195c16f8ac48137108c15883190286051454b8ac3086e24ec04d89af05c201bc13686bf0dba00148fa8a0281372b0c49d8437028605141938a970c06026c3db90af2696280c8c1806f02223124093851e813700145018abf158624ec04d8326886f2a5c2ec893a8633001450181f1064e2b0c18c8abf0ad624ec0fa9349135d0c660028a03063224ec0f8832703ea26bc45e80a7158a026e3dd809a86330c6425181f1091e10da251c143028a22dc089830b064e2a5c3018601094626bc5528d9d26a212ac6878ac2894722dc0a18145064e2a5c3018601135e2a942558ac301120eac24c8001214a35a2247c327152e1edc55f85c7127510de0a18145116e044c1938a97086e123c49d9183260d123e1938603135e07d449d443782860c2c094414382860ac218cc0051405)) (q (ReplayFast.packedGroup 6 0x143a1a7c56d0af617fc2fa8f38853300dc9d3858b095632d46b88e5d070205646f7415595f2284c5508b0310562312012c0250a2a04bc0944025802e04fc012923d1e2e0d6c79b412182aa04842b6856b0c5a4b22090c121041a14542a8812f0a3218d4280863105de0bfc8e081f108460c3437287950532017c7b64299825e07c418686e30e6a1b6c76683bb069e273c14c8ed913b50eee5b38a9517310d3e32d873f22462e2c4c087fb1f3a106c21785fb2051048626a812f0242009c1f983a70aaa3ba4301834f025e197c1088635243e180c15c838701ae1a12090c63524aa3914090802885230f341dd8e450c6a0fdc2b5829115e513560aa83cd0776391431a85970b2a1354090c63103ba0482287c60b25c114365eb86548a0b077456b44fd936a273487d899c89f7191417887088767063c0e78884874b0e941d98c2504a633ba1d9c25f076513e612392e889ef30f41238c3a89d3070c9a344d3a5ea441c15b44d18c6638ba266c1291e2a4e5c7ea44c18e02241a25fc7011dae0512112c2252301128e32d8972857f0afc45581111129123e2cb821288c307e41d883110dc21b8c3ae881088bb0ad430344538cb62e6a223d1870ca6095221ed1030bbd1076113834700210fd623984aa87c70d1c89e43c585c21f4a1cdc5d707f508564669019038e08521bacf1d0135003e2e4800e869b008c08c80f51ca502ee73184810a5202ea006ce011c36091c00643498c260072190d04126be479a183cd9b1bb6054c6444241860e09046ea82591bb5090612382411bbd0c1e6e88dcf049a374a182cd7b18ce053c69842d380de25ca0eac65b0211034e3078387016e0fbc0ea40c79a06034c0638c308557157c14a81f90b76422a0f2c00505f207940d042338ad6117210fc65b028907ce440810d022221f20cfc65b00390676178919482c310cc240401d83e600744bf821f0cb2264c09487bb126600741cd8886803b0dcc1a6837302c224fc00e821f023e3e94831919f02ea145c2ab401d82c224fc902821f03e602e4274862d060a0c1c0cf8fcb003a3e9409d819d03a60744909871f056900760f9821f02c224fc05c84e90c5a0c1c0cf89850c5e263c00e895d12ce447c8fc8445207625da0cfd0310c063c5494b859e82c3067c499897f06c607cc491821f020a0ca41a482330cb2264c31986e10eda00744ae834d1f4a152c155890b24a24e2c4c78985230a10cc4bb85510aa625bc90f8160855725fc1b181f31246087c0828329069208cc32c89930dc21d7400e895d0556263c2fd8609130a262c727851b12910aae1b181f31246087c0828329069208cc36d87390dc21db400e895d0ffa09c430f8e7d1d6e0c8200ec21f020a07cc491897f0a9a007449f819f12660d2411986e10eda19644c992d9131e14ac3ef890b20ea26120cfcffd055500762a6821f03e600745118fa70c66264c1d19377119a05dc079819f097d087e1f1821f078a0dd42a5863705a60fbc2ab817503510f8e1ba851706e50f161b9888706ea1eec499839b8a2e07cc491897f0e0225ba10fc37503e6248c4bf839b12ba3ff44c985170a3625bc10e84ab092e087c4438701021624cc211835d1ab5087e7fe89930f7625fc1cd895d1ffa264c1ba821f12ee146c10e84970956400c363851712de07cc31b89330d2604dc62d87c31afa36e497d81bf0822100c6d8421f86ea3ff44c9893f078a221c2a5851712de149c3dd89331cc605a410f43c592fe07cc491842310550e6e1b987bb127e24cc7fe8993078a0e6c1ba886f130a152449983c50a2e25bc0f989230c6e25fc3808887026a3e9448581951ec90f160f9834912450e6e0f8837503e63ff44c98933124618dc8a386db0e720e6c1e883cf042e138c74d439b86ea145c4b7900323fa25da1bac34d06e73ff44c9434d8f7624cc4b381f312463b5c1a6896e86430c844b7434d83e6248c4b391d1064315444bb41f383e61f944c942ab8f76264a134c34704d1093e262824e852705dc83b40fb81f6111a148c5771ca109868f88a4a80e70724039425da49637d2090c62f0241093e01288328073044c25c8936805b00e401641f7821645f20f2c56b0c6a180c1f083b522022bcc17f839a83634e9c8c9807c834321742638ee90c064a741424109947e03be077894d049e06c43dd809f01de25340d8845713ea068404d864302123e840f2891d044e1bac9028345066604dc28c8a2c834309fc1cf883f03420dba0f2ca0d03ca1a8c2d1809f01de25342ff87bb13ea247411392e300de0a4a0f2c65714821eec077894d0cae2904084873303ca146c28c8145145a0dd465b41e581de253404f85a3064224744fa82270bfe10dc5064109836203bc4a6809f03ca26ec44e866b14661eec4fa81f71472182440b891d14760c8404d8df50b8204220fbc7bb13ea03bc4a68769123a182420e8a3a83cb03bc4a6875d142e07dc51c81e5141a393c127c609147507960fb8a39069a285c3ae87bb13ea0794148851b028907de077894d0c12247451d85c103ee14643dd8a2d0d260cfc2f889f483ef03bc4a6891d0c1228ec2e08a17055612ac3dd89f5064248920f2c55d0c32187c310855f1476193428c851b068a28b40a28137200a1ba439d833307c613f2077c0ef0cae10f2077c0ef0363195c52040ef813e06c451c860301de) (q (ReplayFast.packedGroup 6 0x1fe0c68083010a216409787ff0432062c424807f039e065a03fc083031a021442c812f0ffe062c4248219010201fc0bd885309761a940cbcfa50f6105ee0978423031a020c042885904321ffc03f86371f4a04cc3d8863f1056205418f881c810b04bc0bd8199032e086404280810a5e18cc040808500fe1d1c3a4874d0e7a1c8435586f903ee209c104885f049e094410785170f5220644108a23105e125c22d4251810a12ec2408edf0f76200a127c08504a10826042824f0412094628d851910721eec24088068413208410485171059093e319808500fe1014104820f0a2e1ea440c8a23105e125c22c83ad0f760a14421420f90723e943d54209810a13d4240851f0f763e943d24197810a1fb428b8196833308647fa818b021a1e8c0cc87e90a9a3de20ccc08501023b3c1d587e70a32065e3dd87f109021f820bdc63300fe1fcc0cb884b0a2e146441d8825043204443dd880b02f618fc4188e830f5905ee042807f02f5065e3f9819710761eec40587010f5a08647d24197845a1cdc37287bb2472202a0c6c08310d221540c6884d01021eec731880e831b1f9428b8109028a062e0888ff482f7125c1d584df23ba1162041c08100fe04bc0c681970ffe05ec40e88270dee1aa404187b11fde086499d8848810704bc3ff817b103a209c37a876d0e421b3403f8083031621b43ea8fdf0fba21d423d88371fc221e20c5c12f0c6a062a0bdc12f1306154442981990f6205ec81d855306de1c7c1f785f7256506663ff808100fe086499d8849022644947f74197832e04bc3fb4197825e086431990fd032e1eec99d87a50f52154476b87aa832f065c2a18f78832f020403f810b032e1a9c39886df08464214187862309b61eec403418d825e020403f8869021206343d787bb1d86203a0c6c633025e062e10c90fc830b19641d1812f0846042402f81fd04a21e3402f84230c96187430c908a82bb350430a8d4282ab07544fd414b86ea042209ec7c30d8104ce28b8515003e1e84902407987163932029d19b08f20dba027cf2f0579012e01385ff0af609f417a401f8a2a01e4002804b015a013c02984c30c6e12f400f40798096145c0278423098601e4099820900a201348b2804304ea4cd410784ab049e1efc2858342826700142618637015a1fac02540798986013c31b9027009602b403c854927be130c02980ad0096013c31b886100f2152409e8dc9281101e631b804b09863a6c0569163000a085a025c515015a145c0278053098618dc09980790096213c27990030ca6171421c842304aa20042558b0b0b160a6473786ad1135012e03c804f098618dc40080790b4602b428b8133084618dc96e815d006e0f6c02584ab1616162c14c8e331c2239343c58d12812304fc1a14079a4de02b42558077026602b40278053098618dc4308fdd266a13cc03c86530742024203cc04f10c204cc0568053098618dc99a84f30f7e194c03c801b012104ce28381330c0a02b425590bd09de078a09ec3a11dce16bc2be40ad815a13ac9c540ada1d6013c43085950ade130c8e79031015a400c3e782e71bea0d5a056c4ed271502462be801f0032160a027c091009e18b497b409d861a0982048c5170a2a0274027830305ee108c2618637027a4cd426480370a0e027409e854b230e02440cc409d809e0c0c18082ff05ee014c04e80ac827b014c09e81f10296017c17b82ef084647c49e690a3160d052e09e82f700a60bfc10d877d009e0a7c048842302aa062c19b8b0b0956162c340413d85fe0c0c029804f05ee0a7c0c28091098610e409e84f3024a45ec0238449161612ac2c58def1cde3734689818d084904f621182ff00a60c04329813d02962c2c14c418b895632620a5c091070d027604e884f005204941ce91b6815b013c048830306020bfc17b862d00a602744278029024a0e9c573843b0295013e04883030602013c0c58029015a0ef41ca83b91dea145c17b8423097a00dc0ccc4ab0332162c585833727fd066621184ab0331062e31b84eb009e145428b809109de06bc180830305fe014c980818b0caa0c0417b907a83174a8c30283f50872062a027c09106060c0417f8053013a013c02883cb00961d94329851707ea06bc21c93010317162c0c58cce81230c0417f805304f20244028804b1bfe484c15a409184f20a8c04880991d150a8e17f8279098618dc151804d023e4f1c9098056854709e4316901f098613cc9098653054502762618605013a09d402692a284f3481417b851704f20c04181802924de108c19a83811d2612f401b86ad27890a8e18082ff05ee014c26186371f4a3ce49e3832284f3180c1818301253a00a2029c0530bfe04ce31b87ee80a7014c099801b0a2a18241fe424f986e0552029c34f026618b480f84c304ea014c02880430a2a5022029c5ff069e18b4099801b098609d412782f504f2014c04882a320860e1a17ac4430bf1014e09985ff057a0bd42758515274e014a17ac63724a1093e2ff933a826717fc7d2813282970c0c17f814a82670d3c1808303077600a417f824f0a2a04cc08a812f0a2e0f3203ccef505ea01e21e6c609084610e403d926100060a643568941124a26044bc882b11110eee1a7862d025e17fc1dd85990602085a1ddc34f06020c0c09780ad042d0d6e1868108869f2184097834f05d6) (ReplayFast.packedGroup 6 0x13fc29281790c6e1e4c117809482f3140429140bf808a07248d840958cb20f0a022c5510c8e025402280a5a4de1482022c095008a154419280a50c8e04bc21c9103097a4c0429086370a864944176409587460114192812f014a108c25485510c8e0cec3c686dd012a0dec8694095825e0e3419d4045825e108c04a85530aa20c940528647008a487c1c381d3017e2bf48f182d709ce32ec01b84b11de23d2c25e84031c8a036602881e2808b03648c980d9025e108c05284a9008a084c2a980bf03ce0b5c15740d9a42604bc21180a5095201142a3921101b23ae40d781790d750dee082837a812b154c5778095014a04bc0e98423070e0bac25440958a8e154c21f85fd0c1602fc8c9809509090c964c185510c8e04bc902836105fe0c940f788010c6e14821c5c38b1d0d0e363c68e870e5e0e2e3238cdb22464a848f8409f815204bc30d809e814b0e2c32380a4821b22640868a1487171a5c26291650a864e2c31a820486f719640a54367828a43ec04d400b80160514924921686170c2c4a4435980363ba494e84c724f50d3e30185a107c222f4818876524f503de32080f6868f2dc432d8b7c82eb05d42b582ff0c6a01a41a38f52861b3a5471a430b827a34041bd8419081a1104622426b8bde23e447d887b0982240a11ec04d040b04bc8c4409f813e3bcc1b340698ad60d1c034863505fe05d46da821482eb0814135406982ea18042b5835908460cec3c686dd06ce3c640f8859f075208f445e80690e5e0c2c32b93c913990c2e0fa8ffc82eb0d6419d878d0dba108c0ba80a703e23c64790417586b2108c19d878d0dba029c0f88f1900d205d43978657155a2acc8f9821c847b01a40ba835906761e3439786dd00be108c11e80a703e23c64185830d0c460e3418b84d9075622ca185caa3062e22d211ec647047a01a4891423d8c0215ac11e81f10b3e0f4c1d4888306761e34397856b0c6a136425a9242847b01a41ac842306761e3436e8f1906160c5432b8cf480d30d642b5845f00d20cec3c686dd03e2108c18a8f190cae042c45c40698a9601a42b5845f040a0d6419d878d0dba07c42f5856b0c6a108c935834f0c6101a6304926506b20cec3c686dd0ad6117c0f880690a96108c7be823d069d01a619d878d0dba0d642b5845f084607c418591530a963f54034434f8c5e0bbc85084f282eb0d642b5833b0f1a1b74211834f02ea07c478c8366869f0e2c17f8177069d0e3632c814487174b34962437584364a2c2cf4359961247c21a7d17303dd0d1e1068ff9014d0a4614890ae810b233404282788677017c2118f6c866b18049484323a34e154405c92a90aaa06048a88052825b18d4096407f80fe3c02190c07f0d150c7e03f8eee86272cf44e2827115510c0e291801f0a490c0672a927f1cb10bde8e3923285eb026c32c873e85cf051432d8b4285bb0ec40fc842308c21884311858d222e11a2032c6ef1d9a05ac0328fe6854743fc2694299822637f4189427f8f7a31841b5427d83ea0f1210ccb890f7629e40688b8d025e28d40bf840512ee01bc10c8b6b0d26147c09b870111be152c3ef918709560e3462d421982fe03445c6897700de04bc51a87bb14f20bc421186330a2e2d3410c8ab910b6141c28089d9233a07d498e80e117221afc2e3922e843304bc2118a3502fe37c490b88df07561f7c59140d181a205fc0978219146a2d343dd8a79003a07e41a390ba8433128c068812f03aa087c211817f03f242ea068c21901a2094609781d481a30344251821881a305fc10c85cb03f215fc3dd812f02fe01bc2118633080a03440bf849f199629dc2a482f1026a0ac44eb40d181a2086c1098cb524de12aa068ce1101a231f210cc7bb02fe27f428b8b6b14f204dc3498b8902fe101410c84ab071a36e210cc12f146a2e2438088df05e2108c40489d9245226ec5ca417f84a209f45cc821d025e28d40bf8b8d0a3614645a68b6b084643ec55c87bb0aae216c253417f8a3605fc5ca8561169a04bc51a851916d63ed411687350f761dfc53c417f825e28d43048b910abe25dc28c851b0b762dac3dd8b4d0f92108c53c8219164604dc0bf4219a1f608b43e6821884fb19645c44279a2060602110c2210871083e107811c8127024c41f42758ada32dc7cd867e84a3083c32b811c849f080c18f420f825e083c0ea417f825e1eec3498633144604a40bf8d20841f083c90c865b028a14645b487bb1dae29da10cca51127213ec55b420786ba081a107c51b243108262ec82b0839b089c1948f8d086d07061a8844281c3044488740c9838248ea02ec5df063a3dda016c6370c661482008c02d00fa03746f180df1c8602dc77a8d0d181601ec10d90bd1af2006400d8e071aba0ff42d1878b0022053411b8da9067614442d7402d80fa03746f180df1c86038472e80c11dea343472c805d091a01ec10d90bd251600ac7038d5d1caa4f6c93382971ef600b44a480c905ba07320fbc8a700be1e420d4c9491ec61efa0ccc10924920d6a0cbc6571e11027e32c809e82eb1d5405340bd817a05d41c381a903564b54824836e80a7060c0c0801700a5024e1cf827f01260dbc0e38aee831b16ec896418ba78e3f020bdc47d20c206bc07986ba81030cd48b9407f80fe02043e84085a03223341ac92d706420fc41c34083825218dc98d40818cae))))) (q (q (q (ReplayFast.packedGroup 6 0x4a43cd87b5036a228c44682bf05c2384c1388a010be622d2008c12f0252012c8938fcf00ae1ab43da81f1036a228c3d385cd20fe1d84372801080af00742f9865b12b1012e09781290c6616cc0f1862b0aea1dec79e80570d5a09aa022c0dd0c6604bc02285b321ce078c2ba83d70a2e0bec28f82ed053e4bf49684045825e0112004c60900110116283872a806f29d45c189d5033a2dea01ac465021100965d78261159e39ec2c4401780b21482004c017273a182c09781c31fb20e040128009042612f48818f4b0bfe013c014805103c6141c20140098c1604bc01a81c31fb200949948381001e02c44588aef19e2384406e81d300ea018c3569055001100d6012812f038600d43dd860b25c6484c5778fbf012603740e9869304261ab400e803700ee40840d4837f27fa1daca004041a1d232d201bc2130a3604a40f980371a7635446a28d1b065a0e2201bc21302ba196c0c740358f76182c0e18fd9004a04bc971921315de3efc06e81d30d2600d435680b1006e40840d48f7f07ae1dac0b7851704d500de97186ad0c66146428d8231025210b497d83df003205bc13540358c16070c7ec812f042612f4881804b0bfe013c12183090a3213440f14025806e484c0e180350ada17ec097860b1fb2009402090e1076a3c9c13f4041806a00dc0e192130c163f6457781d3004a17ec31a86550ada17ec31a80450a2e0102022c51f040e150c2708023199100962fd86352716205c15e87bb041a009465b404195ea153a012c4eb004900de01a856d0bf6166401b9047271500de2b685fb076a438431a812f21b20e449468522806b00dc07280d701c6074c06e80c1016a10142b685fb025e010440b804f1e66498432f863d008a1eec28d85190d264bdc78b8fcf006a1e6c00e81f31ac6359430a8d50806b4cfc1478053036a0afc29981f31856089c2e080351c3a366c7198e31058a06f433b4053851e1ed400e80531a96351430a8d4880a700041658053187e35646ab8d551aa6308c9878495011d014e17186d50ce232e462386151891011609783610242155c1978520808317ec31a86550ada17ec31a812f21b2498c318853704e900de3059042804b04bc0ed4023825e0702008c65b0331003e1d1800f0022008c17f91b302ea135a011c023006e108c012403780460044007938b008a182c01b80ad0aaa4a9a01bc0110c12008c053864903e20cec3c686dd08460114323812f0aae16f4177835b0cb60272011c011001e18d402293bd004601a42ab8e951f46045c1c3823921c20a8407f81b30f9d008e02280110fbe37d400793bd025e04a41ab82de801f0044022812f00461f7c01b8423001e02a423f400f81420fb4300845f0a9209ec1e7800e806f004401187df0c6a0114097803704ba0db430090d8806f00448708023002218d42b68601205231e49c94023808a00440538023207e04bc77490f103e2108c04f40258022029c0f880a9025e3db432c878d0212420c3c34023a40a004431a824f07b1005e909838280230e8c0118011004a07440e9871f002e108c022812f242642a401b84b1097a1e1479e8ea503c5009601180170022108c022812f070e2c149238555038e2b9c01b91031e2a082c186402386761e3436e8011084604bc011401786761e3436e8423002204bc00b80238406010200bc54b0c6e108c02281331012155c74a8037038e1e5c0d540118022008c1d180530bfa182c00b80451bea04bc04a83b70a2a15540948357004a143c853921f012e409402785f7078d025602980250c8e0292029c3a30676008c3c6860900be10e40f88759160e404c0cb402380460aea020c659031e042478c809a8047008c012c6590cae2c1c0c289e08047008c2aa80a9025e108c7b6878d0e5e009421c926f0715009601181c3039204bc1c380a91d561df468040238c1a005c0228011025e008c57e921f070e155c02080dd01ae14541fb82211e0612f48128f3d03c5008e0978423002e02a4022801115fa008c28a8657004a06141fc4023808a0bea00bc017008a11448d3809500a606040118eba812b005c228918a802f005c2aa921f070e011495492e101ae088409792050c8e09e49414017808a08541d14011808a025400b8011107e0156954860e804b23b48f8831716b5004604a8025002210e4796804b825e4e0c25e83fd27be078a008c0251ec6005c3238303002e02540978011201a0ff47b58f510ca21c62008c0950c8e000c03b84230f420042012c025002e487c1c34025804a005c5828095008a191c05a860f0aaa1004025926f0a39012e097843900961a2406c8216804b033c02040178746005c012804183160e1a012c647025e15e4012812f0b921492012c12f0af2191c012807b25160104431402580ee108c02f809507fa191c008812f0af201149bf81e30a461404292824f0e5237d43c983d106ae391402a40118022326a00bc423025e12a41688095008a191c00b80190046009c30792790aae36fc2924017812a02fc0b78025002e0314314862d00360ff416880cf0c1e17f47ca817901be48420bccc7903c503169308054817f05dc17f81fa804b0b440678095008a37d43078cd706f20ff493c8557275a0d5c01281e2812b0e8c32380c5008a021405f86090c1a0252042c1ff15a2021407c409590ce017c21186471bea) (ReplayFast.packedGroup 6 0xb4129824d1779004e00980a50c6a189c01980a700ba027c2d9933d01522f4a04fc0130c6a18cc994405d814a004c01980a7013e101431a86270c6601745e18bb7267a16cc0568bba814f00b431a86270c6618dc31c932903ee16cc05382350b85017602e80c1029e2f62060cc0f0c6a189c319933d0b662fe4056c0ad0b4a1a1a02ec6330c7201741b040ad8c6a3b9202ec131029e017401686350c6618dc5ed8bd51f7619b4290870d09ea41bc2d1932880bb18d4314933d068500ce210809e8027027c210809f080a029401686510c9e2f1c6048c13182e00cc1c7805d11e6053c5f080a917fa004c3378200815300b431a864f0c72077419c92f501173ce41094013805a302406586510c6618dc31c8bfd0496022c6008f6f00260ca40758f550fb646843c8408b819205645f2405d805a302406586350c6e18e499e805d02522ff42ef828f03120804075866f002619e4600808b054e2f42053c627114216ca04fc063013e18d431c84bd0199013e028802d0c6a18dc3278639042612f47de83df08ea013a052c423177e302c0168c0304ca0d22050c03300622fb204fc0d5013e30d45e1409f881210445e0409d8c6a18e402dcbf1203a01e2016c05b0059025e328864f0c722f1c5f2815902a623cc0788be0812b16cc994408f8c6a18cc245405b8846016c04a808f0c4e142c2d9409580b60254314834280b7025402d83810672025c5f28be10ca2193c0a9814d178e289447940978c66025402d805f06720e0431a8639012e084c40d88b117c62ee40a98bde812f0b3c04b405b812a194431a86330c6e193c31c8c0b00be027417590150206044428681292172016a04ec6350c6618e41098370812b11dc04a409785d64b8204ac6350c6618e410983a31162225a047c6350c664ca42aa800f243e01e631a86330c7222fa031d2270f76018a03bc111226d01a60d087b680c70874031920f00ee01a441e406380d2489c2d18077043a196c0028109129217040318a5b25c609a44de9183011e04cc0a28079022204a42d3408f8a3e1a4c9c593bd09da002c680407980ee1f7c2d1922700ee4b8c005821d129217040348943044e01b48c18ddb02b23222036c5a325c6089c2d390bd09e20c1a034c06900ee17ec7504069843a01a4002865300ee4e2c0ea894908461fec3584069843a178c03180050ca6489c4a4807727161804005806900da0e1c2529399234e001431983230aae147c0e293af0cce08ca036ca4d13fe26a454988b301120b92034c6532716178c05c832680c71eec913405785ee042202ad1b309ad014e008838680970e14008c0090022008c1f781c30c7a4f1c00480110046002c74a89830c6e04bc307836100930bfc40081ee804704cc19140118016002400885510046003c00380548047004400492130646002c09787b923c50046290800b801204bc31981c300161eec90283810d26004420285190a36155c1f7898309d23a2c0c58129278e030406b8f0b04e6034c011919721ce411489380490be624a448a895912ae1c0443f4049825e04a43da81b50be60434088821e804704bc09487bb0d26008c3da87a7036a0afc2e680af008b1ed40a790cd0631008e31987bb0d2604bc094802303e6011425e8f3d088a17cc494891512ae3b5c4aa40459e16260c0978045057a194c024836d0a82449c98e40498b4631bc1b485ab113e014c6af802b1aca310c6a88c8b1ac1008e0978213234e4d6c35680448023002c3dd92050702070c3198009025e3cb467280110a2e155c1f789830a863a2c9e3839b15c6030413980110a2e155c99d87bb0d260d8c06985a30b66439c2ba81e300ee181c3948243054a0a3c35693fd00f20b1417186d30df60df40de90e480231eec28f83230a0e216c0ab400b8016070c3198009025e012c01185190f76193428d833f0d260d141c0860f05aa155c118939d016e4f1c91590fd0a8e004402486ad0b2e10b2024c6ed1d1e3bfc7a58e91035a006c5e4804900ae27ec50c90cf145d015e02b834715662e041cb89d280af11ac27e914300da1a0a024c65b0212026c0a290fb13a21fec5b9402399ca1934025800b03860024097838106ba183c971869305aa4f1c01186d925360124356834f003a17bc0b240498c6604bc2cb859500ae3fec15c8c610c61008e004804b0016183c9e382d506ba1a4c9718381068a3cb481081c30c661efc0d4821d0d5a015c28f85510a02008c024860303490126319812f047a078410280490be5015e09785172062199c2ab404b8016002402590211e5a01dc67287bf0c6604bc7bf83d725fa145c271820708d9012e097800b0c66146410382310386155c971804b00ae3d2c25e8243273a10b202bd213038618cc00486ad01ba3bfc9a3871f08ba43f2025c64d068a146428d812f0023007432d810906ce25b2005c60d00221eec11b8fc12426009c31982730cfa01cc28084b50f8a002475681c3025e32f457e8cdd1fb2155c21180dd09ba0ad4176851f085a0ea400582b5025e17bc446804b0cb62692025c12f0096265c44588511331012e1788d0720ce0b9a022c2b504d50046008835d0682493c79840118c1a070c004812f08464e747ec8afd2426337406e8693008a146428d81290022439c41e91271f9e180c0938289096a012c0f985f31252245468389568097)) (q (ReplayFast.packedGroup 6 0x4caa050c013272d027e00992c6813b004c9294097802631da04ac0131dcd023e0098272811b004c0f5408b80261e62042c0131d3501e6009865480e3004c318406d8c8a1c0a01bc0371461005e28d8515001e005a030c08d0ee1017e0318599060215bc2b583fc8087004c87e40318a8a00b62118061089a47ac0188063005a145c02184970956017c2bf83ad13fa0a6a02fc0610062018c02f83ab00f20014038891b00da2412038c031000a01c40428a3480e30184018806300be0eac03c804318f601b439989d90e2e17641cc405f80f247ac01685170062001402f806314ca28744e38b4d05e201c44b04079a3d600b428b80610062017c031807907520eac5328b490c0642bc4b081cd169501e602180790c06067c0188061089a47ac02f802d0a2e0a14031808514f207345c840858cb6010a03cc061089a00c425580630086125c8f5802d0a2e0f5c5c689750bb239aa021d1eb005a145c0308031000a017c0318a770212477c0a2402d806200148f580d10432010c077802d1709010e02191ea805b017c53b82f1005a00c428f854b00c62e249c589d712e601c6037820880db017c08892171f660bc44954061805a01b43ef8061170a196c5c6406d9646196c590406181a247aa02fc7bb23d501762df806280b7004c511404f8932018a019c3af00c500b6019800f005900ce3dd8032805b00b455d88e1025e28dc5c58b99041e37c44bc402d805a00cc17f88cd26ea444c92e87b3239e0212016cb990026276c0978a370066108c0bf824f15760bcc0168609172e1fec4bc402d825e28dc016842312f201bc158403d84e233fa019c03d0066047432b803d8066003c5cc40338086034401985170062018c097810911ba29dc0a28b8502260bc421180e1242e1a6410c897307520eac2ec806f1642059c30081cb215e01b45c340338062018c097803d0066010e32d8218807b00c4031812f145629b45b488d7210e073c08584230dc61a6c8ba896a8067042446e8a770216108c84381370dc61a6c1698162806310140bf402f8c0642bc0db81e4800304b4000402d8b7e17543434013802618d43278639005a010c1098fbd03be0182016cd2f001e004c01686510c6a18cc3278639085610a477f82bd091201e44588bcb011d00ae0a281110211004e0278013005a18d4319805b0b460174019837300622ef45ff8bf526f60b1c782866d00563da4604402b805a18d431b86391f5a01c45f4802b005e440c0958bd4806300cc02e805b0b46013c009802d0c6a193c31c803104260a3c79c81d7007a4dec02f8bfb05863c1c9b5405f805a4dec31c864f0c6a084c79c81d700320a3c881863306e6168c32886370c2a446c02f8071005e04ac479405f8cda19d478286d726d60b8c1608bf2807b18cc0198373002600f2019c04f0066025402f4033805a013c019405d809e00b402e808b00672fd40198c0881170174027808b012b09941258bfc81170174027805f977600cc5e3405d8c720174794801303be3ef4028802b0c6a084c147804f005a18cc1b9805f018e00f43278651091218d431b808b17f6304416185cf080a0b32045c615182603f433786791f622f4202fc02d180e2ef45e68c0501d203f202ec05b009e004c01686350c4e18cc04583730062301c5de8be917ea16cc02e8c09051e2c2c7b481e90b0a107c60240318c66013c0458373002600c401ecbc50c2a2f1a018c633009e022c1b9801300622fec30a8bfc8063016c319804f01160dcc04a80310b46004c31a936d0d6a3c1433c866d040210147b4805f183a00f407e8c75182502560098bef0c2a2fc2045c08b012a2ee41258be6812b095c861408b805a2ef45f4824517e9017602d85a3009e004c01686350c661ab41b9809d1ed2017430a8bc517f62fbc9bd826326d9017631986350c7200b41148be880b7013c009802d0c6a18cc9948bc7181230745fe824b0c2e0dca027c02d0c6a18cc3278639009e4ca482a8bc71812016c5f882b704ae3ff4458405b805a18d4327863903ba022a027c05d0b62013c02d405f80264dfa02dc6350c72084c02d404f80ba2f1c02e8c1700be01742d18013005a193c60e937f00c610b404f82bd17e237dc018804f18363d1c79d405f80ba00b4604405d802600b432886350c9e18e402e8c07012a077404f8505042630142448bcd00be3ce204ac095005a01745de863317d2097c1b94095805a01740098611180d01762d18013012a017430a85b1182a1044031842d012e027e02890f6812f0994016937b0c6a18cc327863917de00c47e38c191bee2f3c15e8297072622c202ec09504ca017204ac013178a185401686510c6a193c31c801d04b22ee40ee90f70a0a084c0288489176a3ce45e0805fa5ea115402f808e80bb18cc1b94013802618d43198b0b084200b402e82d725e5017600986350c4e18cc04a404f84ae21da01ecbf1005a302431a86330c9e18e415e8bd1116215e422688228027004c016804f007a304c5e38c0917e230340658257058a01740728f630962101422680710cda19bc338870d0e0a19e44118bd108ce306c2108c170e220fac9858435037a06ec320917e80bb00b41c3403d81422f0401e8bb8809f004c0168bc718122fc406582570062025c7b18fc1080a2c3c038844d08ea19bc5e886791045004e02780128067) (ReplayFast.packedGroup 6 0x5e40c2826103f6021c31f404f859200f628b804b0a2a04cc027811909de01ac65b8663017200f413381ac80d7145c28a81a10956011e21180471cb9013e02581330a2a00141f6404b80960f3c03581b900ea013c32e40758a2a0f3c30084ed0966036c243804f81860752025c515009e145c21184ed0006130c25581a1008e381402591cf035a04cc0d9809f23ae057403a816e809714540238005009e137400180f500960c22027c119023e13bc1b240478006145428b87a0807b000c2619305013a021418d8308803f08c40278b268007145c00184c3007a007c1e4928b079e0f041e48273008e15ac04b8f70808f06840d68267196a01bc0a8401f808e00f40808003025e007c26180b30ca6180428a84f3024a020c079817d0ad62b8c06380bf005902ce261801f000604bc01e80b30b410406001812f003e130c08a80b3810a0842023c01f098600f4009800309864cd408c8364807b000c26183d5021a000c090800307aa011c65b803c808f006400f8016807b000c1ea8101009a4cdc00f812f038a011c00c828b083612ac0d080b303560bd4044803c8203007c00c828b0836000c1ea801b025e108c261879f09e612ac329820d043a02fc2b593050b3e02cc89c88ff066e0dd42f940bf84f20702012c0350cb605c2001c1230a2e007c1098002802f40640bb80bf1bce0a1a001c0030a92007c28a8229002d000e28b8002802f12ac0d08b0b1c21000e00f81010392005c08284230a2a06cc0d582f5032a07f4077841b0dc218243ae81ad0006204c0124101803e037a00bc517003e06ac0d984c309e60ea40e480170a2a088421181fd100a1a4408581c504060bd200bc183003e00540e48423025e09840ea81870a9615244668185032e005c0b2816b0202106a0c3c1c9003e04bc0d482610846130c28a84f30752037c0b28b0b0d21060e0ea81c9003e04bc13080150846037c2aa81650306061c0ca854b19e6032c20d416f834212ac6854017802a007400b81c902de05940fb86e10eba063414f416f82ee0aac0ab4017802a07d40cb801702ca05dc14b8157030a455437086cd0fa60b640294017802a07d40bc819703ee1b8437186cd0e421aa40b7818501120a741378f87085e116c0e685592746005c890416f85e617ec7d28079041e41ac89040b39382065c0598199040205ba0e0c41b034212ac7208e6f08660702148c6530a9a152c1ac8f88840706cc148820301720724152833d054e0074155c2ab053d0a9e32d82a58522080c1418178853f18240d6428383260602014c029050641442fc4297a40a0efc10182918f7204bc050814e851f067432d819e851307f484580ee850b03fc26f4069800a180c034427f8c7638441278e0c84f709ec6f48def048a31aa13dc27b049e0974636427b98d2091c6f542798846099c13c822b0cb625f213cca47174223c44158ac884eb15ac98e84e300e109b6139842704ea09b428b930c84db09d413c826d27761eec1ed931d011509e61e593f484eb109c1398b0a84db09b4139842704ce007411e8baa84e70f249df426d884e017411084ab079e114a09ac26d026a08fc497426d926208f4543426780ba08fc00e406387ca018a131c40700c50976206806284b3128403142578816018a127c40f00c5092e20a8062848f106403142458822018a037c06f00c508fe2e38062847b174c03142398826018a11ac40900c508ce20b80628463127c031422f87ce018a115c5d900c508862e58062843b149c22441838a4e060a0c3c527030d00b62a0802c8433154c01642158a6a00b2107c547005908362a1802c8417132c016402f8f7600ba104c42308c1081e18e843c82fb05f41a641438846050a02cc0590a410816211822a817b074405e420188461fea0ffc42304d907ee2a4833483ef108c93641efa80e489a0f5c353216507a621192ce83cf180c148932683cb08940ba41e1875a018a0efd05b1a02077c0ac814d189a091c62741df89ee097c68b41dd8426416c47783b303b730ec1298d3681c704bc071844483af0214093416385e60bc40b141d58aa200b20aec1f5083a05720e6c49700c5003e00793648393003c3124059801e016201bc00f006d00960078024806b003c01a41c5801e333a0e0c00f062506de00785ec8327003c0c94007801e001a0d9c00f090506b6007868680eb003c03a41ab801e099a0d4c00f1cf506960078fea8343003c2c54171801e05c20cfc00f170506760078b768333003c50d4197801e2cfa0c7c00f165d062e00788e8830b003c47b4181801e26020bfc00f13c505e60078ba882eb003c542416f801e2aa20b2c00f159d058e0078a5682bb003c4d34157801e2a420a7c361009504d62dc806282631314016412da0620512095d1471e32112a093d163042d0476801802c822715340654043808600b2086c11f2669040e0288f7f25fa1a7c10b40ff8756018a02cc0590a4503f67268e11052e344a078d0e10c1d03be0fe831481d70ab403140e980c610043df40e58ca60af2009c01304090126009804881c7004c1a840df8026093a06ec01315a5036600984cc81af004c1b440d580261e72069c013095903460098462819b004c39540cb80263d72064c013275d031e0098ad4818b004c09a40c1802619ca056c013047d02a60099242814f004c25740a58026))) (q (q (ReplayFast.packedGroup 6 0x43dd80410a36001400180590096003c1cd8048801f003c00880010a3601040028047009600b47bc404b8002146c7b180010a361c52007c0010f760164001851b1ef20014007804b0016013202cc00325ca4834279404b8002146c0018041000a0e6c016c60103c5003e000851b0006010477d84ab01a2317c098811d005a03cc00740418002146c00280030a9601043dd8173230e012c0e880bd1df6013606680498092013402c8e6a809b01341198235195d01260248247047209746534049809232b41318cb080b339b412b8cb4809f02549e9404d995636b40a98de48097012c02680ab070d0136000804d1f4a146c2a591870f760104002800301d2078c066813b0c1202e2026cfa50082152c30185fb05fa167405c92eb00261394572404b8002146c2a591870082000c0e981bf0016100425982c903c50126125824f1cd101067d2800109de138c2a5851b000a000c3dd80490082180c2b587df0bf61d2c13a91ff017201c404a80ad0611010600080490a36152c0028041037e05ea020c00100921eec271851b000601042b98071111e4c72020c0010a3600142a584e303ae01043dd860700a63dfc06e80991bfe0ad2024c0010a360fd40008041070e01243ef800a8093000402484e30f76027c020854b000605cc28d800503ae331400b404180024814277854b0a36001401cc3810071005e00e83ff06fe005c02082310d95012600084e30f76000c28d83ff0a96461c0b984ef000a00ec3ef85fb00164e641c3403ba67e027c0018049009a012c0468c89189231740578cb5194a049c0768a7f091a06f41658c7d04b20c7c01d81d900c601fa026d33f0092012c6448c4918ba02bc65a8ca5191e03b453f848d037a0b2c12c8321063e3bdc1179038809704d412e8c8719460cb462d4049996231646428ca1065a04d201cc1af02f60aca01bc7f503d500d608880e1027100963dd8000802f36cc1278db8801301bc0ff40018012000200ac95b0ba1003e106800e800300040d9400783ea48b413e400188460004003829705ea02843ef8113035600540e440078072009401a8423025e001c0d682bb012605dc00b80368073448c01a82f5051e07540888423145100968918035084601240c5819d004a026c01c81d4804b012401a819d002e04bc902802506c10126000860122460444211804900f200c48e9872d0e6e3b3437291db02d2459c1b64049a246044401a842305ea196c51481d5033d00d68918001006a180427a842321f60bd48a1807905de4d1462f8030806b108c89190fb05ea044421181c9045a1cdc37280ef09ea00040d580070092024c08b8c5e8003000432d812f036e04bc00480350096098487d9120806b00d409781b7009604bc01a826105e60024890819f20d6075201ac65b0001003e980802c8013000c02c400182f20024007938b0096000420d818f006a06b42b2804d028a013c0ce81d509724802027d38b0aca01340a28603025e042417984b70c8203dc3b386db0ee641e41aa8043255e062a026c003206208340ce85e5031500d60c78009001e4e2c301804b025e04241798001083615ac1aa8035000640c4106901f033a062c21984bb02d6161c298826f0e8e334436f8d08806b04bc004800f031e012c08482f306c6051409783550222450c0a5819d0dc6079c39a8284801f012c09781090002106c0e481810b9a0812004c0010836012c097810902fe08040c04001884604bc0008109001e0024025804d033a0e1c90f90fb043204b425d818b006a24da026c0090a1e0bac1c3400f809607241798609035a07a40c0400180960134179817f000207248ca829e800301340bf856d0bf618240d6804f0086000494e8131041a4324054805c800305fc0c7818b0112003c000404f8c1206b4026817f0096013c0ce818105e60b842e0814303260484037404f809a17ec0c7804b05e612ec027818b1f4a0b6a02ec17504d20602027c17f00ca1b2413e8180809b04bc0844001825e15b42fd91c50001012e02582f5025e037c0a7404b80960bd402982e9000e183a025c09305e9012601880c4808f000c1cd402585fe1eec14b88cd2032009402382a900f24d1410a80d70f66012498985ad0121011e3dd829701f1009680c827702ee183a011c4450059005e14b80170046055c00191210366069490281d5068a41a200bc2ff02ee233480c829301020d0c09f81412626082c04680168047037c32d8282802b065420d40038a2e009428a8b0b0a2e00940e485150006011c24881230266068402680150a92008c0fe842302c6428c025841b075217f42448ef50c1207ba025c015009a012c112823102ad005600a823102fd0136084823104c1011e023804d0a2a12aa026c517004a07247d3860508e617f4427841b035606cc08284230ac20a22011c5490196008a025c10903ca05fa020cdb90ed635c4020814d1d1e37ba012c5170a2a000c3d08024807b311c6b882451ad5009628b84230a2a00f43cf81a109563974012815f193a09142858e56804b145467285151dea145c211803d0f3e06842558eaf1ab6000c6f0814d1b4e1f6c0d38024807b145c2118515000600f430083cf24ca131c1fe804b0f42396472a805f04c6210472e404b807a131c1e7851524ca012c02682810236145c0d68cb7009e000c02e807502ae) (ReplayFast.packedGroup 6 0x43dd812f02a9005e0008017004a1824006800b0f7604bc0848429084e00f44fd890f13f2126c2e093fe807b000400b8427083e10a41d487bb004a1824971800d001600f40978109026e00fc24d8d9927fe316c6d885a504a6248201fc03d025e000c51384b70f963ac2012c12f0212196c00087bb0d2600340058025007a010425b812f129a000c4ce89fb026e011c05c8a0501c639fc13884cf1aee367c39684332022083c0ac803f18a100960008025025e253401e800d0f76002c349825113f6290c09b8603008e05840214047825e04240018129036a34544524041825e04240018ebc804b009401dc001000604bc2bf803d002e042400687bb001648143498a2713e6126c48b81370b9a36e421581ed0156340462e820704910096097894d007a12dc89a912b0e5a1ce475b80010f7604bc4fd85cd121d003600680030a3e000401d80a1025e26ec4a6854d001a3ad402d803d04a2290c502899d04e200940b989fb026e39fc10983771b0500f6097800d04a228ba01dc001001a04bc0018109084609445178a27114a073c89f87bb13f5005e00680030a3d0036000812f000614640848423001a08c400b803b0bfa1804513894d148600cc01e81b5114a137c0e7873322821d7412390b6807b000428c812f021200341188017007618045218605133a194c00e812f00de08f43c18213230e31f201dc001025e146402b800c802f000428c812f02120034118800305ee0074513806f002e290c01d87df036a3b640188f788077000409785190212003417b87370d3a1f7c0008519025e042400682310846000c01d4017800214640978109001a08c400e806f0006289c17b8423047a00cc00b87330e6e1d7434e90b7129a044c01dc1b5114a00660e78166802f04bc00184df1a3a010c0da400d8a1200040978019002e003428c81bf007500660008017001a14640978003007a006409e8041007615ac04e92a480830004006803d003204f409785190ed6141c02440198032039c1c340198002146425940178002146400c806f0082339400b8cb480830004006803d27fe146400c87bb1a0201049e98047019e1ab2023c0010a3204bc00180d9095501060978003243500f6000851903610066000800d0a3204bc00c8eff274e086c8c38faf01ca03f447c4019801a006401e8001025e000c88f85190082207c1ee87df25590106001812f122e00cc07f891f0fbe245201ec019001a066c0d18017000200340c4812f0f7619346dc8d131b9a243c1c08e651c9a0cb40b68e3325ea390200ccd012802005e00085191ec50036000812f0a32000c0949205001a339400b801900de003c6244017800204bc9028519001a33941c081cb000604a400c806f000a005c9cd4019800204bc9028519001a33949e3835d000604a40f9890f1ec6358c01e8d1f065a140c0478d48801b000409781090082481400181290a32003409e8d010032012c0e78047000a07ca025c87d04562292023cc3904660c1200cc0010a3212ac239847100f10036000835d025e000c09481090a323bfc9d3821b1f5e01ec03e8019016e08dc02381cf111621f407e800d049a00146a44047825e000c094824103e634ca020c001025e000c0948519008233947b18251036a00740378c46808b01bc1158cb480830004097800302521464020813d1dfe4e9c10d807b00fa095405882b5003202dc3028053051901060008519025e12ac7d7860515323404238803b215e010400e823d14850106110822b123d00ee1338a4704562482016c00106ba06240018129004e0324039802d0076097c680403b8312000c09481cf1a4d00b60c480030252073c61c402791de006e27c81da802f00041ae8013187234ac1298eeb1a51004e000835d07024f1c3e287b4802300040c4800302520d740e7857f1892004469a910307024f1c7aa87c5008900460e78d3507020caa007c00100060d7c12d802a800b08ac0da40038082000c9e38b0480070004902835d0006146c008801300d2003c93792fd028e001427584e303ae012c94584ef011e005c013801a802f002c000401380020044007851b240a4a2c1ae84eb09de138c02080050c1a1a4c0478013004e16cc23780170702029c00d4017a516000c35680170616070c7ec826a804f003c0018fce80230004007851b240a4a2c1ae84ef0d26004400bc26d1ec63402008c001001e138c902802700260d7404f80030d26146c1ff928b09de010400886ad06164f1c0e180168027014400940118002009c007920506ba000c349851b07fe4a2c27584ef000a0b641c0807905a20c2c24780f10c1e17f400840278002003c271920506ba027c00186930a360ffc94584eb09de115c062938b0956002c081830b02b61ab200dc1df0615005e000920506ba000c0a4851b001e0ffc94584eb09de138c02080050d5a0c2c7ec826b011a0a1c870801700750046000800f0a364814945800307fe09ec1ae800509c6027c02084eb23ae13bc10983b303ba0e9413f819101d5003e000851b0006003c85e807d023a02d462f400f8002003c2a4800b00021eec00785490a36138402784ab0002146c3dd80110d260122008c00109da152410686530c9a000c28d8041000a3d841fd80c1004e006c94e80fb042e317c0e380b5014604f468081df0be6091c1f4887e801f)) (q (ReplayFast.packedGroup 6 0xbc400f8007000600540888209008a2de44f28519088e12ac03780ff039a0f5c6554015803a003400587370dca001c001829516b5002e000801f00060074003920506ba00340978017002a00844228b5b028a07e40128519168604dc029802b09261274005804b00aa083c02181731b12363c3638f4d189a1aec13280391b09015609b8645001a00740fc82f1240a0d148fe84810176398c39d87410862158c36e866907c60ccc198810f020e088c0dd807e80970004001801f002e00540108145000e2d6c01280530056002c28c8b43026e0034178801d240a0d740978213097a440c12181471b5e16ec5af80550c12012a02ac001001a00740fc8007240a0d14001820f08ae40dc5b1400b8002000c0038519168604dc5ad920506ba04bc1d4844f08aa1204107804302e6002c006801d03f2363c6c58cd51dfe10b4626912704a609942ff8d811b0a49e47a040538002000c00f8017000e00540108b5b028a009428c8b43026e003400e81f9240a0d747d78b0f03da109c0a4805300aa363c62682650156361202ac001240a3ebc09b801d06ba000c10387c51afe000c0038b5b001a0bc409785810176083c7df80d280a7000400e920506ba362462b8daf0f8a094c6cb402b8002000c00f8017000e00540108b5b028a009428c8b43026e003400e81f9025e015425e824300a600aa02ac001240a0d743498d8c80a70004001801f002e001c00a802116b605140128519168604dc00682f1240a0d740979103028e36e42c080bb041e002e00580d280570004902835d025e38246d69103028d009600e80030956078411e81cd05350086000800d002e0bc400e80070222404410482850a322de200bc001000e48141ae800d000629a40889011050a146453940158002007c001801d000e48141ae800d002a4e2c301820f009a0a8c00b80250042012c28c802b23a600ec1138b5e805704bc001814500563b62025c007001a000c8e98b6302c22d0a00bc001009a0034178801d000e48141a280030d7a005c5af8227007614640258b430e8219a4036403b803a12ac03781cd2306321a00ac001003e000c003800d0052009400a89cd0222404414280378a32274a014c12f017217ec65b856d21c2010c86c808b076a3f5401440258002001c0068003155a0444808803b05090056000801d001a4554371869b0db61ce40fa8007240a0d1401285190096010c2fd80370222404400a8b80806f00040068003240a0d1400e81f5000e00da025c007001a000c35e86f2804b000409780250bf632dc2b682911ef10096000800d0006007c9028345003a07d40038025022200de5b1801580160052012c01d00de00340fa8007240a0d14001828502ce2d8c0e58014803f0004001801d000e48141a2800d165a2c5c088801f1db2455c8088c7b041e010c25a8b1d0a3212ac0378695230e2ccc9c585fb13862cec05c8035154e031c2ac82711919007e000800d000e48141ae8a6100062c5c088904a803b0074003c003000e087a004c00d025e000c03040078002000c32d812f001200ac0068007004a017402c82f103d6238c00f84bf0a322dba012c037000e18140124037800e000c32d812f001200ac094800d042627746a186110c26350469d80e7242100960008003240a196c097802b06ba0d14006802500f200c48348ed914fa1ccc3ae8036800f000400192050cb604bc015835d068a00340038601004a01e40188a2920d23b6404d87370dca20f418a80d503ea2682012c00100064814097802b06ba0d14006892d20d2008e0188078800f000400192050cb604bc015835d068a00340038959125a3b5c178896d004a419a003c0010006481432d812f001200ac094835d068a00340118a5f115a001c4d08603009a012c28c8a6f22860bbc02a92488047000400192050cb604bc004802b02520d741a2800d05e241a484290670dc60ea439a8cb709b612d425b805300ae42bc30691e50ca6180c3e281f11dd2029401187b503aa05a416c88d913a20d2c58d405780020d1c0128b2880a70004902835d0b46170404f85a680130034088865b00120284029805700bb0004902835d068a00344bd8959125a0ec48a740578cb6002402980a1001a01641788ed700ae07ac5b74059800248141ae800d14fa0b7452f4053814248141a2800d2716180c107804d1452035404d40098cb601440299205068a003409780030012016417890691dae419c107896d07520b9413481eb010e0d1c5b791e5037e4a6202cc001240a0d741a2800d125a29bc0fa880c8013000432d805100a648141a2800d01c21afc1ae851900ae24b40fa82e10456002202bd205068a003483481d480a70004902835d068a00344d090691dae07544e8405182220032026c001240a0d74001823a8097095402540458e6e1b949028345001a0c4434e872d0dce013200fc4ab003e0112026c137247e01b2025c22b00de3122022c22b008a42f46b84049839e00d2023c001003a108c00690f9101a07e43dd8a88808307545bc403f800200340978003117223b446988db05e6146401981b520cd00f653082dd151100ee28c8ab2804b146407f4017801a04bc001802b14520512006c12f001a005c084865b1431005e00087bb0d2600940978017196e00f401d8251007e0ec4521403b825e000c01d8a20807b) (q (ReplayFast.packedGroup 5 0xc4738b75097e2a0a007c001025e000c0058007240a06d41ae800d243e071c10c836f1b2611ac14c88b88013000c902812f001604a400e800f0f69001600480050016001c9028345001a04bc00181b500224e2c00a88c31f3e00c200ac001240a004400286032306005409780030016001c0da8129003a0d741a2800d009a0a8c01381f10a2603fc5308b3704ce169a008c015000e48141a2800d0022005c17892cb01fe00cc5994017800204bc001800b000e48140da801d06ba00f400640118002003400a812f0006002c0039205036a001400e835d068a181454c8255006241a45418a89047a004200ac0010016001c902801d06ba0034457801511da07e40198076802b000400e8007001601bc0978003036a0014094800d0c064e2c8c18c49047e23c4026802f0062364c45c40058002002c00e8007240a0d7400680050012005444888af03ea01da00ac001003a001c902835d068a0034965851305e207d44d24009800204bc001800b000e48140da801d06ba0d1400688d314d2421c03786e30d360052002c007001604bc0019205036a00741a2800d00120c54371869b000a234c037801582ce073c0a24005803a01bc09780030016001c9028005036a00341a28009062a1b8c39a8ed901fe1a6c09780030016001c90281b5068a00545968167039e231a00ac601004500261d48005003a001c006800303e207d499b89cd01fe270a002c00b003a48141a2800d025e0014004806f076600d2002c015025e084c001800b0252007400b8005047208cc61d8faf1a81005e09782130006002c0948007036a350a00ac001025e48141098003001604a41ae8345001a005400f86c7274a005c6a182bf0f4e089444640178002005c902812f0006002c094801d06ba001400d82651e4634ea00fc12f0006002c094801d1a7e00147054017825e000c0058129003a30ec0028c7c802b0004005920506ba0d14006812f071200249968884801700040039205068a0034001800b0fbe016c4dd80a1002a2d6c5568b63032a273200ac001240a002c02d800713760284006835d08d60d148a1811120d60c3c83386e10dc61db439a91570c3e005c0198015006d005e00580070fbe010200ac001001a001c902801d068a0a2411e8519156641d45c0400b8002007c001801d000e48141ae8345001a002c39b86e5002a29a408882dd1e3a2a2452a885b0051005600587370dca000c00a801702890056000801d001a002c39b86e522aa1cb439c801f000e48141ae8003002a005c4e6938b0c06083c02691fd05462d7c5a182270a3200ea00bd23900190056000801d001a002c39b86e522aa) (ReplayFast.packedGroup 4 0x4006800f05e2002400180050a32002c00e8007240a0d1409781b5002a4b2c26f804511b5003e000800b003a001c902835d001a003c0f881f903ea2a244d290e105f20aea007c001240a0d74005812f00060afc0048345001a3ecc00a4009a40a0024033800b000e0d140978003002a00440da800f096e404439687370d3a0064000800b000e48141ae84cf115d003e00080050a32002c0039205068a003402488da80130ea4004800f002a004c0009205002e18bc1ae92f506d5004e001800b000e04bc0da800100364814005812f000604a400e835d068a00348088737070e1a7437281cb0026059c195825f0255006e0009205000a005c31784b506ba4bd428c8007068a003402884db0e6e1b9478e836b1565005e000800b240a0d7402793c7011d003e000920506ba4bd40058003003a001c1a2812f07023bac06491070c5e47941b58015036a00440168047007d00261d48009001e005600080050006051428c800b000e48141ae800d11a629a43808b42801f002c001812f0252007400381b5004e00540009205196e479c00588d103e204bc0018007036a001428c8129068a0034168800f0c1e3ba493c911521ce11143ba880d1ace2c7200ac1f1025e084c150800e8023000400285190016001c902835d001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32116 : (runProg 6 (evenMask 217) (s32116,get4 s32116 0) p32116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h12 h64 h69 h76 h84 h94 h95 h96 h108 h112 h116 h120 h123 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s32116 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4322,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z888,Z5330,Z888,Z888⟩,⟨(R Z1816 u103 103),(R Z6486 u116 116),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u126 Z2815 126),Z7517,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4911 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1064,(R Z5490 u112 112),Z1064,Z1064⟩,⟨Z1972,Z6808,Z1972,Z1972⟩,Z3380⟩,⟨⟨(R u65 Z431 65),(R Z5063 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R (R Z5690 u112 112) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 (R u108 Z2216 108) 111),(R Z6980 u116 116),(R u111 (R u108 Z2216 108) 111),(R u111 (R u108 Z2216 108) 111)⟩,Z3611⟩,⟨⟨(R Z647 u69 69),(R (R Z5176 u84 84) u112 112),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u96 Z1649 96),(R Z5811 u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2563,Z7202,Z2563,Z2563⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4475,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z5376,Z921,Z921⟩,⟨(R u108 Z1849 108),Z6715,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z2946 57),Z7589,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z294 u69 69),Z4947,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1103,Z5530,Z1103,Z1103⟩,⟨Z2048,(R Z6849 u95 95),Z2048,Z2048⟩,Z3446⟩,⟨⟨Z485,(R Z5083 u84 84),Z485,Z485⟩,⟨(R Z1337 u94 94),(R Z5725 u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z7051 u116 116),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,Z3675⟩,⟨⟨Z687,(R Z5215 u112 112),Z687,Z687⟩,⟨(R u65 Z1701 65),(R (R Z5844 u112 112) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u116 116),Z7233,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4566,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R Z5401 u112 112),Z971,Z971⟩,⟨Z1914,Z6738,Z1914,Z1914⟩,⟨(R u57 Z3032 57),(R Z7680 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,Z4997,Z334,Z334⟩,⟨(R u7 Z1132 7),(R Z5568 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),Z6889,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3512⟩,⟨⟨Z538,(R Z5113 u84 84),Z538,Z538⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5754 u112 112),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R Z2346 u125 125),Z7090,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3724⟩,⟨⟨(R u71 Z736 71),(R Z5261 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,Z5998,Z1746,Z1746⟩,⟨Z2673,Z7320,Z2673,Z2673⟩,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4659 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,(R Z5461 u120 120),Z987,Z987⟩,⟨Z1951,Z6779,Z1951,Z1951⟩,⟨Z3319,(R (R Z7780 u95 95) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z367 71),Z5034,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1195,(R Z5665 u112 112),Z1195,Z1195⟩,⟨(R u108 Z2163 108),Z6912,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3568⟩,⟨⟨(R (R u12 Z569 12) u44 44),(R Z5149 u84 84),(R (R u12 Z569 12) u44 44),(R (R u12 Z569 12) u44 44)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5781,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u57 Z2512 57),(R Z7139 u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3783⟩,⟨⟨(R u65 Z845 65),(R (R Z5295 u112 112) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,(R Z6226 u116 116),Z1764,Z1764⟩,⟨Z2691,Z7448,Z2691,Z2691⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4334,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z907,Z5353,Z907,Z907⟩,⟨Z1821,(R Z6526 u116 116),Z1821,Z1821⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7541,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨Z267,(R Z4919 u84 84),Z267,Z267⟩,⟨(R Z1073 u69 69),(R Z5496 u120 120),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1976,(R Z6816 u116 116),Z1976,Z1976⟩,Z3386⟩,⟨⟨(R u12 Z451 12),(R Z5067 u84 84),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨Z1282,(R Z5695 u120 120),Z1282,Z1282⟩,⟨(R u111 (R u108 Z2222 108) 111),Z6995,(R u111 (R u108 Z2222 108) 111),(R u111 (R u108 Z2222 108) 111)⟩,Z3633⟩,⟨⟨Z652,(R Z5183 u84 84),Z652,Z652⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R Z5820 u112 112) u120 120),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7207,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3854⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4490,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z938,Z5380,Z938,Z938⟩,⟨(R u108 Z1859 108),Z6719,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2953 121),(R Z7595 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4952,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1109,Z5540,Z1109,Z1109⟩,⟨Z2069,Z6857,Z2069,Z2069⟩,Z3456⟩,⟨⟨(R Z489 u76 76),(R Z5091 u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1341,(R Z5733 u112 112),Z1341,Z1341⟩,⟨Z2313,Z7069,Z2313,Z2313⟩,Z3694⟩,⟨⟨(R Z701 u94 94),Z5223,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1712,(R (R Z5850 u112 112) u120 120),Z1712,Z1712⟩,⟨Z2637,(R Z7255 u116 116),Z2637,Z2637⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4583,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z975,(R Z5412 u120 120),Z975,Z975⟩,⟨(R Z1922 u69 69),(R Z6746 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u64 Z3089 64),Z7713,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z338 7),Z5010,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R Z5578 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6893,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3527⟩,⟨⟨(R Z544 u76 76),(R (R Z5131 u84 84) u112 112),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u12 Z1397 12),Z5762,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u126 Z2391 126),Z7102,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3738⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5270 u112 112),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1752,Z6030,Z1752,Z1752⟩,⟨Z2677,(R Z7351 u116 116),Z2677,Z2677⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4667 u112 112),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z992,(R Z5470 u120 120),Z992,Z992⟩,⟨Z1955,Z6786,Z1955,Z1955⟩,⟨Z3339,(R Z7801 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z386,(R Z5040 u112 112),Z386,Z386⟩,⟨(R u96 Z1210 96),(R Z5669 u120 120),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2171,(R Z6930 u116 116),Z2171,Z2171⟩,Z3574⟩,⟨⟨Z599,(R Z5155 u84 84),Z599,Z599⟩,⟨Z1490,(R Z5789 u112 112),Z1490,Z1490⟩,⟨(R u57 Z2525 57),Z7147,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3789⟩,⟨⟨(R u65 Z853 65),Z5305,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,Z6358,Z1779,Z1779⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z7469,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4350,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z911 u84 84),(R Z5360 u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1828,Z6610,Z1828,Z1828⟩,⟨(R u64 Z2895 64),(R Z7559 u116 116),(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z285,(R Z4934 u120 120),Z285,Z285⟩,⟨Z1077,(R Z5506 u120 120),Z1077,Z1077⟩,⟨Z2030,Z6829,Z2030,Z2030⟩,Z3422⟩,⟨⟨(R u12 Z456 12),(R Z5074 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1312 u58 58),(R Z5702 u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2230,(R Z7025 u116 116),Z2230,Z2230⟩,Z3645⟩,⟨⟨Z663,(R Z5188 u84 84),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z5829 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2592,Z7215,Z2592,Z2592⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4523,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z5388,Z943,Z943⟩,⟨Z1876,Z6726,Z1876,Z1876⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7621 u116 116),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4964,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1118,(R Z5552 u112 112),Z1118,Z1118⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z6867 u116 116),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,Z3495⟩,⟨⟨Z493,(R Z5097 u84 84),Z493,Z493⟩,⟨Z1364,Z5738,Z1364,Z1364⟩,⟨(R (R Z2320 u46 46) u61 61),Z7074,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3710⟩,⟨⟨Z705,Z5229,Z705,Z705⟩,⟨Z1729,(R Z5866 u120 120),Z1729,Z1729⟩,⟨(R u119 Z2658 119),Z7273,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4611 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z979,Z5423,Z979,Z979⟩,⟨Z1928,Z6752,Z1928,Z1928⟩,⟨(R u126 Z3205 126),Z7742,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z343 7),Z5017,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5653,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u121 Z2126 121),(R Z6899 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3534⟩,⟨⟨(R u12 Z549 12),(R (R Z5135 u84 84) u120 120),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u12 Z1404 12),(R Z5768 u112 112),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u127 (R u111 Z2439 111) 127),(R Z7119 u95 95),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3760⟩,⟨⟨(R u96 Z787 96),(R Z5278 u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1756,(R Z6094 u116 116),Z1756,Z1756⟩,⟨Z2681,Z7400,Z2681,Z2681⟩,Z4211⟩⟩,⟨⟨⟨Z164,(R Z4699 u120 120),Z164,Z164⟩,⟨Z1032,Z5476,Z1032,Z1032⟩,⟨Z1961,Z6794,Z1961,Z1961⟩,Z3353⟩,⟨⟨(R u65 Z415 65),(R Z5048 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5681,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,(R Z6957 u116 116),Z2180,Z2180⟩,Z3591⟩,⟨⟨Z625,(R Z5163 u84 84),Z625,Z625⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5797 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),(R Z7165 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3803⟩,⟨⟨Z864,Z5315,Z864,Z864⟩,⟨Z1791,(R Z6394 u116 116),Z1791,Z1791⟩,⟨Z2755,Z7490,Z2755,Z2755⟩,Z4279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4383,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z915,(R Z5370 u120 120),Z915,Z915⟩,⟨Z1837,Z6654,Z1837,Z1837⟩,⟨(R u57 Z2939 57),(R Z7579 u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z290,Z4941,Z290,Z290⟩,⟨(R (R Z1098 u30 30) u54 54),Z5526,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2042,Z6840,Z2042,Z2042⟩,Z3433⟩,⟨⟨Z473,(R Z5079 u84 84),Z473,Z473⟩,⟨Z1317,Z5715,Z1317,Z1317⟩,⟨(R u108 Z2276 108),Z7040,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3661⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5199,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5835 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u116 116),Z7222,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4555,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z5397 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1897,Z6733,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7641 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4976 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),(R Z5563 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z6885,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3503⟩,⟨⟨Z509,(R Z5107 u84 84),Z509,Z509⟩,⟨Z1375,Z5745,Z1375,Z1375⟩,⟨(R u111 Z2332 111),Z7083,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3716⟩,⟨⟨(R u7 Z716 7),Z5247,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,Z5974,Z1740,Z1740⟩,⟨Z2669,(R Z7285 u116 116),Z2669,Z2669⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4643,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,Z5444,Z983,Z983⟩,⟨(R Z1946 u46 46),Z6757,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7752 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5022 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z5658,Z1182,Z1182⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6905,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3551⟩,⟨⟨(R u12 Z557 12),(R (R Z5141 u84 84) u112 112),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u96 Z1421 96),(R Z5772 u112 112),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u64 Z2474 64),(R Z7126 u116 116),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3776⟩,⟨⟨(R u1 Z814 1),(R Z5289 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,Z6138,Z1760,Z1760⟩,⟨Z2685,Z7418,Z2685,Z2685⟩,Z4239⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4723 u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1053,(R Z5485 u120 120),Z1053,Z1053⟩,⟨Z1966,Z6799,Z1966,Z1966⟩,Z3373⟩,⟨⟨(R u65 Z424 65),(R Z5057 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),Z5685,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6969 u116 116),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3596⟩,⟨⟨Z632,(R Z5170 u84 84),Z632,Z632⟩,⟨(R Z1574 u32 32),(R Z5804 u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2550 121),Z7192,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3809⟩,⟨⟨Z879,Z5322,Z879,Z879⟩,⟨Z1805,Z6418,Z1805,Z1805⟩,⟨(R Z2770 u125 125),Z7502,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4290⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4323,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,(R Z5333 u112 112),Z895,Z895⟩,⟨(R Z1817 u103 103),Z6494,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u126 Z2816 126),(R Z7520 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4914 u84 84) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,(R (R Z5491 u112 112) u120 120),Z1067,Z1067⟩,⟨Z1973,(R Z6809 u95 95),Z1973,Z1973⟩,Z3382⟩,⟨⟨Z436,(R Z5064 u84 84),Z436,Z436⟩,⟨(R u121 Z1277 121),(R Z5691 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2217 108),Z6987,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3613⟩,⟨⟨(R Z649 u69 69),(R Z5178 u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R Z5814 u120 120),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128)⟩,⟨Z2570,Z7203,Z2570,Z2570⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4478,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z5377,Z922,Z922⟩,⟨Z1851,Z6716,Z1851,Z1851⟩,⟨(R u57 Z2947 57),Z7590,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z295 u69 69),Z4948,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1105,Z5532,Z1105,Z1105⟩,⟨Z2052,(R Z6851 u95 95),Z2052,Z2052⟩,Z3447⟩,⟨⟨Z486,(R (R Z5085 u84 84) u120 120),Z486,Z486⟩,⟨Z1338,(R Z5729 u120 120),Z1338,Z1338⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),Z7054,(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,Z3677⟩,⟨⟨Z689,Z5216,Z689,Z689⟩,⟨(R u65 Z1703 65),(R Z5845 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z7236 u116 116),Z2613,Z2613⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4567,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,(R Z5405 u120 120),Z972,Z972⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6739 u95 95),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z3033 57),(R Z7695 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4999 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R (R Z5569 u112 112) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z6890,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3515⟩,⟨⟨(R Z540 u76 76),(R Z5127 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5758 u120 120),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u126 Z2380 126),(R Z7093 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3733⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5265 u120 120),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1749,Z6002,Z1749,Z1749⟩,⟨Z2674,Z7322,Z2674,Z2674⟩,(R (R Z4162 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4662 u112 112) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,Z5462,Z988,Z988⟩,⟨Z1952,Z6780,Z1952,Z1952⟩,⟨Z3322,(R Z7782 u95 95),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z368 71),(R Z5036 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u32 32),Z5666,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2164 108),(R Z6915 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3569⟩,⟨⟨(R (R u12 Z570 12) u44 44),(R (R Z5150 u84 84) u112 112),(R (R u12 Z570 12) u44 44),(R (R u12 Z570 12) u44 44)⟩,⟨Z1447,(R Z5783 u120 120),Z1447,Z1447⟩,⟨(R u57 Z2516 57),(R Z7140 u95 95),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3784⟩,⟨⟨(R u65 Z847 65),(R Z5296 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z6294,Z1765,Z1765⟩,⟨Z2719,(R Z7451 u116 116),Z2719,Z2719⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4339,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,Z5355,Z908,Z908⟩,⟨Z1822,(R Z6562 u116 116),Z1822,Z1822⟩,⟨(R u127 (R u119 Z2866 119) 127),(R Z7544 u116 116),(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z268,Z4921,Z268,Z268⟩,⟨(R Z1074 u69 69),Z5497,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1981 7),Z6818,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3388⟩,⟨⟨(R u12 Z452 12),(R (R Z5070 u84 84) u120 120),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1288,Z5696,Z1288,Z1288⟩,⟨(R u108 Z2224 108),Z6996,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3635⟩,⟨⟨Z653,(R (R Z5184 u84 84) u120 120),Z653,Z653⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5821 u112 112),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2584 u58 58),Z7209,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3858⟩⟩,⟨⟨⟨Z35,Z4494,Z35,Z35⟩,⟨Z940,Z5382,Z940,Z940⟩,⟨(R u108 Z1862 108),Z6720,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2961 121),(R (R Z7603 u95 95) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4956,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1112,(R Z5544 u112 112),Z1112,Z1112⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),Z6858,(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,Z3458⟩,⟨⟨(R Z490 u76 76),(R Z5094 u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1349,(R Z5734 u112 112),Z1349,Z1349⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z7071,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3696⟩,⟨⟨(R Z702 u94 94),Z5225,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1723,(R Z5854 u120 120),Z1723,Z1723⟩,⟨(R u119 Z2651 119),Z7266,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z4087⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4591,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,(R Z5415 u120 120),Z976,Z976⟩,⟨(R (R Z1923 u69 69) u103 103),Z6749,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R Z3095 u44 44) u58 58),Z7718,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5014 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5579,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),Z6894,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3530⟩,⟨⟨Z545,(R Z5132 u84 84),Z545,Z545⟩,⟨Z1398,Z5763,Z1398,Z1398⟩,⟨(R u126 Z2393 126),(R Z7105 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3739⟩,⟨⟨Z758,Z5271,Z758,Z758⟩,⟨Z1753,Z6046,Z1753,Z1753⟩,⟨Z2678,(R Z7360 u116 116),Z2678,Z2678⟩,(R (R Z4178 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4683 u120 120),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z994,Z5471,Z994,Z994⟩,⟨Z1956,Z6788,Z1956,Z1956⟩,⟨Z3341,(R Z7810 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z387,Z5042,Z387,Z387⟩,⟨(R u96 Z1222 96),(R Z5673 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u108 Z2173 108),Z6941,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3577⟩,⟨⟨Z609,(R Z5157 u84 84),Z609,Z609⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5793 u120 120),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u121 Z2535 121),Z7153,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3793⟩,⟨⟨(R u65 Z854 65),Z5308,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z6362,Z1787,Z1787⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7472 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4359 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z912 u84 84),Z5361,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1830,(R Z6622 u116 116),Z1830,Z1830⟩,⟨(R u64 Z2896 64),Z7567,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z287,Z4935,Z287,Z287⟩,⟨Z1079,Z5521,Z1079,Z1079⟩,⟨Z2032,(R Z6830 u95 95),Z2032,Z2032⟩,Z3425⟩,⟨⟨Z459,(R Z5076 u84 84),Z459,Z459⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5705 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u111 Z2233 111),(R Z7029 u116 116),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3649⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5190 u84 84) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z5830,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2593,Z7216,Z2593,Z2593⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4539,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,(R Z5390 u112 112),Z958,Z958⟩,⟨Z1879,(R Z6729 u116 116),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7625 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4967,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,(R Z5556 u120 120),Z1121,Z1121⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6869,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,Z3498⟩,⟨⟨(R u12 Z497 12),(R (R Z5099 u84 84) u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1365,(R Z5740 u120 120),Z1365,Z1365⟩,⟨(R u111 Z2323 111),Z7077,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3712⟩,⟨⟨(R u7 Z707 7),Z5231,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1734,(R Z5869 u120 120),Z1734,Z1734⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7276 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨Z87,Z4615,Z87,Z87⟩,⟨Z980,(R Z5424 u112 112),Z980,Z980⟩,⟨Z1931,Z6753,Z1931,Z1931⟩,⟨(R u126 Z3207 126),Z7743,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5018 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),Z5655,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6901,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3545⟩,⟨⟨(R u12 Z551 12),(R Z5136 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u12 Z1408 12),(R Z5769 u112 112),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u127 (R u111 Z2443 111) 127),Z7121,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3762⟩,⟨⟨(R u96 Z798 96),(R Z5282 u120 120),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1757,Z6102,Z1757,Z1757⟩,⟨Z2682,(R Z7409 u116 116),Z2682,Z2682⟩,Z4214⟩⟩,⟨⟨⟨Z180,(R Z4711 u120 120),Z180,Z180⟩,⟨Z1044,(R Z5478 u120 120),Z1044,Z1044⟩,⟨Z1962,Z6795,Z1962,Z1962⟩,Z3355⟩,⟨⟨(R u65 Z418 65),Z5049,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5682,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z6959,Z2187,Z2187⟩,Z3593⟩,⟨⟨Z626,(R (R Z5165 u84 84) u112 112),Z626,Z626⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5798 u112 112),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u121 Z2544 121),(R Z7186 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3805⟩,⟨⟨Z868,Z5317,Z868,Z868⟩,⟨Z1793,Z6402,Z1793,Z1793⟩,⟨(R u119 Z2757 119),Z7491,(R u119 Z2757 119),(R u119 Z2757 119)⟩,Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4411 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z916 u84 84),Z5371,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R Z1844 u44 44),(R Z6666 u116 116),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u57 Z2940 57),Z7583,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z291,Z4944,Z291,Z291⟩,⟨(R (R Z1100 u30 30) u54 54),Z5527,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2044,Z6841,Z2044,Z2044⟩,Z3437⟩,⟨⟨Z476,(R Z5080 u84 84),Z476,Z476⟩,⟨Z1322,(R Z5718 u112 112),Z1322,Z1322⟩,⟨(R u108 Z2282 108),Z7042,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3663⟩,⟨⟨Z679,(R Z5201 u112 112),Z679,Z679⟩,⟨(R u65 Z1695 65),(R Z5838 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2608 u116 116),(R Z7225 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4559,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z5398 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1902,Z6734,Z1902,Z1902⟩,⟨(R u57 Z3020 57),(R Z7650 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4977,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),Z5564,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2095 57),Z6886,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3505⟩,⟨⟨Z519,(R (R Z5108 u84 84) u112 112),Z519,Z519⟩,⟨Z1381,(R Z5747 u120 120),Z1381,Z1381⟩,⟨(R u111 Z2334 111),Z7084,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3718⟩,⟨⟨(R u7 Z719 7),Z5250,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,Z5978,Z1741,Z1741⟩,⟨Z2670,Z7302,Z2670,Z2670⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4651 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z984,(R Z5447 u112 112),Z984,Z984⟩,⟨(R (R Z1948 u46 46) u54 54),Z6759,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7754,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5026 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1183,Z5659,Z1183,Z1183⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6906,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3563⟩,⟨⟨(R u12 Z558 12),(R Z5142 u84 84),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1424,(R Z5776 u120 120),Z1424,Z1424⟩,⟨(R (R (R Z2476 u44 44) u46 46) u47 47),Z7132,(R (R (R Z2476 u44 44) u46 46) u47 47),(R (R (R Z2476 u44 44) u46 46) u47 47)⟩,Z3778⟩,⟨⟨(R u1 Z823 1),Z5290,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z6142,Z1761,Z1761⟩,⟨Z2686,(R Z7421 u116 116),Z2686,Z2686⟩,(R Z4243 u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4904 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1054,Z5486,Z1054,Z1054⟩,⟨Z1968,Z6801,Z1968,Z1968⟩,Z3375⟩,⟨⟨(R u65 Z427 65),(R Z5058 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),(R Z5687 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6972,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3606⟩,⟨⟨Z635,(R (R Z5172 u84 84) u112 112),Z635,Z635⟩,⟨(R (R Z1575 u32 32) u63 63),Z5805,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,⟨(R u121 Z2551 121),Z7194,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3823⟩,⟨⟨Z880,(R Z5324 u120 120),Z880,Z880⟩,⟨(R Z1813 u103 103),Z6430,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u126 Z2803 126),Z7506,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4330,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R Z5337 u120 120),Z897,Z897⟩,⟨Z1818,Z6502,Z1818,Z1818⟩,⟨(R u126 Z2818 126),Z7526,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4915 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u69 69),(R Z5492 u112 112),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1974,Z6811,Z1974,Z1974⟩,Z3384⟩,⟨⟨Z440,(R Z5065 u84 84),Z440,Z440⟩,⟨(R u121 Z1279 121),Z5693,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2219 108),(R Z6990 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3620⟩,⟨⟨(R Z650 u69 69),(R (R Z5180 u84 84) u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R Z5817 u112 112),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128)⟩,⟨Z2576,Z7204,Z2576,Z2576⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4483,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,Z5378,Z924,Z924⟩,⟨(R u108 Z1853 108),Z6717,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7591,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4949 u120 120),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1106,(R Z5535 u112 112),Z1106,Z1106⟩,⟨Z2053,(R (R Z6854 u95 95) u116 116),Z2053,Z2053⟩,Z3451⟩,⟨⟨(R Z487 u76 76),(R Z5086 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1339 u94 94),Z5730,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),Z7063,(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,Z3689⟩,⟨⟨Z693,(R Z5219 u120 120),Z693,Z693⟩,⟨(R u65 Z1704 65),(R (R Z5847 u112 112) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R Z7246 u116 116),Z2623,Z2623⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4577 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5406,Z973,Z973⟩,⟨(R (R Z1920 u69 69) u103 103),Z6741,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u57 Z3034 57),(R (R Z7703 u95 95) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z336 7),Z5000,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z5570 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6891,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3519⟩,⟨⟨(R Z541 u76 76),(R Z5128 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1394,Z5759,Z1394,Z1394⟩,⟨(R u126 Z2382 126),Z7096,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3735⟩,⟨⟨(R u71 Z742 71),Z5266,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,Z6010,Z1750,Z1750⟩,⟨Z2675,(R Z7330 u116 116),Z2675,Z2675⟩,(R (R Z4163 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4663 u112 112) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z5465,Z989,Z989⟩,⟨Z1953,Z6783,Z1953,Z1953⟩,⟨Z3326,(R (R Z7789 u95 95) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z369 71),(R Z5037 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1205,Z5667,Z1205,Z1205⟩,⟨(R u108 Z2166 108),Z6920,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3570⟩,⟨⟨(R (R u12 Z571 12) u44 44),(R Z5151 u84 84),(R (R u12 Z571 12) u44 44),(R (R u12 Z571 12) u44 44)⟩,⟨Z1461,Z5784,Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R (R Z7143 u95 95) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3786⟩,⟨⟨(R u65 Z849 65),(R Z5300 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1767,(R Z6342 u116 116),Z1767,Z1767⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7463,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4342 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R Z5356 u112 112),Z909,Z909⟩,⟨Z1824,(R (R Z6594 u95 95) u116 116),Z1824,Z1824⟩,⟨(R u127 (R u119 Z2869 119) 127),(R Z7550 u116 116),(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z269,Z4927,Z269,Z269⟩,⟨(R Z1075 u69 69),Z5501,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1984 7),Z6824,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3390⟩,⟨⟨(R u12 Z453 12),(R Z5071 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5699 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u111 Z2226 111),(R Z6999 u116 116),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3642⟩,⟨⟨Z654,(R Z5185 u84 84),Z654,Z654⟩,⟨Z1659,(R Z5825 u120 120),Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),Z7210,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4503 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R Z5383 u112 112),Z941,Z941⟩,⟨(R Z1867 u116 116),Z6723,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2962 121),(R Z7616 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4959 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,(R Z5548 u120 120),Z1114,Z1114⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6861 u116 116),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,Z3489⟩,⟨⟨Z491,(R (R Z5095 u84 84) u112 112),Z491,Z491⟩,⟨Z1358,(R (R Z5735 u112 112) u120 120),Z1358,Z1358⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z7072,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3707⟩,⟨⟨(R Z703 u94 94),Z5227,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1724,Z5855,Z1724,Z1724⟩,⟨(R u119 Z2652 119),Z7267,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4595 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z977,Z5419,Z977,Z977⟩,⟨Z1924,Z6750,Z1924,Z1924⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z7725 u116 116),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z5015,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5582,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),Z6895,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3531⟩,⟨⟨(R u12 Z547 12),(R Z5133 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u12 Z1402 12),(R Z5765 u120 120),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u126 Z2394 126),Z7107,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3741⟩,⟨⟨(R u12 Z765 12),(R Z5274 u120 120),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1754,Z6058,Z1754,Z1754⟩,⟨Z2679,(R Z7390 u116 116),Z2679,Z2679⟩,(R (R Z4179 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4687,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z996,Z5473,Z996,Z996⟩,⟨Z1957,(R Z6791 u116 116),Z1957,Z1957⟩,⟨Z3351,(R Z7825 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z389 1),(R Z5044 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5677 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 Z2175 108),(R Z6944 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3579⟩,⟨⟨Z620,(R (R Z5158 u84 84) u112 112),Z620,Z620⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5794,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R u121 Z2538 121),(R Z7156 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3799⟩,⟨⟨(R u65 Z856 65),(R Z5310 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1788,Z6370,Z1788,Z1788⟩,⟨(R u119 Z2748 119),(R Z7477 u116 116),(R u119 Z2748 119),(R u119 Z2748 119)⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4363,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),Z5363,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1831,Z6634,Z1831,Z1831⟩,⟨Z2897,Z7568,Z2897,Z2897⟩⟩,⟨⟨Z288,Z4937,Z288,Z288⟩,⟨Z1082,Z5522,Z1082,Z1082⟩,⟨Z2038,Z6834,Z2038,Z2038⟩,Z3427⟩,⟨⟨Z465,(R Z5077 u84 84),Z465,Z465⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5710 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u108 Z2270 108),Z7038,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3651⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5193,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z5832 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z7217,Z2596,Z2596⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4543 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,(R Z5394 u120 120),Z961,Z961⟩,⟨Z1893,Z6731,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7633,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4968,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),Z5557,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2083,(R Z6876 u116 116),Z2083,Z2083⟩,Z3500⟩,⟨⟨(R u12 Z500 12),(R Z5100 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1369,Z5741,Z1369,Z1369⟩,⟨(R u111 Z2325 111),(R Z7080 u116 116),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3713⟩,⟨⟨(R u7 Z710 7),(R Z5232 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨Z2667,Z7278,Z2667,Z2667⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4623 u112 112),Z88,Z88⟩,⟨Z981,(R Z5428 u120 120),Z981,Z981⟩,⟨Z1937,Z6754,Z1937,Z1937⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7746 u116 116),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z5019,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5656 u112 112),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2131,Z6903,Z2131,Z2131⟩,Z3547⟩,⟨⟨(R u12 Z552 12),(R Z5138 u84 84),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u12 Z1410 12),(R Z5770 u112 112),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z7122,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,Z3763⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5283,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1758,Z6126,Z1758,Z1758⟩,⟨Z2683,Z7412,Z2683,Z2683⟩,(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4715,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1049,Z5479,Z1049,Z1049⟩,⟨Z1963,Z6796,Z1963,Z1963⟩,Z3357⟩,⟨⟨(R u65 Z421 65),Z5052,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5683,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6960,Z2189,Z2189⟩,Z3594⟩,⟨⟨Z628,(R Z5166 u84 84),Z628,Z628⟩,⟨Z1564,(R (R Z5799 u112 112) u120 120),Z1564,Z1564⟩,⟨(R u121 Z2547 121),Z7189,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩,⟨⟨Z875,(R Z5320 u112 112),Z875,Z875⟩,⟨Z1794,Z6406,Z1794,Z1794⟩,⟨(R u119 Z2758 119),Z7496,(R u119 Z2758 119),(R u119 Z2758 119)⟩,(R Z4286 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4415,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z5374,Z917,Z917⟩,⟨Z1845,(R Z6682 u116 116),Z1845,Z1845⟩,⟨(R u57 Z2941 57),(R Z7586 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z292,(R Z4945 u112 112),Z292,Z292⟩,⟨(R (R Z1101 u30 30) u54 54),Z5528,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2045,Z6843,Z2045,Z2045⟩,Z3439⟩,⟨⟨Z483,(R (R Z5081 u84 84) u112 112),Z483,Z483⟩,⟨Z1328,(R Z5722 u120 120),Z1328,Z1328⟩,⟨(R (R u108 Z2289 108) u112 112),Z7043,(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,Z3665⟩,⟨⟨Z680,(R Z5205 u120 120),Z680,Z680⟩,⟨(R u65 Z1698 65),(R (R Z5840 u112 112) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u116 116),Z7227,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4562 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R Z5399 u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1903,Z6735,Z1903,Z1903⟩,⟨(R u57 Z3021 57),Z7673,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4992,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1128 u94 94),(R Z5566 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2099 57),Z6887,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3506⟩,⟨⟨Z531,(R Z5110 u84 84),Z531,Z531⟩,⟨(R (R Z1389 u95 95) u123 123),Z5748,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u111 Z2336 111),Z7085,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3719⟩,⟨⟨(R u7 Z722 7),(R Z5251 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z5986,Z1743,Z1743⟩,⟨Z2671,(R Z7305 u116 116),Z2671,Z2671⟩,(R Z4147 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4654 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z985,(R Z5451 u120 120),Z985,Z985⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6762 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3317,(R Z7761 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z365 71),(R Z5029 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1189,(R Z5660 u120 120),Z1189,Z1189⟩,⟨(R (R Z2161 u46 46) u58 58),Z6909,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3564⟩,⟨⟨(R u12 Z560 12),(R (R Z5145 u84 84) u120 120),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u96 Z1427 96),Z5777,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2507,(R Z7135 u116 116),Z2507,Z2507⟩,Z3780⟩,⟨⟨(R u65 Z840 65),(R Z5292 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R Z6162 u116 116),Z1762,Z1762⟩,⟨Z2689,(R Z7432 u116 116),Z2689,Z2689⟩,Z4247⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4905 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1056,(R Z5488 u112 112),Z1056,Z1056⟩,⟨Z1969,(R Z6804 u116 116),Z1969,Z1969⟩,Z3376⟩,⟨⟨(R u65 Z428 65),(R Z5059 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5688 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2213 u44 44),Z6976,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3609⟩,⟨⟨Z644,(R (R Z5173 u84 84) u112 112),Z644,Z644⟩,⟨(R (R Z1577 u32 32) u63 63),(R Z5808 u120 120),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨Z2556,Z7197,Z2556,Z2556⟩,Z3830⟩,⟨⟨Z882,Z5325,Z882,Z882⟩,⟨(R Z1814 u103 103),(R Z6442 u116 116),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u126 Z2806 126),(R Z7510 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4303 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4331,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z899,Z5352,Z899,Z899⟩,⟨Z1819,Z6514,Z1819,Z1819⟩,⟨(R Z2821 u120 120),(R Z7529 u116 116),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z247,(R (R Z4918 u84 84) u120 120),Z247,Z247⟩,⟨(R Z1072 u69 69),Z5494,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1975,Z6813,Z1975,Z1975⟩,Z3385⟩,⟨⟨(R u12 Z443 12),(R (R Z5066 u84 84) u112 112),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u121 Z1280 121),Z5694,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 (R u108 Z2220 108) 111),Z6993,(R u111 (R u108 Z2220 108) 111),(R u111 (R u108 Z2220 108) 111)⟩,Z3632⟩,⟨⟨(R Z651 u69 69),(R Z5181 u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R Z5818 u112 112),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7205,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4487 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,(R Z5379 u120 120),Z926,Z926⟩,⟨(R u108 Z1855 108),Z6718,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2951 121),Z7592,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z297 u69 69),Z4950,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1108,(R Z5539 u120 120),Z1108,Z1108⟩,⟨Z2055,Z6856,Z2055,Z2055⟩,Z3454⟩,⟨⟨(R Z488 u76 76),(R Z5088 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1340 u94 94),(R Z5732 u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2295,Z7068,Z2295,Z2295⟩,Z3691⟩,⟨⟨(R Z699 u94 94),Z5220,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,(R Z5848 u112 112),Z1706,Z1706⟩,⟨(R Z2635 u55 55),Z7252,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4579 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,(R Z5409 u120 120),Z974,Z974⟩,⟨(R (R Z1921 u69 69) u103 103),Z6743,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z3071,(R Z7710 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),(R Z5009 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),Z5575,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z6892 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3524⟩,⟨⟨(R Z543 u76 76),(R Z5130 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1396,(R Z5761 u112 112),Z1396,Z1396⟩,⟨(R u126 Z2384 126),Z7097,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3737⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5269,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1751,(R Z6022 u116 116),Z1751,Z1751⟩,⟨Z2676,Z7337,Z2676,Z2676⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4666 u112 112),Z141,Z141⟩,⟨Z990,(R Z5466 u112 112),Z990,Z990⟩,⟨Z1954,Z6785,Z1954,Z1954⟩,⟨Z3337,Z7798,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5039 u112 112) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u32 32),Z5668,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2167,Z6927,Z2167,Z2167⟩,Z3572⟩,⟨⟨(R (R u12 Z572 12) u44 44),(R (R Z5154 u84 84) u120 120),(R (R u12 Z572 12) u44 44),(R (R u12 Z572 12) u44 44)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5786 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2524 57),Z7146,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3787⟩,⟨⟨(R u65 Z851 65),Z5301,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,Z6350,Z1773,Z1773⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z7466 u116 116),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,Z4267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4343 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,Z5357,Z910,Z910⟩,⟨Z1825,Z6602,Z1825,Z1825⟩,⟨(R (R u119 (R Z2874 u103 103) 119) u120 120),(R Z7555 u116 116),(R (R u119 (R Z2874 u103 103) 119) u120 120),(R (R u119 (R Z2874 u103 103) 119) u120 120)⟩⟩,⟨⟨Z270,Z4931,Z270,Z270⟩,⟨Z1076,Z5504,Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z6827 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3415⟩,⟨⟨(R u12 Z454 12),(R Z5073 u84 84),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5700,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u111 Z2228 111),Z7011,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3644⟩,⟨⟨Z657,(R (R Z5187 u84 84) u120 120),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5826,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7213 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4515,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z942,(R Z5387 u120 120),Z942,Z942⟩,⟨Z1871,Z6725,Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z7618,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4963 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1115,Z5549,Z1115,Z1115⟩,⟨(R (R Z2079 u103 103) u120 120),Z6864,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3491⟩,⟨⟨(R Z492 u76 76),(R Z5096 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1363,(R Z5736 u112 112),Z1363,Z1363⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z7073 u95 95),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3708⟩,⟨⟨(R Z704 u94 94),(R Z5228 u112 112),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1726,(R Z5860 u120 120),Z1726,Z1726⟩,⟨Z2655,(R Z7270 u116 116),Z2655,Z2655⟩,(R Z4095 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4602,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z978,Z5421,Z978,Z978⟩,⟨Z1925,Z6751,Z1925,Z1925⟩,⟨(R u126 Z3204 126),(R (R Z7739 u95 95) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z342 7),Z5016,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5584 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z6896,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3533⟩,⟨⟨(R u12 Z548 12),(R Z5134 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1403,Z5766,Z1403,Z1403⟩,⟨(R Z2396 u112 112),Z7118,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3756⟩,⟨⟨(R u12 Z771 12),Z5275,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1755,Z6082,Z1755,Z1755⟩,⟨Z2680,Z7398,Z2680,Z2680⟩,Z4190⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4698 u120 120),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1023,(R Z5474 u112 112),Z1023,Z1023⟩,⟨Z1960,Z6793,Z1960,Z1960⟩,⟨Z3352,(R Z7835 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z398 1),Z5045,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5680 u112 112),Z1235,Z1235⟩,⟨(R u108 Z2177 108),Z6946,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3589⟩,⟨⟨Z621,(R (R Z5162 u84 84) u120 120),Z621,Z621⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5796 u112 112),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u121 Z2541 121),Z7158,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3801⟩,⟨⟨Z859,Z5313,Z859,Z859⟩,⟨Z1789,Z6382,Z1789,Z1789⟩,⟨(R u119 Z2749 119),(R Z7481 u116 116),(R u119 Z2749 119),(R u119 Z2749 119)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z914 u84 84),(R Z5366 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1834,(R Z6646 u116 116),Z1834,Z1834⟩,⟨(R u64 Z2898 64),Z7578,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z289,Z4940,Z289,Z289⟩,⟨Z1088,(R Z5525 u112 112),Z1088,Z1088⟩,⟨Z2041,(R Z6837 u116 116),Z2041,Z2041⟩,Z3428⟩,⟨⟨Z472,(R Z5078 u84 84),Z472,Z472⟩,⟨Z1316,(R Z5714 u120 120),Z1316,Z1316⟩,⟨(R u108 Z2271 108),Z7039,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3656⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5198,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5833,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z7219,Z2605,Z2605⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4547,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),Z5395,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1894,Z6732,Z1894,Z1894⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7637,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4972 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),Z5561,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2086 57),Z6884,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3501⟩,⟨⟨(R u12 Z503 12),(R Z5103 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1370,(R Z5744 u120 120),Z1370,Z1370⟩,⟨Z2326,Z7082,Z2326,Z2326⟩,Z3715⟩,⟨⟨(R u7 Z713 7),Z5233,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,Z5958,Z1739,Z1739⟩,⟨Z2668,(R Z7281 u116 116),Z2668,Z2668⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4639 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z5429,Z982,Z982⟩,⟨(R (R Z1945 u46 46) u54 54),Z6756,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7749,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u71 Z362 71),Z5021,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5657,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2136,Z6904,Z2136,Z2136⟩,Z3550⟩,⟨⟨(R u12 Z554 12),(R Z5139 u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u12 Z1414 12),(R (R Z5771 u112 112) u120 120),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R u111 (R Z2449 u103 103) 111) u112 112),Z7123,(R (R u111 (R Z2449 u103 103) 111) u112 112),(R (R u111 (R Z2449 u103 103) 111) u112 112)⟩,Z3775⟩,⟨⟨Z811,(R Z5285 u112 112),Z811,Z811⟩,⟨Z1759,Z6130,Z1759,Z1759⟩,⟨Z2684,Z7413,Z2684,Z2684⟩,Z4230⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4722 u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1051,(R Z5481 u112 112),Z1051,Z1051⟩,⟨Z1965,Z6798,Z1965,Z1965⟩,Z3372⟩,⟨⟨(R u65 Z422 65),(R Z5054 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),(R Z5684 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2204,Z6961,Z2204,Z2204⟩,Z3595⟩,⟨⟨Z631,(R (R Z5169 u84 84) u120 120),Z631,Z631⟩,⟨Z1565,(R Z5800 u112 112),Z1565,Z1565⟩,⟨(R u121 Z2548 121),Z7190,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3808⟩,⟨⟨Z877,Z5321,Z877,Z877⟩,⟨Z1799,Z6410,Z1799,Z1799⟩,⟨(R u119 Z2761 119),(R Z7499 u116 116),(R u119 Z2761 119),(R u119 Z2761 119)⟩,(R Z4287 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4474,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,(R Z5375 u112 112),Z919,Z919⟩,⟨(R u108 Z1846 108),Z6713,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2945 57),(R Z7588 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z293,Z4946,Z293,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5529 u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2047,(R Z6846 u116 116),Z2047,Z2047⟩,Z3443⟩,⟨⟨Z484,(R Z5082 u84 84),Z484,Z484⟩,⟨(R Z1336 u94 94),Z5723,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),Z7048,(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩,Z3671⟩,⟨⟨Z683,Z5206,Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z5841 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z7232,Z2611,Z2611⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4563 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R (R Z5400 u112 112) u120 120),Z969,Z969⟩,⟨Z1905,Z6737,Z1905,Z1905⟩,⟨(R u57 Z3022 57),(R Z7676 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z4995 u112 112),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨Z1129,(R Z5567 u112 112),Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z6888,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3509⟩,⟨⟨Z535,(R (R Z5112 u84 84) u120 120),Z535,Z535⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5750 u120 120),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z2339,Z7087,Z2339,Z2339⟩,Z3722⟩,⟨⟨(R u71 Z733 71),(R Z5255 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,Z5990,Z1744,Z1744⟩,⟨Z2672,Z7308,Z2672,Z2672⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4655 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,(R Z5457 u112 112),Z986,Z986⟩,⟨(R (R Z1950 u46 46) u54 54),Z6764,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3318,(R Z7777 u95 95),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z366 71),(R Z5033 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1194,Z5661,Z1194,Z1194⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6911,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3566⟩,⟨⟨(R u12 Z563 12),(R Z5146 u84 84),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u96 Z1433 96),(R Z5780 u120 120),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u57 Z2509 57),(R Z7138 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3782⟩,⟨⟨(R u65 Z843 65),(R Z5294 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z6178,Z1763,Z1763⟩,⟨Z2690,(R Z7442 u116 116),Z2690,Z2690⟩,Z4254⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4910 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R Z5489 u112 112),Z1058,Z1058⟩,⟨Z1971,Z6807,Z1971,Z1971⟩,Z3378⟩,⟨⟨(R u65 Z430 65),(R Z5061 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),(R Z5689 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6977,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3610⟩,⟨⟨(R Z646 u69 69),(R (R (R Z5175 u84 84) u112 112) u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1579 u63 63),Z5809,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2560,(R Z7200 u116 116),Z2560,Z2560⟩,Z3833⟩,⟨⟨Z887,Z5328,Z887,Z887⟩,⟨Z1815,Z6450,Z1815,Z1815⟩,⟨(R u126 Z2807 126),Z7512,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4307⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32116 ok32116)
