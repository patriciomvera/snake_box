import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s36817 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 90117) (lf 90117)) (node (lf 6375858207) (lf 16107601972) (lf 6375858207) (lf 6375858207)) (node (lf 680003) (lf 1130514569895690302) (lf 680003) (lf 680003)) (node (lf 1603338648727339076) (lf 7010510428015306260502) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 614411) (lf 327691) (lf 614411) (lf 614411)) (node (lf 10847144912193109426215) (lf 131953878417466) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 57729259970569) (lf 738665111048454152) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927727) (lf 828750298272432160) (lf 7449927727) (lf 7449927727))) (node (node (lf 10134659219) (lf 900805692213231644) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 123159932878938) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 666609716033650700) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 828753596270444582) (lf 3162371) (lf 3162371))) (node (node (lf 32437673631771) (lf 14227767336) (lf 32437673631771) (lf 32437673631771)) (node (lf 101717107957927) (lf 1130493676758532122) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 675621313871790100) (lf 1794139) (lf 1794139)) (node (lf 3457321) (lf 1071957873766629432) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1138823) (lf 3342687) (lf 1138823) (lf 1138823)) (node (lf 158331889221648) (lf 1080966177364590646) (lf 158331889221648) (lf 158331889221648)) (node (lf 97926681079912863791333380) (lf 138004682096720) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062977070777794724) (lf 7453340372176197894166) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 7526974222789667537028) (lf 963870384875814966) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 57728185999399) (lf 16107798604) (lf 57728185999399) (lf 57728185999399)) (node (lf 99739700883462732043010058) (lf 855758700152176648) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507124990128) (lf 792723697592254500) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10182836931262867980292) (lf 112160655638556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030833297) (lf 137997836435464) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107586579) (lf 7231817308207136849932) (lf 6107586579) (lf 6107586579)) (node (lf 3293449) (lf 1044926379995037734) (lf 3293449) (lf 3293449))) (node (node (lf 120409073885339) (lf 1026937269984591912) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651826838) (lf 1130500274231050272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 720657309608706068) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473717) (lf 8781695125257353756746) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3457387) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 1008923976489680950) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 5903624711100845686792) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241481) (lf 720660608680460314) (lf 15638241481) (lf 15638241481))) (node (node (lf 1433739) (lf 14362402902) (lf 1433739) (lf 1433739)) (node (lf 58827831894059) (lf 128657491050586) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478226456714) (lf 828737104132898824) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1126035161941164210) (lf 855774095059959844) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 117110136283269) (lf 131956428996636) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388627) (lf 137998104870924) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522516036) (lf 738667310608580620) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227925) (lf 5906235434) (lf 3227925) (lf 3227925))) (node (node (lf 1279038238836817932) (lf 102266124582956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276699) (lf 1130534359360454692) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087583) (lf 7010555462912068419604) (lf 6376087583) (lf 6376087583)) (lf 3522875))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (node (lf 125906229436579) (lf 125356808634426) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 675614716265152520) (lf 1646665) (lf 1646665)) (node (lf 15906726117) (lf 855768597501820954) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957257) (lf 981894679258415176) (lf 5435957257) (lf 5435957257)) (node (lf 103915460010125) (lf 123158724919368) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097464516) (lf 1044909887320621064) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1900728) (lf 792724797103882278) (lf 1900728) (lf 1900728))) (node (node (lf 10134659209) (lf 123157382332456) (lf 10134659209) (lf 10134659209)) (node (lf 846777897163571364) (lf 137998642053140) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5839151127) (lf 7231952416195958210572) (lf 5839151127) (lf 5839151127)) (node (lf 3522845) (lf 1044931877553242160) (lf 3522845) (lf 3522845))) (node (node (lf 6936696433977169445004) (lf 1080992564972961836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228341791) (lf 16844980266) (lf 4228341791) (lf 4228341791)) (node (lf 123709958095008) (lf 8781695095570539806740) (lf 123709958095008) (lf 123709958095008)) (lf 3162443)))) (node (node (node (node (lf 155659) (lf 3227993) (lf 155659) (lf 155659)) (node (lf 14966595743) (lf 1026943872423198772) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 1130531062570352702) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 8191102048734865047574) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1155085) (lf 9060532264) (lf 1155085) (lf 1155085)) (node (lf 95668720124038) (lf 117661166649416) (lf 95668720124038) (lf 95668720124038)) (node (lf 57730333745161) (lf 747672307753074696) (lf 57730333745161) (lf 57730333745161)) (node (lf 131957436268750) (lf 882793493800976416) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10403111059) (lf 94568469331996) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 1080992568059969626) (lf 12819243183) (lf 12819243183)) (node (lf 130856783569098) (lf 8781316788803793485836) (lf 130856783569098) (lf 130856783569098)) (node (lf 3252619) (lf 8781478932684030279718) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 15301640232) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107859607) (lf 1130504671874973722) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558295504352788506) (lf 6789095454835348815892) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244331) (lf 104459510874174) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204363) (lf 3391845) (lf 1204363) (lf 1204363)) (node (lf 10805813393) (lf 117659958689846) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289283) (lf 1130534363923857512) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449927719) (lf 882787995705966614) (lf 7449927719) (lf 7449927719))) (node (node (lf 139275) (lf 12482723851) (lf 139275) (lf 139275)) (node (lf 57727649128485) (lf 125358553464916) (lf 57727649128485) (lf 57727649128485)) (node (lf 113813212455107) (lf 7010555456314998652936) (lf 113813212455107) (lf 113813212455107)) (node (lf 679987) (lf 1044925280483098660) (lf 679987) (lf 679987))) (node (node (lf 12147925139) (lf 15033663516) (lf 12147925139) (lf 12147925139)) (node (lf 131953275027600) (lf 1130514566271811592) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295916691) (lf 6051252709085342334988) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 8781695105466144456742) (lf 3244301) (lf 3244301))) (node (node (lf 6862900449933387776138) (lf 15033221160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 171527639580724) (lf 1130514567882424352) (lf 171527639580724) (lf 171527639580724)) (node (lf 14832853205) (lf 6493992585651732906004) (lf 14832853205) (lf 14832853205)) (node (lf 3408183) (lf 8781695136252470034526) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 55528088969251) (lf 123157516959798) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412670170696942895236) (lf 7010429355525432049672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076801099) (lf 8560027925209495666714) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695879) (lf 1835143) (lf 1695879) (lf 1695879)) (node (lf 90068884532267569981440010) (lf 15705309290) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 7453340364479616499720) (lf 44535388921925) (lf 44535388921925)) (node (lf 974903) (lf 8191237164420267802660) (lf 974903) (lf 974903))) (node (node (lf 1252047977422446610) (lf 1080992563899219996) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1482805) (lf 137998105182220) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 7010510422517748121612) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277079) (lf 828759094365454384) (lf 3277079) (lf 3277079))) (node (node (lf 103914654638235) (lf 117659287601196) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126003273486450842) (lf 1130507971215212582) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025162959) (lf 828743700665794580) (lf 123710025162959) (lf 123710025162959)) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 774704907143184412) (lf 40134926016521) (lf 40134926016521)) (node (lf 125906229436549) (lf 900822186901176378) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899512329) (lf 6051225685288554807304) (lf 4899512329) (lf 4899512329)) (node (lf 16175177933) (lf 6125057710773940551712) (lf 16175177933) (lf 16175177933))) (node (node (lf 9731940489) (lf 117656804704342) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 123158993354828) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854107422429315212) (lf 1071931485487562760) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056429) (lf 999890383049932838) (lf 2056429) (lf 2056429))) (node (node (lf 12416376969) (lf 954863182198259752) (lf 12416376969) (lf 12416376969)) (node (lf 846777897163456660) (lf 1130493676490096662) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 135254830145746) (lf 855760900383555596) (lf 135254830145746) (lf 135254830145746)) (node (lf 3277089) (lf 855785089639366712) (lf 3277089) (lf 3277089))) (node (node (lf 8117414155484147122316) (lf 8412535051706494795828) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911309487) (lf 138004682096682) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859683) (lf 8191048005539336503318) (lf 1859683) (lf 1859683)) (lf 3375437)))) (node (node (node (node (lf 548883) (lf 3440987) (lf 548883) (lf 548883)) (node (lf 12819095703) (lf 102266795671606) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 1130534361507938372) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 792716003158392854) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81000834017446539126980612) (lf 94567328956460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786663461) (lf 13422608456) (lf 26940786663461) (lf 26940786663461)) (node (lf 127556839309448) (lf 7231871349203642138632) (lf 127556839309448) (lf 127556839309448)) (node (lf 131957436039342) (lf 8781695102167609573408) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14161240211) (lf 98966515908636) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 1080992568731058276) (lf 16040583343) (lf 16040583343)) (node (lf 1513254010252492816) (lf 6493929530858903093260) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3318163) (lf 8191210143922015158310) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 918844280247222312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 137999044706330) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733439179) (lf 693635712381304852) (lf 121510733439179) (lf 121510733439179)) (node (lf 3457325) (lf 8781695118660283990078) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 12214648886) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 5903588682303826657288) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498665) (lf 8781695096670051434518) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647199) (lf 981886982677020730) (lf 647199) (lf 647199)) (node (lf 31339370061833) (lf 15034138710) (lf 31339370061833) (lf 31339370061833)) (node (lf 129206375243971) (lf 792708307113869320) (lf 129206375243971) (lf 129206375243971)) (node (lf 2023635) (lf 792723700276658212) (lf 2023635) (lf 2023635))) (node (node (lf 10537312389) (lf 16107405340) (lf 10537312389) (lf 10537312389)) (node (lf 3959857203) (lf 1130531058946473992) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 7010483400919983849484) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 1044931877552914474) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539877081226) (lf 98967589650476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515701) (lf 1130531060557086752) (lf 1515701) (lf 1515701)) (node (lf 15101305037) (lf 8191093040436098662420) (lf 15101305037) (lf 15101305037)) (lf 3211577))) (node (node (node (lf 11074084997) (lf 3424627) (lf 11074084997) (lf 11074084997)) (node (lf 55528894308389) (lf 131953609982006) (lf 55528894308389) (lf 55528894308389)) (node (lf 5839118409) (lf 5682272789415183171592) (lf 5839118409) (lf 5839118409)) (node (lf 13355938164155175485482) (lf 7453232287984164061210) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7600842271574581133446) (lf 1106022) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 24741897609229) (lf 16107995236) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495237412451287052) (lf 8781505937789120135176) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023639) (lf 999889283538616356) (lf 2023639) (lf 2023639))) (node (node (lf 10671546515) (lf 963864884028997672) (lf 10671546515) (lf 10671546515)) (node (lf 11363446580124630417428) (lf 1130488178797658132) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 117112082825364) (lf 76971719868428) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195163) (lf 855780692129726512) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186381) (lf 128654404042796) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107357) (lf 137999850078246) (lf 12685107357) (lf 12685107357)) (node (lf 1008928926708973774) (lf 882786896194338836) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3227973))) (node (node (node (lf 1188989886728896521) (lf 10469212171) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1026919682161262724) (lf 1008923976758116410) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047159881) (lf 720650712538939400) (lf 7047159881) (lf 7047159881)) (node (lf 15906480301) (lf 6789149504627947126816) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456905) (lf 15033524326) (lf 11879456905) (lf 11879456905)) (node (lf 1433647) (lf 1080992567120445516) (lf 1433647) (lf 1433647)) (node (lf 663631) (lf 6051198665889813790732) (lf 663631) (lf 663631)) (node (lf 1941693) (lf 7453277330577507614758) (lf 1941693) (lf 1941693))) (node (node (lf 12416458889) (lf 1053942375476805672) (lf 12416458889) (lf 12416458889)) (node (lf 31339772698647) (lf 1130504671606538262) (lf 31339772698647) (lf 31339772698647)) (node (lf 135254830145686) (lf 882782498684698636) (lf 135254830145686) (lf 135254830145686)) (node (lf 3309861) (lf 7453367412465659838520) (lf 3309861) (lf 3309861))) (node (node (lf 2214846487) (lf 112162266251316) (lf 2214846487) (lf 2214846487)) (node (lf 105015844192414) (lf 138000521166896) (lf 105015844192414) (lf 105015844192414)) (node (lf 106993846205060452603936802) (lf 738672805079711766) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3539277)))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 1138821) (lf 1138821)) (node (lf 1318945) (lf 8043618185729653817398) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 1130534361910591562) (lf 55530505183301) (lf 55530505183301)) (node (lf 1062977070778040516) (lf 828744800177422358) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 112710479093893) (lf 1026919680415924276) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339370061863) (lf 15034056780) (lf 31339370061863) (lf 31339370061863)) (node (lf 58829040083011) (lf 8560036922513145774088) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192074417) (lf 7453232293481722200100) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 29139004465157) (lf 102265050841116) (lf 29139004465157) (lf 29139004465157)) (node (lf 11215841098488869093392) (lf 1130488177992351752) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933395) (lf 6125012663782550487052) (lf 5704933395) (lf 5704933395)) (node (lf 3178761) (lf 882796792335859750) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897410068490) (lf 1026930672914726952) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 1130534358689366042) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245001371) (lf 720657307058569236) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326257) (lf 8781695121958818873412) (lf 3326257) (lf 3326257)))) (node (node (node (lf 872488965) (lf 3539303) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 1008918478931460150) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 630578719991365640) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282128667113555558440) (lf 6789122479731647971354) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1302673) (lf 13422878792) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678582308) (lf 16107880534) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 129207314768067) (lf 7010591485112017682440) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056371) (lf 828752496758816804) (lf 2056371) (lf 2056371))) (node (node (lf 14295408773) (lf 1008923974744850460) (lf 14295408773) (lf 14295408773)) (node (lf 12148170915) (lf 1130488178260787212) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369477) (lf 8560009903114404757516) (lf 48933972369477) (lf 48933972369477)) (node (lf 3293455) (lf 104459510726698) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 100067101294636) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 1130507971080994852) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832738461) (lf 747678907372978196) (lf 14832738461) (lf 14832738461)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 116560715481146) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1468220762757857346) (lf 6493929528659879837704) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 1126030764565946570) (lf 7010591495007622332442) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 3288473613) (lf 15704612970) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 1008918480139419720) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 909801896888844296) (lf 121509793849485) (lf 121509793849485)) (node (lf 2015464) (lf 1044925280483475492) (lf 2015464) (lf 2015464))) (node (node (lf 14429708439) (lf 131952938418216) (lf 14429708439) (lf 14429708439)) (node (lf 99517816152213) (lf 137998641741844) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401683) (lf 792710505600253964) (lf 5973401683) (lf 5973401683)) (node (lf 3375389) (lf 909823887121399856) (lf 3375389) (lf 3375389))) (node (node (lf 103914654638221) (lf 1026943871886327852) (lf 103914654638221) (lf 103914654638221)) (node (lf 851282596235411612) (lf 138001057775658) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1008928926440472734) (lf 81369766690836) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227975))) (node (node (node (lf 1138699) (lf 94567328481320) (lf 1138699) (lf 1138699)) (node (lf 56628540153895) (lf 8634058113476532584506) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874309) (lf 6493992579054663139336) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076833871) (lf 792721500716531744) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1543675923) (lf 774704900767809564) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 1026943874704900182) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 6789068428839538032652) (lf 6375989323) (lf 6375989323)) (node (lf 909375) (lf 8781442903887011250214) (lf 909375) (lf 909375))) (node (node (lf 101165137297544) (lf 123157785034792) (lf 101165137297544) (lf 101165137297544)) (node (lf 93696104730989123407855654) (lf 1130525562327777302) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 189121973370964) (lf 8781695091172493295628) (lf 189121973370964) (lf 189121973370964)) (node (lf 3260711) (lf 101160975990840) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 15033860148) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1130514569493037112) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 738672807629848598) (lf 15772442819) (lf 15772442819)) (lf 3260753))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 10805829787) (lf 1008916279773954100) (lf 10805829787) (lf 10805829787)) (node (lf 6644392003) (lf 138001460625470) (lf 6644392003) (lf 6644392003)) (node (lf 1603338648727339044) (lf 7453232285785140805654) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1155211) (lf 1138728) (lf 1155211) (lf 1155211)) (node (lf 10847144912193109418018) (lf 1080992565912485946) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333810761) (lf 738665111585325064) (lf 57730333810761) (lf 57730333810761)) (node (lf 13503516619794991923246) (lf 855771895499833376) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403094675) (lf 123155771621404) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 1053965472737607770) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 666609716570521612) (lf 14966972619) (lf 14966972619)) (node (lf 3187075) (lf 828753596807315494) (lf 3187075) (lf 3187075))) (node (node (lf 50029859676187) (lf 14362001448) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015777091751) (lf 1130494776270176282) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 6051225691885624573972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522857) (lf 882809985938522174) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 10805829789) (lf 109963377180726) (lf 10805829789) (lf 10805829789)) (node (lf 112713432342723) (lf 138003608223832) (lf 112713432342723) (lf 112713432342723)) (node (lf 7449944167) (lf 855766398478565398) (lf 7449944167) (lf 7449944167))) (node (node (lf 7527046280383705464964) (lf 100064887095350) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 57727112241161) (lf 117661971955796) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 74772159741960) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507124957360) (lf 855774093314965540) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10182981046450943836164) (lf 116558702215196) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97318457409680) (lf 1130500272620437512) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430150867) (lf 693631313797922828) (lf 14430150867) (lf 14430150867)) (node (lf 3326217) (lf 1071947978161913894) (lf 3326217) (lf 3326217))) (node (node (lf 120407194820755) (lf 981902372551442472) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653868811560468630) (lf 1130504672277626912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224362949183415074970) (lf 720657310145576980) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3506485) (lf 122052099637328) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3506539) (lf 2483134469) (lf 2483134469)) (node (lf 1017911383462019235) (lf 963870382661222454) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8412670172896167502018) (lf 6051198663690790535176) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175145161) (lf 8560009910810986151962) (lf 16175145161) (lf 16175145161))) (node (node (lf 1695883) (lf 14362001419) (lf 1695883) (lf 1695883)) (node (lf 90067113590792198824411146) (lf 16107913306) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 8560117987306438590472) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023543) (lf 8560145024297365651492) (lf 2023543) (lf 2023543))) (node (node (lf 7822230220957683957892) (lf 1080989265364287516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 1130500272888872972) (lf 12550824099) (lf 12550824099)) (node (lf 1531272257522515988) (lf 8191093036038052151308) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162391) (lf 7010591507102250238000) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305586188) (lf 109962706092076) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1126004373065261234) (lf 137999849701414) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12913148743045081579550) (lf 792714903646765076) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244351))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 99517413499013) (lf 12483084346) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416069) (lf 675614716802023432) (lf 5436416069) (lf 5436416069)) (node (lf 15906726093) (lf 8191210137324945391642) (lf 15906726093) (lf 15906726093))) (node (node (lf 3288604689) (lf 123158725222472) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 1053965471529648200) (lf 130303739076749) (lf 130303739076749)) (node (lf 990904631520952460) (lf 1071931485487497224) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056427) (lf 828753594659717158) (lf 2056427) (lf 2056427))) (node (node (lf 12416376981) (lf 131953475354664) (lf 12416376981) (lf 12416376981)) (node (lf 846777897163571348) (lf 1130534358286712852) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6376054807) (lf 7453313345080875483148) (lf 6376054807) (lf 6376054807)) (node (lf 3178785) (lf 1071953475720118320) (lf 3178785) (lf 3178785))) (node (node (lf 8117288054694580748428) (lf 6863008549512073887796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4228309039) (lf 16845045802) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095008) (lf 6125012669280108625942) (lf 123709958095008) (lf 123709958095008)) (lf 3195211)))) (node (node (node (node (lf 286731) (lf 3277145) (lf 286731) (lf 286731)) (node (lf 10671579287) (lf 123157382742068) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1130534361105285182) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425541) (lf 792716001010860054) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 42334217805837) (lf 9328967720) (lf 42334217805837) (lf 42334217805837)) (node (lf 100066766635142) (lf 119860189937736) (lf 100066766635142) (lf 100066766635142)) (node (lf 128106595131529) (lf 6494001586253917896712) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957436268718) (lf 87966836457504) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 12013723795) (lf 8412490002516081475612) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 125359358787684) (lf 16040468655) (lf 16040468655)) (node (lf 12396576851988690042896) (lf 6051207673089068548108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260675) (lf 7453340380972290916390) (lf 3260675) (lf 3260675))) (node (node (lf 50029859659795) (lf 835624) (lf 50029859659795) (lf 50029859659795)) (node (lf 135802102669479) (lf 1130507970409906202) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287405265141786) (lf 7010456383720266088468) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260715) (lf 999903577189843006) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335435) (lf 3424613) (lf 1335435) (lf 1335435)) (node (lf 15100813469) (lf 119858981978166) (lf 15100813469) (lf 15100813469)) (node (lf 125907840311491) (lf 5460866824533992112136) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 882787996242837526) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 253969) (lf 12483387450) (lf 253969) (lf 253969)) (node (lf 31338833158153) (lf 14227914836) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416455883) (lf 7231916385199915925512) (lf 120410416455883) (lf 120410416455883)) (node (lf 1666396739890462770) (lf 6789194542823244169252) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14295408787) (lf 125354795368476) (lf 14295408787) (lf 14295408787)) (node (lf 131953275011216) (lf 137997836746760) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698602707) (lf 6125039685380314759180) (lf 14698602707) (lf 14698602707)) (node (lf 3260685) (lf 828759092217905194) (lf 3260685) (lf 3260685))) (node (node (lf 8043492070650799079562) (lf 16106962984) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1405154423445291048) (lf 137999447359520) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14832853197) (lf 7010501419716539875348) (lf 14832853197) (lf 14832853197)) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 8634103147273783115830) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 666607517010395144) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076604459) (lf 747682203357724698) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 1835019) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 1966304) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 855758701360300040) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798679) (lf 8781532974780047196196) (lf 7986798679) (lf 7986798679))) (node (node (lf 1252047979033059346) (lf 819749693805658152) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 31339638464533) (lf 1130525561656688652) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 747674509326467084) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293463) (lf 8560118009296671146032) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682651) (lf 15033794604) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004372998078618) (lf 1130511269750145062) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025162911) (lf 7231979442191768993812) (lf 123710025162911) (lf 123710025162911)) (lf 3547567))) (node (node (node (lf 1188972292932182020) (lf 810733704162213916) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 810742502000967812) (lf 8633977048683239768122) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5973352521) (lf 7010456377123196321800) (lf 5973352521) (lf 5973352521)) (node (lf 16175177901) (lf 738678305187987488) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 123159933182042) (lf 10805715085) (lf 10805715085)) (node (lf 1062952877965025420) (lf 1053965471798083660) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1062970472097415308) (lf 5534689831825006821388) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056413) (lf 6789194543922755797030) (lf 2056413) (lf 2056413))) (node (node (lf 10805747849) (lf 981884780365135912) (lf 10805747849) (lf 10805747849)) (node (lf 1499191) (lf 1130494776001740822) (lf 1499191) (lf 1499191)) (node (lf 122060220809366) (lf 855760900920426508) (lf 122060220809366) (lf 122060220809366)) (node (lf 3326241) (lf 855785090176237624) (lf 3326241) (lf 3326241))) (node (node (lf 8117414157133615890572) (lf 1080963978207084596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105015911309471) (lf 1130507971886301232) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913040483) (lf 720658409120333846) (lf 6913040483) (lf 6913040483)) (lf 3440973)))) (node (node (node (node (lf 548899) (lf 3473755) (lf 548899) (lf 548899)) (node (lf 14966579351) (lf 7379535399074901999670) (lf 14966579351) (lf 14966579351)) (node (lf 42336097181763) (lf 138002265931850) (lf 42336097181763) (lf 42336097181763)) (node (lf 130307766132901) (lf 792716003695263766) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 112709673787525) (lf 131952939196460) (lf 112709673787525) (lf 112709673787525)) (node (lf 31338833174565) (lf 128656283091016) (lf 31338833174565) (lf 31338833174565)) (node (lf 15570903176) (lf 7453232278088559411208) (lf 15570903176) (lf 15570903176)) (node (lf 131407344681134) (lf 6494001601647080685604) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 7748434236364146507923) (lf 8412526031313100505116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176731410598) (lf 1130480481410842632) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1728595) (lf 675616915288408076) (lf 1728595) (lf 1728595)) (node (lf 3326211) (lf 8560145025396877279270) (lf 3326211) (lf 3326211))) (node (node (lf 85232590831888008332066826) (lf 954873077803057192) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 137999044771866) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733373595) (lf 8559982885914686996500) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178801) (lf 107758045757508) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3359079) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 128655075131446) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 6051162634893771505672) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273269289) (lf 6051252716781923729434) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 9961593105864873607178) (lf 102263910350906) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 57728186064937) (lf 125358687682646) (lf 57728186064937) (lf 57728186064937)) (node (lf 129207314784459) (lf 8191147077034557440008) (lf 129207314784459) (lf 129207314784459)) (node (lf 2023603) (lf 8191147092427720228900) (lf 2023603) (lf 2023603))) (node (node (lf 12147990677) (lf 7822320292945868685340) (lf 12147990677) (lf 12147990677)) (node (lf 3959873587) (lf 1130534357481406472) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 7231844329804901122060) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 855785088431357994) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 7379508371979579588652) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 1130534359092019232) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 8560027921910960783380) (lf 15101304989) (lf 15101304989)) (lf 3227961))) (node (node (node (lf 13221568645) (lf 3506547) (lf 13221568645) (lf 13221568645)) (node (lf 55528088969221) (lf 1080992565644050486) (lf 55528088969221) (lf 55528088969221)) (node (lf 6912860233) (lf 6051207670890045292552) (lf 6912860233) (lf 6912860233)) (node (lf 131407411962059) (lf 747682205907861530) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187857) (lf 835595) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 15704342630) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 882780299124572168) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023607) (lf 1044925280483409956) (lf 2023607) (lf 2023607))) (node (node (lf 12282159251) (lf 123156845396008) (lf 12282159251) (lf 12282159251)) (node (lf 1387137825643986964) (lf 1130491477332590612) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 990909030104334484) (lf 1044912086343565324) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244315) (lf 8560145030894435418160) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 16107536428) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058221) (lf 1130525563401519142) (lf 12685058221) (lf 12685058221)) (node (lf 8265145767599913156766) (lf 882786896731209748) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3342661))) (node (node (node (lf 13490004101) (lf 10470121500) (lf 13490004101) (lf 13490004101)) (node (lf 8412526040113556504708) (lf 1008926175781404730) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286921) (lf 720650713075810312) (lf 5973286921) (lf 5973286921)) (node (lf 8855504637150434525356) (lf 7010510433512864399392) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11879587985) (lf 125353654534244) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 1008926177660452950) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 6124985642184786214924) (lf 6376005711) (lf 6376005711)) (node (lf 1810621) (lf 792724799251415078) (lf 1810621) (lf 1810621))) (node (node (lf 828750302433935496) (lf 12482723880) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 34638307680295) (lf 1130507970141470742) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568553951382) (lf 8781532961585907662860) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162407) (lf 882806687403638840) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 116560312827956) (lf 4228128799) (lf 4228128799)) (node (lf 105015844126878) (lf 1130525564072607792) (lf 105015844126878) (lf 105015844126878)) (node (lf 15772459235) (lf 6493992586751244533782) (lf 15772459235) (lf 15772459235)) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (node (lf 1297054836638056464) (lf 1008908583326662710) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 55531042054213) (lf 16845045840) (lf 55531042054213) (lf 55531042054213)) (node (lf 1062977070778040484) (lf 828744800714293270) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 112711552835717) (lf 98965375467572) (lf 112711552835717) (lf 112711552835717)) (node (lf 26940786663433) (lf 125358016593996) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979623499) (lf 8781397851398063046664) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507057856689) (lf 747687703466000420) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46731190509573) (lf 7527109337371195686940) (lf 46731190509573) (lf 46731190509573)) (node (lf 1369121227842879504) (lf 1130491476527284232) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107619411) (lf 693631311247785996) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 8781559997477323096102) (lf 3211529) (lf 3211529))) (node (node (lf 120407194837147) (lf 1053952271081603112) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925158) (lf 1130493677161185312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 6789122476433113088020) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375413) (lf 111056580640842) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 12013838499) (lf 1080976072969388086) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 630578720528236552) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621353597059530792) (lf 7010483408616565243930) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1433745) (lf 13690830859) (lf 1433745) (lf 1433745)) (node (lf 89464347826474012186542088) (lf 15034171482) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8634058124478226456770) (lf 7231952413996934955016) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1859795) (lf 828752497295687716) (lf 1859795) (lf 1859795))) (node (node (lf 14295670933) (lf 1080981568782778396) (lf 14295670933) (lf 14295670933)) (node (lf 12148170899) (lf 1130491476795719692) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369429) (lf 6125057699778824273932) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326223) (lf 1071961172301299754) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 1008906383632285740) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414162721943142426) (lf 137999715794980) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8265136760400524181660) (lf 747678907909849108) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3440955))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414891845003001860) (lf 117660227125306) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1468229558850879554) (lf 6789077433839769534472) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 1126029664987136202) (lf 828746999200677914) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 5435957261) (lf 1966215) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577765) (lf 1008923977697640520) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 909801897425715208) (lf 130305886871693) (lf 130305886871693)) (node (lf 16510681272) (lf 1071946878650351652) (lf 16510681272) (lf 16510681272))) (node (node (lf 14429905047) (lf 819754091852234792) (lf 14429905047) (lf 14429905047)) (node (lf 103916265447589) (lf 1130500273425743892) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376071255) (lf 792710506137124876) (lf 6376071255) (lf 6376071255)) (node (lf 3440925) (lf 96762929479728) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682637) (lf 123156845871148) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 138001460477994) (lf 1564735) (lf 1564735)) (node (lf 1004422578034032798) (lf 999880487445594132) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3260743))) (node (node (node (lf 106507) (lf 98965375057960) (lf 106507) (lf 106507)) (node (lf 10846928735012546469922) (lf 1080983769819332666) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 44535120437257) (lf 6789140484234552836104) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833839) (lf 792721501253402656) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812111379) (lf 810733698323644444) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 123159664443478) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 7010429357724455305228) (lf 7449731147) (lf 7449731147)) (node (lf 778303) (lf 7010591501604692099110) (lf 778303) (lf 778303))) (node (node (lf 101165808402568) (lf 1053944574500093992) (lf 101165808402568) (lf 101165808402568)) (node (lf 93696104730989123407855638) (lf 1130531059885998102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549287205854937160) (lf 6051207677487115059220) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3309863) (lf 999900278654894136) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 125356405981236) (lf 6375596059) (lf 6375596059)) (node (lf 565315) (lf 138001057972280) (lf 565315) (lf 565315)) (node (lf 15772442787) (lf 738672808166719510) (lf 15772442787) (lf 15772442787)) (lf 3293521))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 286725) (lf 286725)) (node (lf 10805829783) (lf 1008918478797242420) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 138001460691006) (lf 13624713411) (lf 13624713411)) (node (lf 13134550210374361710628) (lf 747680006884605974) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1269899) (lf 117656804573224) (lf 1269899) (lf 1269899)) (node (lf 100617059360931) (lf 112163608428616) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933703852041) (lf 8191093033839028895752) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192090831) (lf 855771896036704288) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 1026906483658653724) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 1053962166686498906) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 8191020978444014092300) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 8191183122324250886182) (lf 3195139) (lf 3195139))) (node (node (lf 32437539397651) (lf 14630469672) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015777091735) (lf 137999044395034) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558297154224275530) (lf 6125012668180596998164) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 882809986475393086) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 123705863954589) (lf 112162400469046) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853827) (lf 1130531064717836382) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 8191210135125922136086) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046286980976582794) (lf 1053942377691824182) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339370061861) (lf 119860995244116) (lf 31339370061861) (lf 31339370061861)) (node (lf 99740291233317385855918090) (lf 74772696612872) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132506990739632) (lf 90165322530852) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10182981059645083369476) (lf 117658213859356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 131953275027628) (lf 1130504670667014152) (lf 131953275027628) (lf 131953275027628)) (node (lf 14698586323) (lf 693631314334793740) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 1044926379995103270) (lf 3178765) (lf 3178765))) (node (node (lf 120409073901723) (lf 123159664312360) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 1130507970812559392) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 8560009907512451268628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522869) (lf 127550328864848) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 8634040096878999814198) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 6124985639985762959368) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131957033566408) (lf 6125057707475405668378) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1302663) (lf 14630469643) (lf 1302663) (lf 1302663)) (node (lf 90068884478223274941366282) (lf 15302656100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 8781478916191355863048) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974951) (lf 7453367401470543560740) (lf 974951) (lf 974951))) (node (node (lf 1237015) (lf 1053928081826037788) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 1130507969470382092) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 8560027917512914272268) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211543) (lf 7453313364872084783152) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397525) (lf 112161729380396) (lf 88521223397525) (lf 88521223397525)) (node (lf 9224227824150620029082) (lf 1130500274633703462) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195735) (lf 792714904183635988) (lf 123710025195735) (lf 123710025195735)) (lf 3277119))) (node (node (node (lf 1368199) (lf 85770966990876) (lf 1368199) (lf 1368199)) (node (lf 125906229502117) (lf 128655343566906) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 8781325793804024987656) (lf 5973286981) (lf 5973286981)) (node (lf 15906726061) (lf 8781505947684724785178) (lf 15906726061) (lf 15906726061))) (node (node (lf 5436088337) (lf 981902375839809622) (lf 5436088337) (lf 5436088337)) (node (lf 846773498580074636) (lf 1008923977966075980) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1062962225558880396) (lf 999873890375893000) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056411) (lf 909818389160345638) (lf 2056411) (lf 2056411))) (node (node (lf 10805764233) (lf 12214255656) (lf 10805764233) (lf 10805764233)) (node (lf 828761849185206420) (lf 1130488178931875862) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122609976631447) (lf 828739302619283468) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211553) (lf 7231979461982978293816) (lf 3211553) (lf 3211553))) (node (node (lf 8117414157133615939732) (lf 100067638165556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228309023) (lf 138003608223786) (lf 4228309023) (lf 4228309023)) (node (lf 15101313184) (lf 6789095455934860443670) (lf 15101313184) (lf 15101313184)) (lf 3244363)))) (node (node (node (node (lf 548875) (lf 3342681) (lf 548875) (lf 548875)) (node (lf 12819095707) (lf 1080989266974900276) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 138001863278660) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425509) (lf 6789194535126662774806) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 80999653353768227677749252) (lf 11543085067) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100067236438150) (lf 15034024008) (lf 100067236438150) (lf 100067236438150)) (node (lf 15570903236) (lf 6789149491433807593480) (lf 15570903236) (lf 15570903236)) (node (lf 1080995317913600174) (lf 1044923081460219936) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14161207443) (lf 774704904660156444) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 1053967672163516516) (lf 12819226791) (lf 12819226791)) (node (lf 12396576851988690042896) (lf 6124994649384040972300) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3285391) (lf 855775194034716710) (lf 3285391) (lf 3285391))) (node (node (lf 50031738740763) (lf 15704342568) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841239) (lf 1130511268944838682) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350219) (lf 7231817312605183361044) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309867) (lf 1044939574134636606) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3457381) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 15033876534) (lf 15100813457) (lf 15100813457)) (node (lf 125908377182403) (lf 5534653800828964536328) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 82469278318614) (lf 1908841) (lf 1908841))) (node (node (lf 647185) (lf 918836587893719098) (lf 647185) (lf 647185)) (node (lf 57728185999397) (lf 16107864148) (lf 57728185999397) (lf 57728185999397)) (node (lf 129206509478091) (lf 7453277314084833198088) (lf 129206509478091) (lf 129206509478091)) (node (lf 2056439) (lf 7010555471708161441828) (lf 2056439) (lf 2056439))) (node (node (lf 99516339626131) (lf 10469818396) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 137997836812296) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 720652909012058124) (lf 14430134467) (lf 14430134467)) (node (lf 3293453) (lf 855780690384781354) (lf 3293453) (lf 3293453))) (node (node (lf 8043618172539944263818) (lf 131957099675688) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416639157) (lf 137999447425056) (lf 12416639157) (lf 12416639157)) (node (lf 14832853149) (lf 738671708118220820) (lf 14832853149) (lf 14832853149)) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 55528357437477) (lf 1080989267109118006) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167501956) (lf 666607517547266056) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 58830516477995) (lf 6789149501329412243482) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695903) (lf 15301640203) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 15301656676) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 855758701897170952) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 8191264186018032074788) (lf 7986798647) (lf 7986798647))) (node (node (lf 1252047979033116695) (lf 11543085096) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1387139475112869924) (lf 1130534357749841932) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 120960574963908) (lf 747674509863337996) (lf 120960574963908) (lf 120960574963908)) (node (lf 3326231) (lf 8781478938181588418608) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 125355869110316) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107381) (lf 1130514568285077542) (lf 12685107381) (lf 12685107381)) (node (lf 122610245099727) (lf 855765298430066708) (lf 122610245099727) (lf 122610245099727)) (lf 3178821))) (node (node (node (lf 1188989885118226436) (lf 819740903416971292) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1026919682631049378) (lf 8043699252721969889338) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7047094345) (lf 693629114774667272) (lf 7047094345) (lf 7047094345)) (node (lf 15906676941) (lf 738678305724858400) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 119855827959898) (lf 11879456909) (lf 11879456909)) (node (lf 1062952877763625100) (lf 8634103159368411021388) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695823) (lf 5682263784414951669772) (lf 1695823) (lf 1695823)) (node (lf 2056381) (lf 7010555472807673069606) (lf 2056381) (lf 2056381))) (node (node (lf 12416458901) (lf 123157516566568) (lf 12416458901) (lf 12416458901)) (node (lf 34638441930791) (lf 137998775959574) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568553951382) (lf 8560145011103226118156) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195173) (lf 8191210153817619808312) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 102266661453876) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 1130514568956166192) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181475939) (lf 720658409657204758) (lf 7181475939) (lf 7181475939)) (lf 3457357)))) (node (node (node (node (lf 9518817198302440800260) (lf 3490139) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 14966841503) (lf 7527109351664846848054) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021443) (lf 138002265997386) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108474179749) (lf 7010591492808599076886) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112710479126669) (lf 12080021515) (lf 112710479126669) (lf 112710479126669)) (node (lf 22542605918217) (lf 16107765832) (lf 22542605918217) (lf 22542605918217)) (node (lf 127556839309448) (lf 747672310303211528) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507192107241) (lf 6789149506826970382372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 100066027552796) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 1130484879457419272) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 675616915825278988) (lf 5839167571) (lf 5839167571)) (node (lf 3350935) (lf 8781505954281794551846) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897477251082) (lf 981894675969933352) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135802505322647) (lf 1130525562596212762) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066955) (lf 6051252713483388846100) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244337) (lf 1044942872669454404) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3408231) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 16107618358) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 630578717441228808) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139051561) (lf 6125039693076896153626) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1187979) (lf 1053944576715079738) (lf 1187979) (lf 1187979)) (node (lf 57727649128457) (lf 14362132566) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410416439491) (lf 8560081958509419560968) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056419) (lf 8560081973902582349860) (lf 2056419) (lf 2056419))) (node (node (lf 14295474325) (lf 8633995046589074866204) (lf 14295474325) (lf 14295474325)) (node (lf 12282405043) (lf 1130484879725854732) (lf 12282405043) (lf 12282405043)) (node (lf 8043744303020015894674) (lf 720652911562194956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244303) (lf 101160438923306) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 1008905284120641580) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 1130494776941264932) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 6494001592850987663380) (lf 14832804045) (lf 14832804045)) (lf 3277113))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 55528894341157) (lf 109963645616186) (lf 55528894341157) (lf 55528894341157)) (node (lf 6912925769) (lf 6124994647185017716744) (lf 6912925769) (lf 6912925769)) (node (lf 9224444023324234498250) (lf 747682206444732442) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1140957193) (lf 1138790) (lf 1140957193) (lf 1140957193)) (node (lf 1351104630041640972) (lf 1966182) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886871749) (lf 882780299661443080) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577650871) (lf 1071946878650286116) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 94564845453352) (lf 14429642899) (lf 14429642899)) (node (lf 1387139475112755220) (lf 1130493676355878932) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 120960574849172) (lf 6789194529629104635916) (lf 120960574849172) (lf 120960574849172)) (node (lf 3277083) (lf 882802289357127728) (lf 3277083) (lf 3277083))) (node (node (lf 88521223348365) (lf 1008918478260371500) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058205) (lf 1130534359494672422) (lf 12685058205) (lf 12685058205)) (node (lf 1008928926708973726) (lf 8191237155624174780436) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3162439))) (node (node (node (lf 13490069641) (lf 1026906486276390940) (lf 13490069641) (lf 13490069641)) (node (lf 1026919682631049348) (lf 8412697184591615311930) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7047028745) (lf 6125057697579801018376) (lf 7047028745) (lf 7047028745)) (node (lf 1957999) (lf 747685504442744864) (lf 1957999) (lf 1957999))) (node (node (lf 792721505079361672) (lf 128652189450342) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3288719399) (lf 981902373356781654) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 666609713483513868) (lf 7449747535) (lf 7449747535)) (node (lf 137454792966332) (lf 792724799788285990) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 87970997764232) (lf 963872580610506792) (lf 87970997764232) (lf 87970997764232)) (node (lf 34638307581975) (lf 1130514567211335702) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 76971720179724) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211559) (lf 882806687940509752) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 117659824472116) (lf 6375612447) (lf 6375612447)) (node (lf 105015575691422) (lf 1130534360165761072) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789635) (lf 6789140491931134230550) (lf 15369789635) (lf 15369789635)) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 1297054836638056464) (lf 837769593094619190) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 55531042086981) (lf 138003608223824) (lf 55531042086981) (lf 55531042086981)) (node (lf 1044961022799544484) (lf 8191183113528157863958) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 112711552966797) (lf 12214255627) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727649128487) (lf 13691043916) (lf 57727649128487) (lf 57727649128487)) (node (lf 58829979639883) (lf 792708304429465608) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507124990184) (lf 747687704002871332) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46732801187861) (lf 8043618171436002656284) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369121227842846736) (lf 1130493675550572552) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 5839151171) (lf 6789095450437302304780) (lf 5839151171) (lf 5839151171)) (node (lf 3227913) (lf 91265371340838) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 954875276826345512) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651925142) (lf 1130494776672829472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 7010483405318030360596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391797) (lf 999910174259544138) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3359083) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 954863183406465078) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 5534689829625983565832) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175145189) (lf 7231844337501482516506) (lf 16175145189) (lf 16175145189))) (node (node (lf 1695889) (lf 14227767307) (lf 1695889) (lf 1695889)) (node (lf 89464347826477860678582280) (lf 125358956118106) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8043708269824413548682) (lf 7453313342881852227592) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 8781478931584518651940) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626117) (lf 8634058096983858167836) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550856883) (lf 1130493675819008012) (lf 12550856883) (lf 12550856883)) (node (lf 46734814781461) (lf 7010501415318493364236) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178773) (lf 107758045659178) (lf 3178773) (lf 3178773))) (node (node (lf 1279039888305635348) (lf 8412535047308448284716) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105016045559963) (lf 1130525563267301412) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 8560036929110215540756) (lf 1826911) (lf 1826911)) (lf 3473723))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499043) (lf 119859250413626) (lf 99517413499043) (lf 99517413499043)) (node (lf 1468229559387799624) (lf 7010438362724686807048) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 1126030764498763978) (lf 8191183115727181119514) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 2214731785) (lf 1966091) (lf 2214731785) (lf 2214731785)) (node (lf 103915728511117) (lf 8412679177889687191624) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 74772696924168) (lf 121509793800333) (lf 121509793800333)) (node (lf 2015416) (lf 8560289139485441769508) (lf 2015416) (lf 2015416))) (node (node (lf 7896026205551422750854) (lf 12080021544) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973625493) (lf 1130507970007253012) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 8560081960708442816524) (lf 52232775720983) (lf 52232775720983)) (node (lf 3473693) (lf 999895880608383024) (lf 3473693) (lf 3473693))) (node (node (lf 103914386137229) (lf 1080989266438029356) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341815) (lf 138001863180330) (lf 4228341815) (lf 4228341815)) (node (lf 123710025212065) (lf 1044916484390387732) (lf 123710025212065) (lf 123710025212065)) (lf 3293511))) (node (node (node (lf 221195) (lf 100064886702120) (lf 221195) (lf 221195)) (node (lf 10847144907794660253730) (lf 1080989267377553466) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 57730333745221) (lf 7010501413119470108680) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960527) (lf 7010591498306157215776) (lf 7449960527) (lf 7449960527))) (node (node (lf 1812127763) (lf 819740897712603164) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 131956429471830) (lf 4228243499) (lf 4228243499)) (node (lf 778319) (lf 7231790286609372577804) (lf 778319) (lf 778319)) (node (lf 7449862207) (lf 7231952430489609371686) (lf 7449862207) (lf 7449862207))) (node (node (lf 101165808386184) (lf 13422362664) (lf 101165808386184) (lf 101165808386184)) (node (lf 93696104703966975552176150) (lf 1130534358420930582) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 189121973370952) (lf 7010438369321756573716) (lf 189121973370952) (lf 189121973370952)) (node (lf 3326247) (lf 1044936275599687736) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 12080431156) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 1130534360702631992) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 6494001593950499291158) (lf 1876069) (lf 1876069)) (lf 3342673))))) (node (node (node (node (node (lf 548869) (lf 3178841) (lf 548869) (lf 548869)) (node (lf 12819112095) (lf 1008923976355463220) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 1130525565012131902) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 747680007421476886) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1663115) (lf 125353654517800) (lf 1663115) (lf 1663115)) (node (lf 819750800901554310) (lf 116561655005256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874249) (lf 8560027915313891016712) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192090799) (lf 882793493264105504) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 6641602571436743295004) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 131956025901146) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 8559955859918876213260) (lf 16040845519) (lf 16040845519)) (node (lf 3227907) (lf 8560118003799113007142) (lf 3227907) (lf 3227907))) (node (node (lf 50029725442067) (lf 1835048) (lf 50029725442067) (lf 50029725442067)) (node (lf 135802505339063) (lf 1130500273828397082) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224275482) (lf 693635709294297108) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 909831584239665214) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (node (lf 15100813471) (lf 116560447045686) (lf 15100813471) (lf 15100813471)) (node (lf 125907571876035) (lf 1130534363252768862) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274535) (lf 8781505945485701529622) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980775231620) (lf 12483354682) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26940786647049) (lf 15034122324) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 6789194527430081380360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 90165859401764) (lf 811091) (lf 811091))) (node (node (lf 10537312403) (lf 119857237147676) (lf 10537312403) (lf 10537312403)) (node (lf 1080961229026328720) (lf 1130507969201946632) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916739) (lf 8559982881516640485388) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 1071947978161979430) (lf 3195149) (lf 3195149))) (node (node (lf 120409073868947) (lf 125359358771240) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813353) (lf 1130511269347491872) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305051) (lf 6125057704176870785044) (lf 15101305051) (lf 15101305051)) (node (lf 3359031) (lf 130849266401360) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (node (lf 29139809902627) (lf 1026943872557416502) (lf 29139809902627) (lf 29139809902627)) (node (lf 8412634141899923931268) (lf 6493920521460625080328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 738675006653104154) (lf 1925227) (lf 1925227))) (node (node (lf 1433735) (lf 14630871130) (lf 1433735) (lf 1433735)) (node (lf 90068884532267570048622602) (lf 1835110) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 7231979435594699227144) (lf 1679437) (lf 1679437)) (node (lf 974935) (lf 882795692824231972) (lf 974935) (lf 974935))) (node (node (lf 1252030385236402194) (lf 131951865151516) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 6863008549520194945170) (lf 1130514566540247052) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531272257522401300) (lf 6789149493632830849036) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227927) (lf 828759093828583472) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397517) (lf 116559775957036) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004373065261210) (lf 1130504672680280102) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 123710025195727) (lf 8560081965106489327636) (lf 123710025195727) (lf 123710025195727)) (lf 3309887))) (node (node (node (lf 1122313) (lf 85771235426332) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 16107651130) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047028805) (lf 5903651732698609958920) (lf 7047028805) (lf 7047028805)) (node (lf 16175177957) (lf 84668301574170) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 123159664312331) (lf 5436219409) (lf 5436219409)) (node (lf 1062952877965025444) (lf 1026943874033811532) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062970472097464460) (lf 1044909887320686600) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056379) (lf 91264834158630) (lf 2056379) (lf 2056379))) (node (node (lf 12416458903) (lf 918834384642424872) (lf 12416458903) (lf 12416458903)) (node (lf 846776247694688404) (lf 1130491477466808342) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804653068439) (lf 828739303156154380) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244321) (lf 7453340390867895566392) (lf 3244321) (lf 3244321))) (node (node (lf 8117414157133615939724) (lf 8043600170231632674868) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11732412989545260630046) (lf 138004279394346) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101296800) (lf 7010456384819777716246) (lf 15101296800) (lf 15101296800)) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 14966579355) (lf 131953475764276) (lf 14966579355) (lf 14966579355)) (node (lf 1017928978064244931) (lf 1130525565414785092) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 125909316706469) (lf 7010555464011580047382) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 1026915282369413164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 819750800901554310) (lf 125357748158536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490487432) (lf 7010510420318724866056) (lf 13490487432) (lf 13490487432)) (node (lf 1080995317913600174) (lf 1071944679627096096) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12013756563) (lf 1080958479038251036) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 131956696989796) (lf 16040452263) (lf 16040452263)) (node (lf 1513254010252525584) (lf 675616912738271244) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3293443) (lf 855775194571587622) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707987) (lf 1966120) (lf 50031738707987) (lf 50031738707987)) (node (lf 100617327796375) (lf 1130514567479771162) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350171) (lf 693635711844433940) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326251) (lf 1071961172301512766) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (node (lf 1008894837821505680) (lf 125356540198966) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747322053) (lf 5682227753418909384712) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273498697) (lf 1044917583902081046) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385055) (lf 981886982408585274) (lf 385055) (lf 385055)) (node (lf 57727112224777) (lf 119861129461846) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410282221763) (lf 792708306576998408) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 792723699739787300) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 128653330300956) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 1130525561388253192) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 6789122472035066576908) (lf 14430134419) (lf 14430134419)) (node (lf 3326221) (lf 96762929217578) (lf 3326221) (lf 3326221))) (node (node (lf 8043618171440365453450) (lf 6715425585324827770924) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515703) (lf 1130525562998865952) (lf 1515703) (lf 1515703)) (node (lf 15101305045) (lf 738671708655091732) (lf 15101305045) (lf 15101305045)) (lf 3178809))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (node (lf 29139809902597) (lf 1053942375477198902) (lf 29139809902597) (lf 29139809902597)) (node (lf 5302198339) (lf 8559955857719852957704) (lf 5302198339) (lf 5302198339)) (node (lf 1630363545429098570) (lf 7010510430214329516058) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695919) (lf 15301959780) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 128658162139236) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 8560145008904202862600) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 90165859713060) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044239291965458) (lf 900814488306286632) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1387139475112869908) (lf 1130485979774369812) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 120960574963860) (lf 8781397853597086302220) (lf 120960574963860) (lf 120960574963860)) (node (lf 3162395) (lf 7231979457584931782704) (lf 3162395) (lf 3162395))) (node (node (lf 121506572230805) (lf 11543560236) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107373) (lf 137999850012710) (lf 12685107373) (lf 12685107373)) (node (lf 122610245099679) (lf 855765298966937620) (lf 122610245099679) (lf 122610245099679)) (lf 3195205))) (node (node (node (lf 9740205152083120300036) (lf 10470088732) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1026915284114751620) (lf 8043744288718243676218) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416009) (lf 693629115311538184) (lf 5436416009) (lf 5436416009)) (node (lf 15906676909) (lf 8560027928508030550048) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715081) (lf 119856096395354) (lf 10805715081) (lf 10805715081)) (node (lf 8707709976289488437388) (lf 131955086377036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465227) (lf 5903624713299868942348) (lf 5436465227) (lf 5436465227)) (node (lf 1941725) (lf 7231916401692590342182) (lf 1941725) (lf 1941725))) (node (node (lf 12416360585) (lf 1026920777309929512) (lf 12416360585) (lf 12416360585)) (node (lf 34638441930775) (lf 1130500273559961622) (lf 34638441930775) (lf 34638441930775)) (node (lf 135254360342678) (lf 882782498147827724) (lf 135254360342678) (lf 135254360342678)) (node (lf 3227941) (lf 8781505964177399201848) (lf 3227941) (lf 3227941))) (node (node (lf 2214846491) (lf 109963242962996) (lf 2214846491) (lf 2214846491)) (node (lf 105015844192430) (lf 138000521101360) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181492323) (lf 6125057705276382412822) (lf 7181492323) (lf 7181492323)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 7896044233139708969014) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 1130525565817438282) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497435301) (lf 7453313350578433622038) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552868493) (lf 12080734260) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112241189) (lf 116561923440716) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 747672310840082440) (lf 1663051) (lf 1663051)) (node (lf 132507192107185) (lf 7010510435711887654948) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801122323) (lf 1008906382558543900) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215841098488869093392) (lf 1130485978969063432) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107603027) (lf 6051225687487578062860) (lf 6107603027) (lf 6107603027)) (node (lf 3547567) (lf 882796791798988838) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957988797898440714) (lf 123158724673576) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 135801968320663) (lf 1130531060154433562) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066907) (lf 6125039689778361270292) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309873) (lf 1044942872669519940) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 1008916279908171830) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 6493884492663606050824) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621353597059760200) (lf 720660605593452570) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1187975) (lf 131953878720570) (lf 1187975) (lf 1187975)) (node (lf 57728185999369) (lf 128657222615126) (lf 57728185999369) (lf 57728185999369)) (node (lf 129207314800843) (lf 8781442887394336833544) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056403) (lf 7010591500505180471332) (lf 2056403) (lf 2056403))) (node (node (lf 12147925125) (lf 1008922875233206300) (lf 12147925125) (lf 12147925125)) (node (lf 12550840499) (lf 1130485979237498892) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 720652912099065868) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 1071957873766367274) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 1080962878158569516) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629418) (lf 137999715483684) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832803997) (lf 6789149498030877360148) (lf 14832803997) (lf 14832803997)) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 112162668904506) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6912925763) (lf 675614713715015688) (lf 6912925763) (lf 6912925763)) (node (lf 1126030764565946594) (lf 8191102050933888303130) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 2214731789) (lf 15704342539) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511141) (lf 16108044394) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 8560172030501967134728) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577798329) (lf 999889283538681892) (lf 16577798329) (lf 16577798329))) (node (node (lf 12282224791) (lf 1053936877918584872) (lf 12282224791) (lf 12282224791)) (node (lf 101716973740197) (lf 1130494775867523092) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 7010555458514021908492) (lf 1761367) (lf 1761367)) (node (lf 3326235) (lf 882802289893998640) (lf 3326235) (lf 3326235))) (node (node (lf 103914654638229) (lf 981879283612598316) (lf 103914654638229) (lf 103914654638229)) (node (lf 12684992669) (lf 138000520839210) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 909808493958610964) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211591))) (node (node (node (lf 900799099506311300) (lf 85771235934236) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 30239321546787) (lf 981886980193992762) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933703852101) (lf 738665108498317320) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960551) (lf 747685504979615776) (lf 7449960551) (lf 7449960551))) (node (node (lf 1204243) (lf 131957099946090) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 8634058128869695373398) (lf 4228259887) (lf 4228259887)) (node (lf 647243) (lf 6493920523659648335884) (lf 647243) (lf 647243)) (node (lf 909407) (lf 8560081975002093977638) (lf 909407) (lf 909407))) (node (node (lf 101165808402580) (lf 981886979388424232) (lf 101165808402580) (lf 101165808402580)) (node (lf 65425170161703) (lf 137998776270870) (lf 65425170161703) (lf 65425170161703)) (node (lf 1549287205854937160) (lf 1071933684510818316) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3227943) (lf 909828285167910968) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 119858847760436) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 1130507972423172152) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 7010501420816051503126) (lf 15369789603) (lf 15369789603)) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 158331889238032) (lf 8633913996089433210934) (lf 158331889238032) (lf 158331889238032)) (node (lf 97926090784102505085681668) (lf 138004279394384) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062975421309026468) (lf 8781478923887937257494) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 6346382602072256233604) (lf 12214951990) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31338833174537) (lf 128656551526476) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829979607107) (lf 828737101985300488) (lf 58829979607107) (lf 58829979607107)) (node (lf 1085498367919587504) (lf 8560036937906308562980) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 46732801122309) (lf 109961632350236) (lf 46732801122309) (lf 46732801122309)) (node (lf 132503030849709) (lf 1130494775062216712) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586627) (lf 7010456379322219577356) (lf 6107586627) (lf 6107586627)) (node (lf 3260681) (lf 999890383050244134) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 1026932871938015272) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 137999447048224) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675162) (lf 7231844334202947633172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424565) (lf 1071967769371213898) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3441003) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 8043744286519220420662) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 5682263782215928414216) (lf 125907840311429) (lf 125907840311429)) (node (lf 132506789388489) (lf 720660608143589402) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1302667) (lf 14228217940) (lf 1302667) (lf 1302667)) (node (lf 58827831877675) (lf 14630568026) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634004080183119200394) (lf 828737103596027912) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1728691) (lf 855774094523088932) (lf 1728691) (lf 1728691))) (node (node (lf 117110136348821) (lf 123155772129308) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388643) (lf 1130494775330652172) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 738667310071709708) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195157) (lf 1071964470836232234) (lf 3195157) (lf 3195157))) (node (node (lf 1279039888305635340) (lf 1080963977670213676) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 103916399648923) (lf 1130531060825522212) (lf 103916399648923) (lf 103916399648923)) (node (lf 6376087639) (lf 81369229508628) (lf 6376087639) (lf 6376087639)) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 15033909306) (lf 125905692565667) (lf 125905692565667)) (node (lf 1468229559387799618) (lf 7453160220494521352200) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 16175177963) (lf 855768596964950042) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473609) (lf 1966219) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577741) (lf 1026943873765376072) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 999873890375827464) (lf 130305886822541) (lf 130305886822541)) (node (lf 16510681272) (lf 8781695104366632828964) (lf 16510681272) (lf 16510681272))) (node (node (lf 10805764245) (lf 900818886352863272) (lf 10805764245) (lf 10805764245)) (node (lf 103915996881045) (lf 1130514567077117972) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401623) (lf 7010591487311040937996) (lf 5973401623) (lf 5973401623)) (node (lf 3490077) (lf 1071953475720052784) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 131952938893356) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341807) (lf 138002265882666) (lf 4228341807) (lf 4228341807)) (node (lf 15101313244) (lf 1071938082557263892) (lf 15101313244) (lf 15101313244)) (lf 3342663))) (node (node (node (lf 352267) (lf 102263909990440) (lf 352267) (lf 352267)) (node (lf 10847144912192706764834) (lf 1053944574500454458) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 48933166948361) (lf 7231862342004387381256) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927759) (lf 828750297735561248) (lf 7449927759) (lf 7449927759))) (node (node (lf 5570224147) (lf 10469310492) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 1080989269256601686) (lf 7449468971) (lf 7449468971)) (node (lf 909391) (lf 7453151215494289850380) (lf 909391) (lf 909391)) (node (lf 1720439936224313406) (lf 7453313359374526644262) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 1269787) (lf 13690830888) (lf 1269787) (lf 1269787)) (node (lf 105015777091763) (lf 1130491477735243802) (lf 105015777091763) (lf 105015777091763)) (node (lf 189121973354568) (lf 675621313334919188) (lf 189121973354568) (lf 189121973354568)) (node (lf 3408169) (lf 1071957873766563896) (lf 3408169) (lf 3408169))) (node (node (lf 6375596055) (lf 128654940913716) (lf 6375596055) (lf 6375596055)) (node (lf 614467) (lf 1130511271360757822) (lf 614467) (lf 614467)) (node (lf 57731139018789) (lf 6789149499130388987926) (lf 57731139018789) (lf 57731139018789)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p36817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a409981aea2cb459435a86e90dc61b9c1f789ff17720944567861b0c7a2b5a8b4c6ad22cf0e9436e51658dc626328b1c739016545865c5827516e5457e198834ea2bb0cc41dc515b898a30028abc6e30dce455c5325159a09e2e128abc3dd0dc628ca8aac3310699454e08181b0a2a3080c84e4275841609d28a6c0850dca1b9c8a6514f810a1b94373803900762d145ae914d820607340d7514b86660f741dc50bf81d642fa39fc73f10b61c6a8a4cb850c962e3a8a3cb8305322e222eac5d5163117060c685c11729451607e911aa0cf2f9483390b183fe42c28a1c6e7042245061c283f6a27f03a487b5043817202fc821513d8dc61a4c276831aa14f0c443718237214e13b4349513b862241a289ccba903e22dd2886d10d16ca07bc5b3470d8e1a44da5a8c14701fa03e45a851378e6e1de4059867f050544d60718baaa2670b14843c0b3210e1e1a3c2c8590f0944c611b90a6a25f08dc3148282a25b18a4140512b90aa1dda894c14716d9449e06f80d9162544963b3912390aa1c7284dc29b213544660719119173944863258bcca23f06cc10d511d89ea2f3a88dc0b3219e053a88cc0df02e22c7a88bc6e50aae158c2ed8bd2a22b039c0595113869a404c1dc47b790be1eda888c40509d5443e07180df163544360f881f716fd1e763ce834ca21718a45e6510990b61c9a883c6291705441630190578d56415c413510380ae027a880d0f521ed43fe03f823721ce0b143ba90fd90b61e1a866d0cd0eed43ee39888590e4943e602c80a2a1ef020c026809ea1eb1bb4375816520e9431637686eb0e2b013402781e88e231f7c05987150e751c0e3b9877b0e061c4438c87dd21891c2638490f38e6a02ca878c0b30e621cd438187090e321f64862d0c500dd43be059845b0e6a43b642a87d8a1d71dec40f87dca1d3140c2ed50e7846e09f2872c3ff0ac6117a871c62908b5438637390a4a1bf42745d050dd8c960ffc2c184a684eb021413a506781ee03f48338b84a1b7158c0a650d980d6000c0a3431b863602ca86bc0fd2195435686780b2a197432c05950d390aa1d1a868c6e315ae19dc56a50cf8e8e433642a8734a1971c3439b431b8e720c6c3cbc7110f2d43268638b9503fe2d92863c1f703f62de2862c00708b5430e3258b74a18301f403f8b84a17f020c0ea9042a17b21643a150bb807a037485cc06b216f02cc824d0490e3142d607e8501216702cc39a87090e8e42c62b1814ea15f0c340328383050d42b64228754a15708341f95047a08e2eca854c7790e1b1c343a48146a14f0bd437380b30e6a1c241f7877706d609ea852c36b07dd428e143836b028d417682e8772a14305845b1509f83ee051a84ec1c720e1426e01d806aa13321643b9509790b61d4284ac6ed0dd20baa849c6e7206d424660c908f89de3082846c8590fa9422e27881fb211302cc39887030fe6142a843c85b0e65421639980b2a107081c840c6e720ff0c241f9507d8e061d8c10e507b80fe0bcc83cc0e320ed415682a8738a0ef086c05990490ec541d60b081e4a0e70c341f950718dce1b94837c0850359411682281b701062d32836c0b9064541ae373820707e541a637383f2a0cf08348175065800601aa831c749108a1de2830c14700d6417e3a1905d90b21c6282dc76520b3216c39f47af81661cc438187af0751415e42f884c9fbf021c7ef505584f6414e388877aa09b1dec05987110e7109d637386e5209909b6136801d04e94146042904ca09f08dc13d504d821206c2825c31701661e4c824c8590e61411e0728c20a08b06cc0da81b716c62d34821c055013d410681c8bc0a07f1b9c81ec0b901760fda81dc065061a40e611c8286a0671b9c81983eea06f02e405d83f2a06b11bc61050338d5a3ec2818c01f006609aa817c6e70dca40b604281b087e31b9c1f7c3f101960fba815c6e70dc60c4434980cd07e540a621787ad8b6a153238bc7170f59404e80987b6a04f08fc12086c0a04b21743ce5023819e1762810cfe10069407e1e8813320391e9e42f87a6a03b0cdc80dc3b106c54066321869ca02f148c80ac5b7026a153a809c85f0f35404619b813b06c5403e28b8542a01b0cbc13c837890a32144355500b8eb6200642b8800901f203c42f8758a013161c1dc881510461efa803c85f101d40160798322a007190c36c43c78dce0f1a3cfc8570f3d400634c86d89fff16d4336843b09c1148628b8521083e00543e688590e013ff630c86ef0a993fee2ba85150a813fe600d803108893fde11d8ff09feb3fd42368cdc9feb11ac2388ce09fe71dcc42c879287931b9c1e783c89fe31b9c1e44fef817202f42eb4fed800e000c278846b0abe11640a48feb8fb63fa642287489fcf0f3419b83609fcb159c2e84fe38412175a7f0c23b047a1b027efc50309893f7636885d09fb71a74352830b1fb3141c0684fd7820e14d27eac5b109cd3f4e2d884ea9fa30ca47e7c0cb045d3f3603080f100ed3f2e0308fc9891601da7e3c0f306513f1628587d51f8721643f94fc18252097401a457186161a422b5c5710d6215aa7dfc6eb0bcd17565948583165d17462ea80cd0ba13ef6134826100693eee33886b71f7316e41eb86f49f6f16e437a482990ba20a27dac5b10de93ece24d85889f630ebc36e4faf822206aa7d6c5270a5200d27d5c51b0b09) (ReplayFast.packedGroup 6 0x2e7c06e91cd215202ca8e6c6eb0d5a1b9c35b85e30ae6158c1ef8a70a153476c1018b9f01ba42a48f450dba3da42a48ed820d03da436c001914f028e0bf486a50db8196031405f86e50dce436c0d791b5805e0a2286dc20300ce47ac8da820d23d647bc0d9820303da02cc39891cd10b2436c3b182cf043a2e828f7c2fd05e62faa8f5d15123b605fc8b98203041e09d40f686eb0d5a1b9c35b91eb23da473405982c10bc615cc2b18a70a39b42a48ed820303da1cc439a885910aa1d8c3a3814701f2473459d914d16a547b610191d0a3d706cc10190db059606b286dc0d522a242a48ed81ed011a1ca442a874721b5454685491db0406083c10681ed180e2ebc5f280dd00fe0bf48a880b323d31cc439a885910aa1d8c3a391cca2a3083c2788c1ca15342a4107836b04ee2f4c5f2817f22e6033406580c5017e1b943718287006646fc2628c270c96305a854c27721522f2e5e1827709fa08345e4915102fe45cc0f680cd01961b8c03f82fd01661cd442a87d917962f34325869317a92f2e13b84fd23b6033405f86e50dc613141fc84050ac611642348bcaa3cf46fc60551e5860a2fa28f1cbdb06de2f628f0cc0106de2fe28efc0cd0196031405f86e50dc6477c60050398196031481c50a986d642a2820c36b0196031482051df898a00cc14751dd88d2116a8edc27504ee2dac5b6817f22e6033406580c5017e1b9437191bf16fa192c8eccb75239f13140198288a38b08e414451bf819a032c8b6c6e30d2542a606580c5051909de107820d04ea033406586e304ee2dcc5bc869322d909de1018067215209dc8dac0dd221e2e8213bd0a904ee05fc8b98203041e07b406680cb236a0a6c5d08bd7237221148e751b584ee07b48df830120c143368278b9ea0c3436440f877b04f6003c0029060a15309dc10781ed238a46fc18090a9219a436440f877b209e2f9286cc7210e964362854d1c5237e0c0413b820303da037406a8b3b229a2d4c5cf80f92152413a866d1c5237e0c0413b81ed219a211439b877904f6002c8da50cda38a46fc13b91cf23b10a068668280a3b3080c06680cb0dc61bf48ebc693176546fe13b820d040607b405f86e50dce453c5d280dd00d61c6438e885910aa1d0c3b391be97632ec434c8bb2a39f1da43a491cca23f447c0d751c584060a8c8e891c5239e083c5f28be723ae1a648ea51d7819a032c371868f23ab1bf45f451d3908a1f128e8c0dd01c22eaa8e7c27702fe45cc101820f03da033406586e3237221143a48769239a2ebc5d886fd23522eca8e6c1ed017e1b9437391bea38b09dc0bf91730406083c10681ed019a032c05f86e50dce2e9406e8bdb237221143a48769237f051c10d80f7238909de0bf9173041a09dc1ba91bf05360a541518beb17723024889cbdb019a02e406580bf0dd61b9437486e3065245e434c8c0b0c963004888c4c12222131213bc203041a09d43738b6716e603741808277237a0a6c88991c987ba22a2889c275041e2de427e81ed093302cc39888590f260c7213bc27522262cdc01c820f16f213f41068b730602080c5b380dd03da032c8e480b30e66216c382873110b21c64392817f22e602e405f86e50dce01ac13b8499035e06cc04691cb85960c8a24cc27504062d9c06680bf0dca1b8c01880f70206131400a8b4f16ea12640dd808ea22709d41078b7909fa08345b9830104062d9c06e81ed239202cc39888590e3245345a7803b00d60a545b491132205472603f8b6ca37f080c1068375229e2e9406e806b0e3221643988743237e471e17d8bdaa38b06cc0d751bf841a083c60381ed237e2d7407c91c38ac605228e0c4f9016546fe1068203174a03741078c0703da45345a2807b236946f65f5837516dd444e13a911316d146e617d823700fe1b8c39b877901660a0c33c86932371461e0f890710dca1b9c04281b101ee06cc8c351bba0fa1d0a8dcc4fd184d1d4e07e81f700fe0ed41ba8191232e434c3a951b78d321a2a8d5c6e3236e0f9c1da86fd172e46ac5cc51b78f8e207c39c91b589fa02ca8d9c30b0d2546c65cc83b517d11f4642a87d0a35f1a647e347df8f921f7a8d6c699065146ae18591a98d321a3a87dd0fb0165469e05991a58a223f0c39851a386161a728d0c73f0241454606e80d5173a454459f4b518dca1b9c5a88147010a03dc0d7519f97ae0ed45f5519d847242ba8cdc0d523352d5601c803b16aa2cd48818b5aa33702340369199a2461ca28cbc0fd028d46561da82c2a32701948b4519180fe0b0a3cec85d0f3906b604286ed0dd61b943738307064602e407681ad231f40bc08181eaa31b0eb41b1518b860e0c8a3dcc85d0f71462606e81f1230f086c0a39185a1a61d9a8c1c8450f15460637586e522ed45fe3ec845a8f1b1ff43e4872e8e5b1e3440f872ca2fb00e401e8b3922f72e048bcc0ed05b20c8a8bbc5e70ba145d60708b90a2e745c41d788d8a207020c07682d9220545c635686dca2df2de48b6c6fd16f945ae18382868f03212c3c05049816641240365157803601340f581ae91b3455c46c5169860e40e28b2c22b0bcd444e37686eb019602e410191650645236637186e714ca1b8c51986e30dce0ccc46c824507de45a41d2916b222627fa8b5c3b122d345a45fb516585b207aa46cc6ed0d7245941b386e50dc61b9c1f788d91716)) (q (ReplayFast.packedGroup 6 0xafc5f48b8517b61bf40c7818907ba2f94109918916d919f606686e3019644dc3479033219a09dc0f690c10dc61b9c18d8a6715ae19f48d88c0aa26f1ba48df86a0a12313fc848511d980e084c5b951138e6202ca888c3b5138143368f782f717b541ae8608b85209b08dc33c4c1188de144239cc3b514e5089606680cb0dc61a4c11282110e721d4e3a98303060a2f223a9cbd50602302a39cc753044a08141088739209a2f545d98c0b184e2fa413b8b9900fa07b427e80b30e66216c3c38751019a02e405f86e50dc60ed411b82c3059641140ca85831832130426284c7080a3044234908b184141363a9822504221ce413b86f717a6301c5ca8be5076a13fc5f2823704ee2e5403e81ed019a02fc37286e301661ccc39a885b10aa1e1c3ec82c90c96305c26283f9080a18a45dfd1dd181d286e3148bce90bb11bc2854753844a08148e84679a09a09f2112c225019a032c3718679044a1ce437b8b788e73089413b86b90d5a1b8c373821504260e8c5b98b6516d61ce414d82a316de2dec5b683b50ea62df442e82790cee287a42ec225042609dc5b2821516e62db41da885d0dc61b9c53f485d842608945b5873905362dbc1518b7b0ea62df413b8b65042a2dcc5b6807d060208245b380dd03da033405f86e50dc6192c33e8b750166131439a8b7707f22154237917e8ea7033406586e323511ce6112821316d61d4c10a8b730602033406586e30e7209f4349862916f91d4e11b8b6c8e73084c112820916ce037413b8b6500fa2dac10a8b73060207b43bd881f0e7202cc3bb88550f12033406586e316da08dc1da82c90cfa19e63498b7c87e313bc5bb42258d721ab40a286790ea60fc41ed837507462174112830104ee43848ac877b0ee6207c42c87390e421e4c37e8b9914362e1c06f831c9437033437180cb0d1e09dc0f6869917222e5c07084f3090e02cc000806e90bb0dd4180827703da033414d82a3044a43845c39175113a46ac5c2422586ea0c040f680cd01961b8c03e822523a22e7c11b83b507ce1f14422913723ad08961ba8a1b1782062448a822514590fc63a9867904ee032c85a911107e22e2c03e885d05360a54151911290bb0fc433c8753019642d4888885d23cd2b06065869290bb09dc5c58bbf0dca1b8c181862904fa1dec40f87dd10ba30042c18ac11763192c5ed43f1819619e485a91110ea609dc8358b7f219a09dc5bf807d03da02e4065829b05462e845cf8bb107e142d6104821517492ec61b5832923a20bec85a8bb0a22707b405c80cb177e2fac5dc8c0906460ca48bc869922260b2c5ed8b4518160bec06a85012265217606680bf0dca1b8c26283f90ac613f422f484f90ba213c35550cd8ea619e406586e720d60fbc1b590cd05f62e7a866c1ed219a1dec40f874b232d4446603906b175d43865ca820916fd286e373822714351d4e3a98bc297831b943738a2b07ba29723a9c679173a08245e980cb028a41ac5e4827717061b9435686e70d6e0ed452e85bf0ae6296a33cc6e70ea642943a9867904ee2e0c06e81ed232e2ed63a18b3f90b21d8c10f47c38596410a33cd0e10cf11e2e14a803d00d51d4e3c587530cf11e2e3a9827703da2e0c5e491970e8e21543e18bc305fa0ed41f3475384ee03740f6875317062f2403e8bc1167e1e2c0d981b516ae410c1658bc305fa0ed48889103176a08d4161878710b61d9410f511184ee2e0c5e48bc305fa0b2c03e81ed178a46fc5ea911d0635436e89187948f1709dc5c180dd03da1e2a5e0c277170603740f681b70f171de41da8bc28ef303f403e877903211d4e3a9827706ea2e2c03e80dd028a07b405c80bf0f16300c5e08037007200f401f8b4517722ffc04f80a122060b2c26b91bd18020a6c17a84ef209542de85b8070978309dc5c580fd0432051410b80dd03da1bac372806d0e3221643a181490aae45da5dfc23717b51d4e373836b07de0dd406e81ed036608743b388550e3a1d4c3c5c46f18051d4e37686eb043209dc0f381b30dce0dac1f783751716051410b85bd01ba01b4038803d05361d4c8de47798ea2216c3b2821c8cf3037413b81ed019a02e406580bf0dd61b9437486e3177e1de433c8b8722e62e1417d906105460ca45cb8699173244448a4467983da1de406e807d232e1d2442287370cf247323bcc0dd05360bd4830467983da465c3a488450e8621643928bbf01ba033406586e30cf21de48a890608ef3037405c80cb05460c8c19482cb0f161de41818be90d322f9a3c5c07d000a2d040db808c8ef301f40f680cd01961b8c349913717d119e60f691970e9221143c587790e6e01f406e80cd0172032c371823705f602cc14183230d260b2c16282c3237219e41da821518152efe06e81ed0172032c86d807d232e1d2442287370ef21e2c8bd829b052a0a8c8e68323065245e41658bb7177e08dc17d8699058a02cc1418679178147360f680cd01961b8c5eb82fb016613fc3498bf48ea7032c8bc8bbd176e08543a98bb8a2f703740f680cd01961b8c83082fb22a30c0c3498be8a1b7037413b81ed21b6418417d8b84a1b709dc065829b052a42a68bd8b86979711bc01f806c84ef083c13b90a917962f4a854d1db0406083c13a915111ce13f485448e78dd61ab435b85630ae6178c47350a9a2a2476c101820f041a09d40f690db17b6) (q (ReplayFast.packedGroup 6 0x178c8418beca2eb061437383f317b544ee1f98c00a16b1b8c8c490b505fa47642c181fb211601f43718225182603f407084f301661cc4399885910b61fcc3a8878703221a4c60980e10186032405e846f22ea44ec16150b58b061b943718bdf216a021c2828027098944461679110a3b3018c84586e3216a0bf48c486e30d2601f42c18c1301c207ec27980b30e66216c3c387510e6221643f9871900c6030c05e846f22ea0b0c89d819123a3000c0365175846208dc1448bcca27706cc37586e9059644ec04f80a500b2138289dcc1309e62d1c045850aa117422c89d513787e6301a845d13700fa1b943719175010e141426084c723a20bc4188908b18054746371918922e946f68198c02a2eb44dc2c181850dce300418883f2a26f160c37286e3076a45d40108027019244da89dd1bd180e061489d51bd876a2f928d4c18507e5415660984f320a946262828692a0ab06143738c0118260c448a180e107ee2fe41b58391179a0bec11b829f20aa02ca8bac3b5216b160c0c286eb0dca1ba43718bdf010e141426084c5098e101427590b521c32f8486ec07d21170384237908aa16b0bc417b80d101da2f5a852c735224601ba821c55702912da6613856316f91de68ef8bda830b46fc3bc8209040e06140708c030f87308437e8c1c8ef347440c2468f876a066233ec00700d909de39d80b2844b2de42c18b74831f45ec8524185a3521f0c8df86e50dc61b9c1128185031e29e413b821517b6302c33e864b1801063e11281850d1e1f0c0f6818f04ee085485a877916e509de112868f2085063e112868f030e063c10a9042844b1a3c3e191bf0dca1ab437186b70432081c10490e117b6302c33e8b730ae6158c600864b0b062bda0c2c1850d1e1f0c8ba91bf04ee43040f68225231202cc86e8b68a3131a3c13b90c103da1cc4399885910b61d8c3a8819301fa08745b34225830a1a3c3e19175237e09dc86081ed044a02cc82190dd842a42965ed82ff1815410e13b8b69a066085a112c7c303da1cc442c8763044a087485a42258e6a21543a3868f04ee07b43738217044a42948cb42258d1e089406680cb018a02fc37286e316f2160c8ec468f8f8645d48df8277218207b40a28211223a2f6c60582ff01661ccc42d87e30cfa4374600467d844a033406580c5017e1b9437191ce830b1f0c8df8277044a430437286ad0dc61adc0c481850cfa08641028207041243845b9857317b6302c2b182ff15ee192c347467da066063e0d987c322ea46fc0c78277218207b45ed8c0b174a0bfc0da81b701662d745a287332206410c42d8bb905961c143c3867c8f8745d48df818f04ee089486081ed018a0f6c8bd80b30e66216c3a8878723521f0c102820922de476c8c4819123be003c07d80fd05862d3c16591bd217e2da41688b36a31309dc8d883b5231145be86091e7033203f48b751e7a36245fe1da917ea3b746a40c480c5019602e40f6822504ee43040c79175237e45ec8d487c30412476c8efd17f17d146f635c86ad22d205b41ce51a9a37e089406680cb018a02fc37286e3239e46f23e1c277218245d40f691bf22f602cc39888590ec61f0c8d487c304ee43048ba81ed237e45ec059873310b61e1c3a883b523be06428d4d1a9173d2e6e5cf81b516b11f0e3e18277218245d40f691bf22f602cc399885b0f0e1d445cd83b50332477e00782c30596477a5cdc1b304ee43048ba81ed237e45ec059873110b21c640c78be1173e11bc0db8b4122062edc59ec03d00d91f0e0d98277218245d40f691bf22f602cc399885b0f0e063c18a818923ce2e6c8f48005007a2d545db8b3d0f860b0a8f4c277218245d40f691bf22f602cc39888590e3247a45d591ed88de01b28f5c4c70a1547a613b90c122ea07b48df917b167f02cc59f8730973706dc5cf8b9b046a0b4416151e7844a479606580c52389477e0c791dd8172032c19151db81661ccc42d8787051208c48ebd1cb0585473600e8288a37b09dc8dcd17322922e628d5c64b094d46a60f6821aa31308248bfc6fd17c945ee17e91e4a2ef2e3401f846900d945d68df84ff09e230828adc0fd029144de2628bdea1c342d46038207175d40e689187f6831f063c81c903317d540e60c7903909fe46fc5fa504185fa0ed400880130332127c164503984ee43040c78bd705fa07b4059873510aa1d1c13b818f170e08945eb83b503da1bb437491bf17ea41045d086fd17e6084c5b780fd028e1de41b581b3036a06dc5ad8b4320720b9c821504184121bf45f9418fa37e063a5d3c2b508ea43c20c7c18f20662e9c85a8c0b0dee301a5d3d033219a063c13b90c103da1b8c373904109fe02cc870873516fe2e7c42a83b514ca1f643258ba6a1c308240c78225206643348208277218207b405987310e6e216442287930f8a1bf48708be5076a0f9c1b59039226e2ef28a8c03d054e01aa820c277044a43040f68bb317d246c41048c2709fa02cc398873710b221143c987c507ce410489bc2a7177f0b3418b4ba789fe033405f86e50dc61bf433b8bbf04122ea426283f9080a116c2348ba6977f033405f86e50dc6305c26283f9080a2efa347c1ed09fa477c1b590b28cfb2f6c13b90c1019a02fc37286e3007a08d400a82c507f2192c8ad418f819a1b8c06591370d1e40cc13b86e50dce19f45618a6715ae) (ReplayFast.packedGroup 6 0x44ec2e0850714d2302c06781850dc61b9c3258a7f0c52450a896ca690b82141c60590b505fe140c27680cf00fa0614373818d01661cd442a87d90eee47a411b8629226e0a0c8968c0095031b9c540517585f20c0c5e250b594d2033c8ba50818072132c047872710b61fd442e4c0d86ea192c50f4a69981a03540708b490106037c5f78be1076a034c0c280670dca1b8c37390812406415485a8c2109822f3c26b862923b2123c534520380ca0c1c06850b5a0aa30466098c210c963042840cc0d01c2170437c908a98231b8c373897b179d303685a85c11822140c84086e309fe13c461092030ee7021c37286e30a06131420283f920aa0bf403e8bcf17de303411b829b007e11a4037871910b21c043b98015209e03ec07e836d16c22ddc0b18bfaa16b1b942e081851822140c2ed8557010e1b8c262840507f21304263908105fa07e403e80b30e621cd442c88550fe61f6485a51eb88f6142a8e6c0870dca1b8c2628405004e1304374830701a203b47e950b590ba42d422c4c11a3d63042384c1f900fa1c22820c46f182540d605e80cf0645304637c85c10dc6304481a8c190a0e480a81ad08105fa01f40fc80b30e6a21543ec873310b61e1c3a885c1030a1b9482091cd019e0c3c2ed8557206a1162608cc1121020bf403e81f901661cc442c879324162f345f6920d85360c72905d08105fa01f40fc80b30e6a21543ec873310b61e1c3a8873110b21fcc1da85c1030a1b94820920b2116176c2ab8459183711cc60d4c11a1020bf403e81f901661cc442c87f3241a0c1c8e68c1118254736032908105fa01f40fc80b30e6a21543ec873310b61e1c3a8873110b21fcc1da85c1030a1b9437186e720824824237885d08b2131c24d84cb0aae473445a82c70bb60b2c05e850701462d32906c5c10dc6483460c85072365483684082fd00fa07e4059873510aa1f64399885b0f0e1d4439888590fe60ed42e09041241648241858c20a4170614372846f10ba116424d85570592176c11b850717a94826371908b0d263082845c507184142062e0908b210213c45f050818dca140c04386e3098a10141fc84c1098e2f7484084690faa21643f9850b17c1422e84584ff21160c140fc807d0166481e39888590fe6481a840c1850dca176c2ab9080a40f30445f05205860a01f40fc80b30e6a21543ec8bdf178618a489b8be0a11717045f486e30a0e422c901c30f0d25422e839913123d6422a900c29b23ff0dd483051eb89ee13c4609513185ee0c045e2508b83f201f4059873510aa1f6437281850a0e176c2ab8bdf07fe420622c846f17c141ce28390558dc646ca384c0fd06ea446a2e0d0550e1217048458ba72066301a5d3d07300fa07e41da8c2705fe420427f80b30e621cd442c88550e321f6489891eb17e62e9c607c6e90dc61b9c350867715052e9e059873510aa1f64399885b0f0e43c422d8ba7054e004c1fd8c25177a0b0c60782390c2a017c165826ea3d7420461384ff05fe02cc39888590e321cd442a87d922621fcc60e830723d544c661384ff17a618a4864c67d08b5422e3848be4a10311bc60e45c18e121704839c0e11839419e5e98c270dc61b9c4bdc62914fd170682a8709184e305c27d807d02fe06143739067180e2f9417f864b0b822f4c18683f706d60e4486490d7044917063848be500fa05fc37186e720e62fcc14d91310b8225ea839c1852101419e82a87090df2309a384d05521161c2483991f50e124154845907318160bfc27e81fb00fa02cc398873510b221543f987d92066419c60151fd816647ee39888590fe630428fcc0bd065147de37e8c20a3eb037406f80e118062fbc8f9d083175547a60c286e722870fcc5e4512d86d60fda839c1fb00fa1bf483950e1880a03b42755073a0e60384610507385fa13f405987310e6a216442a87f30fb213f4610906788de021c37286e30b7e116428583f9098e130a384c1850dce47a4384907317b5302e8198c0a8e1347a482a84fd03f601f45f48bc317b60c0c87091f10e12419a870d05517d22f0c181908b010e1b9437180cf0982131c87050678eee1d1c18181850dce0fdc1b5912d20ce0a7c5b6914317b147ae03280870dca1b8c144803323d6130a8f8c0e117c147a682a91d4a3cf00e4048508ba0aa160c27e81fb00fa304c070908b17be479c600830d06122f345f6829b2261479e2c190a58dfa3062845c58320aa30640c286e70dfa44ea82ac6e50dc6415484580870a0a13142028c0f007e11a48528c1ca3b7448c3c450a580fa0384278916d05e20c2c187831117e62f4c603829b03f24292845d055182e01f460e80e109de422c178830b061e0c445f98bd3180e0a6c0fc8498a117422c8b6513789de0ffc87cc46f08b5422e82a8c17183a0614373913720aa11bc05e80c309de0384845807d03f22f9417e80b30e621ccc42c885b0fe61e1c28684c70936132426582c7181e2d2c16590f8a1bb037c06a8b42a0ab4154187830b05e2033c060858303f601f437286e323b6130426284c7080a43745e78bef181a0a6c06f84fd007e11a4852d0a50165476e6098bed179a0384279829b0931415637190550d25476623790b588d2303282ad08b216a45d42c181fb00fa061437586ad0dce1adc27685051802415460983f70ae60894070836b01fa158c88d8a7105e6)))) (q (q (ReplayFast.packedGroup 6 0xc1c25d807d030a1b9437186e708de2bdc0fc910d16aa2f6c605850318020ffc325916f14f21f940c08855210224f438e8b4503aa2d745dcc03b00d92bde50d818f097601f40598af70e66216c3f18bb9180e302c2818c0107fe45ba5dcc8ef1436063c03e80b30e66216c3c38751017a0c1c25d9207076a066400791d695ef11bc50d88ef060e019425d807d01661cc439a885910aa1c643ec917f18162bdc5f38bf7051208e45dc803d055601ba33ec0b30e6a21543ec873110b21c64237867d21f12bde2de86e50d5a1b8c35b857316e6158c57b867708b945fe03e80b30e66216c3a8873110b21c6423784bb237a47525f3c30700ca0e241464a1b8a0e286c5aac1f903f6301a50dc50700fa47ec0598a1b00fa47ec0598b5508de141447783070dc62f9c17e8c0117ee0ffc345869918120adc8bf88590faa1164902c55b18092f9e477807d23f602cc25d8b5508de0c1c3718bdb17b21a2c34c8be7056e01f428887f70ffa21543e4871d0eae01bc00183df03310b0637582190bc60b028e3c85922ff1c640384b558a0e02f4477830700ca12ec03e86ad0d6e47ec05983290d320a341448389047215cc50d86e522fe0bf45b98c0916aa2ee28bfc6e517ce2db45db8b558ac60abc4d14b03974a0bf45cf4a1b980e0bf45f242c18dca1b8c3738a7316060b041ef8bda91df0614373907f11dd0a0614080b293af0bec82748ef96aa286c60148ed98162f2437286e30dce18a447688ef160a29dc0688b0717b60c7c15f89d694372d5450d84ed20aa306e27f8c209437306c5aa917f03f201f482a875301661cd442a87d9143630828bfc4bb0dca422c5e78629157d306e5aa8bcf1836415425d86e50dce471c314917f14ed306e5aa8c1b0f85471e37d8c269837033c0fc8b5500fa14146098bcf07fe0c04059873510aa1f6460f8c1b08b5307e37186270d161a6460f4b5589e2471c5e48b55030a1b9490285db20aa155c23789ad16ad481625d807d0a0e140c6058c010c520ffc89b916f0fae47d642d87e2a38f13c45aa91c720aa1d4c37281850bb6155c82a807d03f202cc39a88550fb22d5a8e8c08709812d5e2378b56a38f2d54283875308de141c281807d03f202cc399885b0ea21cc442c8719097646f49028be8a37b0ed48d2d1d1033145d619080d0a2df46ac5ed4b5580fa13c42378b5520aa1d4c8b78c0703f6469a8b7cb5520aa1d4c278807d03f247f2852d0a5182d2e6e37585e309761b94373873917d12d5e22c845d07f20ffc909910b18312d5623784f100fa2d546038bc903f62d5c3a991a696af033c278807d0dc614146008b57226e189c345869918112d5e3ec88550e6a471c0594b5588de13c418a807d03f245d43a980b30e621ccc39a885910b6215438c87510fb246942ab916f16aa057c0368007007643e45b1862916ad2d5606484bb02fe061437686eb0d721ab45cd815d0736058c03681e5007a2d528b7c07d03f202cc399885b0ea212ec0bf916ea34b1cd442a87d90e62216438c846f09e21cea8bac1f909e201f48ba91a501660c045e9855b17a1469623784f1234945d628281f908de13c403e8a690166451617e913b86022f0a534c7330e6a216c42a87510fb229a422c4b7b96f6189c5e9856316d52dee612856316f52e6e0fc807d01ee04040cc8193076a2e6a534c1f9097601f400883ff03320ed45ef44bb94d247d425d4c0f8166433c0a444bb94d212ec8de4a6b81661cc439a885910aa1c643ec873b80da17060038458897712ec37285c1030a29ac2ed855714d201f4278846f2276450c605903317b60bfc28887f70ffa21543e487d90e761174059818d181d450e187916ca27711bc27884bb0dca17040c28a6b0bb6155c534807d1f7e302c8ba913b181e482a7dfc46f09e245b418889ad08b20fe41ff9213180112ee37285c1030a29ac2eb8a69097648547df510d82fe1b9c0f7910d174a44b61c883f6897712ec18381850dca170453585d7239a176c2ab8a6900fa1b9c278916d181644b46008bdf21060fdc17f8ba906d60e440f7914516e944b653585c10dca06142ed855708de13c489644bb94d629a42e0807d20aa302c27f84bb2286286c3ec88550e6a02cc0f7921523e62e9290ad0831805286e27f86e5030a176c2ab8a1b07f20ffc909910b20821172909c6e50dc6484604384c4a2870c0c5e74a1b89fe1b940c285db0aae286c22f44bb94d229ac82a8c0b09fe1b942e081850bb6155c03e846f228612ec9088629241e2f2417f9083016607bc5ce521194d6170437281850bb6155c5349055181611bc905520f8c522f0a905c4ff23d326b422e44bb89fe1b9437187310e6a216442a87f30fb2142c22c845d098e0fe425d910aa28711bc5348a6b20aa302c27f86e50b8206142ed8557225b0ffc85ac459135b44b43ea49ab935619dc4d64a6b94d629a460186e7019e46a2535ca690b82141c605850309da01f437486e30dce11bc85a82ff14d61a848198c010c962a0c0c691a6a25b216486bc7f30a2129ae53485c10a0e302c85a82ff0a0613b4067807d02fe0614373912d14d630041fb908307220dac88690d716e929ae8a18a690b82141c60590b508de1ba437186e70c9629ac80c8a82a28713b403e8a690b82141c60590b505fe44ee0c691fca25b29a42e090b50a06033c0c286e7225a) (ReplayFast.packedGroup 6 0x61437686eb0dca1b9c1858a69093e2e2c601808520e206c40118103174e06048b08b8b229e13b428285071802301c1ff8b04893f415424f8a690302061437286ad0dce1adc06184ed0a0a141c457877317222bcc6098275036202045bb857301ee158c53783df16111dce0c08507115e141427680c3093e29a40c286e50d5a1b9c35b877317be2e3c60b807f05fa09d40d88b750ae603dc2b18a6f16130f7488d477396120324061830b030a1b943738773167346d40d84773810211bc0c08507115e13b4534830b062a1b8c5c282fd0ee602cc265873116721a2c42c86990e322e5c8be90a9055e01ba584c1810a0e22bc28284ed018629a40c286e50dce2dec5e68bdf171e305c180807f16112dee0c08507115e13b460d8275228a0ffc040846f14d20c2c37184bb01661cd434588550d321f645bd84589837060428388af09da29a418586e317060c0425d86270d1622c634c8b96893f29a41858181030a1bb437586e50dce22c45c58c03010a41c40d8802302062e9c0c091611716453c8b984ed0a0a141c600849f180d2f9e04290710362008c0818ba7974e0342458c6e3061629a4458869294d306040c280dd01aa03845d58b49213a2e42458c1810a0e22bc28284ed018629a417e807f030a1b9437380b30e6a21543a388b117222bcc13a81b117ce2dda458c181030a1b9437388b1171e305c13a81b116ea2f9e07b91c29777060428388af0a0a13b406181850dca1b9c4588b8f182e2f34584c27503622dd407b8375216529a60c081850dda1bac37286e723e229a45f08b8509e2021483881b102062c249018ba781da03cc0f54b0983022e1413a8b6d0dca1b9c04281850362040c5ac803b22e614142838bdf17ca127e24f8b0588de158c53dc06d14f3116453bd08d0e3129a682a91f1030214142838bc317be22bc180808109da0c2c0c080b30e6a21543ec88b117222bcc60f827521ca2dda458c18122e6126c3b948af83fa08045bc827517291dce040846f211112ee0408711226d06060c080df01c22fbc25d818101c203748f9471d9792302c37286e30c522c1225dc4bb0302038438e86e50dc61b9c6018c2117c20ed453c867714ed1c760c080e101aa037c06984bb030a1b943738bef18062d245f0830b076a020c45780d10a0e12ec37585df1435060653481810e3a22c43b98be109da02c403e8bef22862f3c14d90a68ee729a45d3871d180622c427691430e3a13dc27e8c130ee63072534c8b10e3a306a458d0330e3a300c5d388b1030212ec1da86e70dca1ba43508a7a91631c745f3807d1612060453490cd01661ccc42d87870ea22f84601871d097601f437286e7076a22c40cc8195001e03ec0d982c305960b3c1668b6116922eec8a1805b017a027a7dfd12117a92f9e0fc8c0294d32e9c584871d09761b943738bcf14d2300a5d3c71d17c12c2638e818117dd1c76278871c94d30a6c53447e3909e20d238ed03303021ba438e86a109762f9c3f1871d8e3a1b8c5848b9b86221a4a584c71d228606143728b0903f22d542ed85571f7d2c26237818100fa2c248f780b30e621ccc42c885b0e321d445cd8ba7076a2f2414d8070974f12ec03e91a4973701f40c091ef01661ccc42d87510e62216438c84bb233e4692584c18116122e6c89882f517912e6e584807d01661cc442c8793241a2f0a584c18117ad1c760c084bb0dca1ba4371871d20661a845cd81f916aa302c5ed85031802192c5844b9b8e3a40cc3f1c18f174d1c763f180cf030a1b9c283871d16aa44b4863471d819e061437383f30e3923be5f9856316dd1c76237818100fa23bc282850708de060403e8bdb17ca1c745eb47e3830212ec37487e30d422e6c5f3c1f918162c1e37286e3161219dc5834b9b8fc62e6c5d3c07d23f92e6e81987528fc7033c0c286e70a0e1f8c1f98b548fc71b9c067818507e6141c0c084bb0dca1b9c3f18bd317e6301c14d8be514d30ed44bb47e388de1f8c237818100fa23be8f791a68fc714140c0807d17ae2f6c38ec2f7016629a4347c55b17c506060c288ef030213c427684f709fa1b9460e8c13239a175a0c0c8ef060e06140c0868f03f24854886468f91de0c1c34786e723511a3e0c088ef060e12ec03e81850dca1c748b6818f01661ccc42d87e318062e6c3478ba70bae4734903904115ee48225cdc8ef060e060438e916d23ed1c760c0807d0e3a2bcc0c780b318061ccc42d87e303022bcc25d807d240e2e9c281908b15ee304a579c50718391c760c086fb18050606477830700ca12ec03e81850dca1b9c38e8af303f2443484180f301a2020c04388b1168a30040c0908095e72bcc38e88ef097601f40c286e508de2e6c5f3818f01661ccc42d87e30d1e2f6c6058c0715ee175c8e68c008d1f1cd442a87d90e66216c3f18751097601f40c286e5174e176c2ab8459240e00443474ba7897601f46138be5174e2bdc60b4be791de0c1c8b64b9b8e3a23bc1838065097601f437286e317ce063c059873310b61f8c5cd8bdb18162bdc6008087239d2e6e38e88ef060e019425d817f030a1b943738b9b01e6034445886fd23612e6e2de86fd17352f9e477830722da1c764778307030a1b9c1f9871c95ef0ffc8d54af391de0614183906894371b943738a72927b1adc35685730dd6178c3728b6d0ac62bca38eca1b11de)) (q (ReplayFast.packedGroup 6 0x20742768bdf170a2f942c1868f0b8506068198180830b13bc5c841818302061437286e30dce0dcc1bb8b8b22c2021413a81b114d200c407b84c11802131426184ed0a0a140c2638bdb031e301c03f81ff14f202ca260c18106ee45845c586e50dce02140c281b101ee008c017837314d245cc04084c117922f6c28c864b18160c3c27b870d03fe301c3bdc50722851c36059873510aa1d1c85144c1810206041bb916117161b943738085030a06c40818b5d20e206cc1b98a69229e2fac84d871b10b61c9c26081f1174a300c84e8b450996023a260c37306ee2fac0c0916117161b943738085030a06c40818b5d14d2426c38c88590e861cc417a808101ee02cc0a484ed09f2155c2ed8c0686ef0dcc0c081850dca1b8c1bb80870e1a14643bd87c3015602c445785030bb6484c2608b050aae0fe420284c704ea476422c8b910faa3f0c42e47c38dc61b9404381850dce29bc3e181b114d200c407b84c5098613b428184c714f202cc03f807b16da2f945a0909d11cd29e6398873510b221543f9874710ba2ddc8e18c1c8f8706040c286e5170e2d948608b9901be13fc059873510aa1f643e1921307f210145c6846908b2155c2b185db172929be0c08275170e43045cc80df09fe02cc39888590e321f0c909840522ed1f0e0c08a6f17311dee28291428e1b1b941bb83730302061438680ab016222bc28185db24262c142ab83f9080a09d45c68b871706476401f829b14f201ba386c37306ee44c43bd86e30dca021c0c286e7169a06c401884c50e1a140c3e14b4da2621dec0c08b99170e2e0c88384ff01be0a6c835477b830206142829213006210148178b8d170e2e0c860803f08d2037c14d806f0e32216439880b309e22e4224fc4fb211d0dde1bb8373030245cc844827514d2307c84486e50dce02140c281b1020645ec848877b093e2f7c5af807f007602cc39888590e324104036449f8dca1b9c0428185036203dc13a917b030245cc0408b7901661cd442a8747093e410c2ed449fa2f60204059873110b21d8c38c818122e61b943738085030a06c40819071036641a424f90810c96086c5a6477ba1121b943738085030a06c407b8275212206048b9877b010202cc39a88550e8e2de45bd864b16d205225bdd1c317c92de660d8b7c8ef72f7c5ba8c1700fe158c607445f97da2f5c3258bf486ef0ddc8a1837708be09d4582837314d244c43bd8bed179a48045ba4b058302061437286ad0d6e1dcc4574a69830a037406f90df21b91dee1ff84f7010244c437286e7010a06140d880f704ea02cc39887330e6a216442d88550e321c143a387770ef629a45b59117029129a637286e7010a06140d8810301ee09d411b801500762d6c5a7829b06ea413a3bdc6e50dce02140c281b102062f5c5ac909b17851dce2b785da88bf0ddc0c08b8f22860ffc27b837303022e1c06f8b830536117c5c986e5030a176c2ab847308b212668e387d488bf06045c1829b09ee020417b80df115e12621bbc3730dce033c06186e5030a0ddc0d8802f01920a2422f4519a3de43345eb449f94d22d645f0803b23d9117e37380c30dca06141b983770362040c07b82750302141c4578a6909da44c45bd807f01661cc442c871908be29a45e78b6121362fba22fc3732262060428388af14d21b9c06186e5030a0ddc0d8827501ee2dec03f86b90d5a0e8c5dd8bc086ef060428388af14d213b45c38b8f17220bdc04091fc86e706048b981850dca1b8c373849f06e62e2c8b08c0b010a06c48a7803106ee01fc17f864b18021314276850314d2300c603846f03fe41221bbcbdb06e7127c0c286eb0dca1ba43718b0506e60c1c5f39089010e130426290e124050dce24f8753160a06040c286e50dc61dcc2ed855716f2021c26084c5098e00c41fc8405205e2e345cc8b83220e00fc23484ff08be1f543eb87dd10b2216c40f87cd0e0a1dec210841f030245cc2f690c1170a08dc873912f002a0a8c14a837706e614648824b79960a1b940c287730bb6127c35686b7211209d42b74b5786ea461a3b9c49f160a06040c286e50dc62d5c04384c5006240bc3b98b9896af127c3a9818122e642445ab8fbf23be01fc5bc864b174f1bf460b4b798dca1b9c0428185036203dc13a8181115e2df45b48bd506ea446c06e80d516992d5e24f9091030222bc3a98b0522e6061437286e701c2422c0428275036203dc8ef8b7900fe02cc39a88550fb21d1c5ab8ba70ac6430a845c0e1212206045cc8b83171e18a425d4be78dda1bac37286e717cd42260c091b8a10701fc88d4fbf83022e42582cb051f7e41a60c091732116140c609864b17c13efe24f8b050f852e9e5be8ba717a92dee2768bdf17862db404083750166433c8944b05819e0324061849f030a1b943738b05036200bc144870d8dce030c3728185036203dc13a818122e62dec281870d183f07f45be8b751837192c5b6470da2f60384276818122e61c34584807f01661cd442a87471f7e18a45be8ba786ea051a386c0e109da12ec60c8bcd17be1c345ba4b7b8dce1b8c06186e5030a06c48bd803108de03842768181115e142426184c716f61de25a6cbb3213a2d325bcc181115e45ec6138be517a62de4386c07f046e0dd43864b7b80fe4222584d20f17d12c160c0917317324524537c5030ee71bf45ca449f8302) (q (ReplayFast.packedGroup 6 0x1b8c5ed864b15ad23ae4758a6894df01845374a79a1ee2d12537c05100ed23ae28386e315821bac37288ea94d3301c2c186eb0dca178c55d4a4f94ce0f7451a46fd8dc61b9c37e4a3f83021b8c3738b21076a192c5414a1f8dc61b9c22f919f14c9287637286e30dce297453285830c96309a0cac373032a1ba43508a19076a1b9c5334a19a1a22fa250bc1810dc61b9c5998b210dfb192c1da8a64832b1b8c0ca839b81960334349419583021ae435686e7032a2ca45ef83b50dfa05c41cd84c51421285607384f301651bf65ef83b50dd61b9437e8a138dce1bac2f08a5e93470b9c05149458e6e02ca48ec6ed0dd61ba437382eb03ce25141da891d1346160c8888b4a93471b943738a5c923b1b943738ba116862fcc0db8583123925163728b41173e2f940db8583124d22c60c086e50dce2c842ea83b514b906561b986ad116208940ca8bc3076a1bac37286e714ba160c37e8bd2832b0dcc45882c303291dce277911485871ab4112c1710db906561b988b122621bac37287730dfa03a40fc807d126a0ed411b89a30e66216c3a8878705860b2c87b8945036606540c880fd0449268e4bd8bef1756307407191c092f713bc05980e701ca2e824a2c0e9220124d637585e30dca2f94476c58315751dce37686eb0dca1ba427381e70dfa1bac37286e70bc623b41da87731237160c53948ed8dd6178c5a08be109962a62458d13103f201f40c08b1f16562c8459180e709de0ed411b80b30e66216c3a8878705860b2c16782cd16262c740418057116242fc0758b15013e03ec0d9819091630ed437586e50e3a1bf628388ea86e70dcc37e91bf23711de66018c010dda1bac37486e3168a139c0f384cb036e24d239cc5830e711dce3738b4b175e30740db84cb12351c7637585e303021b9437385d514e51bf61b980cd20aa1bf46008c0b17621dcc5b986b90d5a0e8c5e480cd20aa302c3148181164e1bb437586e30dce1c7453f8a4f0b0606241b88c07128a2fdc104816f03c91dce06690551816051488e858317621c7237ec6ad06e6033482a86b90dfa2f3460c910b0ee60e8c5ba837514611dce1098ba68dfb0dcc06690550ea61ab40f686b90dfa0e8c3b982090df2424403e81810dd61b9437486e30dce2ccc5ea8b7d18422ecc8d8837501fa039450f8a19143a446c24d862708aa28546148a13091613823b9c6fd06e6033482a88b10ef11bf61b980cd20aa081410986fd0ef115ce2b180db2235130687d809086e71b8c3738373098246e40fc8c0117922f6c605864b0e3a18a40c68a7e898313045c59073115d13068398b5486e715cc26091b90d721ab41b983a303021b8c35b8773164e30045e48c0b16e618a4325871d149e160c1b88c0717ee05c42b791808ee71ab4260857323721ae41b983a30dce0ed43b98bcd16ea3064885837514391dce2b984c123721ae43568373074622c447686e50d5a1adc3b948ed876a23b437286e712f6268c50c497b8dc61b9c4bd8bd50c9629924bdc6e30dce0dd45be8b7912f5268e05e80c90dd61ba437186e7143e2874325849b17aa285431384e709c230a40268fc891db060437186e7163e2c5c6068b3291630ed435c86ad07462f042c188b1184d15ce2608bdb0df22fa2260c4c1171641cc37d8b9489830dcc2b984c090bb0ed445545738d721ab41d186e50d6e41cc2b9885d18022f246038b730ac6160c51f89a304f22bd242ec6b70d5a41cc2b986e7076a2f04112885d179a305c1ba8563142d239e5b5836d16e1217635b86ad0ae61b9c112858317a60dd450b855f1845130635c86ad07462f6c5ef8bc316da0dd45b686e50d5a1adc839857317ca158c2c18a3e86e713041b991b911ce217239cc6eb0e71217642e816510ba03c437686eb0dc61b9c5348c011792302c47686290c9629fc0c49075128929a637383b514d22f3460c862914c529a637586e50dfa23ae2f385d68dfb0ed4475864b0dfa419a475c6eb184e160c39cc5e30e71239e1b984c110ba05941b988e718021be460c48e786e64304260885d06ee1b8c37388e71792302c314864b0e3a29fc0c490f51289239e1da8c11076a1be427680bd17aa2ecc11b80e501661ccc42d87510f0e0b0c1659045032203ec85047398dca1b9c39c48b18c96419a42ec1810dc61b9c58f8b2716522ccc1da864b12f50dce82a850706e6060442e8165165d21761b9816503021bec5934373a0aa0ddc28383730f861bec5d780e515e51f5660980e517511f0e60180e517491a3e0c08b1b01ca2caa260c1811642059426090c1173e2f7c5f484fb06ee1a3c05980e517c11a3e5f484fb0e6a21543ec83ff16122f8422d846b17c513060c08b2102ca2f841858181164203c45c28bdf00c60ddc37586e5173e03941b9907301a2178c5f2858311d50dde1bb82fd05f62f221bbd13b17b50dce28384ed218202cc39888590fe60dcc260836b06ee45cc5c58b8f17222f0424d850e898b2f341b68bf886ef13b4059873310b61e1c3a8873110b21fcc28380bd06160ca4191869905960ddc1da8c03181211b428844c189da02cc39a88550eee02f418584c1170608dc141862711620ca2260c4ed01661cd442a87770e66216c3c387510a0e02f4185832906461a641658377076a2f2460482370c4e0a0a1bbc2c3001e08dc0cc8bcd0b062f4a1b9c737108a) (ReplayFast.packedGroup 6 0x179c3a182430582013403b86d92006122c194856f081e138406585d1006a22bc07b86fd179a2ea43ea8b5716e91bf65e08b790dfa126c8238a250c960dd45e142c18dda1bac0f582c120e11d0e0c286eb0bce05bc0788275010a1bb437286ad0dd21adc02887510d3a3f2c2b784e10ba214243bb83230146032c3a14777863e0b641608be68ea31bb437583290656032c16c874383d641c2160c20f03da05fc46c8275010a1bb437586e50dce0b040f581af01ee429437ec08116f2127c059873510aa1d1c0a3868f86ea2f0c3258bd4832b126c0ca834b14490b0e02382750d721ab41d182c28bab0bb4287d14d02ed0dce24d8a2486970dbc1ba8bc685870c2c0c280f10d5a4004194419596d62dc41b68a24830b05fc46c827503022c7c5948b1b162e0c040f98375030a2ccc3258b20830b02040c08b2b0d1e13bc059873510aa1ddc0c28283046e2c820c2c30b03021b8c34586990c4e2cc2023c185008e46e4187819505862e1c0c08b191716019435c86ad0a1e2e240b28b65073a0dbc143896504720a945c042c397162dfc0f98b8505fa2e1c071830f00ca47145c3830f170a43045c082cd227906560238b8f030a46e427b8b8b170a0bf40c08b1921821ab43bc8b91172e11b40ca822516fd06560f980e5234d011e8b8804714d20652023c2c3076a06540c286b90d5a1b9c023817102ca0e741b985d50dfa0d2c5ba45d58dce2ff45be836f14210dce18780650d721ab4456434ba3c22842023c2c3076a011c0c286e50dce0d2c52e81810ef617521a5c18116521ba459986a1147d0a26187818f80ca0a22023c1f9032a061486080650d721ab43a8818f008e0dcc1a582cb02ca05c41ce916b046246543c488550e8e1d0c37e8b7523c2465a3a1c1f917fa2df41b79196869703cc8c54047832a06140c086ed0dca1ae435686e716421e1c5db816516da05c40b580fd23c6465c5ec8361073a2d643a18047069621644f189e70e7a0624090478782e21e1a3a8c19503021ab43a8822516511d460c28195060e019435c86ad05861d440b28171115b0e7414647d9840a03423e2c03308951e1e03286b90d5a45a40b2839c8ea30ed427b875107fe06045958779166211b41da82fd01e60c1c86086e50d6a1ba437186e7064645e41658b1d0c3608d48ca878910aa1f6422d86930a0e17544bb863114e91de618386e3236d1d460c08b2b01e61bac37286e90dce2c4c27384cb115a29b42ea82090a0e480a161c19503020b0c59041958ea230040c28bdb032a1de4605864b0dd21b8c3508ad68ef31bac37291430a0e178c4768c068ea3061437186e70ea22f7c1da8a6514261dec60c867714c51d460c281950ea21de484887c50f0e07e437586e50d5a1adc2f385d10ade058450f86fd17662d8c0da907a8f8b1ba43508a188f0f24d41da8a1c8ef3061418781950dda1d4403286eb0dd21b8c8a180c3017a141c48e804d0d161a9403b8289091608e427089a28ea322c43bd8a16832b1d44600818517b60654605864b03022c9c0788ba500ca1bac37486e30e72300c3bc869d009a01dc24585e709c22ffc2648aea8ea31d440c08b29030a065460c8bdf03f2063c18390c118261f5427a80b30f8a03c4183873310b61e1c8e591948f8b01943e24751832a1d4437c90468ea30614860819506e607e40c7875111d6424405948eb81e20c1c032873310b61e1c19182cb232a1f1611882888ea3063c5f48be109f603c4059873110b21fcc288806508c2118c03b805317b91ce607886db860e0ca21b9c1810df22cca0cac195030a0c1c37185070d250b061608bab01b62cea160c0e501ae2d220cad0c116aa06546008c070b06301c27c8ba50f860b040598737108a207490285c2832b06545ef83b5182e1bac37286ad0dce1adc2f18a730b7e15a4538419596aa061418390c1032a01948e287390db62ebc07284ef06e51ce660e873917c10dce37585e322f60dcc36d8c2717ca0ed432582350e3b421c16446db8e7247520cac185060e4304356819501e213dc19486990db60c1c078832305961f1437585e316aa1c7405987310e66216442d87f30ea21e1c4758c1d17c2160c1da9195001e0662475cb5511d62f9461283b5232a11b4163800f0a1a126c0cc48eb8b062f041c48a1b076a24f23e2c2fd16062f942c182c08e3b1bac2f187c5183a1c745f047c581ca2e7c5d7871d876a160c50d43738dca1b9c5db8bbd076a246a0cac18116420ed438e418586e606545c78185170e2e440c08b1901022e2c89887c50ee607f40b28b648f8b060458c873510aa1ddc0b88b8317162e248a3836d22b1143e0c08171163106160ca8b8f06e62e2c8988b8716fe2e2c5c181850102038c0f980b30e6e21143e2873110b21e4c18e831b170a45cc37382bf07ce09e4531419586e60604374807d032a2c9c6008bc917d60bd4475850f18061a8450a877314d21cd453f8bf6942b302c5e48b070c520634540450f97922fac17a8181164e01f450a817117ee0a6428781f71505143e37285070412175c60180e709de060459380ef0ee61cc442c87f32096143c11582cb099629e250acbeb179229a450a8bf6950705945b94a15980e2d540c08b2705ea01f46018a150e6a29fe42a874702ca2dcc07e8371028d29a60c08171164d23ae0ca8373180223ac60586e90d42))))) (q (q (q (ReplayFast.packedGroup 6 0x418213ac29f195906c60d88e0306de3bfa0d8c37506da385a0d6c181162e2c941b88b1e832b1f243f341858e4a02ce42c874e808f060437686b90d5a1ba4373804702fe09d40c280b3073a23640ca8b2916ea47840308a11035a2f7c15f89b905ce08e414541ad8d721ab4023827501660e740c2819516ea2fb45fc837717990656023817f0d721ab413a80b3073a236404286e50dce065410181b1005e008c0d6828717b6192c605830f051d0a1e0d68bc9016606b45fb818517d60a64023817f22c20dc437281950406427435c86ad04ea0e7446c837312d6126c4b341ad808e09d40c280b3032a080c84e9071038a05fc35c86ad073a23645e0849d093606b428c82c30dca1b9c04281b1004600bc1b9828706960c3c1b791e30c962ff2161c6ed0dd20bac04086e716de2d3c59b8b6d0082036416789c107c213020d6c04702fe1ae4356827501660e7446c81950406427437586e90586139c1a54195808e061405981ad0a3206520d6c17f010a1b943739161174a2fac0f881ad17b606bc0d984f720f50dde1b8829912c90656023818501660e8c0bf86b90d5a09d41ce88d9178212740ca834b035a40bc065820f06ee0dbc1f88ba2835b09d40d643a3808e02cc13a850f06e71bac37484e6835b040c0bb40b3830a011c0c080b302e22ca45938081040641c40e281b3213a09d40c08b23162e449c5898b1505ee07f402081ad011a1c9c42d87330ee62caa0d6c181059e2c82059c185008e05fc0c08519016645845938c01174a2fac0f8816f0102038c5ae80f9180a06b41078c0709ee15ca0d6c04702fe45845d2818517d630040f88519074641c2059c185008e09d40c086eb0d5a1adc0598b2917da2ea45ba816f01c630540d6820f182e17842b6840e835b305413a8b7516be03e45d4913920e206cc10d876710aa1d1c0a485570aba460460b40b3830a0dcc28c8047016605bc1bb81fd035a032c10784f707e22d4c5d68baf01f2157424f43f18d5a09d435b856d0dd617840fe845f01c6020404286e50dce0fc40d781b320ed117e5f88bf3081f157455843f180ca00bc07b828706d6103c0a341ad808e0614376851901660ddc0fe80850dd61b943739071036207ac07b80e907e206b422f849f881e052222fcbad0aae15748c08bae87e3019427680d1061e127a0d6c04720e206cc0c2851901660ddc0fe808120f2011c37686eb20e207ac07486e50dce02140d880f7005e02040c2851904ea05fc5ad83f108be23641b581ad081f1d24422873709890fc6032830f01a20a1c283836b11de2fbc072911a86ef02040c28519008e09d41f883768167020413a81811646443c58b8b1b03fa103c58a80f90166083c59784f9167d02ce0c08275162e020437290710366086c3b3876910aa21143a38737029202cc2ab84ed09f2176c597440f8302040c817820f0df62cba1b9c185008e05fc0c0837322c22c9c6008bc9174a2fac0f8816f0102038c17a8b5d01f230142079071041e301c27e85738aba303a207cba517920bd40f883a38366300c07180810ee641f43984373808e09d40c2818106e62ca45e68bed22722ea45ba816f06ea038c5af8bb503590dce02382750d721ab41d18185178244c40bf88d9010212741bb81fd06e602e4069857301650dce023818504ea1ae435683a3178205fc46c849d06e605bc37e8061093601dc230913101020ddc0fe84c50e621cd442c88550fe61d1c2b9820f0baa06cc20780f916b62d8428580e316a517560fe80850dca1b9c0d78b5101ee0dd40a48bd10aba2f4a2b9c0850dca1b9c83881b1036603dc20744c5810225ec059913517dd103e0fe87310e6a216442a87630e8e051c1ba8bc5173a446410d437784ea2d9c5b781f301c62cfa1b9cbc102fe236424e8081226209d404281810dca1b9c58f8b23221e2c5c58d837503fa02cc398873510b221543b18747035a2c54081911e835b03e40a34185830a0c1c0328047010a1b9437381ad04062ce20d6c18500ca011c13a86ed0d721ab43748373073a06b48b485d486e70614160c065075e0c1c1464185808e061410180f3213a05fc13a86b90d5a0e8c46c81810dd61ba41bb82c122c22c9c6008bc9168a2f6c325817118162fdc18583710652300c273869909963024150896685831b943738085040606c407b80f3213a05fc46c827505820b0c1b986eb0dd2139c3478bdf18322dd46098b4700fe07f40a384f501b643521b9c6e50dce02140d880f7004605fc46c82750dd61ba418580d109ce13b428388af06962f7c5ba8c13168e305c03f857286970dcc5e042c38696239a160c1711782060437586e9163e2ca458b83750936139c5124185808e06146008181164e1bf403080f100ee11840408ba502fe45840f8837718061f0c27780b30e6221643f984ef0a2106560ca8bc0830b011c13a86b90d5a0e8c0c282c30ea60b0426286b50d72090c20786e90d3a1d0a207c06101e21bf403b8275010a1ad435b848b02ee103c08180348dfb013c37e474381e209d437686e90baa0caa262c18501e205fc46c82750dd61ba402887430d3a3f2c270868f183213148858a308e87021437286e706521d4406591528dfb021437686eb0dca1b9c8ab468f97822de424d868f14490b060c2816f01e2018413a817f11b2021437586e50d721ad435686e90d6e) (ReplayFast.packedGroup 6 0x2e96369863d0dbd2e8e295859e9743040c0d44b9f8a4a15325cec65f0de92e662838690972f19ac3224b958c021ff441f444d8cce1a92221c443003e11325c9c05909ae2e462028444971f1b64357861a971b1e941a64b8b8d7a187a5c4c5c50bbd2e1e1d886dc970b18f430c4b8390261f242684b818b5214942a74b7f866e3fc25bec41d09a1162e2df858a96f714942a94b798c7e18625bbc5230aa12dd607985df04123f6a5b9c5230a9d2dc621d861e96df404c8af4b6d8daa056c1ce4b6b8be619525b4c5ab096616725b3c5ad16cb06842cf4b63886a3ff25afc8111002150a5aec5f70bea00d25adc6af0c3d2d6618f9174964b0f3c37a4b23823a07021ddc331077506c659281b116463c2a5abc5170b112d563ee90ed20a643cc005827c96a7020427d87e096a3020c07580d0969f006c1354b4d8de21bcc2704b4b8b56168a3f1c7e30c552d2602c80a0968f474490884051fa52d161ae805b04e12d0e5a281f716852d165a28de703fe398a5a2c1fd03f208046f44b4383f607e47124b41a2121f5a59dc0e101aa037c6ac4b3987fe11d459bc45b14ee01ba598cb3119520c1465b4b3385ee0f9a598c2f905ee3342597c5b303d52cb601f846908b62cae53b806c965311a42398f56964f01340504b2583623882591c37506e23d9a590c20b021206a258fc5970e4d04fe02f826f04da00cc09f844a963b043c19b81a8963703c458cc0531f952c5e30a844b0b52153a58ac103040607140d44b1384da0f54584c26d04de0ce41b14b0781b6011426780908c77120c31d44158cc21052262c5fb09892c1627e84f11f392c0e378869c95ef16dc37a4af585ba1bd2579c2d706452b061ea83608e3b01fc17e83b50e392a0e87e82c8950320442c2478b84661e2c82e827a94ff13cc3f04a7980c608440684a7586120c8a539d199011d29c63918a6d8ef21442534c6630cb529962f98618947f0844184914094330fcc1fa83d11431287e18583228fb3018c3ec4a1d85fe43ca50dc3f514330cf47f84a17842a24f250ac5232051284e1fd845893cf1a1406849e3820205724d1c21d011e44243b2497b89be11224bbc27d0026116a4b5c50710ad24f61888fd8882b17cc32d425b882a096a49ac65f0cb5247605981929237133c04748ef8b6a153a476c03900d523ae019827086af0d5c13848e78292418c141470b82923fa438548d9817602e41fa48b18066111a2e0c7e104ee1c643ef85c0915f121403848ad9fc209ba2e0c5c100dd217e2ae821d230a052242dc53f024521667fb826a90af0c4434843a187421e2242ac3fb08b50ba633282e685cb0ba437882e485c3015c07582e103b3076404f485386220fd2428c615089121361b5884b87660fb241ec08d107a1ca2424d12300e1211e33282ea89bf102420386c085c7015c17184df0145143e171850e908b01ac82f874290831e9c3cd41918372064241ed12300d50e8689589d6832303ec0c8439987321acc1d0470da1d6116a290c0650e19147e28f8520897713dc25d483b83e242ea41bc1371f81064617e8190906701fc8ca482d81c247aa415c4f30a21209617b831c9047020457b470986021c22410c07b2335207e3168ff4903b03cc7e8481583e20522406c4f121f1202e03d91e690130bec87f409180f60242162c07f0589064e03e8192833301f40cc408d80f60232251c0810945128604084a0894b0204252408f80f6023a164c07f0591129e04084a6858f01fc163419780fa065a401c85710a11eae42b87aa8ffb215c415470790aa1c1a3f7c85510111ece42a87b28edf21543b7474190aa1d023f0c85922251c0642c87008f9721643f047c18f961f023d2c7cb0f491e0e3e587828ec31f2c3b047ed904620523f3c82310051f5641187ee8ebf208c3af47d3909621023e7c84b106d1f2642587ec8f8f212c416471390be1c4a3e1c85f10791ed642f88328f231f2442447878f9220823bdc7c910191de63e487fc8eef1f243e945f1903e17c23b9c81f108d1dc640f883a8edb207c3b84769908a20723aac84510151d4e42287b48ea321143b4470590b61c123a7c85b0f9d1d2642d876c8d57214c3554713909a1aaa2f8c8250be1005638980148e1f1c3c00a470b8e160052383c70700291c1638280148e031c0400a4747876a07e417e83e68e8703f484f473780ca45aa39ac6d10db91cce1e6901c8e630f3480844bd810e12f2053c083014d028e04180a2897f021c25f44c3810e130a32bc6e30cad0a3e032828e85170194145428d80ca0a321e2c6e70789167e372859e8cb71b8c32d45a18dca16822d1c6e50b451676372859c82bb018c0ae40a18106028204fc083013d029604180a48cb31b8c32c465d8dc6197232ac6e30ca901de030807687971b9c1e543c38dce0f0a393c0851f5d06ae04281aa835302140d441af810a06ba2d2c6e50b491bf60288fcc8d1f060459645d583022caa2b9c181163d14660c08b1c8a1f0b8437a44c58bf200d2260c6630de9127e16a87a1093b212c3c8445f81be426a0f1c65f0d4907860f186f303c1103e33882e687e31b4436c434b85ee038c18b419180fe07e41da834b03210dde3c488550e8e0dda1d1c67109c10dde0fc8375232d0d2e1a582c886e7175c2ec852b0b450d2e8c187548587207c3e34275853209d2143c1f706e2)) (q (ReplayFast.packedGroup 6 0x5c01288510c2a09c429b83490249441e35d8656a20b14dc09151018b56139a87fc1bb21fd1c1603f82370e0943fe06b808ea1f716dc5b941c9818a008c0e483bd0351433e01380170b5e433a4d1c1bb134543e635d8552a1ef1a6c7e350f585a60242875c5c30f0e1d3257ac0c7016e2bd419150e787a206aa832c0df05360bd43f08c0f0e324192872c0610d1e1bd2866d0cd08e6437e2378f78a1ab0184853881f21aa11ac67050a788e6429a86ac061103e339a853c46f08ea3e922a5c461214e232486a846f08d211cc86f854b1f25437e86a847308de429c86f88c8a1c3355c30450dfa1a23de286ec2fb21cd435646490a7219a018423090dd19ba118c86a8cd4a1bb4334030846108d6119466990d58a9643460b685e68a97009c00b854b219f16c422250cd80c23304863c46b197d430e33586f4a17707c410f50b3804e005c224866d088942a614a8eb8a14f429c239846f1bb1429e0308c4d08d6312a852c7db21da3fa48798009029132d63d087810575326665a8c98a1470c048ff50a18c2a2d1284fcecf052a3c7284ed02506a9426e2da8b72a12311a47b94851804e005c428508f89ba2bd2633c37506022f02620c671013a13aa61fc3ff094130160fb8c0498630fd46664c2f985e310461581b7187d30be6178c310372319a617c1bb036a30ba59bc013000a2cda835c3d120d5422e3338618a11317ac30050878cde1bd2840c06108de33927d8c6d31f6141f62af8dee965b0fec596507b852232ba83cc291052a32c27d3c0c500c638b41ba86291f12214c7d35075865e09442f58bb10d9a415a839c5230add23a631482911111228636986dc910b23a44508279110941c61288ec8996b0a4465a4bbb87ae2eea835c5ad03420792834c29d18f1419e1e686f4a0c716b437a50619b8e311c1518db4a0bf21ac8af4eab85360a5475550558cde09945c5cb8b06c11cee38f87db08de1cea599c1f316651c0e381827ca09f1aec35f8242a0930fec2328458a08f0c0c13e5045817a02ec349504389ae410620284bca06707cc83b45978b2e40b2817d027051d407604f80a320270f447db50118b06066227dc2f309f5053e0fb80fd029d402e07581c7013d14b6296840d0d81400617d82829ffb03a403b4ff58a0a194c20684be9b5f1f4c4094d7b9b5e157c6bd480f80ca063c01580d0837f203c0df4fd988363f462f686008fab1f544174b918c36186402f8b909f9b17cc32b4b958bda2e543274fcb867604bc1b34fc98bda209c3e1864e9f870f5c338809d05d53f06213843900693efe0e1900b0a893ebe02c80a69f3b3b8c77f864b1e112e362f68603171a20c274bc0831cfb19bc13282ec9cc7192c77c4e3b86de3a5a71bc0c30182021c3578d989c4309343044e179eda38941b88f109c0700ac1474de9818602fc04380850d6217642d24d878b62361a355c6ab0a831f9c2a04d9d8cce1bd26cdc5b909cd366632d865d0cbe1a426c4cd9b1b1206dc67c4d878cd231926acc6031aaf1f1c3d04d31865e0d3a696c5af16e5348e6ca81b719e1347e16882cd1aad226669e82cf1d59221e44c824b04aa221a44cc87b049a2262632c0870106139a60ec5ed0c0530666328c19036e06e46cc4c1998ca020c67a81b51a59305e24d864e90d3021c04285a910d121b61a7886b8f4a2012434c5250b450dee60c8c1d115600a405f815d028a030405a808307da21b41998735074a305c36883b110ce21ac364837b0f5240941a6824504a2092c43a886905ca0ca468dc63d0db121b601480bf02ba21b439a8c1782ce058c60b4cad849a2ec2632c083010a346c71b81bb1b0d306645583dd113d2ce627b8b389827304c72c4c1781060214387cc17183117c62f8870e9853373c0dc8d6a982f305c6ce81b91a61309e3dc87a89833306471d4c2581aa46840354c239cc23a140db8d6a9843021c042852b0b45307e01c806d2332202a60ec029017e057460e81670e69307601480bf02ba020c04281e102c61cd260dc1bb036a348a60ccd8b0376347a60bc1b5036e33ea60ac1b91a6d304e6af81b71cf9304682f8146981b0c1c60549a180b2028a4cec9a1133a10644c94c0b8472063a604c2330e01301e314845c980b03f46074c03810213e43f04c01856a2fc47834bff860208048794257852a08cc12b4bfd826e0da25fcc0f317ef081c0684bf581e62fce10480d097e32fc465a829f1ded2fc61598299056232625b2c52b16c92fbe2f6860697db017c4bd4beb81a202147f84be98996132467e4be78cba198c25e4be58ef61c8a5f1c0eb1a011e4601c84cb011d13ee16784fa8e5b1e443c744fb811a1cb48c844a589f6192c17f80db0996023c39287850f96128c252801316a606341644be1a33202325efc0e109de303a42dc04910b52f76331865697b70384242806c8e7f11fc29f873f00d92f661e083ee97af03e407e8cec97ab0c241fa473f8e7e048a5e9c10f20592f46632864b18bd2f3e167823723212f3602f803497930bcc11a82cd05892f1627f862308b52f0e105810902b92f060f890d502992ef636983ad0db90cae07680a2864b0cac05d8324977716e404e81ea87ef0c241fb4bb78a0e15c25dac5af0bcd2ece781836f1c0d2ec62f58602975f1ed44134bad8bd644122f0c5b30bc12eae1d88ba982660d8a5d3c5af0a99) (q (ReplayFast.packedGroup 6 0x1fa408e89c50ec21bcc2d385931fe20cb419e89d913761fc41a787a10f8e30a44a9c25112a51fc61d389528ec32e143f489c5023a06cc4e6841d0ec11fae0f88c0e8ec3462c5c286e722b21bd425f801f081610140a1859f1baa0ef437d8dca89a3047426887eb0fe220043b085451646144c0bf859e8fab095420e87d48fd32e143f491ab816e456425f40b78066007c05b5159819e02f48ac51a98bde19dc32747e98fd2169c4fc47e9970a1b9c24b86f513f617b44f8841d1362022c26887eb0fd21ff43e186010c9e18b433a8b02a32f465c32751a5862a1a8247cc8f91851468651c89d504aa467e1978352a2b30c8c8ac40b7881a101405b515380ae02825c2c3cf0dce461c8a986f50b260f1c7f886bd06860cf45c2919f07e92e1605c80cd097e007c20280a105da2e14138484186f221046985199905e20c43d287e723320d4a8cfc0bb019e0c7c25f82eb003e02828cdc67713f946663548544a32f19d4316869c8fab30a43ea84d0a32b186c7fa869ca31714cc0d3859ea31309445d851859f12118c7c251538b5a454a8bec3cf22fa2c9426c82eb0c7a0c7c8c4869ca2fb461c8be83cf164a136417582ed063e44348c2517d879e0f0c35e8b2509b2134c1768b8522f9461e1e786e70b561bd28c2ca1b019a08349088ff722e9286e0d58a1aa2fb0f0c1e3834322fa09c2592c6e71649460e05e9210a30303341fa517f806248428bec01b003e06ac0669210a2f710142a651798b62177a8bbc6d3200545d600f8270a2e716e41eb86e70de945c62a2916f8fce20ba8b6c40d080a18628b5c20b021206aa8b4c6d10ad145863cf8354a08f263c1d38a34941f19dc507481f903e411a8acc5050d41455e853817a8ca317bc33b86509ff7106c7fd40c7818e00d28a9c6e51649453e21f914d84ce187a8a4c63f086212428a3c43f09d54076101822e9a3f1b9c80e4c0180ce300258bc05f162d217e0fa885e8e3b07e438e4287853e0a1a0a3c0d7028d1cee070873a89f7036427d48999a3e22628a2c0e70639450e06e821c8977038425d493d810624f287ac04321e93aae14f8eaaa02307ec80845e18456178212bc03d04ad301e27f8c069237036c48d4bf986122fe22c5c51b0b15450633486a490670bf4419482b81ca20aa412c0e31049208e27b8822a25f0bfc89748218072208287bc23f21ed0ff627783fc920f083c483513d841e03225d4c3d5175143fe02090fe988316e4620513b861646ba89cc6651f9937a63688de897570f545d54853842a214a5b2c5ad16c9202e06a880aa26b1b9437381af00621b8c83780cd242208340235113866e444a5b5c66116d5165e10785969d2f0f4c74b4ffd809a3ff258fc20f163d44c6335865f0cd244c405e80a5014644a400f84c2a26319ac32f866923a212fc894801f014d44b63148702a2531bc43779127834244862cf911f8d7e3fc21ddc07d00fe0eea88ec6ef0bbd446611c828ea22f1ac436e51158d621b62889c3cd078532b63188caca2230c1c146510f8c62093415d8bb110521dfa886c02f003609c2535ca6b0002003453d510b805e1b9c1e583c3204e0f4429581aa83b303ac0ec50f787020a2a59bc239051509fe59b827ea1cb17cc330861a97cf2f9c32b50cf81be1c0a1cfc6bf073d433638c806ca1670cdc1e683c4a14f278c0be434b859a0d2a381cb370e05427e119829304f5400611b90009c83016c0a14c29883a2fba60acc291cc1009e0138c151c8142062d7854e903f429c40f505581e20ca2823d0a719c211ac6734fa7883a106c4c8483d807220f22cbc1110b2d24f603080e912792c9e0748b269a4b1bcc37782ec986314942cf44a1841e2e821fec3fd09921282140c30106da0a0241ec0d51079244e088859b2059242e06e806a8843012c23c85ff0841241e28185990bad24161e9905491f7198c2fc84b10ca923e647c88fb120e094448548fb8496093448948f991f2241412a88fa95eb0c8c33583288d1708441fa46898d12033c34549a38d5e1ad435d902711d30c1c0c7488585ee039c8d3486580b2027a428c629208d005e031801710a211cc2378e2c90a3018c0308c6308d631823b7c5b903d50966394876f04b11e2e2da85528a97071c05041478082268a064c599035503160f880e3181d02de135861e802f152c07c811508c201940318061002e11cc01d846908de232486a8f1d1f26433c0ba822b016e3d6c06f845f05360bd438c871b213241648858ecf0f1608cc1b58fa704f902de0c080c7018a019401190f715ea1bd48028d75079e0b5c0d4909f1cce06e44324027837606d46924017919202dc232846b00c2334c0328c9521aa152c2af90cd022a118486785e7002e0ebc442401780ca018464a80c9018e009c00b8d2d10a21124640863d1f8e1a4465788e919c502de2a5811500c601840ba854b08c2018486a8cdd08c613c466a910d1192433c61890b3016e07f48408ccc816f03e4030814721961d1403d80810002416461d8cdb09ae02da859c0610d1e031c06d80e7187632c487b8af4a10311840308cdd08c6335446490cf0a96045406480c503fe07dc8408c6f039243948598b8116e6176a618c06100ca325c06380c506d60dd4618510d80ca018464b80c705ea0c0c65891af19d144160ff91c2816f02dc0138017014211140d99104a217) (ReplayFast.packedGroup 6 0x7940f480eb0145404e00e803308893f66215861e9e7f16e43368099228d3b2e28185d89d932e7c1e14dd5810a0f1a5efc19d1fe12e7e1a1834500692c2e0408bde9603101425f4af98dce0d0c2fb86c095d316dc1e886e70dea199c56549978b6e265a572c24b06992b7e69e861895b3148c2a64a0b842a0f1a503c66d152d280e20284c29353148c8b447c380aa027a05bc0b718521f0a4cbc1350aa91f0e3e18ac8907f19ac59247fd9aae2ec23e1c0b7185202dc24b87c31416474426185050066007c20584050faa45a450386ef0d3a18b4321827115be2b6450187fd16022bec57089a90b7e106483847fd8bda46a441f87fd176218041288419132d281e3e180b71416281c2614adf95be2be422a8b0a941719a42da8b9f2422281e205917a8f8702dc29285a90f8645ec25f85050faa37544ea4a039406282c22a8a0695b32b94574845515b137563218b810dc2372e0b78492973f2c948ac47c38cd202dc2d485251b961b9c37a84ab0f852b9e2d48b9e8f872b1433484970a9a10446ea862d1fa2209c3e18ae69bab350c581495384aa254a6e5c5a90a4a36c621d854c9b570154076809e9ae70a6c65f4c298b5e177a5c2c6bd0785070608a81c093ab16a4292854d170226ee202805d088d1fc64028bee887f16a429281d380be016c2a940b78fe2074c05b843f0dce19a44dd8aa68fe3074c33489d48fab199c3ea41d3887e47442618031016e074c3f8915883a70334067866b079e2c940e98aa6961b1b9c19e86d30d812bb619e83ca940b106c7ec8541105d243637985b311f306ac7f846fb84aa09444a640b7887e02dc37786f10cd21bec2f191d1019e130c01880cd045623e237dcac9087e02dc33484c323a214143358033003e199c13984052262125c37d8ac5158e272c54c867704aa107476546fb921a209c50489b5140a1bec20e8c291e7e0b446b94a9b8c86123205bc43f0dce02dc54d85b1164a26ea54dc43f016e1b9c8e884c3019e033401889bb079e2c940e9c5b311f102de05b81d3152e24a24edc3a70699074e21f91d10986033c06685050066007c3ea827122b20f3c59285bb05da074c4ed4a978dce404a486c7c31219276e50c83c693ab45cc8be40b7952e02dc21f86e7159226ee8ac89bb23a102de54b843f13aa02dc8ac921093ab275454b89db023a10fc373849713762b144e5825515da0d4c54d832f0da628b254bc1b3087e0f3c8be91d10986033c066803111f1286e075809e93b706cc21f86e713aa45f44fc89bba2b226ea4eac1b3087e474426180cf019a00c48ac83cf11f12746282869c937748445a385b10bc61bd400f81d891f306ac47c490da352282a47cca1b078d13463168bb0887f10fc26887f090030e9437047f1a23a2a9a268c43f092e44a43f8892f0cd21bbc4ff880111f2134454f48f98cce447458648018cd627423f8c43f225226ec400890d0fe2095420e88f9223a24a2436c6430dc1151e43685468fe310fc33386ef0fe125563b887dc921b10fc334911d153123e608e919917dd200621f89bb2252199c3358497152e275440088f91219200633586ef092e047440088270f8646a42ef89da900310742f6866b18521804128862d100220fc8d4895490031e7c40085450d521b841d2834e93ab19a4335911d13a92a5e333866b223a276247cd1a9107e1ff447c49bb887e44744fc46f7865e1b34389443f887e1bdc2d585df154d2426197834c900b355c1aa443f8dee16ac2558b85121210fc4dd89290bc6201454b4d4fa3461a926a1d1b30d4934f635e8ff0887f1bdc2d585df087d2a5e31e87d5143e1a92402c0bb01e61ffe34986a0887f021c3738b850dee16ac8c5890903662a5c257849713f22b2437a811d0c7a23243ff852b0da22e8c36f83bf074a1b042fb8035158e10fc8d48621107e09148b047ff951a18f45588ba50a2a1b1c2ba8a2d0a860cbc3ff88050e261e941a985e9048a186a5d2c3af1749346e3688d1a952f10c4275913f2291242637b85ab12122a5c2ef8928952f1b9c523c3d10de9242637b89090b56177c5644909970a1bdc48485ab148e34f454b82550bbe047424b8aed06a60cbc5164d3d8bda047424b8a9704aa1b4c54d87a10f8e1f4c8cb860295db1e84575c7d315cf46a45634a9ba2ce0d5254bc5df1395291e2d587f092430ebc36f49098b56177c4fc46fb8cee282a268c41d0116134237bc9bb0dee248c5c291ab0dee1bec4f94761862a19d435046fb93762e143738aa7138e456454b8aa90b4e12fc04582550dea00cc00f840b014e09cc2cf8d43077a1bec69e46f793761d844978b8523562e144dd87611222242424b8921125617b412a841d22b230a425f88270066007c20287c304e63b2437b864e937716b41e891268ec32e148d58b850ec227fc08e81b3092e26ec4e8808b15922b3c2d3841d09a128e62d386f493772e1457589c515da169c6d54761970a46ac3b047e984f2353a3eac63d0d391d863f4811d170a125c3b089bb0de6169c2c885931fe20cb419e8a3901161f545238a9b069e1e843e991a916152a6e1d389a694732b9c51c91a10bda1b243cd87130a2a45a457249bb8fd21d8424b811d036626ec54d8dab84aa462c5c286e722b21bd425f8033003e102c0a182730b3e36c41de86fb1b5526ee04587d50fe3177c5624761970a)))) (q (q (ReplayFast.packedGroup 6 0x49d620290709f9b19847e6451da1a61c1c28e91e6a4e712cc5a55271861e0a32698c11d1a6149be09d83688f8b017c3e28272a4db13bc286526ba37e00d40948362a4d30eb436f526782761542206c6bb0b3e168c2069070a4cb1b9483152638a0612f240cc5c30326425c40c52618972167292fc05f23dd3e7e27c84f30a023e7a867c2f5219d497610181a8a4b7039c28640158fbe005292cc1cd0355495e813828aa4ab00ec07d81b501ba064c90b806ca4a71324210525189fa4122927c4f10abe4122926c4f707fe1162925c0fb03de064a8a1c1f522854926084913c8e7f00ec39f524787f6119429f841e8e271c4c1be4c318b5230c2922c3751ed51c4e2b08712a48718a47b7524187a20f1291fc43516f138261b7836d1c1148f63148c8ca47720a45d8824505cd48e61e783c2a46f2e1491ac6650cad4636138826f07a60cd48c6473b89e21cea8a2c2f9228946ae1ea91aaa41b16c42f3514f8ce2453a5b8c66d16e124f610a893c85d30f3c17450f581b243d25d1c5a7174545f62d6917ca3e719bc906510b879a47ca272c3432215138e27286ef09c51c36314870d10a148ce0f891e694f71cec2378fe9102a00440018a7a980b01f46025231a4020262917c8290c1148b608e915ea4570f4c37a522980ba1112913c30b17e9350e6a1869ca44b020c04384e8a447021404385a2870f0e1c36052218d621acc089521f87a2021405f80c11432375290ec0e90145486e2fa842d0c31486654886771525031e06080c6a42f425c38d52158cce17cc5c88eaaa42708541f9520f8a4a14a4816520d8bee097c30d520b82ce15aa904cefb052a32e236ac6d502b615ba903c035033a0f1a096c269025948163438656974717145d152018dce0f4488e424f849e45528ffc42d0a4e154a8f7c08723dd3cbe1ea8133045207aa753c215078935466a88f2f1ab60b447584d519d4e0b341698d509d4f35041678ea6a3fb02d40608322a2fb067c8be518f8dea463c0f351fb8616195a6b3cebb1ace0b4c7a451f780be186250fd045143d246e022891aa2b31af411d9158a3e70cdc1b151f1841a40b25a7c02f169d47be2028034a3db199c34e51eb829200243f051e781f205228dec0ed2379478e32582c4a3c3484c02351df881612f27dbc5f31f6d47666608f4905363c0a464c0b91191475e28a884e825b0f5409651d5861a063a765cecb0b45473e0e381cd02f947362b18c049d5717cc333865a8337066c2cf4ca78c522cb2096cfbd237e04b41b1497392e6259263dcca718f63aac74a51c784960ae28e2cf511d820b3479c51c1825a00d28dfc339067600d28dbc33f236d46f682286a0a373084c0bd4f4b874a05f22f1c5cb0bc5329e7a58ca69f6f3edc32b51b7868200d28dac6930d4546ce7a98ccf05363c4a4b9c3dd12e540ae8158046a3633c0c75d829519813f2e7e58367067200d2519ca330cee28c28cdd19b13fd3d2e15382911919330e6618f4b05363c1a8d7c1eb03d2088c81651ab82660da2653ceeb1d56329a8d4cf6d0b0639628d1ca5907ba289a5f8cbf1056e0acc1508c8aa343041408386c0a333199437186f4a32f08242ec517ba2f63bac1518ca692431b4c4904fb787ae17cc33286e30cb614148cb8619080a3edc83184bc9f6f0f5c33286e31f6d465e2f986650cb614148cb863d0d21465e8b4868715951c7611b871ca2fb14cc2cf517b853a0ad4646517393ca45be1ee89eca2430f5c2f986650cae45bc0d085ad22420f1c1888215143145be50385f30cca195c32d8505097a101430c863d159645a633283d70dc644762d986f4a1c3112c24744a99faa2d1c2548fde9d9b43841a64ec58b66179a610c16b091d2fbe02284fa96cb145c28a8aae95030264505c5b322c9232605e85da802f005c45c486b8b6e153a3f8c7f10699216621485528d5300cc13745878d52161a401c32f0d92200a367c66909d517363c6850a86e719a454b413190d6151204cc859158a21642e6901f026202645648acb157627e488f895306e616dc367437395322b2c5648aa70886145c20e849b17de209c80385850b7a02dc20e849b04da3b12098d01f0b9a21641e886e706e616dc37a867302622b2454c8abb0ba227e424d80b704da2ac437d85bf1d991fc66ab8bee86e7407c2e6813115922a9c54c8abb0a2e126c7d885ed13f22aec5588a2d0b7e0dca367c735074a1fc22e6c3d10dce16e45b38aca8263026409843738d9e2a0204ccb6511920f440d08ff1067a17342d685cf0dce0dcc88e80bb16ca17341e8852b03421b447f885ad1842026425f856f003e07940518a0a813316b40d083d1095e02645cf46cf865e1b3c401511f8da2400a3f8cad916e6104408a87f096cf19a437a49df8cee277a098c1a107a2447c0984a0b82be079a098c5ad03420f445b385a314163b2a04cc131013207a28b0c279221d36be13c862a8c9f36bc3274fb3806614d269ec62f17612bae12a890895d345bc3044859940e2ba41e886e715922b2c5538d9d0b5a2aec28b8a9909362bac80f8acb0c7a199c1e88d3d10b12bae0bf8fb315d6204a8acc61900be09aa8a4c0bd0bb1451e32083f0a26341643eb5129a00e161a4edc32f0496276a893cfc10c312b7e19186a490b32b7c42c861aa23b0fd41e350718a0612fa5bcc66716f1216602f885883cb) (ReplayFast.packedGroup 6 0x2d94463c189201122d6443865f0d3a1a146a786a50db238dc5fa88a30de6179c54648b3951a228e32f86a5103e03c403b8053113f227c238846708da3e4a44fc89f1f2a11947d2489f88c611ac7cb489b81e222460298076911f134c2c6928c911700740198448910f435445c487b8bde305a43cc0871269219e3368866804f009c6c648678b6a10ec912485d803200ac138464f8936193c2c2471185460ad46da42738ce23ee2010c02104e513e66918d8280f334a471981b91b29008643d8883004202fc06180b50182380c00c802b07ea01e444988b7064609ac43b407980f218b494088870db101e615a82a3004202fc06180b50182380c04380850c5a01e42d285a10d761bbc2d388b50d2623c427c86231df113e605a80c10186219a03cc021017e030c05a80c11c060a8c43c8087010a01e47258ee50b06231a03cc021017e030c05a80c11c060a8c43c837b010a0fd45a18087010601e442e8e511a32378c72784f908ea03542b182fd0e22493242ec37b018202fc1fa82b50546008406180b51c06021c42e8f0b1c023bb42c1856308ea0ca4470911f11c921e606080bf07ea02147748f1110ba395a43bc2a3056a0abc749427390f609ca43ac085067a0f2215fc1b91a5509ce13982bf23fa19bc96680c3018202d431688679a860ca215fc2bf018202fc1fa46c3986a1b0c61982cd186d1b0e16782d118f10afe139862d0d860afc45546c3810a0f1c45b86f10d850afe31682bf0d86199c46f46c3803200ac3708b8f076209aa15fc89f0666020c74b82e5112e091444183a7069a1b643cd86c30f4e0f7495188d484e709cc43d80b5003218b415f8077200638dc65a88788bff33c42ff8cfc857f030405f80b501060064015808507ea0ca463b86b31c6e21fc1e5817102de0ec40f08271057e306443b88750c62219a443c087010a1ac46f485a70b4521fe31686e090f718b44904879818202d43518af50d3909ce46a8273114618b431388cf0c62030405f802b0da60fcc934818f10fe23dc64742739146030400c802b010a224c19e83c904e6222c3138879111e221c0c78c7490f3189c00c802b04e618c4060802b031e21ec43c825518e9222e00c802b1126021419e83c904e6030405a88f31136224412a818f11160c8c8348c749147228c63b48a597a2315a451c6af0d660304015828f017e02141fa83cb114622d445988a4916b030c06080871b3122ce47a88b50c4e0f7464748a386f60304015828f0186191c3498c5f1942322431388a307ba22ca644cc890c96326a650cca10c96334262fc0c100560a3c0438cc918be324c699837511454b5e0db821ca5ab43b422d5281818602fc1f885da98ef18b436c4b7f87e2176247bc019005609c404288cf112e220c1288c69076a31da45bc085079e0f1a449c085079a2dfa15fc08305ca224c47b82bf116d30d661a8c7705a6327265ac0c301821a4a1a8ccb506a143e62da843b21f22dc25a5c0310a622d2c940859ca5a70f3c1848ff1041a0342968c3cf1d914b3e2f98031068a48d420a83c90a0a069c25e52cd810e10528a6c66f08824532965c3cf05d24b2617680ed014128262fb825f16e127664d18656936b177c377869c934f141442b496192c2282412689b491d7017c475844892a7254c4ec824b134d1e763ce87a8a58f03740364a7794ee493282bd0570c014b1611992c385ea09f204bc09705dd4b0684687cca57f17ac37b52bd83fa479a95dc0e11795178e11385e2a5733fc41f752b7a44e1a725bac6a516ea179a95ac95f023a2402923c049248d36be3668daea56749c4888869e95cb0cbc3668279074e2b9431587b50f352bde1eb8af6a56309441d3832f171940be186902ea55f102c2ca9210a55b11cc64048b1803a22c2955c33906c14aa6337861aa54f11ec7ab4db18b6a36c2913c507244d3a9e1078ea6a54b14ac8ef52a384f20ccc1bc4c99a546326464352a3a5460a6c14a8eb4a5473a7c1538ef69dab13c427f8ed4a543038406e8e78804b00cc0158025003a0f44764515184722d1218bd151054e0c5a36ac5230da94a7e37285a90de94a762d385b303554a6e37786f305d54876026921ca25b478420280469c7301742a643b787ba0ccc1db49e9a25a27a40dc8e38a5330b4c06c912b0f2a0c6294bc66d0c414a5608181070b3d44b60dd89e89e3706ec0da8d189c870d8c37686c09c7b298c1ee8a309b4b13fc8964d9f81aa01ba6cbc1f301ca09da6c9c5b50aa934ce31386231e35348669081b9036a34ca690cd21037638f2697cd2f19e536366818d91036e368a6c2cd8d036e367a697cd85036e365a68eccfd19e613fc11983fb08ca1c324f4cd2f036a3472499c4650a7e24ca4decda51a0e06dc6c949af837606e4721425984b227a412589bc84b3094412689ae8087010c169825921e9380e70180d0805b00b4223529380720232948cfe116894a3e281859920814a362819040a51716040d550db8812111a18bd0db062d4a263a8821ea50f157c2bb5285807201b2941c10d02b949fe00d927e87730ccc1dc5281841e06a293fc031088d0d1e0198031068e137a6f7cdf506da37ba3bbc7770e5d49f63378618a4f70e9c4fc493f81ca0872481c917120609e449f467996aa116c00680130cf149e618591f90ae149de235850a881b10342d1859f0c3a)) (q (ReplayFast.packedGroup 6 0x33ec6758ced178605a41b5839119f233cc14c8c7793ae33d25b6c951010213bc07287e11a652b7605d80bd0d2125461798cf4910b378c67b80e7054e00f403787210f2e1c6484683191a12141c2828d0519fe212e92687718ab6340a18cccf7054e039c17c83190c770b3467a433f9a0213c46838421067e33ba2ffc15d19d50cfe11c82e5005603c4680801d00ee11841838cf500fe019439c8af505da0f3c7ed8d0507e620ac67d877905fa365a0a5c33f19e603bc58c8d0319fa17fc17a829906e2340492787db0fba3fa4829814b001e09ea19fc315029e34240778061061e063c1468c0b19ea00ac19f8cf105ca340c0b88165059a33e467582a50abe25442b58a1716d9053e31b816519d6053c67b817119f21fec6798d0305f213fc0778b1919fa119482487d70fb643b487e8fe90fee18ec1b5836f19f633d4103830d20760a3c6788231059a212c8c8463b80c2052c0a68bd703da07f40ff808519f6341418680d11a02140c63b925a829f18dc27f8b1b19fa340c23290490fb61f748768fe920a61fdc0b88cf9029e33cc181862906e20a0c007814a829f2c6c67e814f06d644420a7c0ef029e053467681ed015607fc04292031a0a140c67f8b431a0118e69018cf31a3a088467a46379506119e2af8d0288af038403744219a0603bc030845719fa0fec31c863719ee014467884211a12119c15685ff82e233e2210c5ff19e233f41fd862d091a00846f184f10616489c682855b08b21f5c3a79253084233fc26385051fea1f6430e856b15b9115e01080ef1bc6018427880530c6e00341ff8cff0c76380c28287710c4e115c679830f01a207b41038cfb110a33dc704877b8e9a1dec2be47719bc613c43b8463b80a6378c2788d090c4618ec3b8ce3308b918ee3cc8cf702e233e4311863700221f6c3ee8fe90ee218ec15082ad02ca33cc6788ceb2326157c1b5814a8c6f378c71b8d090f32188c5e28cf70fba05c43b88cf90c760a84156863719e633c42fe91930472463271bcde309e2380c22c8e338abe2a0a701c0211bc613c43ed90ed1fd21fdc7018e09135a33da704c0ef00c205c4185922717f233e406887d91a0a33ec1018ceb17ae0dbc8584e038fb61d546f185071a0a156c2be49ad81ce144231ccde301ce13c44d6863892ab1fdc2884639a49e2a0a233c62319fa17fc2338bc512aa18e2396c2ff058a1cb43414de98a064aba3a1c74319d9360e03f904c8ff734043cac3030c5213fc0738d9918561e5414c8cf902e2340c6778c3508d61fdc3fd90ed0ee6116c22e868307f20ffc6c1855b0c8e33fc68285030a1a12fa3cacde31bd21e548a24de98c5213fc876912b08b6004c4284de388d6340a6ccc0e706060a6c6cac46f1b4936362788d009b13039c6804a8382ca33aa3b7c4f51a0114360f6821903e207bc6758ced02121664924902d07a21dba057c4c703da02bc67d81f903fa33b467585992492042454b902c815f140c05580af03da2e6c1f986470766143467a8a830fe9360e00682f901ce13c48d3479989e211b43cc9145056a0acc14e82a9185633e46798cf102e246746778cfb03e6360c5e2800d1109360e3cc9145055233c415a8c2b056633e40b88cef053a33cc8ce8cfb03e6039c17c84f121da43cc536c07f19e91e6623680e709e229b43cc4d338fe60394695cc351a052f66681846b1a012cae0b48c2b0e1b11cc68140639a4607bc0fa81f319da341467d8bc30aca159c59a8063205e33ca031cbc319ea05a46158d0308e6155c03188531a11018e0318c07000e2caa031c4ff0c5208dc03f830300c62cd4386845b052a1f7487687df19e2414c391912f06d634ac8798167165a01b46778cfd006e07bc0fa81f319da341467d808502122f0c2b385651fc22f6426f80349a570374691c16719dd08861108d070542344268cc6fd19e205a41498cf8844301fc181862909fe34440b28cef163633f41fd829319e21bf42308d011a06116c07287db21da1d443fb90f3044249dc0fa81ef03663264682924919d934460b48cf896df2dbc8ae4d0b8a9e40545d04cd199a233542378f9299a3118c2348cdc9993027c27549e993d23622661ca2f07ba29824e0c9b907ba2702650ca2d07ba297a472c3cf11c9326e64d82d1059a344264dcd0b059e37ca0cdc5ad0335193e28d864e993331dc6eb84cd1a0131de26784c919fd317e62f8ea105ee3a8a62fc2f305fa3ab2627c699091930de0f8855f029930d6278846b0a21307e335869c983303e48654c1780ce05f25f8c05f08952f4606a8c1e96cb01540a14b5f80ba050a5a1c4c924d92bce0aa856e93ab03842428511207201b24c9d2b5132523de60682ec91eb303c85288f380221162478c3a51c12385a472c3c9041a0f0a470c2270bc9237e5f8917b198522d6107858f20dd228e8ac826c90ef145c5af85848e2341843888c4f053636f2388c711053a311214bcc99052e21dc4518c99052e21dc63c48b392ba1bec4c4429799320aa415782971915228e14e8c748d3f197c8fd86870d3d221e443865f0dc61a9434e8d4f0d0a1b6435886d11c6e2fd445188b30de6179c7ee85d90172083c2d1927313aa2bcc87248b38dea4a7c2d78fdc91471b8c32f88b50dea1a7436c86d10da61acc45186850b7a22cc2d3911d0bb63a9c5118a8714aa247c54583dd0666) (q (ReplayFast.packedGroup 6 0x33ec0fe8ceb03e6348a3a3c4ff21c5053e23087470c5233cc6068d0319e2053c415474787f613c4230849188b643b43fb882a860b33f41fd84f1010e11840ab80090a060c14684849119de1d1c0788b2f24060c246798cf519f618a40f992d517d11d1e0438503060a342467e800918561d1c3148cf3181a480c7198cf08e8f13c40ab8b2c892313c467e81570012052c0798c2b2406329c67943058a0633f4004830b165e124434c83051f8e33ba182c6990012140c1858b2f185613c40ab896b19ea33ec03f81f305fa0c1233ec67d040207fc67d8ceb08de13fc3a381571a06156c8f447478c5233cc1c891108cfb11bc0ab84ff05fe01fc4a287e104ee3fa438c87df0cfa18a46798c0d222233c41b5803d00de239c675856311e642c233ec07f05fe13fc0ab867c8e13063c67a82310db70bfc8f1463b8c761b6c679463b8c522edc68445218012052c6778c170cf633fc2819203165e33cc18586291a110f9e03f82cd20950e5e85284588697002417882f9165e33da18bc4851a050c1687991231795055e07080e506090026004815683db118c50941579a02055c67582050426341468185e508d6156c0ac8ada801334040ab8ceb041633b403e81ed001233cc1028cef01ca084467d8301042634142308e0282af340c68084f1001233cc2af815719de052c1018207185633b467d80e10e11055e68080e5072e00246798c3702ae0dd467d430599de052c615415783da0844106821519d62f5c8e18d0480d7037c17b8316801300240358c2b02ae18ea035c3050012081467780dd042634141088cfb07ce07b4035912319ea2fa42798d00860b032c01e82c3981633c2004c2c3060a002467543058196063c677820719f6080c67683e7047e33d41e583b5044e25e2004cc2b07ce03740048d091dca08e46788cf5007a01ac38c8721217a1e5c1828cfb0a420d2c599430583da08342338bd70291002661580dd07ce07b43b7883b001200040018ea1219500261f3883b01ba07b4182806b00123042182c3e703da037441d8845217233b4182820d19f50b0e0a581771a0633ac31d836b19de0f9c2af8c370e960b0c3a3856b11c226923a3c63b07060dac1078ced19f61d1c67a463b87ce032c147823f19ea18ec6758d030abe2f3410a820f19f633b41e583b512ea172c4bc4bcd87ce032c147823f0c7633ac681855f029615ac2f289a48c7733d4108820b0426056467d8ced0796341468183b50ab625d21f3c3e71cae33aa1f3c63b029633bc065828d06d60f9c681463b83da032c6158c0b051a33c47538cf506d62f341558d0900fe0bfc6758cf9070618ec6808cef09e203841018bd721953b96065818e9d4f33c415782a71667341c5998cf69caf032c0ab828c90770dac67a82ff00fe032c147823919e200740f680b9107601dc2308d0309fe157c72b88f4907730ac3b7883a8c77032c31d836b051918ee2908d071856037467d91e519e20a9c67b8b330c763422599c0b9019646b231dc1ed060a13fc31d85631a0a083c6768bd700fa432a31dca6d17811486615863b0a420abc3a1cc0d19e114862908d090e860dac93847439856037423a8ea700e2341438c820f217a1d0a31dcc2b01ba33ec0f680cb19ee0ad431d836b21b20b0c5998cf5076a3b9231dcc2b19f60bdc06e911919e20c5e31d83168a4330ac06e85211dcb33b41078d051d4f03742b184fd14f63402290cea103da30ac03e862309fe11d48788521055e08e4678452181fa01f40f680cb0a413a8617f8cf49caf03946804be78b2a2f9c9574a83842205724d1c46719d50f9e68080e5186e0e5e61a87790e990e3e680814b19de03941cb838f166a268c360810d072233ec1b58cf509e2055c1f348e7860e30341468bcd19e11086278803d090e115c391877901c214420a7c04b07f6039427887f70ef243b4927904919d6155c2ad8d05042633d403f823505fe1c1c13b80f71c6e05720a5c14b1a0e1084680414b81de053c684814b19ee18de18591ac829718dc0a58a82801f03bc58c400b83fa0dd400590f3223644ac00782828017002400588e69ca30c34725c7fb19e538de0f881f319d60e4467d4e339a0213c40788c2b1a02034c2378a71167922160ff81f519d633bc0b288851855382601791d49c0713cc8d34d978fee1fcc86991ea982f021c0108cff1a0e19ec6804bff8c4e1a4434c8d06965f018407880d0880349242cc8b2f07a24142114cd050ee23414386908d1b1a034c22c8229001a001c67c806d07120e148918cf317fe33ea114c15b1b1a423411483a5182d08a610c8be3045208b42378d030ab624e439d904908b21d542008fbf0aed34ae03380f31e9534760f982f70fc10f9e0f9807f05fa251481991d303661d1c1f38ced076606a25f4c07f05fa43ca13dc27b20ba01c25e6c2ab052a33e41c48cf296db137c5e6467b9bc6039433d8cf716da1fdc695484b87a22cba33dc0e507fe13bc03080f116362fa44258d050cf607cc0f881ef19f633ac67680851a06285c93b8d090fee43b4926845b0aae18a45e1839119e519ee58d8cfd01ca0ffc277867b08b643b43fb8b428cf72c6c5f480f11a0603941ff84ef010249dc3fa87f323ea1f8425182f10cf646b4684484b96362fa407284ef0a161fdc876884a96db43b4926855722562db40f981f103de) (ReplayFast.packedGroup 6 0x33ac681855f1a02340c23b814b19de13d40ab838f19d607c456d85e50cf60fec1cb83c199fe140c1a5438f9a020e3c0a58cef0046002459a83e703ea07cc0f78d0519f633b42b3867b19fe140c2868599097a40b41e0852c87cf052c677800907ce33dc58d80f1182e14bc23384991a1234142818d03060a18e437e8cf08a5f052c67785218cf633fa24cc4f307ce33dc58d8cfd02ae0e3c2ab846307f642d2233c50506162cba1c7c14b19de36346818d010cf611ac67f840107ce33dc58d8cfd07f60e3c682855b08b24234699438f804600240ae8d01029633bc33d8cff08020f9c67b838f19e62c6c67e80f1010e055c6c68521060a140c1a08d19165e0bc45aa440199de00240fa81ef1a0a33b428184010b32174a1f3c14b19de13c44a88157043e1d8c53687e0872b07c42af8396868313c42318854863b33cc17a815709da1e5468485050a0e33fc682808107fe378c18e90f321da1dc422c431d83ea33bc0a58771185612649264281862a34242838d0502ae13b411c8cf119ea0bcc44283e684430a6c6c4884882a7340c239919d166e33ec1c48ceb0abe07f447a41138be6187a057c1f3043d008e6c68d010046119c67740238a5e0a0c0a58de3185612641108cf31bc600a401183951a120a04682922719ee14bc0a58c2b219e189c683815319d625e418e8341050629b42e081fd19f625ac34a8507022633b4018924d08b233fc0098599015e12f2297c3951a12088467982811a0a008c014846719de052c9138c2b053633da233ca6d05060c740a98ceb12f203dc3f54395850234141a08283063a054c675897901ee00a4004839519ee34042338cef03e229ec6158b2f0a0633fc0408c0e88cf0d041408d0500460e5467b8d01063a088467989790c5200a45fa8de30a06301c67f87dd0ee622bc34143958442392a1a0c31d044233cc0a98ceb12f20a0c1a08d090c52002c67d83091ca233da1a0c31d044233cc0a98ceb12f203dc1888cfb19ea07f41ba90828443054c675846706820c1c67b8d8902a633ac1868cfb03fa33d403f897901ee00bc110434182a633ac4bc80f7005e0a0c18e8a6d051e0dac88d81fd1c1233ea18ec15313450a060a98ceb03fe158c4bc80f7050629b4607419989fa4732089c1991a12044c679815319d607dc03e897901ee0a0c68084f1239a432c682836b050106660898cf3063a06640898cf302a633ac1848cfb06ea0a0c1ca41998506066218ec7fb19ed06660a98ceb022633cc1ca837519f6066400483f4833313fc0a98ceb03ee01f44bc80f706d60a0c8654113805e044c6c488e919ed044e0bf8113005e066418e411382a6008c014802f001213b427f84fd1a123414187828f01a20d0408985330a5e23221cac4ff063b054c675807d03ee03dc4bc90ca85030dd44298cfa8443446c0ccc36b0515054e11081531a120c2c67b830f19e60a041888cfb19ea36244bc819913ae0db467c816918562cac03887210f2e0c72140c29b0532344461541998442054c684830f19e60424676831119f633d41da8237061633dc6c48281019e01f44bc80f700621dd489590fd212e43cc164819909ee191c1ca415385020424676807d12f2054c3b782832109054e0848ced0442054c67b830919f633d41da830719e608dc14080cf12f203dc01890fd212e0b240cc86470c960e562c0921119fd054e3fd8cf3005e054c14542818442033c05d810919da25e40118029015607ec0f781f91a0a33bc67d8a1702962fe41868d09185633dc679829b0e1a3692110c2811a121df401480230012088406880d3142633cc0848ced12f218a427f839519de07bc33c439581a6052c5f18de31b4a30aa140c77d0052008c004822101a2034c1408cfb142633cc0848ced00fa04340858979166a2134323839519fe36341fa8cf506d608dc4eb8775225643f48fa90f3059206344ba43958ca60e54360484d84420a045cd8cfa8cf32f6433c477d8052008c004822101a20a0467d8a1319e61df468487fb19ee2cbc615829f19f20e1446c477d844200a45098cf3179a341c1408cfb00121a441fa8699070a33dc14c8cf8872b0e541fa4221850233ec5098cf3021233b40858979017a13b4141877d0442342428385051a02341467f81fb1bc6300c86b422199ea1fec67b822118560a7c67c8a3f07920c8a3becd01142633cc1418cf509da0a0467d810919da01f44bc80f700121df468485070a0a341467f81fb128a458c8569053202221344eb477d846e13b40848ced12f22144314877d1b061f7c0fd8b331a0a0ffc5e5c50319fd2cce2768de308b51c7615180708503042467680f705022ccc856871d0a0e14145e58d04979b002414e82a319ee2cbc615471d85020a0c0848ced142633cc6c6871d0d252f2e67f9011076a33d24bac64712e92ede90884bf0b56167a38ec6470e3a33d2599c283021233b40fc807d12f236344a2428185020a0e0ab8d00850334245098cf3021233b403e897903f21dbc87990ed22c6414c3148b3319f20db41408283213e1fec14f801319e233dc615845b08c21bf2599ca1319e618a40848ced00fa25e40fc90f3224643b40b48b2b219230aa509c153005e0a3a4bcc97905e200bc0c7497999e60bec67a497587fe129a473c1f51c0522be3258cf4908b055c18bc31700d920ee4578d028e97)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7f4680814f19e60dd4031414f82a633dc0a78cfb029630ac8c98cf1007a01940048ceb1a0207f40698cf517d2448c4224153829e052c615815b054e0a6c0a98cf1047233ca0adc06501a6052c615800919d633ec0fe815b214633ca0adc14f029630ac0ad803d19e2088611c8065039702ec147415b801233ac67d81fd029630ac03280d314da42e20a9c0650176052c615829b051e33ca0a7c36b001233ac67d81fd00ca034c0a58c2b1a02018e53687e121961c640018316801300240ad8063029e33ca031c06502a603cc68080090aae034c0a58c2b08de13c467a82fb14d6018c0be41c981a6052c41d8c2a82a7340c004855702a61c648468bd919ee053c679814b18560194069829b1a0213c422c800704ed054e0a58c2b19ee053c679829b00ca034c3868070829f00240ad806b80ca008e05d828c8013019405d8023001205740a78cf702a633cc1c88cfb0586052c0358c2a82a7053c67b80230012057403280d3017a052c615829b1a0203d4237822d00e21c642ec8228829f008c004815d1b1a0dac03280d3029630ac680846f029e33ec1c8838519e633e414f80710e32426413f8065017a02ec0e4414f80ca008c004815d1b1a0dac05e80bb029e33cc0a981c98c522ffc684415380ca034c0798cef03e60d2c67a414f80ca052c6158023001205741c48d2b19f101be38c883a80cb340467a806519e6052c615814f05360bd42788d8908de1c0c3138d071b32342418e823700de33ec1888153039233ac53c8085010e33b467f83ff1736088432387890fca0b240c684a683930c440118009166a07dc0ff81f119da3414677808512d6034434a81c90dea072c0abc58f0355054e0328cf300fe13c40a58c2b08de053c17a829b1b1242da037c06519e608dc03f84f1029630ac237814f05ea0a6c6c490b7029630ac237814f00ca33cc17a829b1b1209ec0fe8ceb029e01946798d8906d60db40ab4065829630ac0a78d8905020bc41878d0919ea3404237806f19e21e6468384f500fe0304011806519fa00fc14182b102a633e2141c14b18560a0c3908797228901be01e82a700de1c843cb818a80cb019411c805f0c2a2cdc01a82710812101c3698335075a390a15bc05f0c2a0d5c5b642819a02053c18a814b185600246058cf1007a0a9c14187210f2e0c640c78281101d062e1798bbe829f33dc0a78cf482af018c67c414f82ae33fc68082b70012053c6798307101d053e0c5814b185644dc3ee90530fae43f40a78d07046e0bec86e84bb053e18dc67c8d090e961b6c18491ca82af3404278814b185611bc0ab82b70316053c68380230012021c9018cf3060a33d417d8703053e0ca431b8cf90612342467d874b17d243b4895845d225e155c1b583750bfd0d2e5f4912b20010c1615b8009010e480c679814b1856053c68386991a1234041818381053e33e414a8cf10d362cd467a867d1a0a0c1437a82d706b609b48188fcd0c2a13ac8384305829630ac67a867d1a0a13c40ab818b111e0d2a15bc18b029e341c18286ef0de640d431b8d091a020adc47b8cf2856f0b2c276814b185633d433e8237056d0e060a58c2b02ae3652182d035019e2bd4165814f031613b4683814b18562cd431b8d091a021bd416b8cf519e208d433e82b78e5a34143258bca850711bc22b418b829e341c31b8d09031618a46794277890a29c422b41958eda1c820c5cd01029e341c67a800904ee342417f807f060e203c0a58c2b181a33c401e818f046213b401181570cfa341431d85030d3633fc1ff9035059623dc38483cf07ae1e243c790fd03521c1c0ca908519da062c4114277860e46b20a7c277060a189c0a58c2b029e019467982a31111053e010814b1856008c0048b35029e0a8c15782b719e633c467c9203232608e41c584ed07020a0c5b6834b965a33f20a7c14f060b33cc606830519e10cfe813818e860b052c61584211a01053e0a78d09029630ac181828309fe11d4381414f8042052c6158009061634040688157090e141467f91370fbe1c8c13b8b39007a33c4606814f19e509de0a58c2b05460abc3a18cf2829f052c38e8c2a8297053c6838021067e33cc0a580bb017a03c45e68cf7060a34020a5c14f1a0e0cfc679862704ee3424010814b19de0184004834b19ee0c2c2338d0101a233fc278846d0a0e0ffc2488d04869733cc0a78d0700420184004829d0696034418e8d008697053c683829d0c4e09dc684814b19de0c4467a8cfb21ba3fcc412433f84ee34240a78d070042052c677806100120c3c9388289181638dc67a801d19e20d2c068807708c20cfc13b8d091a02141c682815700fe380c179903519ed0d2e03f814f1a0e034c0788cf71a020bcc16682a909e2412a13bc14f1a0e188c6808d0311a6053c683846d02ae13fc010814b186a1fdc3bc90ed08b611741ff85570ab6157c67f8d0519d61004281834b04ed0c1617a84f108da189c4d687f721da44ac4bb414f829633bc1c78ceb1a02055c0a78cf712a2340c27881f108d6157c182800d11e90c162358394829f052c6778c17060a053c68443059a02052c677800908ce14820a7cb1b19fa052c6778c17029e0f9c6808d0308ee155c27a8157029633bc1c78ceb03e219ec1fd8397078215aa0a7cb1b19fa34040a58cef029e19ec682830519fd0f9e58d8cfd071e) (ReplayFast.packedGroup 6 0x16f42ab86f1023223b44938871122a24444378873124623fc3bd85170d92034408b811f037a0edc18b84030b0a20443d592a312590c5e36483d7079e1bc431d88610dfe1a0c33a83168807125c2f4864d0cb624ba0dec6c90f761efc3e0879f0f56200c3f6886322aa4a8c2c286ff048e094420186490be104660de91a3154a27cc2bc877b03121d5408c8e5f18d61c7c5ed41bd8a762794515811d037914ee19983dd0ef614ec08e88c713ed1dee6c58dcd1afa312441184850ef5229e5088d3113d921de2498016837b06240de41878bc6061a18bc31f0d41061e37985e7045a177c2e485bd079e15b41eb83170aae0f4c1f78b2b0e6a05b40b381711a5a41bc0c38877122a27945158a27023a29fa43bc3dd1cc23e246668e2310463fa439d4187a0de296448c88a7115627b452e811d01a236446268d811bb221dc178818703062c2a5aac8ed12312cd6869882295333fe45af48ed87ba24523adc0d511d9161e0fc81f71c4506f60de875b0eb21e7c8038587069d29fe82f900e8adb0f5c1e78a7f0da214ac5d185c50ad929fe37983cf07a60f5c59a8a7f0da22a9c56589f91252297c08e911f0e6a0e948af87a10f461f1c3f38b4b0a8a1a9c36c8d1b153218b41a58ac496972a6420b8a8c966b0fc41e783d307ae2cd259cc33105912cd63798b890da214ac53d856f164249cc4fc862d154e2b2c5648a5f158e24a44c38d1b0bde0474562825106a52cce500898f25622b5a2e7c52b203a08bc2e7859e965b17148bc4b2b874a1cd22b6cb210ad92b6e18082fd1dc52a5e5a482e494ff14ac53dc6d114f32dcc33dc67b0e691a0e5338a3515861a0c4984a7182162a0a536c4910b4529ae0958139006929961178172907707bc41d4a3f85ea2f3a509c1ef24a9119e01f8466941b039461a49e7895e2d2a457c29b115d275e27b8c3e83db13c40f6427b8ce209ea42cc5b510b126b606f92a093470354942499f8072367a4cec55b24a125e60da924a92ef19a480c440183aa1002204c1c5081125d63308a648417082c82849518b5e1552486c343048523de1e8920691d3169c48648af862a3002444c65f240922162318cca90ab43ac8f34851a53609b2426c0cd045d21260758b488a9703ac2a5484580b6408241dc0d725ad208e0fb915a901f0b3c949480d83fa458a0e7c059080a135c2234157841e040c0e781568ffb16647ef439f8d620e7a3fdccd108e611ac2328cd28fd70c3414647e58cd62bda3eed0290d62400a3ccc671152d1e5e36692a28f2b04e421b85508f1f3ec40ae478ba506278c2a7477d884a15323bbc67116491dd62f58dae8c07221c6a143538c06355c1a947738b5619b4257842b09d11dc614892988edf092c1268a0c8edb1b4495286c08e9710c45bc4743a56e1a92396c07f2265126624c8c9b1a1d1c865a78e408e3b0a3418683c28e1318f4384435386620d4a386c7fd06a91c26333861a8e070ec439a46978c22191234ac3610d0f1acc36e468383120ee233ec5eb069519ee0b1856e8cf3198c54b41138cc2044a32ac77f0575194e1588c948c770ccc4274639a22e4052300c045083e1ddc04745ff82a61aec93945e3875e1cd22e9c5b703d607841e8920e8b83131449a458f9d2a3adc1ba8df48a5f13c453d452d83e20872290c6970de914361988ecc897717cc0a944a788624a5a248c1a9035e083c2ce446d88da12444cf44998112326c6f882d31c1512464ce846d082e2662236cfa7133902c607580a4815b15dc40387ef211a1d9c22c80b1015a0872233c47f22864494963445d927e416c42d445b81f61cfa1bbc23706ee20ca22bcb9b078510861e982651f95103608181aa8813040c10181aa880303ac1f3c05501410f068df91e10d810c66128831906a90eb6017801b04dd0e563328391879e0bb21c7c5b516cd0e2e3b082b8870b19a47da43838dc62e721c0c68713cd0d5e1e991bf06cd0d2e20e8600863b10f43c543199aae181218bc6f30bc50c3e02d805102f10c1601a812923190b261288b8c858708b42f2428fa1ce0f0a141c66b0d490a06043850317e501ae0358d5d1a8a0b346a9427f8d621afc1ce427d8cbe2dac86d865484f71b942d5922a84ef19bc30f42298e82048a110d0e50819072610a85d88317199432d415b8bf6054e2598a68829f0c445fb414b89ae280a037c10324b101ae0358f3105a23ad2035c2d3059e3aa2032c0e514fd018e02c91ee80131a2434885050cb50016004814b02ea001403280f312a233da002cd8d029630ac031800519e601bc035838319f20ac4155874319ed01be0a7815b0e421e5c0028cf314da01bc67b815319e233d403280d30315054e03280bb1815053e0028cf314da0024675806501a6052c61590b9000600f48658cf106d60882002c15319ee053c031800919d601940a58c2b14da00140ff81f11a0a33bc5f1815b0e3242646cc8d0910a60dac63b415b80ca002467581f119de07245f1400582a633dc0a7800919d60194069814b18561f8487990b920ca1c64895800500e2115413e4153829e29b4037c00919d601940798cef03e23404069814b18561f84037414f801233ac03280d3029630ac14d8cf701e6340467781f114da1f84879871921da053c0038003219609e4406414f80ca034c0a583171855018e0048ceb00ca034c0a58c2b19f6)) (q (ReplayFast.packedGroup 6 0x33e636086eb0a9d33de5af817499eb0fa41f580d08283045c176412f828204ba214c5b5087a153c2a6842914d510f62da8527182229ac21e85548fcb0b9c3f282ea99e719a434e4cf19c72153a677c6ef0bcd33b6010862d0cd233ae8bc87432419053e116814e825f04bc01a4cd18b4e179a653c3cf246d079e04e85b903cd301e2d88c069797288c1ee8a54972b0bac7f087e580ae09c22dbc51b173916263f285b7172906fe0df8588972b0f445e5499b8a364afa4cccc110a9d21661e9926f06c6098c12e86bf10b230fa4cac0bb1f9d257e4af8995099613246b049959ee2133c6b1495f9aca3ddc2668f72929f253c4af4991933226444cd8b951329326e19482e4929f09544a74bd987ae2f6263cc2e705da03b419445538b6e459200bc0170aa514c600b8530908b005c4224a6b802e29aa0c3c017030d0e1e00b83868b93005c2e446ff802e1bfa08fc017023d1d0e00b87428b83005c2e04421802e10821abc01706ad0c1600b83048503005c14043c1802e0f021c0c0170701018e00b8062856f005c15b4c77802e497a0a7c017029d313600b92d29893005c9684b5d802e2d72623c0171d9130fe00b926a91ef005c47b412d802e04b261ac017237d2e7e00b8b9e9857005c7e04bf5802e2fd25fcc01717f12d6600b8b5896a3005c5a84a17802e285a610c0171fb520de00b8836982f005c7de40d1802e034201ac0170069304600b8fac981744a44134c078ce248aa540c4c5246919e63bb867915011aae28a86cb0bd61aaa601c2b1192112a625480eb0bc6027c00f8fde98033ec45114bd98ce22f625cac49b17292ffe0178fb296d3005c93981a716d212cc32f85c10cb2285c0499100970b2e140c5496b8cc612cc4b5865897ef2da435d815297e7005c298926100692fae36084c5802e13121cec62907392f8e20e8a86947f19a47e947ad88521eb21d0c3a1147d2f6e00b813d23812f6604e82ec97af18a464845c788d23c5a2c7c58f0b8e37bc6fb4bcf87f6107a5e6cc9520f632025e5c38301312efe6da8c47052a36a25cec63120e92e36318908896f716a45bd4b89852a37f25bac4f108b12dc62c084bc96db3e443138f14918f231c7124b6b8c86124a5b3c13322152d8e0fa821c91b732ac2328cb091a30a6463c4017802e236a460c6291d7922e6335922a802f005c5b188b90e6a230422a88d096c7005c4364877854e325a030c8c71c45005e46d83a5002e0184321887696970f341c247278a4a1c9a5a0ce591c9e0dc46f34b358c821b6230ec6410db21abc30e4b0b81de22442aa4b078d5e1ac45b14aa58c7a2e3a4b0c5f70472186a4a9c04f00ed13e64a9896080f301e427c4a7f94fe06e40db8da094ff00140da8d3494f7160c7334a5d8c963d1203cc079037606d468b4a49949235940738d549493036406d8f46866b0f347f841cb8472014419a8fb1039523d633486a0872f100c0bb400d91ea00341cb4a4183e207f47414a378b2a140c8ef4a198cd61a821f9c0bf11260fca3c6c4c7097d024627784cb0a161e3404849af81b6039469b45539f5a154a497c3dd14cd249e2af8f50833301f40cc48c78ac6157c7c5477b8abe1dea1cec4ff21dd0cd619a88c709190cd659b86d30472014459b91d5124e0ebc320839d066a09c2493c239166e01440b08641231914c62998531006924663388fd2918f122c463490b8abe3832476c3d306c5231e4908b369157141c2ed48a7880a10c47e684be90e70aac485432781e60c9a437c1071c8121962f382090bbd218e2a48fd690c330842f348479c822d7c30f481189ba2d22401c18b0a0a48d23ddc23705f60b1231dc979242e18ea3d5c6650bf6195a3cfc3cf108d0a3e14783ca8ef707b45a08b068e2b15744114683946e292422a8a408c9b3a9469f82cf1d5d13a62f5825109d1171e1b88e3a8397072c03b422580a6112a0f2c17103ca1abc36e41e582fe0794112831102e2195c37886dd1f621acc95c422581de081c11780ef040e01842d3822501a2021c91186bb0d7e0fcc32d86f117d5089625b85c683cb0794357822483cb05fc03080ef0b5a19343418087029e195c33286f10e2a17fc0f246ff87de2e7c7f84387a36e0e1a341c5ad040e168c35d865d06222862326c0c3096e16842d18a170d7619720f2c16b03c9171e2d385c70b4119267f588228c7700ec485460580fe0bcc87945f18dde45920c3c66f0c7e061c8f98fc08bc7139c43284e08b931bcc3788b748adb141482044e98c6218121a9cdb10d762dc208bc5c9022e15b41eb83cf0de61bc452f8abb12522b1c0c48585154e04741a98ac5228e13a4595922c89d3047428b879b0f46401c3af87e716ae2c8c2a28497011210442748b4a86a717ac4c382510c620d4a2e4c11707a627e22c2c52314f515e6107906e8a7705d403b80f11eb5100e0778a6e862f26bc69c81b51a4d00b600c802c83873aec7a482911e05061e0c38618837b00c400f8142822f1bcc08b8d2d21a21cd208bc6f3022e177a0c3cb5d04ce188208fd1f3224d046659a8766822f0f3c2f186f30bce08b410c85bd0ada0f5c1e986f10e6a0e940b6816702e2045c48c89ed14ba2964453811d0a2e1e6c3d190070ebe1f9c2c281c30a8a125c04484cd1faa295a08bc3d307ae15b40c386f30bce086439a83a5079e172c1f7906f0b92) (q (ReplayFast.packedGroup 6 0x8140ae4df1912203bc0bb4c798d661afc6f84bdb850a31e22fbc309065117d61ea86bd0bea17dc5ed4e57a4123ada42ac1ff10a912966b58f8f1e723e1c7308c15094a3e225f5c6e317d539461518ef49c87390c3604c9b810602d40608c9a9c87090c6084d998162179a6c2c1710bcd354e094813700690cae02b832a97e3104482b43679aa62fc41b34b8d8f5220a45c64b7b85162cdc955401796f6005a5bcc26116ba2de26bbc3111c8529b653684bf20e203345d0859e9a4334846c28004974f10445d34d5b9aee356c61d8d751b323532727c3810cad392e04380b50bc5390e85592130b3d17067218878897300d425c85c09c871aec9114e3b9fe238dc2064bd38b5a2f4a1a5c41d22e20d2a0abc1571fe137067a7853f1b8138e61e183f51c6f0f0c1068ff08f1708143c54e35a372455a512ca2507ba295a719cbcb19ae389622a8e3c9c374614232846b1f0537c62e2856899b7033c8c04cd794520f7452d4bb7a5920b9a4e8c6631fa516962cf85a50dde27445db464b9f0e3ce43258f8e89831b8c2604cd58dca28e2648cf8908de3332258c4b114d13226281865894bb3b2c2cf4a518dd61b9437486e3008e44b46f848db8962105213ac27519b63e741588c88891338647b483751e01120e46d8a50890312046488299053632fc23b8cba89031204241847f090a3d52241ccaf08ee32aa240ca5d196111f62f385e50b964a7223cc48108f2122423e848319a5221666a8469110933567c1846f198d196e820865a988b310c1488c44890311e4240847f08ee3382240ccd7090a3e52189c31301a111ee018844888f33354240847908f6339a240ccdd09023e92574ca03008e425481f915284af2ba412b4de3a4e23f3246dc5c70532378c46d46278c4e188c7844c919922325423f8f169923121423b8c909c2f197c34e4257a1be33020cac19504ad383600486569c17195c32c8087098933567cb8f93090e335243bc87720f2320c14d8eb090ef3bd443b8e9c9c13320c2378ece993f01742244a5da54e3d6a354c6150d510b4674a8d4705a23b8a13ac27505320a6c64f427584ea3cac52e8f4c84eb0a7c13a4e0388e611ac64a4df7a3b237d66fa8299053e32c26facc9705623bd25d9cbb31bea491470d4df586e20db47114bb397663c3a64ec8f11c2e38741ba8f0486070bec18183011e75171e2e38c9c8d531aa42244df189d64742594cb29053611a478c4defa17e35426f3cc77080a09842244cb785620aac14f8e92993b327464a4c1d9f92307264ec463192109d613a8cb70c9632726f1c29f0b8f11bc2e34d91807600e40024cdb9dc2398c7784c93994a33a43258cda991332246494d5781ba087a528ca51212232fa574c473218d2946237846319751a36185868c9413106c5748ffa90cf1b946ab4017a1f2219c21d85b50cda47fc2758057002e282404f80bd24223ffa430c5af10c215520cfc19f0069241633b8a5085ab091416a435787a60d5c74b8265120a0d8409b8d90965b020c05a80c106520baa58ec6a70a8912a633484a886af0994338836706ae1af47ec435784ca3a5c1b383570d7a453a560cb1d158114e629c884e895316c49068b2d095245e26dac5ef0cee36ba5f1c41917c5355e3379062947f483485f8a3e91ef23dc6ab80349b4b08ac9064cbd8cda10c46d24c9f997a33143258c9e9b6303840364da98116353221ec867141210f46d842c3858633444644d7d9afa27ba6d2cfd3227e123a6cfc25d06ad36561e78d9496f710ec5bd4d9586863fc4472840c9b2310ac61a4d8d8b32083c8744d8b8c7e129a6c4c2511211361e61a83609b073f7c05b4d7d88aa27f26b1d11124e21a826b0c27913f9355e0ce86fe9a471b942d388b89a3b0a6c7a146fb8df622cc12689b088830ccc4f6412f9d2e19bc90d91f30c4211040974d078052348a5c2c6691a0d19e62dc8678901f0354407440b8a06102a583c0e51aad14be06e852e94e30f3c5c249e78c822c1a431c40710c50c9e184832690e700f443946ed8b56279a1c6c38d14e11476862801b226a1bb437586e70dca013402791ae81ff03fc28e477185ea1dc2182c30504e131360418c4c903307ec40c4be781c63472032c1f500c9102e2058be680170c040054d0ba41e342a6aec6652595355e2789276988f19947db48b7916e312209ecdd5188d04b6096813c9aab137c6a9c05d089533ae3348d8719d50fce06083f286570b641954d3f82f634cc5414d3982d6179a699c17d020205ea510c32f1441162637385889a5f0cdc693477d8a9e1df45354d2b834a14c2693c8e516b1348e1e780310036311a15fcd2f1e360afc71a4d198d7a0ce419d8b7998562de2560cba106c504f61ea8ac106d204f461a4bdb97b60d9a68bc0b902b9344610a82110ad533f667e82e68a8f04742a34d0981d60baa351c2d90d45341e2da84e69a030f5c84344218066108208fc66f023d1086018801f206219bc6804307831e0c1c173412f825e1082679c5af0a0e177a1c1c66719e645042d88d070a0a350c87282d70705341e7ea902b05ba0e12682d0351a85340e14486569a0300843168c2b16ba186267fd071016d33f68a982ea872f0e5c0bc484d817a21325a5c6e71695029e05380f48a6314c42d2426f8066007c137427f84fe0cfa536ca6d0206168a67dc0b92291) (ReplayFast.packedGroup 6 0x1e3c01782890bca059c4ac897c918f177c2d385b30de61794077807702e205947d8801b0dba1cd43598a8911f20fbc45bcbcb00c3231c03043998bca177c35286990c5a45e461484430b4e16cc37986ef0ff603bc593807705de23840b88fb10032006c1c086dd0e6a1acc47c83ef1c36335c66191a3140a0e6450448a78bbe1bbc55246a58bca177c37786a50d321632352c6430d4917de2ad85f68edb342413645f788ca26743ed87550af916862cc92628b2701fc50e45918eca425c3b390d301fa208c0c985570a4316042e844b78cc6178a21fd1011faa3fba1ecc6e71ffa01dc05e903d14a10f062f9914f079e48d40c588db134e04f2133c3dd0f2d088646c85f6834711bc0d142179c1211ac956419b96662b420b9c267116d0546043866722da054426184bd017a03344d94151889a05cc10b81510b361724483866722da021c110917d03360d6c81a84bf0be647ec1e0921486b7099c12f80348443085c0a885930dca199c110826185ae1bd2110c173042e05442c986e504424774333916d04c248541ad42618cce45b41ec8b2103522e8413043d992ea0d6e81a84be84c32d3c307866722da40d425f88a723f61484802835b02ed08860b9821702a2164c2e489070cce45b4043918b034a305c05b84b70be647ec59784931721068e6c8806c82e7085c0a885930b92241c043843f02e6462c5ae908b247e226c40f8a8c82e7085c0a885930b36172448380870cce08845818d4f0a0a3fd4349923f0dfa199c6a782d7087e098425c85a1252a068c08483d901a20d6c079817284c30b5c130901507b108860a885930dca367210bc6672329054633382170c36085c333808702a22c0c1108505186216445c845a582d2124a2c8cd4f05ae47741e0cb2f0925085e333916d0d7617cc83885a482a347b43338505253e2e4411080870782047c5ac8151042e163624981710dc10f068f6866722da141494f8b910dca14842c892650616422c02f8087064640148ee80f10b1a00bc5a783c11a321db46a992208edb040480d458d80be1b940438c17006a3f8467b86d307e20572110c6e50b3228dc2c682210cce353c6ce869d1fea0b5c04385c90a06422c202805f19aa41b43b64cd585ae0f041af8c17064648842b38cfa91472e7c1e5476d85ae140c2e486670bb2228c3b645c98cce1a747fa85052116410404385c919a93e9606e80709f2f46cc7cb82b505463bb27cbcca9053a323a301c6670c7a180a7cac08109ee43ca7c5c10109be21123b8c2330ee20a4496148b38df622cc4fd824b13993ab62b7856b0a563fba0f1c1e3236931ee7a88f0f053633324acc8d118f5253e4ac894e9c1f017c028848e805b00b493f88b1056d0d062678fc50681340e06c8604850b0a146814df389de13244164c53a02e426c5a448f3a17a42342b184fd11e644125ffcbff1fc12e265c48df318a60a442af8c5498a7157c6294df3854e0a6c83e4c7d819631f25c4c55f1be62e2462c4927924e383a463c55b118d333e1fb830918fb02e419442db85b60c92157c2af1d863d4c1538cce855f31f465482af1d593e1e2358cca98fb0aa415a8c7c9eef38e4186911282af169c0ab85e508123fc27b8c0cf23f13d3e71c830922253d2e14e8cb09e8b4444172447b803611ea759c8651d66177a47cce3711f1287e3ea8a1f08993cee3368fb49c7f198472e4a5d8b5a2972431c863091d306e27e8f0492332a6448c4a7f94fe38fc53f8c1b1b1d34866908465004d10b62a6842d14d53cc635d914d182134266848cfc9e1716cc09a843b0aa93ace4648f0a9cbb17cc7064cb780ae286a659c5b90cda463a642cc8505560a946594c8b831e2ffc19f49b791d2179a4d9c65f1cb92566128824d13650e664ff82510731255e4ab89b712b1255e126825512c50e664ff825512ad09fe369827f0731321675982b1190923466458cb711a231d2645c2a505260aac6454d3d905234f2795c8ef088e1542502c5150aea281278dc33d247133ce67986a09e2316d42704f0ba1d2178a37dc5fd0df53be650789fe9be3197c72749199be205e204dc09b08662462778c053089139761c0869c8b4316b48be85a09c3b45fc8164de59c3a37940ff8e5c9c3b07dc0fd8e1c9dd3367c4224ee584a227fa765c6ad0de9367e019917494e318a47894a21879e0ba41ca84b10106026c5cf813d19b63132430c42f10c125ae259818b14e21aec4b5438b87161dd2198c33114412fce1a18bf29b1310dc2aa4d2f822e0f62695cecb05d9193e2df864e97ef2c9c5a4848e8eeb18c43ba4bf38bf6090a59ac01d1b3d17e61d38d88825f0994097440b8d76102a258c5f909611eb629387ac93cf279c59a48e781ca239a449c8931a5d2da605f8d2a90b304ec42c45a18b422fca4b5cb6912d62fda585c16b161531360768c4c8f3b0cc43ce87969007062c40184bc936f09444db4ee182de1552766c2410cad2f6e3f58296896f12dc05b45a1810a021c2d0430797b60c1a048c0db01213b2e02a8bb69d9315b47e64ebd8de6179a75ac61f0916186a754c14302f93a9e29285a91d4d211e8d088469d4f342c52e4285850a3832433c3d710cd04c608e81311a613a9675d8cc1054e3d22712ce2517953a867fe8b1b05c93a4e37982ee9abb357402c83949ccf1a84731c227045a0e0272cc17d02f2)))) (q (q (ReplayFast.packedGroup 6 0x2c1c72684cb0b423bfa297c73b09eb1d542bb44e39c9a057c4118dfe897f04d42308f031e0214dc000848d092613c42178b4902c2351c6ff80db250e1fbc4aa43a389c60e8c89f442b80ee3232206c47314ee268a179c30b0a0a1f62163c85d1dd107a606d85cd011d02be26786008123132c28540018d0e0002032c4cf0b9a246a009c4090b0216641fe8efe80033c042788f030122323478089d50002155c0328efd03d2351c0758e71012232340098f01016a2f1c01d803d1b6e3a542978dff0ace15947c540019e0213c40f48d47012232340758e7101da3bac0098773015e4b1c0008127058e3bea093c1f317ce049a057c1e91a8e03ac738801301a61c7c3a882c7015e3bea163c0bd119233440e4406583d201946a341e9858e02d405e8013017610347388bf51dd60244646877303d10b3e2778efe858f024464680391e063c041638f0909ea2752163c4c700263c042658eff099e3bf420285a11c9a49d4323928d146e223c05a80bd017610347388bf51dd6024464687731dc60bcc167842b0a660b1a215c3b3076a35dc77d440d8122323401c80130ee63c04963871b0e3e1c8c88487510ef220ec726840d1dfa10ac26384cb097d10ae3b98f0101a602e487f808f0a1636dc277842a881b024464680390ee64b1c39187790e36442478080130172133c48d8df321fe17d2048c0e91a8e03bc7388f0300263c043cc8efd0122131c2658eff080a4a342d085811c9a06dc0f7875712f2064c6db80fd08191d5e3ab87791419024678084f101de39c40748d471e06004c3b98b070fee1fd487691f5221243fc6db8091000e1164433c55f081b05846ff409181d2351c0778e7121fe36dc06980b9011e02440d981b70b021034726479981de39c40748d471e02133c58387f721da1f4492792471bfe05846db476d9c9a12fe9478efe8123034c05c90ff011e275c2fa406581d232343b980d3007e01b439187791e0213c43b988ae80273c140328d4710ce39c407780f30026024477f401381de32340798eeb1e0213cc3b980d30026142c3fa910903ce202a009c0f31dd603bc6468f0109e61dcc05e84c7099e3bf47718405208212fc32380130a671db43c44013859e0bcc20282c5179208c40098e9518ee14cc3cc8d0303f607fc72681091bfd1e66876912308b21e642b18b1702be37fa433c07b1e021dcc4738919191a03c443349199e0213cc3b980d3123225524cfc581208124663b9876c80cb3c14032891892eb001c96349198ee63c0427988af81a61442032c0eb1ce203a46468f010ee6034c03280ed10cf3bac1798ee28f3322bc4cf40658fee1fcc8918065000201b2048cc8d00723bac780877303ce02423b9cf010ec711ac78145f59b6e10ae0648efe84e706ec8dd9232819306cc0db8e4d02060322111d13d1c9907a65e881e7859e3b8a0cfc5f50e11049e3b180df043d02761eb809d024e2eec0f381030f3209cc4338cb323e2033452841278b720f5c260809d0b720f5c33782231e7e31046cd8c650856049c0f48bd904be0d6c0ce819f019e14147e187d51f8d049e3378c41085616e4632812706b62f620cfce1d0ee6067a45bd1fb19f9196e33292390d7a383225cc1a70971187e3f38b1c8773037483b43998bca0ee40b282690cb60ee42ef839918521b8436e8add14de1abc2d885b30dde187a1dcc65b04d230a42ef85b10e6a228445b85e5040a05747fc83b8916f196c37086dd0d5e0e642ef85b10b661bbc6148269116e187e32289190c3d22de32d86e10bbe16c4614891f0ff622da48fc615088522de1348a948cb7179413485df0dde1bcc2d985b10b4e0e640b8891f1f621a2445b913b12ea1a242f980cf082a196c25e8d092062044a4bac2690bbe1bbc2f28171123e397434448b78be6177c37785a70b621bcc61485e5103e1b641f8897515121acc7fc865b02ce033494e8cdb1fe222da48fc2690bbe16c4614844307731fec54a43998bca177c379899104d22a5440f864507321fec1d286150d290e6613485e50bbe2a5437989910762095a134c5e50bbe1bcc1cc82690d4a2ef44d383ef17960ee41d286dd0e6a1acc544836302be01821dcc9a7179616cc2d38a8b12fa247c5488a55144606241338c270771269e379833702ae406a463c26f21c109a61cc85df0de630a48bc85e508c209a44638991880605ac0b8836884d311841cc85df0de61bbc2f28269132218f440f499181de22440b88b8a91f311cc7c342698732118461485e508060994134881f0d521fea470c3371c71236e19b8f4e918f1184453c4430ff51e3e78e8f5b053633723b6d12313450e6635285df0b661bcc3778c2922f217941cc8403114e1e3c31e86990ed9229e3fd84430c2a207a3c7c5df0de61bbc2f28d4f0db21b841f881670d661b4c3c74399914e1a948bc8c290886177c37986ef0bca0e646a786d90dc20fc435986d302ce05c43fd878f951223841fa80611c722f2a1ccc6a50bca0e643c78a8924161cd23c7c6a50d3217942ef86eb0732231c2d386ef1852155c3c78311132225f4483816712b11e3e35286990bca177c1cc88c70c5a45e461485a70b661bcc3c788db11f126466b186d3191523e633a8fb124e22f2c6ea8e6311f2241e5c4887691f311b44c848dba2d60f1c7d88bca8f1f155c35286990bca0e644638061040a) (ReplayFast.packedGroup 6 0x135c202844b010e2d244d0820d0436052c2b6856b0f560554031421b8cde000c295917d0b3e0d6c5ae81c71d6a05f2106c00109ae268402c840508962d246239070827f000c6db81bb027d07ee26b8b4921f62e4a0fcc461000222440a44119800636dc0dc80fb0e321c6c05991090326000c6db81b903f607e47828efb0a062fe413e406f81c6086a01fc99d2262216a009c55b1e05001e95d90391be5000e0038efd1e0608340018465002614dc2d7854d020e00fc6ff855f250e201c84690bd11e649344118f0504463bfa01fc013000e2b9c29b8efd1e061194106800102be45ac7388e4d02c2323401f80dd00da1c6c38f874f0ea22f3c41d84c70855004e106800300022f1c08c80131a8e1f0c0378dff0202301c5b2406f8232000410680131a8e1f0c33880030b623c0c0038efd08ca157c0378a891e02138424784f51c9a05ac081913d0bc901be781855f028a004c6a380071dfa000c2b585c50b9601bc72684f51e010466000820d07ce351c009c0131e01032608c883a80273c0c0038efd08ca083427884e301b60b8c2858c8d0fee0584876924f1bfd001e781820d0006000400388110b4e351c3b980c91dfe223c7808f050bca306c06d855b0812057c6f28dff0026435a064c20d0002001c4088d471e0613dc1ff80c9191a05846ff816b0abe39c422c80d70fb61d4485d40c989ee083400080071022351c4d187230ef20f8c78040079e023c0c106800109e211ac06487f70fe6448c0038eff059e351c4d18c8d02c205ac6ff8e710abe07c400942cf89ae0f9a064c0c91e0611ac278832b191a038416783e30a16351c77f84c713461c7c3a887550afa156c2af8f051bfe16840af8e4d107639c2064cf0308d613c41068001080a3bfc00387f707c63234448816b084639c45a480c9160d0f8e07082cf0192142a003cf0308d608348769123249a156c2af88671e0a37fc646815f134639c40038d46865734e400142cf841a3c0400083e71e06038424282ce85c7083427192bb207220b2167c4c709ae0b3c285420d80060834762413f81aa268c09f871f1e0a1d445b1427d9dc6203c775420d8456000a0a4cf01191a12147814127934603545394091956a18c45594065840e05ea001cf010006057c6ff84f11e06157c001800100ca07dc04840c98996351a048c42f1c9901967818f01081a11847f680130e3201946d88c8c80cb05ac001cf031e0210342308e71000605846ff855f09e207c400987f31419004e84690bd08b200440a440039e0239c407280651e0a004c77e840d08c2323400180071a8e268c09f817b0e46084c3bc80c91dfe13bc048400781ca000404183e7098e135c77f808109de142c3fb87f5224647d49638b3d000e3a5425191031f3a3bac50b81271df5000e6468f011ce203940328f0500263bf42068461036604fc6a381cd1c9a07bc49f87510e3e2cf474a800302f504fe072803913461c6c38f91090ea2023c3c8883b098e1db2001c1b3191a019478280131dfa3c0c780840d08c209f40008bc7039a07741718e4d03de24fc3b387650ed61d4489190970ef24b1c00181930b023f94249873b160e18542ab84c7027e2ffc099832b0fc901967808f03081a0194738815f1bfe0ff423080e103fe3fb447990cc80cb10340328f031bfe157423081ab91e6201c2be40659e0210342308161191a20ac0fa87f90ea2355a009cf031e02103423080131e0a13cc2b38e7100ca37fc0b08c8d2576119c39181b30ef2138c416406583ea0394279855d0a5a170c2c080651c9a03f438a885f0e9a06cc3bc84e30a150196081806509c606ac285820d0fee365c77d90d307c60532032c1b3039a01946a3452d81ca1da43c387f90ed6142c297852c8acf3c040098f0509e63c0c0af8dff0aba159c0ff8e4d081216042e1816b1036323489192ba8acf004c7828f031e02057c6ff87151fd21c7c95d83fd82d63232009c5671ce205ac2b38e7102be37fc7808c8d25761c6485e87cb00263934411855707f9159e208840d0ace37fc0b0848e8acf3c04781856709c615dc2c8c7f7160d15de7808f0321da493a2b3c1f11e0206cc49f87652212246c6a381cd0b223932297c1b309c513d632481ec89c7000426384cf08570f9c6a3435986b23902206c40d1dfa000421587351e02254c1fec5d10b02323495d87190f960ff477f8503232e46e42ec442b9e0a3c0c20685f71df91036000805d081a3c0c2718f050ab610aa271c40d1e063c042358a8910ce157c6ff815f114238d2206c5571e0614bc646840d098e13d47f48f010a6639c4000842f09c514ce2788473160e1fdc876912312ea1162206c47304fa000491484051dfe10349268d470fb610045a481cd0ea239c40d98e4d03de24fc780452f80ba000403b44f58e763c02215ca8908e610aa25fc89102f510be0e2901c84fb10bc13e84b78a461b442b7442f84fa155c7818f0108d614dc2bb81610eaa1cec646427d9e063c04235842f00022a242ad855f1e0a37fc09c81350426238c2e88ae70b522b842ec8ea70a06141c784867715c62a5413e896b096d10be781842f091e219c2178efd08c23c0c780853703da13d43ed442f897e11847818f010a6e00042178549084a122c646852f1a8e40541f3452f93461c7c39187510ef214bc2ad855f1e0a37fc0af8e711076)) (q (ReplayFast.packedGroup 6 0xd2059c1b3002639c42e8801114ba071c6a340a5802639c40b280019bfe02940598dff001a3bfc0008773249900060018db701f2003477f83ff09ee00043eb87db23ea3fa4251910510464af47828e4d1df6021450b8f9c821f003477f92bb01c21c8c3bc8b42816737fc78084c7000636dc07c800d1dfe0ffc0098e710102000426584c91a8e3bf402c88491342152c0d98e4d03ee02cc0738eeb05b23c0c7718e950abe3fb411a870a816707dc0018db701f2004c738800d1dfe02cc3a290d3212e3e540c982f10b063c141048b510a0e3c2417f8ee2816707dc0018db723ce02962af8f02802702947808763001a3bfc1ff90ed1e02004c5ba40a5814a3c0407281f5015f1d9c10f40ab899a051a009c013014b003477f80a509de3c02052c0a51df602ac56d80a51df607cc0068eff01022cfa055c0e51e01029678180031b6e3c040528c8d00762752052cf031e02003477f80031b6e029477e84c9023202ba052cf031e02000478281211a8e020c50b8f090ec6003477f83ff01563c1c24580a4815f132492340ab81562f12052c121014902ae87687f7141902a64128be70f2502967fe8d4680c701f40f781b5077100fe2c09210801b00346a380ab009a02947828f03000636dc000855b007e028426384d71e023bf40f692c1248d00fe0528f051e06156c60d80ab000636dc0548e4d01f600346a381b3007e3bf403184d703f22a2440c848b0b023c1c2b686270bc22bea055c0a5015e3c12052c0031b6e00346a38f03014a131c26b8f011dfa02ac64692bb0e361d3c92340ab814a00346a384d71dfa3c042638f03000636dc92387cd0fa242343fb924f160e07946ff40a58a06000c6db80a91c9a03ec0068d471e0600040a48efd01660294051921d0366007c646885b08b612f439e80ab0b022472059c0031b6e052477e8503015239340068d471e06000416580b3003e013402b84bd20e2323474a85810c8e11fc5098e7105020bc47718235058a1e2489181268167052477e8503000636dc0548e4d01f600346a38f03000202840d9885b0e7a02cc0a58e7103b604fc8e88581032602ac0fb873f021d052e0018db71e0602a472680fb03de11747804149801a351c00089a1111e49d45a4813f87ae4662093d2bb1e01043e6ff80ad82ca3232054c00d1a8e021c001800101523c142818599041e034405681b3227a41bc017801b0062043c88580a1013e1ff491c84db079e285c18491390fc902b67808f03001a351c0548f050a0616648218efd000636dc0568dff01f2216c39e908d249d02b60548f05001a351c92491cf001a351c0548f052492071c73881d10b32082c084850320863bf400080871e023c0c02680ad098e136c09387fd027a285c705412788ee000c6db853f00920fe420f81198fa21642056c00d1a8e01347818f0101523c1492481c71ce21664084850320863bf423b80031b6e14fc1078087243a498c8e883f9150202b42ab88aa81533c040068d471e0602a408c81c71ce207d4072821d0ed61de40938efd03f220aa093c0e503ea08743b5877908ee20aa08cc0a9001a351c0578f030b7a000c6db8b2709ae136477e8d930a7e177c49b40a9801a351c78080af1e0613cc0d98b27098e135c77e84770152142c3fb90ed133902a67808f03001a351c0d98497015e2c9c26b8efd08ee000c6db8049098e13cc0bf80a901ca039c7388eeb02ca440c6ff8ee31d2a157411a88550a3e06fa006c0031b6e003408c8e70801b000c6db800d1c9a06e4008400d824e02bc7828599191a3c0c239850301aa3c0400881b324923f8c0068dfe824f3c0c780846b1e06000c6db8f010022036c0d981b91c9a05946ff800d027e049c782413f8b32140c7f1400d8abe13c400081271e0a1664140913d0bba15e41788031001a498c7ef81fd09820ef477d41278abe06aa090c0031b6e04660dd8010815f3c0c0018db7191a00ec78084f313a902262d7844280230044775814b191a05240f388208023052c0a4814b015e0b2c6468011000636dc04480fb1c9a021407c8dff02323c0406d80410002049c4d184c70996448c77f84050b423c1477184f3027e39c417983271e123bec1008592815f32340a48820811300440018db7008202bc20281f90296323409389a31042131c38d82cb20b2048c09085370692022402f87c5088a1854249408981120b420a5cf0100223c0c05784050346157c6ff814b03cb059473841a39e0213c40088f0303f2036c28887f70fde15f2057cf0300223c040018db70082000477f84cb015e32340d184611121068e0018db700823c0477f84cb01b6023c397877924d902be242812680233c0477e801108ee3c0a008cf011dfa000c6db8f0312361ca43a080db0a7e216c00880ae82333c0406d80031b6e010478181191dfa11dc29f891b015e1ca4008822882333c0c78080db000636dc020808908d613c40f484c709963bfc0438405029639c40fd888f0b4228dc94690711c9a153c2c081e5191a04640d141e5880a014c0f28225088a18fc0a841fb9e0213c4781846b1e0a27542888c8d0fe623cc0b28dfe829713c40018db7008211ac0f484cb1dfe131c06d8a0d0ff21d4410e883b03ea39342d08f0480c7135c0008b49000643ec00084d71692101402c844b00c616b4764814a80c7000400181fb00b2) (q (ReplayFast.packedGroup 6 0x2c46b58c1524ba4074101801b06762b0403b83650de20f4c4a583ad0116259c2188fd2816323f443e80af00ca373c0598f0f06920e9489f8b27009a0f4c42c836312d230d41d58f3902360fe438287b0807702bc0328dcf01663c3c0518349074a3334072803b02f20dec5908e6100fa03ec09380b11ea2117c38c871b20b21d24092811907a60da41b182631e7230d41fc87048233286c65b80591d823e14119825b181102c61a48127040a03cc1178119064a440c50d80b106ca006c33486bd02ba393c25441279b9e398407d803b1ad63054612411985960f4c1b491031ad6305441e40e5815e0e941ea836300ce05e419d820501c31cd40ae40af8266019405180af12e603840728ccc81c3019405983a5014602bc4b98f0f01c23d4406f81191d0a25945d98b211cc207bc09392890e3d049e0338c911f4903861d280af00ca02cc093815f01c1049e05783a5014625cc032834901663c3c74281271ad61d6c38f875302922ecc1d54149874a25cc0328d6b1642308c41e8735059647744f14127a20636ac76082cb032a21ca08cc0df05ea057c58a8e23050e3982072c06501660e940b080e197662592057c0a300ca02cc1d280af01820394070815f176628d41d286e10e6a190c71940e58166019405780c1014604cc10c8df5074a2d540728c9705563a74881817b1a9a2c840db8e5481cb0e941b6829f142232941da8c6f164205ea057c34900ca02cc1d2816b02c22ecc44e812701e204cc0578f0f1d0a388c14982a103e23b047c691030c6e35ac7c4830301ae0462057c04f024e03c4099807708c20e9403280b302c22ecc44e80a3142205ac1ef83e101ca02bc73b8e8d05262c6c31b8e6d1d123a2c747910307f626bc1ce40e5874a21fa057c0b3024e04cc05780d701ca3c746ba829322063b3a057c0a3074a01940598161176628441f083a500ca02cc5d9834907521ecc0574127874a01940598161176622740518a1102d60d2408683df07c2049c77a8f1d01ce0462093c89d06920a6473d8f5b01ca046627887ae821b3c3c14c8f5081c339dc14f8c7281833c3c14f8ccc8147444c032c3a507de019488580b311b23f9c04c80c11bee05840b58129066e2ea402d83f319b6038442b80a3146a24c456a88dd04f219dc33f86811cee3bd47038ad701c607c42628a8106362f743e18da91541030603283a507de442c06081610422057c39a90a68183263c1d283ef00ca0cdc5d483cd221638ec71c8e3702521cc446c8fe701321b9c1d980b3018229bc0bd89951a4623a41c28d991b3a11b42218f3d1eae38ac78c8d7106e20e82060c3a507de01941e683371c722ea48858e3b02521cc47f3805b07e61b9c5bc80c102f626546918385118d03061d2806507de442c46c816b01c102661e688da80cb0e9446c806501320304070c6e10e6a190c03b801b009e2a0c0bb40c1a08e2802051c0c10612415204cc065074a2364059820707ea0c44184810d00ee026437086dd0c861abc91a80a30182411c77c40c19e4e0a647b140a3a08e258a04cc065074a236410383f50612043403b831101820fbc070810f04da354489f80a303b2402c11580990dfd043e32086e0821b013402882e51aa203864a689b1074e26e2032c3a507de02cc03283091bea0384087810d0232006c090c7351cb1046608780e100ca0c241d283ef0dce04641e7812104e219bc093809d1f6a2652093c065061204641d283ef079e0384087812104e219bc17586e711b202840ed8d0082430f3c172840f0dba152c3598ff082330fbc0328309016637d4070810f01820c4446c826b129a354404f80a303b208ac47b809991f60262086c10d023209ac6f7894c82331b9c1e7811904e20b942078400823319bc17581d508023cec4ca410f80ca032c1d2873522ad043602d805505ca0432070c02f003a02cc03283091bea0c441d283ef12ca2cac69f8e5901c21b74370899502861ac4357862d0b5e1534486861504da1eac41f819a81c300cc015801d07de0f440e286fe80cb0e941fa868b00c902ce3f58b37222202cc07091c5129a49c41458f8f0f5628644d540e1816625cc070828a821b35444a640e1966e4444059823f004a48e44a6801d1aa2008c04f40b3a22202cc15882ab166e3ac2059c0b301c20a941568f6105160a3400e80bb00ee2c6454d8a3501c20a943f58f51051a032c145823f005e072c1d283a706de384c0b0815d06ca1b44272916e81c3072c75882b31db20a2c14687eb003a02ec760807716322a6c8238a3514020f748898a66816732c41528b37190502b61f7903b1fcd02ae662829b1e99029691e8cc480274acc74f401189e20d02006c5652505001e6f08fa11c623e647d48e911af207fc0554003992e3d2c67340018ee6004c7388f010002000c07080ac8007003477f8007249a1f7c39180131ce200040018db7177202b2003cf030022004c7388001001a3bfc27b8f0108d602b40098e71001a3bfc0018db700760384003806d1dfa1c8c3bc850b098e132c4248d468023029464681b31e0611cc05980111a8e3c0402c810f1df902ce781855b1e0a02946468557002639c41158f0308e6004c7388001040a02cc000810d000636dc01d81b3002639c40068eff07fe02040088d470106071c7268f0101f60384087806d1dfa1c6420387010462) (ReplayFast.packedGroup 6 0xb8c46187bf0fda162a173c07d01020b9c42187ed05da2d5c2c5811b917a046c46142ed85a22312173c08100fe0b9c46b42d185a2199416782ad00fa01ec43888cb0b4e2c9491588a9112a0eec3df875f164622f40e08b8085a3235c16888dd1196348c44a42d185da0b44177c3bb11510bb6040807f0f7a1f4c173c65111a50b8e16782ad115222ec46583bb180e2252168c3cf059e0ab446e90c30b4e232a167ca0b11950ace5ab841d1705071632185e70e860712156d13521810aae19b8f76843f087c4fc42a1972a0b9a0d5cc5316ed04ae1508ad90dde148c3ca9017142a045c5db82a116ee04ac291926703561b448a382c68543148c80b8a1505421e5408b8bb70dde1612150c1170daa06ac15082ab084a148c3ca86d11fc22bcc01a42ab9baa0dec25b42a3973e0f22150c2a11a22405c50a86d511b22f5454b42a19a221b544d482a31a5a2e0415042a3886a148c3ca90170daa0a8c1f7813b1b2a09c2151c12b084a06ac29188690da22112150ccdb0bad06ae50a86d5022e148c37186e90d5a1ad435c86e50dd633e456c8a03008e40fc80b81ab07ce0bb20d5c6e30dca280c02386e7035634441fb429f822e4662143c95713b902c605880a485031554029899884fb4444173426ba1ee1fac91c42698c262e5c136425b8c2a2fb20a2c32f0d9a1e9c37b837d0a2605142b7425990a20bba12bc5730a3a0f6211fc279074e0802119c279074e0002114c8f906da095a102c20524fd04e6631856319c900ee21e8f0b002f16d43d68017087619b409c8ae70075088e37883d31d65087e8af8a5e843b16bc2d8836684372efc62282a70536369a10cc3d30759085e05c88908427084c14c829f18b1084e62a82b11bf9084610882991ae508463298000841f42a465f420d841a32ac14f8eee841b0a64601420b8be648d472e8add116d039e32286e081b32cec07380d9187108160178029085211ea100c32f10810066015801904d507ee033916083f317ac2fc82510c6235620f7cb7b000107b608e825106aa0c6430f87a283d3094491741e799ae221454441e58c86263a0edc5b31a01015602a8cfe80df07cc03741d9966e3d120e8c8791be1071e2108d9e838b09a44da4105820a0d620dfc02b16690036109800c83571b9457441a589163a820d1c05f0d51066e02f8de6832f18f40ad8a5f13f21b643578709194209145638a2d22aa1e6c3d38797130d065667a8f1a83270f3c71c41858c6232b45d78db482b7261c7d8927b1459052e1e7831f05d505261d891aa824f1d2c3579002824b094469e405580aa360a08dc5af0b0904662d8877681831dd45d790888147028c2d380c10bcd03961ae8e40817f47dc30d40a3814603042f240a38c7a346c05f80a30cce03941cd87d481cb232461040bf9a36030c05f85da8183199c31e80a30faa32d43a182688147199c96680c11cce028c06085f311124012051c0a30be60e0c34c8bdc81834834051c63d0b923aaa049cd1d197101562d586e500aa028c3349067012609b46ce80c1169a1854226910309cd03062d586e500aa028c334906704da12ec255863d1a85024e2d586e5148d015602a84bb012502c614a88c0812716ac02a8a07014602c402a86690b561b946c590670956180c05b40558dca16ac33490670182039425780b70ffa37a402a809315da0fa404f40938cd2358a047c25912b6252c12a896e80ab028c02a86e50b5619a483388b280ab3ec402a811b0b5619a406080e50dca419c05b84af0ffa12ac051923102320ecc2c084c70d9e024c42983cb11460d1401b843300ba014c0928743184201e406981270296023c6d68da70292310a0a5ce471c8a31a40a4c48705462402047c0fb032e42b4395808f1a7634a461982a30c75049e6d98e6f1c9235144bc818521fd049609386990d2641144ca81251746085c544890712f9049e34c817501ea0492049c6690d42028c04988d914e9024e33485ab00aa1b3c37280c101ca419c05b84af0ffa125c05192310232228c21986690d3a16ac36786a11636024c10b8a8e812718b410b8092824b057463c85cf00f224a202ac11b0cd216ac37280c101ca419c05b84af0ffa028c91884d7227e049402a81490d4203b468f801b024d05260518669018248c489f885307960d14093c15d0b8a1fec2478a8c824b039433485ab0dca030483380b7095e1ff425580a32462046457691bd19e901560518669018248c4072811b0b561b9483380b7023201540768c210c6e18b489f84d7092e25dc3fd8a8f0127486460e8a9280ab028c33480c1246244fc07284d7023616ac3729067016e12bc3fe8de902321a8442988a30126015418e8175045e2e8c24782171512241c4c98d7a823719a406080e50956028c06591dd0ffd046633485ab1c9504361df86f481cb19a42d580a3018248c405840c18cd216ac25985c10bfe056c53486590972069435d83810b3a024c21f40b18cd2139c8de85e2814719a48c3409f87260cfa032c0cd017a033c0618af518420ca201dc4eb013e460c7884015815e01940598f0f1b9e00ec060810d05260a840b280ef1d823e3471186fd163618dc07c84611e723e147c7807f046e0fec3a38049002900ee03280b3074a00ec0b28bb3014608ac4b640a3815e01946e7803b02ca388c07c83a501662ecc07780a311fa))))) (q (q (q (ReplayFast.packedGroup 6 0x26400a823906ca04041b789c1021612640af812d8bce3282085c21907a60f540148fb102590406014823904320f4c1ea83a51f6202b404c810102162264096c0230f85042e10c83d302fa274a080c0991e5a0a947514099843200a40be8fb1074a464c39b801d005600cc1068d8680530e9410c80291f620fbc5b3821900523ec41d283ef22160f3419b810b0dba1abc0948e371fe238ec47480990b32177a04cc21900523ec466d817d10ae04041f783a501321974149410b843200a47d88cdb02fa215c08083a507de3f9c885805b11b202641e6833707e604a41818e371fe238ec368822f0a5605ec5f5856924920a4a080c3a5043200a47d883ef221605f40b58acb079a0cdc1d2910b01c3055c2f3402982fa0b4450083a50202442c0be8015125e05f41d281010dba1acc4768325005200540bc88010e6a0384007813b1766042c6e089271545042e014817d05322ae42af8e008203038400a8029100205f47d883a502d606b408083251ee203cc31b83d311b62c54099881d0dba301c3578695080248d409682db0dea28e45a385dd059e06c464e849b0b0628945a040e182fa042c1d280e702fa0b44500817d02160e94070810105862b2a070c0e10649042e400864102fa2b44014801510020e945d98177022a18b40be82d114022b5409d85eb155a042c39a8ab8821715641a58acb241a2a82082c0b917522d9c5e98f2e820300a400a821306e20dbc0854029874a041410c817d0052039c070c3d304ca19bc1ab91ab1a560da2014c3a5005205f47d8810118fa0382090c12107a6361c12e8c3e82430f4c1318bfc8217323c1588eec820308641d281050052444c3438fb106f60e941e9817d1752406c0b081370202042c33284c5096248d456e8cfc821705f41d28689025a09d4202848e820b086409d817d074a0c94085812102c2057c09988d1020a0d7c137822301ce179c10e848e852709d4096422382fa2b2a096c17d15ad0486014812d074a3ec4090412d82160e9410c8229221605940288b0916261bcc590913f0bce088a085c17d064a08641d2810b025a08a63438364825b0e94014817d064a200432086150e6a04b2111c01504461c3c49442239f620db415f8b54825b05f454a8fb1074a057405c8a6f0905042e0be88010c822a5410c8fb1074a058405788d10c2a1202080c137106e361a014c2d102020e94085802906ca04b2014c10102160e9401488ed04330b44096c17d140100a6400817d002a0eb430a80290c820bbc54a4029874a04045a783ad0c2a00a4018812d221605f40b2913f043204040848fb100ea2a546908b551c3508663208a6e8393336c0e4417d874a05f437041e781320fba0bec3a510da0bb414982c322ce3ec417386b30da20864057813704462eac35786ad0d6204ec00a82f30de21bcc1e6835f0bce0fbc113822924e20a3414591110cae00cc47a844714da079c067817c85e70b9c1c288a68527459c1768fb105ce1acc36883a510da0864057801505262dec1b082f314de058446c8cfb11e2156c55842f385da459c35983a505263ec45bd82e70da221b410c80af04462eac00a82f306073ec41d283ef1a7e265447042f3874a08a2177c5c706da2212149d16705da3ec417386b30da20e944368219015e04dc1118bab002a1bc41e6835f07de0a4c114828d019626548ab42298452380a149c3a5002a3ec403b816101e2358c2c7846b05260a9477942199f620e941b2901b04320e5c1e98a6f075a345a111c3a510da2a3417783a510da2a442f591670da22a24176813b150e145431686b317561ab417382c3043204541a58a850cd2301c7da8b4b0b6228fc11186ed193d08667d883a506ca396410c901a85df0e9443682e7151e0b9c56691670da2115455940c18cee0302176c8010c860b441d289ef0e6a27f422a89f485cf0e9431e86e0802b3ec41d2801510da28d200ac015180109ee4368aca802b3ec400a82d113c908361e9832482fb0b3c2ed85bf1909005617383a50e6a11847d8813b058609ec5218a3d0aea02cc057820d02fa38f400a427b874a1cd47d88455145108361d2846105861b743598bab02761b847d883cd0e663f9c05784650132083471d81a304f6247a161c6dd0d660bb42f386f305850bb6201816b06c90b0e39a869513220b0c53742e788c23ec41d287350d0504ee5c3813b0d621acc2a786f320350b461d383a50dc20b44171cfb105ab190c51a42d19f620e9c1d28735145228c422a8a22859f0e9436e83a5059e2b0c4368a8a859f2afc3688455155d0ace13c8633024a094432a420b87621b820f7c3d3076207ba0e0c1c105360ad479241c19ca23d8208dc0cb02b90206766828a80ff18c48c4407d8782082a03dc88100fa22547d8889d0102223403d807f13b6092c24f407d9f622274040888d00fa01ec03f83b102361d743ac849d0f6e452c45482d51fcd046e08d807d00f6232c0e088811f6222741d886dd11a609e43598081059e01ec399836520360fbc8e48b370de6352465b85e6855b0ec475e869482370b3c43840819196020405188dc81030b4446282e7055a0b8c03e808100f62334159811a85c701f4040807b0b16204c3e482e3233216bc4668b7d11790b8e03e80810b16205c3e083d3079e0bbc44a42ad8cca0b3c156807d010222ec7da83cf022e) (ReplayFast.packedGroup 6 0x148c43142c7a21a0b1a186c01506a1024e00a8092813f0c3404f432785be423a008c0db00210c7e00a91b0863b005475240298052395a0e1c02903850c6e531867d14ad0c664c589fd159a298c59c8ad2860b10640814303891a227c08142f3903e040a177c4f109ee3362176c16720e506567f0819483a712540e9414b93f22dbc52f4097879e19ac04b814b14410b9e593825885a318bc08142cf80aa178a085c10b161d0afe29280a285730a2c3f58024843b038c10e42b394fa0f7452641d388f2040a0cac1d304e1052e43a8195029612b43428508851f217464d42838b3a028a132cc31014507ee6cf8fe1060907be1ed9239198506fe20b8102836313dc58241a78aea040a0cfc033037d06762a48c9e832f040c2d78bb516161fea0c3c7fb091e040a0c2c7fb020505ce3778e928113483404485e68123065c5588ab902e62acc0c389f5177a260c5148ab5012209e40cf89c9049a06740c2877f106a2adc15c87750cbe1d820cfc18713ea2ef45148983156a09e40f7418782e6061a0cec829195a2ad20c3c1871305065e00a8982831316cc0e2418781222ad45598251002a061c0518197002a04545c08013023a24941158fb120d628a466b879d14b5061e55a8ab30312004c0ce81152102144c0c3419d956602441288015032f1c3455a4189956a145c0c3cb9d1f6228a20b9c0651571054e0c48b6e82a321843ee8aca8297199443a8f1b032a285c644412f8256148c4564017887a005a092c5ab01472aec09289f71f6228ac56180a3157a2afc0fc8984824f106c081412595860494321820a824b040c1d88735155e115455f411f8bf62f72036c46100d904462f58318821719dc58841099a7e42ca081ca910206019454a4103951e04244be8631002a2ef40818a95144609e40858bb1104e20c43da87830715042e4be8015177a09340f789c282132a3c4f7897d03f2300203ec3cf224201f2081ca950cd6270c54a865f1526040c4be8a95177a01945478a23030a2a42081c9ef0dde1bc43748103151e367454a410382062a143348a9482070d24081897d129e005454a865f152604243f8832f1801042632f8a930bda1bbc2088be30b0a2a2457392190c9e2a2a081c6f10dd21bbc8618a94818734cc75440bf81f20312032c63d0186049c03280bf110e287a061c0bf0c7a028c06187d50a0e2dfa061c0bf0c7a199c10a8151082a0e6c34e40bf8c7a248431e83f1018602fc03291dd17aa199c1528b8f0db21b8435986af07622d3c0ae8103082a054440f815315120a3c7128060820702fc032863d0cce3412061c63d0cce02fc03291dd17aa40d40938151082a350a034c06916d902fe31e844c80cb18f4051866f01860194081861b04ca02fa081c63d0cde17cc08181091d2e0f4c132819f021606c473e41098c7a1abc36f80a30186019408441038186019431e86af0dbe1ad4051810302130ebc0cb41038c7a19bc1e9810b1172137473e40658c7a20fc08186af0be61b7c1d88064820718f4337861b24fa099403292cd023e134c0c540c38c7a19bc097921b01861b9c1e78065253e0e3c2f98802818718f409780a3017f2e940cb40658c7a19bc6a180c300ca028c68d8cfb0c7a19bc6a180cd1841019631e83cf00ca04941e1406580ca336c5cd87d480cb019431e828324fa3c6c05f8407161902fe1f5833d10ea19bc31e80bf0c360f3c37380a306b60f240ce81110212040c1c381fb0642411435182ea80cb18f4141927d084e19bc05f83cf00ca487c0c38b9f17bd019631e828324fa48fc3a5866f017e02dc8f98173034e23645a4814b07ea2da403241a7850648fc3a5866f0c7a02fc05b91f310ea061c03281a70a6105ce31e927d084e19bc0b9861a85071af491c8283174a336a141c63d0cde350a119c1c112b907ee5378a64812f0c8404b41b1a37a2d2208fc66f0be64b3c20a811f1721049635986d880d3188c5384065879e1b9c86180a30b75004e5568aa7059e07ec33580a315522aac45f89810c623ec4513827903de27cc128823300d22a1c32190030506071434e8a0b0d4a124c95980130d661d0c032816f2206349c49188b5057d01a60518aa9130207ec1678fb11556289c13c81ef13e609443668631059617ac159812500d21dfc3d4883505720b0c6d782f907ca19fc0d84233930207ec1678fb11556289c13c81ef13e619ac6b18232859f00544c041fb81462aa44e381fb13e62aac4c08cad10621e944ed8fb1144d07ee05189c715522aac4c080150c620934656882710621e9c3c181fb150e2ef4513827904ce443c15c8a5908e60c541e6833716963ddc2218b2883f7005405189c715522aac3219177144e07ec24942c3802a40320e0cd6113c9000e0e08002843b07cc17b806f0ea20872158c01504f21b2c19789090f361e9c38942a58dfa226c31040a98b7e2ae203dc07b01510a6603d870a852701ec60c427d80f6203207fc07b01fd031603d80c484c701ec633425d80f6432a117c07b1781088e03d8c0e843b01ec4a2421980f64212109c07b0fc1083603d8706836301ec18d41ad80f6412a0c7cf730c2a3ae20bec0b51121042e1328620818f031c0c74101817a424c52840ad966e09f204ccf31085a153a00acfb1074a00a410c8b7b074a1a1c0148fb1051608641e986f31f6200a41d280ad2226)) (q (ReplayFast.packedGroup 6 0x4ce1cb8e20825316fc49c4109880231b205ac1a1248100465de8010803f0a3414580cb005e0572008c01f002a00444c3401f80222b2c436801f021200c405a4121a24601b2084c0af07dd007e5de801f00223282052cc5b014a03862af8ab4803f02bc4368acb002300441ed911301c22ef400f8b3710da00444b98e3d002a0004082c279146903860088bbd015e1cd47194011977a007c3708011015e00c41f780e10c2a021e043839307563332070c01100621b745de80af07de02d400a86ad0dc204ec00f80e1180e068c0c240e1888611b4043cf85198e0e2c7c14011977a007c36e8b370d662eac370886d01c2021c2458105068a179c0b5901b0de20b84275898f002a00047b280111ed10416436898f0dc2021c24580e10c8221b45de801f0dba2cdc3598bab0d5a00540008f6b1eca3da42fb8f6d0022301c90685b1074609bc65b850313a200fa008c015164e357c267801104f228ea043c0e10dc219044368bbd003e1b7459b86af0d5a041404380e7002a00040498f7105b60c9493c82d71f6a195c1bd40878dba1cd4356813b177a007c1a2808704de0eb472c835f00b61bd40c384d50895021e1a285e7045a089c0438bbd003e1b7459b86ad02420f4c8cc922b06c61a2416d8312820b039c070886d177a007c36e8b370d661ab439a801500023d9c0498c7d05b60c948899157245623b458a85dd23520d12070c86d177a007c36e8b370d661abc39a81e707de336c42b873301c2179c0b583350bbe363432e80e704ea2b5a073c86d131d03865de83ef0e660f3436e86b302ad02d665c83a71ed5007e00f869507a622847f383ef10da038419286dd0d660d9405a816b055903867f38a4e803f2ef47f380310e6a46ac11482ad027604dc11686950de21bcc1e981871c6603840328449003e110a070cbbd1fce0fbc0188325016b263c027c01519723adc1538f4280630ec47fe803107aa0524099899114de04140f04031806229bc03b804f045100c639a80ef017a02e40188cfb07060d142f3403181de02e47fe80af0bca00c40b08ba1177a02bc1f78ca100c224e44d28015182500c607785e5017202d47fe8bbd015e0fbc0bb8b2102ba00c419d812106ca0eb40328e330e1e2502057c20b177a02bc1d880e0815f0f3419b8bbd0762407c1b080af0c2604241e6833720361b9c0ab86f4815f0f3419b901b0252055c09d86e7079a0ec4073838508860cdc80d80af0bce05ac1764129879a0cdc1d88361177a407c084c1551c7102be05783a5177a0386381910b02c2057c5e18108815f04a40578187066e0f341d2910b13220382057c3a522162ef40578337079a0d84155819b14de02e405e88d90dba0e9436884230bb232742ad8090833704a40c3415581762654537817a82530e948858129203e04ec19b83cd06c21b9c12d86150346247c0cd86af0316301c338864502aa224c22b86a0884700545de896c88431bbc03a8d4f15bd02a60548edc883f019420dc091158a261c51685b7158d105e2d78417081e2b1220cced7076a3b4220bc13b1f6216bc209c9f9158e28b40fc8986881f0194565440d82de061a203c40d0aa2013c203440d80be33c402c8d2488133e8c1d38cde880f01740c34215842a0e0a023c0470a064782201d0ed0c090fe635f8e370e4e3fc21fbcb9f17d50fce2938c1114d636221a5c36d0505028e1a580a287d70bcc30a818685070afc141412b82560afc7f043a18196408a1bec36d09cd0d0e5c6833e8147124405142ed87d60ee41d48cba8407080c94541b998960e846ee41ab9aca396c0dc8dc882ab02f442684be825f0c9407a412b805e0d0c7fb8e37251501e67d885230aae1b441f9813b07f234b45b983f10e6a2ddc435909b0dd60d2c0d5812b086e122c0978faf24ae26a42b7888f02aa05640b3928b116601e44818d3b1d3639a474c8c751d3a132c29941ab87f22dcc1a58d2d0da241cc0ac81ab06fa26a20d5c3f307f21cd4368907302b22dcc1a5852310d6426c5bb927f251605a41768d2d017a06ac1fb8928880333642c18cde87ff0ea461d43fd9aa21b0c1c5864c87f31b44291867a87e7148c36883f314f10fde0138c2f071629fa1f9c0650b5e2b2a1f5cf73075632fa1f4c50516e1007e2f1801f080a33221f3c1a7024e1aaa086c6e706960434051428386960a0a1f2c2bf0696153a1f1c39b131d0f861d38876816f0db405b43df88c2142a038c46100e10f66230857a878711842bf410388a2040a1e0c45302050efe22781028777104c08143b988c6040a1dac46b02050eae2348102875311bc08143a788e6040a1d0c47502050e762388102873718cc08143978c6a040a1c9c46502050e2e2428102870f115408143838b02176a1c0c5810a690df62c085d686f716048e843718b02130a1b7c581205906be2c081ae8147168c051436d8966028a1b4c59b01450d9e2ca80a286c712d4051435b895e028a1acc59901450d5e2e280a28343068405143518b5a028a1a5c5a901450d162d380a2805b185401642c9802a0b2203ec66100f9030631880c084e7035c13943298a4a0ca21a0c015238d0b0e36682c281673ec4059409f813e1faa133c01504cd00462318010867f00543cb433d802a443a15ec01505790aee00a82ba833b101c0ce432b85224b1206cc31501b1093e00a824e8653) (q (ReplayFast.packedGroup 6 0x376c4ce80e303ea13f42014057836a08e46dc80d51b8603240a6864300ad00de06a8dc3036a03240a68643031e312c01b82391b72015e14d898e806f03240a68641036a063c62581ab221a217406a8dc301be125c0d682cb00121b5c5b08271056e00dc02b8dd1000a326440581210e5106ae00681aa831f06d4064814d0c8201440c7818504e1063e064814d09ee063c87e80d51b8606d40e58db905ea06b41658643046236fc16286db0c8e1a246ef418f81aa370c0da81cb1b720bd400481711b42038c10c81f1031d06e66f48a3706ce19941c0829f022e136412c40d5836a03240a68c0d1b7206b416b86410c86002493c8ddf030a367c06a8c4b20aa0144184813d075e18a471e8dcc81ab06d40d682d9000a03246c880d500da03240a68641036a06146cf864324f2377c6068db9035a36fc11b82d9000a3dc416587190e361e1488487bb0db6202c323878d1bad06d66d681b9036a370c064814d0c8606b4320800d005a49e41288ddf021619944ec8db90c522b320dccdad035a03240a68641001a002401681b5052209446dc83af0fd609ac6618dcc836b03240f2814c835b03240a686410c86003456881ab04da255c6d641ab869200b20d2cad104a200b20a6c14d019200246ec855f0b4a35fa0c7c1691afd0536064814d223e02420a6cddd131e06946e1814d035618c40c741ab87e22bfa0d2c29d056a0aa46dc8c4b039636b20c7c3f11569003620b854f1bb200241d7818f0abe156c6bf800d1bb5063e06484170a9e1ac480180791571062e38f875507850326004818b1bba37640c783a71896003c7fe8b1902d2368400280b91afe157c0d2841707ca153c2e98529251603246c741a58012062c6ee8dd9074e312c0c781691afe003c6d081f11632034c7fe8005075e2c6c6e18031004636e417a81991b5a0a441698771078206b20ccc61511d5008e0118b18831f37641c98dd0829b01940a6418b873a37620a6c18b092605320c5c14d1bba008400490550e720c9418583091b7247cc6ef8dcd0c4a123461583af1a0e38f20a6c1b9054a19bc19240fb94020e5c03289fa813f3b3c1538f5a808b18546aa8fbb04d900b60c289f900120ebc022801313ca1b24500895d005a27f403283ef13da27ec7c4826706660d0c2f585390f5101168b9802d808a27f40168085870e0242016c9fd046601144ae802d1362280403289fb04da22cc19e8073874e3b3a016c00907e21b4411980450dce282c009811904d627c40df8f17005a110c6ae80650d123be47914045808a447c5004045801208cc505891101220114039817116d62802039c0090bce1bcc03990f70e3901ce78e855f1c090116004816702c6007c5e18e751b7206d47294009808a0024024c015131d0116004801510da2cac048838713150026024809f00123ae403980451efe1a2493c86651e8e0a4407d800080e7063c370864100123ae400888b2808b004404f818f0dc2002475c8049029a09445078ef90cea094c124824d008a021433287ab031600041078f350cae01cc24587bb098a3dcc3c480f707f608320c5c8a1051505360c786e10c82027c56840fb851249c41208284813f21b40c74009831e21b439a8008809701b45f283d88013011400488a1178500260c7887f1efa19040258b3700023864008826d008a3de41878271047a00247bd8d8d0abe027c062c18b0d11002679a80011c320b2c0ff855d013e1a2432386650f7600243c4831121a612240a6409f956a3dfc91a809f04f226aa04fc9051489012e022808517f60044369830f03f609c411c839e808b1b840c780110c82011475c88b31e6a0b2c0228eb9031e21b472d82350092027c0008291041e3d1c245905501f63dcc184804b07f63da410687891065027e022818f1ef221b45fd80c500be045c1e786dd0d621b4c04f801f1ed2386407ec55f19ad03160228eb9031e190443680110cca1a247bf810b04a23be202fc30701590126073818e808b063c320886d002221746cf910d04da017c1518035046208e479a8045034a263a022c18f0c82004442e910d1b3e017c01a823900023cd4118826d05460b2c72d848b1ee60fec07d8045041a1e244198f691f620fba022ce5b01f60bec1658f79008a01246b28dc905b205840b58f471c3239fc071855f06ee06640628f691ef613fc49e8f7e81f703f407d8e1902c237220d2c2cb031e21b472d8cbf04223d1c63e82d920fe35947b480d5007220cc8ed806c80bf063c7bc8e5b00e6017c02b805b197e3dcc6b281ab1b92035422d418f9ef20e9c65f8ffd1ef20e747be83a7197e0e4c7b98b1b1e8e29240c780650e6a1b741028b19001e1b4c05d80b9017a39fc04488d9051a17640ae8f691ef6386424482f709fa1574117418f9ee635944488f7d1ee62c6c7a380bb15ba19147bf818f0c2a0b4c0d28e3f13be278204cc417079e19bc21e8b2d0132007412f8274855b00cc62442ab87de005431686d70002024c6618e3d022204ea13ac3cf176d09be76c83a7190d071632f81c484b70fcc3be413b80f204ec6be8090845316f4614420b892e3eac1b641e78b5e2c2c2f341a38d421bc41e341a1882e43444a8413b8276280420b886d20061ac42a790d1027627e20cdc345164906161d8801082af0c5c4de41558c16211a0a4c6c50d8e2ad209bc2510215) (ReplayFast.packedGroup 6 0x198c2238186807f00fc00b801d005600bc26280bb1c1900fe00b801d005600bc262803f00ba019449a80eb030d005e04a8079007e037405780bd0066017405c802f01aa005c03280890b12015482285d905064a2c0d1401781ba0354012801d005603b406a80dd0066312404a803f00ba005c05340d59f62236204ac09500ca0352076c64505e502561798645030e0bcc30a9013082200fc06e80af00ba02ec017801d01ea02545b284dd0bce030c1d286d715f2144c1d7828d008900fe17980dd01da061c01f888b00ca18543088391064900fe05e8033030e03b417980dd015e017405c8079082e179c07980650d361a642ec88b109ce047c01f80b681e7105c0c382f301ba1a5c592832481bb3ec406e409580ca027404a812e81bb03740328acb00ba2ed402e920d2026061a06ec185017200bc06e81a906de0d4468580d481bb017406e80898112061a06ec0b901ba02f42ec802f02ba01748ab8175074a04540c380c7111604d41328a5f194227e40a9812881d7073c07a40dd80f20356445818680bb03bc17980ef00ba08b40c3840f11150176077818700ba18541a9822d00ca01e40778187017a02ec8cb80c701460a0c71f8b00818f10241d483b519c9028e2df809080bb03bc0c380eb020203cc05e80bb006600bc00e8645088e19a41c78b850d421a4c1b6805d11de1ac436e83af0c8a03bc0c38033003a111c01780eb02020e3c5c280bb017a03cc33486a10d260db402e88ef0d621b741d280b900f20e0c6148185082e18b446c828d02ce413c122826d107e38cc0c281870822018456289f90a1a296a02ec0b9017a01e41c1818501de061c20880f3017604540af816d03ae1b7494586b30da60fd41e5828d055625cc0308090806f00dc1da8876808b27e4553804502622502022c96d122e047410d403d98522b2a01bc78f074e2f32006c009001a00dc0b7818502da00f49068a0b176a2a640c3403d808a00f4565405b87de32840308afc807b003401e805d030a002401b816f05e61b5c0b183af0baa0e94032819d040a15bc02d8417026a031c2238c6501aa037467d81c901462c941fb82ce814704d40048205033a05b41d780a31942128449481cf1d0635a40db8e5e81bb0994141817f016e32840a540d5830a27e400483af0835031e4fc8347080a137c20f810c80b7016c3228443193e0dcc1a3405b837a055464f40579416261a022c037001200340b782f3075e06140c3861108262b1201ec009081a003201cd1a3024e330a01bc0c7006e07942494037806e003402b8039018e016c630803d008a31c202dc1630011011664a80790a6e33742af83d9156a201c13c90bd186d00f60b6800880730614006800902de035402b800d006e037464a86e7076600e4004803d195e0a44640805b168a367c886885d04da011472082a30462334c0d981cd19462fbc61c40dd892600dc3218f710ae2338c1928c7d00ae325406a800d00120ebc0b18bd518c2332c6538375120a294a06ac057001a00dc00480c7192a0ebc0b18c6107de332c1ba80d509260fbc66586431ee215c471e862919c5035616a803c818f031c0064057801a00240b7800d006e00e400491510baa320406a80dd195e0aa467086d700ae062a072cbf705c9035606a80dd8582002206ac039001245446408caf0552338432181a4818f05bc00440398c8200e201ecce1192a0a7465740399b96002201bc0d5006e003400480c7075e0614320864300121b5c0c0816302da063c7798f1d1c0a39d419280dd03e200e4163814d01c600f403687190e3642f488480e501ee157c40a40e581ba060403380e516ca07740ef82df0de903961658d4b011a06cc5af818680733bcc19282cb01ba06040048107033e0b6c16c82d70dea352c20b803901ca01b40d98be0833f1afc7798325059603747b88c7d01c600f4036871922461e14773819f046a333c62683b3072a464434682ff1e45067e78686bf05963b9c91c823505fa2fa441982c51ca6191c2cb89130d1a3e7c78f418f8c82002436b81812222454493892570fd60a347578e11135a3d7c178803d148201b438c821316a614047ac840b1eb9062e194925681c73a6c8888eae818f0794063818500ae0702063c1e5052a00241d280c7100a190c2688ad4818f19043218009161e09e41d78a4c806f00dc14d80e2806f037c0068009006e14dc4f380c722a23c740c7818b00e1063e4f3800922a2060403382b51e421b5c1949290818f00dc06f800d01aa015c063814d8012058c36b85370302495c74d8f1d1c0a00f42af804a818f019c1944057875e002201bc00d006e015c0c2802f16be282c0338b6b1595015e006803700ba015c06f83150302002407182b5054e3b4c74d86d7051242bc87b828b1daa3afc62f84df06d60e240638df901ee07f412e40e383ca0356033849280af019c0c3800d01aa00241ae83150302015c0228f21038e038c090c065131d038e02d835d04da44342258fc3028501161ae804481ab00241ae8181056a00dc02b8f21008b1b5c8508641252208ec022886e80af454430784270472016c59b80c70da6468201bc067030d0036064814d0c8206d400681ab1c1e09c2006c0371bae03546e181b5035a03240a686410012376436b800d16c200bc0198fe1033e36fc02b8c4b091605c40dc8dd11b42)))) (q (q (ReplayFast.packedGroup 6 0x1b8436e86d300ba3d240239271001213c401583b91eea2c64029800f004623641388e811ed6070c03d405d90da0024015889b07723dd2023c047159501560158008808f1b84436806500221a84335826909f23aea022cdf7166e0c72021c6410215010666d8214807f0e845cc402b876a0ea46604025882e01e43c540038bca177c377800302e2002e07786e10dba003c5378b5a8007002c2ef83450b6216cc37985e500060094450828b030e0fac7fc803f04063fc2012c2f30016177c1a285b10dd6179436b81871ff2182c36084df24160e02005c5e500ca1acc36e90f702e20fac005820706fe2f54012400b8bbe17942d886b30dba05c40c383eb21ee0d14032800b133e3dc4012c037131d002e1cc81b10bbe16cc35985e50dba059c87b83450b62061c06380271ff22124101800b02120e9c53d8f9a80170ed41ff80db0752325c6748c63027218a400540039f62008c019802f00560074012888b202617f403284c70cda01dc0018b9f0082281c1798615008a483408c85b114360c942ef85e3008644f43f583ca808b0074012888b202619b40018023006600ac0228c491a3e0194192802f015e281c0208b9f00ee131c5ae85fd0c36010c146871d0796032c4ca86f32516030c2f186d706d22be2021c023003a01dc1188bf3006e1a244d58d5b1ec6010c76d4045805e007400180251116008c03b802b16ba1fac0224041804a222c02080030046007403b80270fd600ac0178b5d008b0bcc30a890c80830f6c00981a7004a222c001801d015e008c03b90130122007450380330056019420886d10e6a1b6457c86150a26010458f88a280830e94368802f003a050c019802b18920c945cf856b241605644db84e50089000e011801d004a222c03b901300660fbc01391a30006069c02a8cd70d6e1ab40238568800700944458023003a01dc1f7802712e6404c33680650d1e01048f98961064a000a020c023003a0094445807707de009c809861500ba0102013c06f076a009a02ed1110cda01944b991a300ba015488883a9190632946588e33059a270408b805e80bb015404f8cdc80ab069c66b8ca1030a282c6978f3a8083222c30a83ef0046007403b90130cda0194208805d0baa01bc4b991a300820152037cccb074e3e2202ec3ef004600744458077202610441da802700ab008c00e8077007e0e94015802f16ba01944b991a3006e0c94121809d065a0ce45aa854722e5010601b81a7064a335c1938140807f00241da83ef063e25cc013c3a919990096011801d00ee061a011c033005e00ac00e80bb017202f4069805d002e00c407880e9004601940f18fb111b20a34012816f02d2009c77880eb014e2e7c4db806f02020ed406a4027802e007401180bd004a05a40b78fb111b200cc03280e900ba02e4017802b00f23cac5da83e50ba61764945802711462d540308938804b008c05e801701e202ec7d8828d11b20194074803100ba02e401787350dba1ac435986af004a105c31c8bb50a9a176445886690d421a4c121834b04da4a2c41f812d02b600046098902804b005c011805d005e02e47d8873502ba05dc46c803300ca3bc401280ec80473ec4044803f002e03c402e82310066037409280411d1639e41c98e871de2404c30a80230bfa131c73581031ce9010600b803f00aa009406e80c9024a010400e80b900ba047c1d98231037603d429d84fb1e8103d60928017007e015401280dd0192007404480b900ba047c017803300562e7c4db80f5020e043407b4107806600740158b9f005e041a092c01701ba03a402a803f005e00cc00e802b173e35d40448393020e35ba06ec0b9002e037408fc02f02ba1b440b486dc804b00bc00b801d0062050c46c8024821b07c413940dd81ba043446c80a6821b00bc00b8055006600740158b9f011200fc083cef10c2a2d74011824282070a4402140dd81ba0ed4044803f002e03a4078805d01a600cc73d8ded1a6e0ee427882f703fa3a241098ef12026185439284c721ea39b206ec01701e203a4017805d00aa00741ed8025007e00c40a18089076a0ee406980dd004603560818d811a2a0354709410382063bd46dd80d51a99040e1ba830103e60ee427880dd04fa098c149819920a60e1c6bd832b1b8904061da8e7b1b4637b473b84f105ee07f407c837504b901be00b80e900ba034c11880c900de3a2c6f58e751a6a03d452080f90602010411183bf053101be00b80e900de352c6898375145901be064801d00ba06ec03780f50a76040c10e40f5834e2a9a037c041037607cc00b80f1046203d4263901301ee4af407c829921a60eec3b3806f1ea903de71683931c5103d60f9814681e704941be40ed9c66029a075c0a7234600e406e81a71942335c505847d004e2d5206ecf931ba63d5c7448d7101ab13c40dd821c814f029c7c483b91f09029e1da83931f05015600b805502d2022436b802f007e05bc05c80bb07da03a402e80bd00661a443228095241a179c5059013253a0d140138b7116aa105405383b5019224cc7c140a78c96252204ac0bd01723ab42ec805a80ab005c00e803f01d20404018805d017a02e4017873502ba05dc0a18a0b0bb20152044c03f00ba0c0c809920d1595015605d903704fe016a01fc41700ba179c5654027804e0ed453f40178066007400b803f0cc2) (q (ReplayFast.packedGroup 6 0x263c63d8005009632a205cc927131e001600282f905ea3c52002c0d918f60f0c40382130172182460581f7030606340028c5c8173250c08581831cc900f620b854f0d62400c01e404b9676364402540b3882e153c35886f120060fe42f88aca80db10940a8804707ca105c2a786b12006005421b8529030a10d41478035011a1eac1b88fb10d7e1aec35b851300f214dc05c80b30dea0f3c1eb86d907de21240d7862d05ca2cec6c8824500da1c7c3aa80bd0786129205ece3d1986335c8b986cb06622eb205cc4172222098472140b382a2011c20b854f0d62400c00a86b701662bdc42440b3884a054402383e5082e153c3589003002a10dc2948185086a0a3c01a808d0f560dc411882cb00be01547d8807905d60f3c1eb83ef24ba2cc417780bd016632c406c80b881670fbc059855f01b2335c65440bd98ae31746288c2d114a064461e40b38abe02ca05ccc9318de32942c3872c81670fbc66b8c0518d5023620b80470a9e10943589003002a1aec1f2815107d20312002cb3b1b2201b438c871b0f0a442482c808d000a048c07c8d0d1a1e0bec8c8400980120c62058c009028902be004821e800309ac00040ab80120802052c00903d90286004909c813f0024098409b9b0a0002049c009121102260048d3081070024575407b856e000203bd0f7000101d65a2800080e300248aa406f82d2000202fc167000101760b1800080b705bc000405582e20002029c6d700010146004834e809f00241aa404d80120d32024c00906f1011e0b6800080870ea4039403f9e2635b476187711ea500ee0328a008057105c2aa40298002105c2458ee0803f000420b854f0a5215541f28079075e2f0c1018727042e05d200ac0150aa62b2a00ac001030a04ec4e9898f075e28d44ed87a10f8e00544f38ad5195a2b4200ac0150002263c0c2813b13a60ebc51a89db0f421f1c565824b082e0c946cc81e7034210440998ad105e618541fe40158002263c0c2813b13a60ebc51a89db0f36401c5658079012208a400a8ad103f22b5200ac03b04161052008d177140100261d2800080071dbc14340018e6a000c0008091070e007a000c00100220054001800900563ff400c802900ca0c9401f8d67129900a60048003005600440008019116600a200ac00900060054008800100560064014804300ca22ca00cca6f003240c45a78051004600d2021c0030e6a2ae41c38ad4807f002400183b480530ed475d4003802221b445086e10c82039c5688ad5146a07e4500400191421cd40008091003e000c4368386803f00544c5401b804e2244053400b882e153a001c0490003007c39a800310da002c01f8001019a3dc40ae898f0022256446f864122190006021800b000621b400f80010596011c0269279003600a44b9809f1e66490c32388088053000401480b11c79006e39a803f000621b40268c7d02ba006c0178011021e09c2026c047008600fc005800310da007c00082cb0e6a0044027895911be1904026910d02361a42027c86d12e632e47a18f3305ea037c11b80710e321e1416286470d12027a026c001012601bc71e404780861cd401f8bc3079e1a1c1e240438e6a00fc5e1838d07920fba01fc00b000621b400f803f19b6215c11080e700021cd46fb806f014a2ad414d890a807f1cd4021800310da011c01f868924f2002c0bc817b00b6196c3cf81d51329011e021800310da1a2493c800b02f2263c08a916900221b7435992390d62000c37086410c5a002c00f800112b2024c886917303de38f47208ba70221010e00f80470005002e001886d003e002c63e927917aa010c023c0470d0e48e2023c86d0002017439a8e15248603847b540438086002c001886d18fa2f5493c801f00021cd40b08bc302ca05740f089e91a0e2d54921892c8087000c005886d01e2013463e8f7120aa0b7416f8043159617848bc80a080871cd41d083830dba0d14765400b800621b400f87350016326c370848b008e1b7435986af008645e490685b10ce2026c0b2816b041213846c68503048648841c1835b0069010e023800b05ca03a40268a0b0141002e370800b00a6282c02186ef0de616c467e404380060144005848b00a61b7435680110c8209c411d82310012367c436828f05961cd428785e710ca177c524804302ca0154068838305e2013c1d983cf079204f43cf8359029e257c27883df0fea43f48c8805f1e6d013e001886d003e000416583ef009e017671e810512e5013e0278f6a80ab000c436850312be2a82027cd5f1eca1dec70a404784f6000a021c67109d5002e03a80038e6a01547fe8043009e011c37086450cde002c2f38417068a05cc53780b9017a0e0c001404f8dfa226c36e86e10d5e09dc32240438012010c1da805c808700440328043008b29bc028802304e1010e7fe82e4803f01ec03b88a12222020c39a801105161fac59b9271003e00743d582ad0dc2022404f80431f02011475d8f6b1df23ff412886411985010e04f8735002202ac77c80af1d6e013c12880431ff902be71e8cd71c6619dc2ac864105662e7452940ab8e6a3dbc07e8e1e813f26ac4b98f6e8113007c93887eb002a024405989ab12e6157c713407b914219ac6b1407791420762037c0010c5202aa02fcaf10cee2bba029c27b008f011c1da8008808f0044565806510da) (ReplayFast.packedGroup 6 0x7c0a89003002a0a3c1e7825b003a00bc1568a83000a04ac0124005826a265c0028174804b3ec446c822101c9007e20b80231f62061402980170dce01e4012883f04da007c0158027057e153401c8cfb07420c8c4c39257006d00e600b8283016e26ea013c18504da009a015c025002e007c0c28417004620fc136807907ca009e29088b30146106200fc0250aa6005c03c8bb5008e089c1f29081003e1afc7f886f1004e33cc1c18c28804f3ec45ea83ca804b105c3228023802e1b9c03280151a02026200dc41700b60a042aa80231121005e7d8801719422ed400b8ca10b5e006c03c8e33002f01e400b8090803700140238554802f0fbc00b8025045a015400d8005030d009600b83ef004a00ac0028055004d00ae20b80790a9a0afc2908060802f2ed45658065158a0614209400f801a2b34006898b00560614007800d0cea104c4fe88d5002e0cbc2fc8251072e1e8416487c715a618243d58127060a004c2148a9c805719d4006800f030a262c4fe89cf0bf21e843e38413002e04cc0938411032e004a00bc6430d3a1634677400f94620036024804d1f620b547d8804d009219dc33a800d00ca0112006c0491f6228cc02680491f620034322818100a619d432f8185001e105c00b91070329005e0c2865f00ce061c0218205011e195c70586bb080d003e0248fb112ca00340c28067001e23ac0c3400f8cea3ec4024804d001a191432f8081030a019c1f081870086110c047800f002e0c8466183ef0035003e024804d1f6200340c28645001e005e033818711d6025c0478042801f19d447d804d1f6200340c286450cbe019c1f78187004e104422488eb22e6468c02c825109d203cc039882f0a2e0e2c2a0400d802e06140908017001a09147d880490cee19d40078971007a023a007c6750cee01240268fb1001a003c00b802b07de19d44b8808f12e61eac14580ae80570914018898f12e2019432f808f0d4200f458d83ef12e6029a00bc00f001a09147d8804d009219dc33a8017006200ac322808f0cd61a8458d8039007a01b201cc3ef014e330c1289172805700c403780551ffa0914029806514a627ac089824b11362c644df82e902e6179c04a40179f62012400b80651469005e0068fb1009219dc00b8a4b04a206144ff40179f620124517800d048a3ec40248251002e061404740178cea1eac01e828b07de06148b980ae801b0124026800d05c6061433a8677009201347d88017008a28cc032910d10ba09b459b80530cea1b8c3d5805f00ea01ec1f7808717ae00ac01c40458c8a3f345294017806229bc0228269017601943068e0d14a5003e7d8804905aa0132006cfb1009a014c02486770cfe1a0400690031469003602980170c8a294c6f181130106003c0378629001a3a7200bc01700aa01bc7fe8387001a39b46fd8d4101ae08ba006c629070e0ed4071800d1cd602fc6fc401780ca1464641808305160a3403b8387072600741208017019631fc4bd81d100f22912057c629191d020e3148c7480db3b9452540639f622592028cfb1146901367d880490cea28cc70b8a348093061402486770cea27fc500865f20320124500867713fe19d4025c06513f6225c1b5895d0466012c4d887ab00be0a2c1f791731e1e0ed4786404b80ca0dac165833d049a09b41c383ab074e024403c8e9d1d8e222c145404980c6012c2fe8051173a0794322832f0d8a012c2f58051109e1ea45ce804d0bfa0d241b586770cea26344a6888300be25cc314804880a3018c025832f0a2601b400984170a9e153408a8411010620c43d2805080db144c0318053009617ac28a8517012218a42b480b106ae209c03680838c5a4222031c62900c501b65658079223e049c009406380960cbc031806d00260f9c046406d80c601e40424063809a012c2f5832f0cee1b1433a806301060f6c1ee806d223e25dc02e92bf104e02cc00990030d6202ba059c67d06362a7c65389c4815f105c5f8854c81071b1402487a9109e0fc402ec0910ac2146c28a8559002638bc02e83e480c7013402585eb065e19dc3628675010601243d49025109e144c03180130a2a02361f8809080c70d241b5841700c615342a78245000a04542f380af139600f45644083809618c402686770cea01b460f894c80db0f6c56b89d3194e24ba031c5eb00f2105c04880630c0e10442a685550a26045495f879b233d018e413883113361e941f28115233d0136025832f0d8a020c12a87a10f361f1c3d38bb10c4a1be4024404b8cee19d4025806315a22b3c70b865f05960cbc1a4862d1166262402682790f421e048d2834080c719dc33a8062809719dc33f86810cea00d4025806380ca3f3456b404b86920dac13c832f0d8a2b444678acf139a1eac145805f14c2330c19f80ab0f5240943dc8093049e012c1db915d048e0b140fb92350f1217a407f884e80bf197c3718ca7246a0f3c66d86bb0d7a1abc69382a080972734567836b065e01440498245007a0fbc5308cc31c02457402f806f1ce6018c647403d85d2329c91a8bd50d7a239201ac121131100162128151008e0f9420b854f0d62400c00a84370a52061421a828f006a02343d582310596017c02a8fb10a2601e429b841100da1b6431680b307de00f42de82090a420e0c2cb822b019e13b47b88849051a0b9412280bd0172))) (q (ReplayFast.packedGroup 6 0x5633488d503122b1a008c00119d62b1a006c0011315001e0068003000e00140098001001e2b5454e911f22ee10740488a310a2a027c505892c801b001c50580030017001400981270002003c4c5892d072e0292003c001158d000e56680018002002c008800700020f5c00c8065002e19bc7d880ad146a09e412b81db1595000600d8019000e00540078005001a01940018053002e09e41b58013003a000403e86891e4e069c0488005002624c456b80890bde02c43cd401d800a019413c86cd002624c4497811d0155006e002800b001e006400a80131256047400386cd04f202ac04487a10f9e1e8c3f38ad1000a0dac009800d0036400c35981ee803709e4366839b00390056005801b0029007631586a70a860e4c2a24019801600d2003c00b006a001c00c89310032002c5688017000a003c00e80131f620064125811d000618b40068a35065e09e4572830d0d4e0eac04f401d93a600660058065139a001400c911f0c86001c7d8800f0496002c0328013145e233c49580910a2a0ac404f8ac50bde104456784950842071200cc005000e3ec400580650026003c1cd800d145e24ac4ed8ae5023a1e8c35387e7013e0e4c2a14007801600d400380190037019402840198016001c00acfb1145d001e00580070023282c5624007801e002c00a827906d601940018017064a18b4008824b13b6293c3d082b90f020aec00383a9074e1e3a00ac2c30f5240944ed89cd002301944e9400b80163ec40078015023a004448a8a0b08250056007801500fe003c00a825110621e94027401580c60046007800d002218c41288b9d0eea005429e80a110690046008800f131e447c00c801b003a1454048401d813e015c47f401b883a25fc6768986803300642088a9a80331b3419785eb20ae447c321805c8023003c008808d05a2049c00680150d9a0cbc2f5809120ae014c28985170ad20d5c4c3401583d220d43ba4011801e0cbc1f3400f92ba005400b89fb001e26c44fe85eb0c6232b441387b51402447c3218149009a18ac00881c0802f01943208002802b005401d89fa802b27f400285eb12ba03ec0098127001e1bec30488270f6a003400b400f8076001400a895d13f6003c50089fd001a18c400c801b1f6227941198775009620e434c92710f0600b477a838b0579006e4fe86d90da2021200cc95d13f6003c50089fd0c6217ac00686c52006447c32186d30d661abc34f89e5046601740c984410fc5003e4ff800f13fa466c00289fb12ba0e5c00981271fa2209c3da85ed002f36bc7d889e4801f27fc4fd801512ba3ec44f28a01001e19ac32189fd256608cc31880c11e523bdc2088c4e802b00ec4fe89fb062a25740068631140219ac7d889e50eea20d441c871704ce27b41e7923a800f000c003864115aa06147d8800d15a217ac4c780030c5a28044e98ae51469001e7d880310006019c4c7862d140228d44e9824b13b61e843c082bb04f22b52001c1851402001400980510006005c4c783f1012214545ce8ad480072b2c003805100060614136898f1f622cdc00a86ef0de2198430b868903a6015402d921d03d62a8449889d315aa022c00687e8802b00147d88003030a09b459b86d90d5e014419286190822023400a80130a2a00140098a01013e24c200ac98f1f6216cc900809b07de293c7cb4007800e369456540079596001400181850e42004c1368325131e3ec41f88cbd166e006400a8711023a001a00bc051000e005c5688fb1131e000c12280930f361e9c56a82c3149e003455087a10fa619bc03e8ad710f6066c5654017800e001400b8013131e3ec456583f1023228d4498814915aa293c08e823e802f0274568400380362b44002898f030a005c0018fb121ca004c5008a3515aa2b5c19786c907c60b0c2f791470f52475c04840178006006c00383db1f62293c5688ad5000a439456b8fb1146a004c010800d07c617bc8a3861d094e10e4213809108222a845cf8515013e193c00b401b8006263c3188ad4800706140018a00800f06145004003931e000c7d88a4f00060f6c36c86b32472007c5658fb1064a008c00d805500b6487442580068037001414b828b003a00cc22581d2800f000c7d8805b000e49c400d4007800a0c9449880070025008e0c28025092622cc1374007823a36f46d982911b8d000e00f8acb1f62000c4c780070442008c012c0552419000e00f8acb131e1b643578003004a3b0c12880291e260a447a99279004d00a67d89271004f48d40858f90804b06147d883ef04420f3c01180550bce1bbc2d982e680071b643578fb1064a008c00180070136336c42b86ef0cad001e761825115a1000e7d886d9064a008c90e805b00aa1ab4344867300061bd40038ec3026e3e42003c3251f620fbc1de83d102ae01ac4874003864a3ec4011921d0d120094037805b00aa0fc41a2800319b601041bd80a9026e001a001c18500063b0a012c00500aa0fc47d8809b044a0d1401985e505160104034803e803f2b2c36c86af1f624aa45c783250dde026c00f898f00472f6c157401f8db2439434486af2552006e4e986f9131e092c76f4017816a24c200ac93b070e251a005c013000b0054002805b001500160028493000a0bca00ad115000b105c002802900b6006c0be8554800b105c0118fb1030a014c00b86e700f2) (q (ReplayFast.packedGroup 1 0xe001800700022b5400280110c86002a002c00500022b540078003001a094400380130b7219e453180710f421f1c00a8127072e3884004813f139d) (ReplayFast.packedGroup 0 0x30a0004001806515a9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36817 : (runProg 6 (evenMask 217) (s36817,get4 s36817 0) p36817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h35 h63 h64 h76 h84 h85 h96 h99 h104 h108 h115 h124 h127
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u32 := (R u64 (R u63 (R u62 Z3268 62) 63) 64)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s36817 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),(R (R (R Z5349 u32 32) u56 56) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u35 (R u1 Z1674 1) 35),Z6580,(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7218,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z942 u3 3),(R (R Z5578 u56 56) u115 115),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1834,(R Z6801 u104 104),Z1834,Z1834⟩,⟨(R u63 Z2843 63),(R Z7449 u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4909 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R (R Z5818 u48 48) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),(R Z6896 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,(R Z7592 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z602,(R (R (R Z5117 u32 32) u84 84) u96 96),Z602,Z602⟩,⟨Z1369,Z6240,Z1369,Z1369⟩,⟨Z2295,(R Z7049 u108 108),Z2295,Z2295⟩,⟨Z3512,(R Z7765 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3757,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z784 u12 12) u32 32) u48 48),(R Z5428 u56 56),(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨Z1735,(R Z6688 u104 104),Z1735,Z1735⟩,⟨(R Z2612 u122 122),Z7259,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z295,Z4334,Z295,Z295⟩,⟨Z979,(R (R (R Z5605 u32 32) u56 56) u96 96),Z979,Z979⟩,⟨Z1893,(R Z6820 u85 85),Z1893,Z1893⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7501 u85 85),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4980 u32 32) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1224,(R Z5984 u85 85),Z1224,Z1224⟩,⟨(R u57 Z2102 57),Z6924,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3357,(R Z7625 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z635,(R Z5151 u84 84),Z635,Z635⟩,⟨Z1392,Z6308,Z1392,Z1392⟩,⟨Z2345,(R Z7077 u104 104),Z2345,Z2345⟩,⟨Z3568,Z7842,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R Z5474 u48 48),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z6733,Z1758,Z1758⟩,⟨(R u124 Z2706 124),(R Z7303 u108 108),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4434 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1038,(R (R Z5628 u32 32) u96 96),Z1038,Z1038⟩,⟨Z1921,(R Z6844 u108 108),Z1921,Z1921⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7535 u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z486,(R (R Z5039 u48 48) u56 56),Z486,Z486⟩,⟨(R u121 Z1277 121),(R Z6056 u85 85),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6955 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3415,(R (R (R Z7678 u85 85) u104 104) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5222 u32 32) u96 96),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1485,Z6400,Z1485,Z1485⟩,⟨(R u63 Z2417 63),Z7119,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,(R (R Z5515 u32 32) u96 96),Z899,Z899⟩,⟨Z1818,(R Z6759 u104 104),Z1818,Z1818⟩,⟨(R u126 Z2803 126),(R Z7366 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4484,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1119,(R (R Z5688 u48 48) u115 115),Z1119,Z1119⟩,⟨(R Z1971 u104 104),(R Z6876 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128),(R Z7567 u85 85),(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5081 u48 48) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1336 u122 122),(R Z6152 u104 104),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u35 Z2204 35),Z6993,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3458,(R Z7728 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z699,(R Z5307 u56 56),Z699,Z699⟩,⟨(R u63 Z1569 63),(R (R Z6476 u85 85) u104 104),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2503 u108 108) u128 128),Z7172,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),(R Z5397 u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),Z6596,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7224,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z247,(R (R Z4170 u84 84) u115 115),Z247,Z247⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z5589 u32 32) u96 96),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1838,(R Z6806 u85 85),Z1838,Z1838⟩,⟨(R (R Z2872 u115 115) u127 127),(R Z7464 u108 108),(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4924 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R Z5832 u56 56),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6900,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3322,Z7596,Z3322,Z3322⟩⟩,⟨⟨Z609,(R (R (R Z5121 u32 32) u84 84) u96 96),Z609,Z609⟩,⟨Z1375,Z6256,Z1375,Z1375⟩,⟨(R (R Z2320 u46 46) u61 61),Z7058,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3521,(R (R Z7787 u104 104) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3776,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z795 76),(R (R Z5434 u32 32) u96 96),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1743,Z6712,Z1743,Z1743⟩,⟨(R u35 Z2632 35),(R Z7267 u104 104),(R u35 Z2632 35),(R u35 Z2632 35)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4371 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z983,(R (R Z5611 u32 32) u96 96),Z983,Z983⟩,⟨Z1898,Z6830,Z1898,Z1898⟩,⟨(R u57 Z2947 57),(R Z7510 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z469 76),(R (R (R Z4984 u32 32) u48 48) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6008,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u121 Z2119 121),Z6932,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,Z7632,Z3375,Z3375⟩⟩,⟨⟨Z646,(R (R (R Z5173 u48 48) u84 84) u115 115),Z646,Z646⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),Z6328,(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,⟨(R u126 Z2380 126),Z7084,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3574,Z7852,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z868,(R (R Z5489 u48 48) u115 115),Z868,Z868⟩,⟨Z1762,Z6739,Z1762,Z1762⟩,⟨Z2731,Z7318,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4442 u32 32) u48 48) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1049,(R (R (R Z5634 u32 32) u48 48) u96 96),Z1049,Z1049⟩,⟨Z1925,Z6850,Z1925,Z1925⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7543,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z5051 u56 56),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1288,(R Z6084 u104 104),Z1288,Z1288⟩,⟨Z2171,Z6962,Z2171,Z2171⟩,⟨Z3427,(R Z7693 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z681,(R (R Z5238 u32 32) u96 96),Z681,Z681⟩,⟨(R Z1498 u85 85),Z6416,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2432,(R Z7132 u104 104),Z2432,Z2432⟩,Z3613⟩⟩,⟨⟨⟨Z160,Z4056,Z160,Z160⟩,⟨Z910,(R Z5527 u115 115),Z910,Z910⟩,⟨(R u35 Z1822 35),Z6765,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u126 Z2812 126),Z7398,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4602 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1125 u85 85),(R (R Z5733 u48 48) u115 115),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1975,(R Z6880 u108 108),Z1975,Z1975⟩,⟨(R u126 Z3197 126),(R Z7575 u85 85),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z5092 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1340 u122 122),Z6180,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7004 u104 104),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3472,(R Z7736 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z703,Z5321,Z703,Z703⟩,⟨Z1590,(R Z6492 u85 85),Z1590,Z1590⟩,⟨Z2507,Z7185,Z2507,Z2507⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R (R Z5418 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z6628,Z1712,Z1712⟩,⟨Z2598,(R Z7243 u104 104),Z2598,Z2598⟩⟩,⟨⟨Z270,(R Z4236 u115 115),Z270,Z270⟩,⟨Z971,(R (R (R Z5593 u32 32) u96 96) u115 115),Z971,Z971⟩,⟨(R (R Z1867 u99 99) u104 104),Z6810,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R (R Z2876 u115 115) u127 127),Z7488,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4939 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z5857 u56 56),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6906,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3326,Z7602,Z3326,Z3326⟩⟩,⟨⟨Z620,(R Z5127 u84 84),Z620,Z620⟩,⟨Z1384,(R Z6276 u104 104),Z1384,Z1384⟩,⟨Z2326,(R Z7064 u108 108),Z2326,Z2326⟩,⟨Z3531,Z7796,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,(R (R (R Z5438 u32 32) u96 96) u115 115),Z811,Z811⟩,⟨Z1750,Z6716,Z1750,Z1750⟩,⟨Z2670,Z7292,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z315 7),Z4392,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z987,(R (R (R Z5618 u32 32) u48 48) u96 96),Z987,Z987⟩,⟨Z1903,(R Z6835 u108 108),Z1903,Z1903⟩,⟨(R u121 Z2956 121),(R Z7518 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z4988 u32 32) u56 56) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1242 57),Z6024,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6937,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,(R Z7641 u85 85),Z3382,Z3382⟩⟩,⟨⟨Z651,(R (R Z5195 u32 32) u96 96),Z651,Z651⟩,⟨(R u124 (R u76 Z1436 76) 124),Z6344,(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨(R u126 Z2388 126),Z7092,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z879,(R (R Z5500 u56 56) u115 115),Z879,Z879⟩,⟨(R u35 Z1770 35),Z6748,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R Z2745 u61 61),Z7326,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4450 u32 32) u96 96) u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1082,(R (R (R Z5640 u32 32) u56 56) u96 96),Z1082,Z1082⟩,⟨(R (R Z1949 u46 46) u54 54),Z6855,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u124 (R u121 Z3047 121) 124),(R Z7558 u104 104),(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u76 Z520 76),(R Z5064 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1312 u58 58),Z6108,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z6978 u85 85) u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3443,(R Z7701 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z686,(R (R Z5243 u32 32) u96 96),Z686,Z686⟩,⟨(R u126 Z1536 126),(R Z6436 u108 108),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2448 u127 127),(R Z7147 u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),(R (R Z4071 u32 32) u96 96),(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨(R Z914 u84 84),(R Z5552 u48 48),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u35 Z1826 35),(R Z6788 u104 104),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u126 Z2818 126),Z7413,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4656 u48 48) u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1129,(R Z5747 u56 56),Z1129,Z1129⟩,⟨(R u35 (R u7 Z1984 7) 35),Z6887,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u126 Z3208 126),Z7582,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z5098 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1349,Z6196,Z1349,Z1349⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z7012 u108 108),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3495,Z7742,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5341 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6520 u108 108),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2530,(R Z7203 u85 85),Z2530,Z2530⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,Z5423,Z758,Z758⟩,⟨Z1724,Z6672,Z1724,Z1724⟩,⟨(R Z2607 u122 122),(R Z7252 u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z291,Z4292,Z291,Z291⟩,⟨Z975,(R (R (R Z5601 u32 32) u48 48) u96 96),Z975,Z975⟩,⟨Z1877,Z6816,Z1877,Z1877⟩,⟨Z2911,Z7495,Z2911,Z2911⟩⟩,⟨⟨Z457,(R (R Z4966 u32 32) u96 96),Z457,Z457⟩,⟨(R Z1205 u56 56),Z5968,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2093 57),Z6919,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3351,(R Z7608 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z625,(R Z5132 u84 84),Z625,Z625⟩,⟨Z1388,Z6292,Z1388,Z1388⟩,⟨Z2336,(R Z7070 u85 85),Z2336,Z2336⟩,⟨Z3551,Z7817,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3792,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R Z5457 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1754,(R Z6726 u104 104),Z1754,Z1754⟩,⟨(R Z2689 u56 56),Z7297,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4422 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z992,(R (R (R Z5622 u32 32) u56 56) u96 96),Z992,Z992⟩,⟨Z1914,Z6839,Z1914,Z1914⟩,⟨(R u121 Z2960 121),(R Z7526 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5022 u48 48),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1270 121),Z6040,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2138,Z6944,Z2138,Z2138⟩,⟨Z3388,(R (R Z7656 u85 85) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z657,(R (R Z5209 u32 32) u96 96),Z657,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),Z6368,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),(R Z7102 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z887,(R (R Z5511 u32 32) u96 96),Z887,Z887⟩,⟨(R u35 (R Z1787 u3 3) 35),Z6753,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R Z2769 u85 85),Z7353,(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4456 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R Z5656 u48 48),Z1114,Z1114⟩,⟨Z1959,(R Z6869 u104 104),Z1959,Z1959⟩,⟨(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128),(R Z7562 u108 108),(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u76 Z526 76),(R (R Z5070 u56 56) u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1322,(R Z6124 u85 85),Z1322,Z1322⟩,⟨(R u35 Z2191 35),(R Z6987 u104 104),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3451,(R Z7718 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z692,(R Z5292 u48 48),Z692,Z692⟩,⟨(R Z1547 u96 96),(R Z6456 u85 85),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2452 u127 127),(R (R Z7163 u104 104) u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3645⟩⟩,⟨⟨⟨Z194,(R Z4124 u84 84),Z194,Z194⟩,⟨Z926,Z5562,Z926,Z926⟩,⟨Z1830,Z6795,Z1830,Z1830⟩,⟨Z2837,(R Z7439 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z389 1),(R Z4904 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z5796 u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z6891,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7587,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z5108 u48 48) u84 84),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1363,Z6224,Z1363,Z1363⟩,⟨(R (R (R Z2265 u12 12) u48 48) u60 60),Z7036,(R (R (R Z2265 u12 12) u48 48) u60 60),(R (R (R Z2265 u12 12) u48 48) u60 60)⟩,⟨Z3503,(R (R Z7759 u104 104) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5345 u32 32) u48 48) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z6548,Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z7210 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),(R Z5356 u48 48),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1678 1),(R Z6584 u104 104),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7221,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4140 u32 32) u84 84) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z943 u3 3),(R Z5581 u56 56),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1835,(R Z6802 u108 108),Z1835,Z1835⟩,⟨(R Z2848 u56 56),(R Z7456 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4914 u48 48) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R Z5819 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z6897 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3318,(R Z7593 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z603,(R (R (R Z5118 u32 32) u84 84) u96 96),Z603,Z603⟩,⟨Z1372,Z6244,Z1372,Z1372⟩,⟨Z2310,Z7054,Z2310,Z2310⟩,⟨Z3515,(R Z7771 u104 104),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z785 76),(R (R Z5431 u32 32) u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1739,(R Z6692 u108 108),Z1739,Z1739⟩,⟨(R u35 Z2619 35),(R Z7261 u108 108),(R u35 Z2619 35),(R u35 Z2619 35)⟩⟩,⟨⟨Z296,(R Z4352 u115 115),Z296,Z296⟩,⟨Z980,(R (R Z5608 u32 32) u96 96),Z980,Z980⟩,⟨Z1894,(R (R Z6824 u85 85) u104 104),Z1894,Z1894⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7503 u85 85),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4981 u32 32) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5988,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2112 121),(R Z6927 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3359,(R Z7626 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z638,(R Z5157 u84 84),Z638,Z638⟩,⟨Z1393,Z6312,Z1393,Z1393⟩,⟨Z2346,(R Z7078 u108 108),Z2346,Z2346⟩,⟨Z3569,(R (R Z7843 u104 104) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z859 u85 85),(R Z5476 u115 115),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1759,Z6734,Z1759,Z1759⟩,⟨(R u124 Z2709 124),Z7305,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4435 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1044,(R (R (R Z5629 u32 32) u56 56) u96 96),Z1044,Z1044⟩,⟨Z1922,Z6846,Z1922,Z1922⟩,⟨Z3018,Z7537,Z3018,Z3018⟩⟩,⟨⟨Z491,(R Z5044 u56 56),Z491,Z491⟩,⟨(R u121 Z1279 121),Z6060,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6956,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3422,Z7688,Z3422,Z3422⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5235 u32 32) u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1495 u85 85),(R Z6404 u85 85),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2423 u48 48),(R Z7123 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,(R (R (R Z5516 u32 32) u96 96) u115 115),Z907,Z907⟩,⟨(R u35 Z1819 35),(R Z6760 u108 108),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u126 Z2806 126),Z7367,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4488 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1121,(R Z5689 u48 48),Z1121,Z1121⟩,⟨(R Z1972 u104 104),(R Z6877 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7568 u85 85),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5085 u56 56) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1337 u122 122),Z6168,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u35 Z2207 35),Z6995,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3469,(R Z7729 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z700,Z5313,Z700,Z700⟩,⟨(R u63 Z1571 63),(R (R Z6480 u85 85) u108 108),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2504 u104 104) u128 128),Z7175,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),(R (R Z5398 u48 48) u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z6600,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2589,(R Z7227 u85 85),Z2589,Z2589⟩⟩,⟨⟨Z267,(R (R Z4172 u84 84) u115 115),Z267,Z267⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z5590 u32 32) u96 96),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z1860,Z6807,Z1860,Z1860⟩,⟨(R (R Z2873 u115 115) u127 127),(R (R Z7479 u104 104) u108 108),(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),Z4931,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),(R (R Z5838 u48 48) u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2052 u48 48),Z6903,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3323,Z7599,Z3323,Z3323⟩⟩,⟨⟨Z612,(R (R (R (R Z5122 u32 32) u84 84) u96 96) u115 115),Z612,Z612⟩,⟨Z1376,Z6260,Z1376,Z1376⟩,⟨(R Z2321 u61 61),Z7059,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3522,(R Z7791 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z797 76),(R (R Z5435 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1744,Z6713,Z1744,Z1744⟩,⟨Z2635,(R Z7268 u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4372 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z984,(R (R (R Z5612 u32 32) u96 96) u115 115),Z984,Z984⟩,⟨Z1899,Z6831,Z1899,Z1899⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7512,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4985 u32 32) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z6012 u104 104),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u121 Z2121 121),Z6933,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3376,(R Z7633 u85 85),Z3376,Z3376⟩⟩,⟨⟨Z647,(R (R (R Z5184 u56 56) u84 84) u115 115),Z647,Z647⟩,⟨(R (R Z1418 u12 12) u60 60),(R Z6332 u104 104),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R u126 Z2382 126),Z7086,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z875,Z5495,Z875,Z875⟩,⟨Z1763,(R Z6743 u104 104),Z1763,Z1763⟩,⟨Z2735,(R Z7320 u85 85),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4443 u32 32) u48 48) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,(R (R (R (R Z5635 u32 32) u48 48) u56 56) u96 96),Z1076,Z1076⟩,⟨Z1928,(R Z6851 u104 104),Z1928,Z1928⟩,⟨(R u57 Z3032 57),Z7545,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5058 u84 84),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1302,Z6092,Z1302,Z1302⟩,⟨Z2180,(R Z6966 u104 104),Z2180,Z2180⟩,⟨Z3428,Z7695,Z3428,Z3428⟩⟩,⟨⟨Z682,(R (R (R Z5240 u32 32) u48 48) u96 96),Z682,Z682⟩,⟨(R Z1499 u85 85),Z6420,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2434,Z7137,Z2434,Z2434⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z4060,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨(R Z911 u84 84),Z5528,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u35 Z1823 35),Z6770,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u126 Z2813 126),(R Z7406 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4624 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1126 u85 85),(R Z5734 u48 48),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R Z1976 u104 104),Z6884,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z3198 126),Z7578,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z5094 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1341,Z6184,Z1341,Z1341⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z7005 u108 108),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3475,(R Z7737 u108 108),Z3475,Z3475⟩⟩,⟨⟨Z704,(R Z5324 u56 56),Z704,Z704⟩,⟨Z1591,Z6500,Z1591,Z1591⟩,⟨(R u57 Z2509 57),(R Z7197 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3738,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z749 71),Z5419,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1713,(R Z6656 u104 104),Z1713,Z1713⟩,⟨Z2599,(R Z7244 u108 108),Z2599,Z2599⟩⟩,⟨⟨Z286,(R Z4244 u56 56),Z286,Z286⟩,⟨Z972,(R (R Z5594 u32 32) u96 96),Z972,Z972⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z6812,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R (R Z2877 u115 115) u127 127),Z7490,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨Z436,Z4946,Z436,Z436⟩,⟨(R Z1177 u85 85),Z5956,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z2083,(R Z6912 u104 104),Z2083,Z2083⟩,⟨Z3327,Z7603,Z3327,Z3327⟩⟩,⟨⟨Z621,(R Z5128 u84 84),Z621,Z621⟩,⟨Z1385,(R Z6280 u108 108),Z1385,Z1385⟩,⟨Z2330,Z7066,Z2330,Z2330⟩,⟨Z3545,(R (R Z7808 u104 104) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3784,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R (R Z5439 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,Z6717,Z1751,Z1751⟩,⟨Z2676,Z7293,Z2676,Z2676⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4404 u115 115),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z988,(R (R Z5619 u32 32) u96 96),Z988,Z988⟩,⟨Z1905,Z6836,Z1905,Z1905⟩,⟨(R u121 Z2957 121),Z7519,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4992,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1248 57),Z6028,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6938,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R Z7643 u85 85),Z3384,Z3384⟩⟩,⟨⟨Z652,Z5196,Z652,Z652⟩,⟨Z1447,Z6348,Z1447,Z1447⟩,⟨(R u126 Z2390 126),Z7093,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z880,(R Z5503 u56 56),Z880,Z880⟩,⟨(R u35 Z1771 35),Z6750,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2757,(R Z7327 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z334,(R (R (R Z4451 u32 32) u96 96) u115 115),Z334,Z334⟩,⟨Z1088,(R (R (R Z5643 u32 32) u96 96) u115 115),Z1088,Z1088⟩,⟨Z1955,(R Z6858 u104 104),Z1955,Z1955⟩,⟨(R u124 (R u121 Z3048 121) 124),(R Z7559 u104 104),(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5066 u48 48) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6112,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2187 u122 122),(R Z6980 u85 85),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3445,Z7703,Z3445,Z3445⟩⟩,⟨⟨Z687,(R (R (R Z5244 u32 32) u56 56) u96 96),Z687,Z687⟩,⟨(R u126 Z1544 126),Z6440,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2449,(R Z7148 u108 108),Z2449,Z2449⟩,Z3641⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4072 u32 32) u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z915,(R Z5559 u48 48),Z915,Z915⟩,⟨(R u35 Z1827 35),(R Z6789 u108 108),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2821,Z7414,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z368 71),(R Z4676 u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),(R Z5789 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z6888,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3209 126),(R Z7583 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5102 u32 32) u84 84) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1352,Z6200,Z1352,Z1352⟩,⟨(R Z2241 u99 99),Z7015,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3498,(R Z7743 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5342 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6524,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 Z2538 121),Z7204,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z779 u12 12) u32 32),(R Z5424 u48 48),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1726,(R (R Z6676 u104 104) u108 108),Z1726,Z1726⟩,⟨(R Z2608 u122 122),(R Z7253 u108 108),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z292,(R Z4296 u115 115),Z292,Z292⟩,⟨Z976,(R (R Z5602 u32 32) u96 96),Z976,Z976⟩,⟨Z1879,Z6817,Z1879,Z1879⟩,⟨Z2917,(R Z7496 u104 104),Z2917,Z2917⟩⟩,⟨⟨Z458,Z4968,Z458,Z458⟩,⟨(R (R Z1206 u32 32) u56 56),Z5972,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u57 Z2095 57),(R Z6920 u85 85),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,Z7622,Z3352,Z3352⟩⟩,⟨⟨Z629,(R Z5134 u84 84),Z629,Z629⟩,⟨Z1389,Z6296,Z1389,Z1389⟩,⟨Z2339,Z7072,Z2339,Z2339⟩,⟨Z3563,(R (R Z7833 u104 104) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R Z5461 u56 56),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,(R Z6727 u108 108),Z1755,Z1755⟩,⟨(R (R Z2691 u56 56) u60 60),Z7298,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4427 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z994,(R (R (R Z5625 u32 32) u48 48) u96 96),Z994,Z994⟩,⟨Z1918,Z6840,Z1918,Z1918⟩,⟨(R u121 Z2961 121),(R Z7527 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z482 76),(R Z5026 u56 56),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1271 121),Z6044,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2140,Z6946,Z2140,Z2140⟩,⟨Z3390,(R Z7659 u85 85),Z3390,Z3390⟩⟩,⟨⟨Z663,(R Z5215 u48 48),Z663,Z663⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6384 u104 104),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2396,(R Z7103 u108 108),Z2396,Z2396⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z888,(R (R Z5512 u32 32) u96 96),Z888,Z888⟩,⟨(R u35 (R Z1788 u3 3) 35),Z6754,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R Z2770 u85 85),(R Z7357 u104 104),(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4458 u32 32) u56 56) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1115,(R Z5673 u48 48),Z1115,Z1115⟩,⟨Z1960,(R Z6870 u108 108),Z1960,Z1960⟩,⟨(R (R u124 (R Z3119 u122 122) 124) u128 128),(R Z7563 u108 108),(R (R u124 (R Z3119 u122 122) 124) u128 128),(R (R u124 (R Z3119 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u76 Z529 76),(R Z5073 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1325,Z6128,Z1325,Z1325⟩,⟨(R u35 Z2194 35),(R Z6988 u108 108),(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨Z3454,(R (R Z7723 u104 104) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z693,(R (R Z5293 u48 48) u115 115),Z693,Z693⟩,⟨Z1553,(R Z6460 u85 85),Z1553,Z1553⟩,⟨(R Z2453 u127 127),(R Z7164 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4128 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z938 u3 3),(R Z5563 u56 56),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1831,Z6796,Z1831,Z1831⟩,⟨Z2838,(R Z7440 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z392 1),(R Z4905 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R (R Z5797 u48 48) u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6892,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u63 Z3221 63) 64),Z7588,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5111 u84 84),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1364,Z6228,Z1364,Z1364⟩,⟨(R (R Z2266 u12 12) u60 60),Z7039,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3505,(R Z7760 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5346 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z6552 u104 104),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R u121 Z2551 121),(R Z7211 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),(R Z5366 u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R Z6588 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2584 u58 58),(R Z7222 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4154 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z954,(R (R Z5587 u32 32) u96 96),Z954,Z954⟩,⟨Z1836,Z6803,Z1836,Z1836⟩,⟨Z2854,(R Z7457 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z421 65),(R Z4915 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),(R Z5828 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z6898,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,Z7594,Z3319,Z3319⟩⟩,⟨⟨Z605,(R (R (R Z5119 u32 32) u84 84) u96 96),Z605,Z605⟩,⟨Z1373,(R Z6248 u85 85),Z1373,Z1373⟩,⟨(R (R Z2316 u46 46) u61 61),Z7055,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,(R Z7772 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z788,(R (R Z5432 u32 32) u96 96),Z788,Z788⟩,⟨Z1740,Z6704,Z1740,Z1740⟩,⟨Z2620,Z7262,Z2620,Z2620⟩⟩,⟨⟨Z297,Z4356,Z297,Z297⟩,⟨Z981,(R (R Z5609 u32 32) u96 96),Z981,Z981⟩,⟨Z1895,(R (R Z6825 u85 85) u108 108),Z1895,Z1895⟩,⟨(R (R Z2930 u104 104) u128 128),(R (R Z7507 u85 85) u104 104),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4982 u32 32) u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5992,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u121 Z2115 121),(R Z6928 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,(R Z7628 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z641,(R (R Z5158 u48 48) u84 84),Z641,Z641⟩,⟨Z1394,Z6316,Z1394,Z1394⟩,⟨Z2347,Z7080,Z2347,Z2347⟩,⟨Z3570,(R (R Z7844 u104 104) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,Z5477,Z864,Z864⟩,⟨Z1760,Z6735,Z1760,Z1760⟩,⟨(R (R Z2715 u84 84) u115 115),Z7307,(R (R Z2715 u84 84) u115 115),(R (R Z2715 u84 84) u115 115)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4439 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1046,(R (R (R Z5632 u32 32) u48 48) u96 96),Z1046,Z1046⟩,⟨Z1923,Z6847,Z1923,Z1923⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7540,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z493,(R Z5047 u115 115),Z493,Z493⟩,⟨(R u121 Z1280 121),Z6068,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6957,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3424,Z7691,Z3424,Z3424⟩⟩,⟨⟨Z679,(R (R Z5236 u32 32) u96 96),Z679,Z679⟩,⟨Z1496,Z6408,Z1496,Z1496⟩,⟨Z2428,(R Z7124 u108 108),Z2428,Z2428⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4050 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z908,(R (R Z5517 u32 32) u96 96),Z908,Z908⟩,⟨(R u35 Z1820 35),Z6763,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u126 Z2807 126),Z7369,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4592,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u85 85),(R Z5718 u48 48),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R Z1973 u104 104),(R Z6878 u108 108),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7572 u85 85),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1338 u122 122),Z6172,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2228,(R Z6996 u104 104),Z2228,Z2228⟩,⟨Z3470,Z7733,Z3470,Z3470⟩⟩,⟨⟨Z701,(R (R Z5314 u32 32) u96 96),Z701,Z701⟩,⟨(R u63 Z1572 63),(R Z6484 u85 85),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z7178,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R Z5405 u56 56),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z6612 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2590,Z7238,Z2590,Z2590⟩⟩,⟨⟨Z268,(R (R Z4203 u32 32) u96 96),Z268,Z268⟩,⟨(R (R Z968 u84 84) u115 115),(R (R (R Z5591 u32 32) u48 48) u96 96),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z6808,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨(R Z2874 u115 115),(R Z7484 u108 108),(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4932 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R Z5839 u48 48),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u56 56),Z6904,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3324,(R Z7600 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z615,(R (R (R Z5123 u32 32) u84 84) u96 96),Z615,Z615⟩,⟨Z1379,Z6264,Z1379,Z1379⟩,⟨Z2323,Z7060,Z2323,Z2323⟩,⟨Z3524,(R Z7792 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z802 76),(R (R (R Z5436 u32 32) u48 48) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1746,Z6714,Z1746,Z1746⟩,⟨Z2666,(R (R Z7283 u104 104) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z306 7),Z4380,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z985,(R (R (R Z5614 u32 32) u56 56) u96 96),Z985,Z985⟩,⟨Z1900,Z6833,Z1900,Z1900⟩,⟨(R u121 Z2954 121),Z7513,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z472,(R (R (R Z4986 u32 32) u96 96) u115 115),Z472,Z472⟩,⟨Z1235,(R Z6016 u108 108),Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R Z6934 u85 85),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3378,(R Z7634 u85 85),Z3378,Z3378⟩⟩,⟨⟨Z649,(R (R Z5187 u56 56) u84 84),Z649,Z649⟩,⟨(R u124 Z1424 124),(R Z6336 u108 108),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u126 Z2384 126),(R Z7090 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z877,(R Z5496 u56 56),Z877,Z877⟩,⟨Z1764,(R Z6744 u108 108),Z1764,Z1764⟩,⟨Z2738,Z7322,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4447 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,(R (R (R Z5638 u32 32) u96 96) u115 115),Z1077,Z1077⟩,⟨Z1931,(R Z6852 u108 108),Z1931,Z1931⟩,⟨(R u57 Z3033 57),Z7554,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R (R Z5060 u32 32) u84 84) u96 96),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6100,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6967 u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3430,Z7696,Z3430,Z3430⟩⟩,⟨⟨Z683,(R (R Z5241 u32 32) u96 96),Z683,Z683⟩,⟨(R u126 Z1533 126),Z6428,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2438,(R Z7140 u104 104),Z2438,Z2438⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z4064,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R Z912 u84 84),Z5534,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u35 Z1824 35),(R Z6774 u104 104),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u126 Z2815 126),(R Z7407 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4630 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1127 u85 85),Z5739,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1977,Z6885,Z1977,Z1977⟩,⟨(R u126 Z3199 126),Z7579,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5095 u48 48) u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1346,(R Z6188 u85 85),Z1346,Z1346⟩,⟨(R Z2238 u108 108),Z7007,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3489,Z7738,Z3489,Z3489⟩⟩,⟨⟨Z705,(R (R Z5327 u32 32) u96 96),Z705,Z705⟩,⟨(R Z1600 u96 96),Z6512,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u57 Z2512 57),(R Z7198 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3739,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u71 Z751 71),Z5420,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1720,(R Z6660 u108 108),Z1720,Z1720⟩,⟨Z2602,Z7248,Z2602,Z2602⟩⟩,⟨⟨Z288,(R (R Z4263 u32 32) u96 96),Z288,Z288⟩,⟨Z973,(R (R (R Z5595 u32 32) u56 56) u96 96),Z973,Z973⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6813 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2905,Z7491,Z2905,Z2905⟩⟩,⟨⟨Z440,(R (R Z4953 u32 32) u96 96),Z440,Z440⟩,⟨Z1182,Z5960,Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z6913 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3328,Z7604,Z3328,Z3328⟩⟩,⟨⟨Z623,(R Z5130 u84 84),Z623,Z623⟩,⟨Z1386,Z6284,Z1386,Z1386⟩,⟨Z2332,Z7068,Z2332,Z2332⟩,⟨Z3547,(R Z7810 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3786,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5440 u32 32) u56 56) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,(R Z6719 u85 85),Z1752,Z1752⟩,⟨Z2682,Z7294,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z318 71),Z4408,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z989,(R (R (R Z5620 u32 32) u96 96) u115 115),Z989,Z989⟩,⟨Z1908,Z6837,Z1908,Z1908⟩,⟨(R u121 Z2958 121),Z7520,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z479 76),Z5008,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1265 121),Z6032,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2131,(R Z6941 u104 104),Z2131,Z2131⟩,⟨Z3385,(R (R Z7647 u85 85) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z653,(R Z5201 u48 48),Z653,Z653⟩,⟨Z1461,Z6352,Z1461,Z1461⟩,⟨(R u126 Z2391 126),Z7096,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z882,(R (R Z5509 u32 32) u96 96),Z882,Z882⟩,⟨(R u35 Z1773 35),Z6751,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2766,(R Z7328 u108 108),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4452 u32 32) u96 96) u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R (R Z5644 u32 32) u56 56) u96 96) u115 115),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1956,(R Z6859 u108 108),Z1956,Z1956⟩,⟨(R u121 Z3060 121),(R Z7560 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z5068 u84 84) u115 115),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6116,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6982,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3446,(R Z7707 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z689,(R Z5261 u48 48),Z689,Z689⟩,⟨(R u126 Z1545 126),Z6448,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2450 u127 127),Z7149,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4100,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z916 u84 84),Z5560,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u35 Z1828 35),Z6793,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2825,(R Z7418 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R Z386 u104 104),(R Z4696 u115 115),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1135 7),(R Z5791 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R Z6889 u85 85),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u126 (R Z3210 u122 122) 126) u128 128),(R Z7584 u108 108),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z5106 u84 84),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1358,Z6212,Z1358,Z1358⟩,⟨Z2244,(R (R Z7027 u104 104) u108 108),Z2244,Z2244⟩,⟨Z3500,(R Z7744 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5343 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6532,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),Z7205,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z780 u12 12) u48 48),(R Z5426 u115 115),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1729,(R Z6680 u104 104),Z1729,Z1729⟩,⟨(R Z2610 u122 122),Z7254,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z293,(R (R Z4319 u32 32) u96 96),Z293,Z293⟩,⟨Z977,(R (R (R Z5603 u32 32) u96 96) u115 115),Z977,Z977⟩,⟨Z1885,(R Z6818 u85 85),Z1885,Z1885⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z7497 u108 108),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z459,Z4971,Z459,Z459⟩,⟨(R (R Z1207 u32 32) u56 56),Z5976,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u57 Z2097 57),Z6922,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3353,(R (R Z7623 u104 104) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z631,(R Z5138 u84 84),Z631,Z631⟩,⟨Z1390,Z6300,Z1390,Z1390⟩,⟨Z2342,Z7073,Z2342,Z2342⟩,⟨Z3564,(R Z7834 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3801,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z5468 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,Z6731,Z1756,Z1756⟩,⟨(R u124 Z2703 124),Z7299,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4431 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z995,(R (R Z5626 u32 32) u96 96),Z995,Z995⟩,⟨Z1919,Z6842,Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z7530,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z483,Z5032,Z483,Z483⟩,⟨(R u121 Z1274 121),Z6048,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2145,Z6950,Z2145,Z2145⟩,⟨Z3412,(R (R Z7663 u85 85) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5216,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1476,Z6392,Z1476,Z1476⟩,⟨Z2401,Z7105,Z2401,Z2401⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z895,(R (R Z5513 u32 32) u96 96),Z895,Z895⟩,⟨(R u35 (R Z1790 u3 3) 35),Z6755,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R Z2771 u85 85),Z7359,(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4459 u32 32) u56 56) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1116,Z5674,Z1116,Z1116⟩,⟨Z1968,(R (R Z6874 u104 104) u108 108),Z1968,Z1968⟩,⟨(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128),Z7564,(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨Z545,(R (R (R Z5075 u32 32) u84 84) u96 96),Z545,Z545⟩,⟨Z1328,Z6136,Z1328,Z1328⟩,⟨Z2196,Z6990,Z2196,Z2196⟩,⟨Z3455,(R Z7724 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z695,(R Z5300 u56 56),Z695,Z695⟩,⟨(R u63 Z1566 63),(R Z6464 u85 85),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2484,(R Z7165 u104 104),Z2484,Z2484⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4132 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u3 3),(R Z5574 u56 56),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1832,Z6797,Z1832,Z1832⟩,⟨(R u63 Z2839 63),Z7444,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4906 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1143 7),(R (R Z5799 u48 48) u56 56),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u35 (R u7 Z1995 7) 35),Z6893,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u63 Z3231 63),Z7589,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R (R (R Z5115 u32 32) u84 84) u96 96),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1365,Z6232,Z1365,Z1365⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),Z7044,(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,⟨Z3506,(R Z7761 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z6568,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z7216,Z2560,Z2560⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3725,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z739 71),(R Z5383 u48 48),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),Z6592,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7223 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4168 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5588 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1837,Z6804,Z1837,Z1837⟩,⟨Z2855,(R Z7463 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z422 65),Z4921,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),(R (R Z5829 u56 56) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z6899,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3321,Z7595,Z3321,Z3321⟩⟩,⟨⟨Z606,(R (R (R (R Z5120 u32 32) u48 48) u84 84) u96 96),Z606,Z606⟩,⟨Z1374,Z6252,Z1374,Z1374⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7056 u85 85),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,(R Z7783 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z791 76),(R (R Z5433 u32 32) u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1741,Z6708,Z1741,Z1741⟩,⟨(R u35 Z2623 35),Z7264,(R u35 Z2623 35),(R u35 Z2623 35)⟩⟩,⟨⟨Z298,(R (R Z4370 u32 32) u96 96),Z298,Z298⟩,⟨Z982,(R (R (R Z5610 u32 32) u48 48) u96 96),Z982,Z982⟩,⟨Z1897,Z6829,Z1897,Z1897⟩,⟨(R u57 Z2945 57),(R (R Z7508 u85 85) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4983 u32 32) u96 96),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1232 u96 96),Z5996,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2117 121),Z6930,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,(R Z7629 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z644,(R (R Z5172 u48 48) u84 84),Z644,Z644⟩,⟨Z1396,Z6320,Z1396,Z1396⟩,⟨(R u126 Z2377 126),Z7082,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3572,(R (R Z7845 u104 104) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z866,(R Z5488 u48 48),Z866,Z866⟩,⟨Z1761,Z6737,Z1761,Z1761⟩,⟨Z2719,(R Z7315 u104 104),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4440 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1047,(R (R (R (R Z5633 u32 32) u48 48) u96 96) u115 115),Z1047,Z1047⟩,⟨Z1924,Z6848,Z1924,Z1924⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7542 u108 108),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5048 u56 56) u115 115),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1282,Z6080,Z1282,Z1282⟩,⟨(R (R Z2162 u46 46) u58 58),Z6961,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3425,(R Z7692 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z680,(R (R Z5237 u32 32) u96 96),Z680,Z680⟩,⟨(R Z1497 u85 85),Z6412,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2429,Z7126,Z2429,Z2429⟩,Z3611⟩⟩,⟨⟨⟨Z141,(R Z4052 u84 84),Z141,Z141⟩,⟨Z909,(R (R (R Z5518 u32 32) u56 56) u96 96),Z909,Z909⟩,⟨(R u35 Z1821 35),Z6764,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u126 Z2809 126),(R (R Z7388 u104 104) u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4595 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1124 u85 85),(R Z5732 u48 48),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R Z1974 u104 104),(R Z6879 u108 108),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7573 u85 85) u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5091 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1339 u122 122),Z6176,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2234,(R Z6997 u108 108),Z2234,Z2234⟩,⟨Z3471,Z7735,Z3471,Z3471⟩⟩,⟨⟨Z702,Z5319,Z702,Z702⟩,⟨(R Z1574 u32 32),(R Z6488 u85 85),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z7179,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R (R Z5409 u56 56) u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1706 u99 99),Z6620,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2596,Z7239,Z2596,Z2596⟩⟩,⟨⟨Z269,Z4232,Z269,Z269⟩,⟨(R Z969 u115 115),(R (R Z5592 u32 32) u96 96),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z6809,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R Z2875 u127 127),(R Z7485 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4934 u56 56),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),(R (R Z5854 u56 56) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6905 u85 85),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3325,(R Z7601 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z618,(R (R (R (R Z5124 u32 32) u56 56) u84 84) u96 96),Z618,Z618⟩,⟨Z1381,Z6272,Z1381,Z1381⟩,⟨Z2325,(R Z7063 u104 104),Z2325,Z2325⟩,⟨Z3525,(R Z7793 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z808 u96 96),(R (R Z5437 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1749,Z6715,Z1749,Z1749⟩,⟨Z2669,(R Z7288 u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z314 7),Z4390,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z986,(R (R Z5617 u32 32) u96 96),Z986,Z986⟩,⟨Z1902,(R Z6834 u104 104),Z1902,Z1902⟩,⟨(R u121 Z2955 121),(R Z7517 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z476,(R (R Z4987 u32 32) u96 96),Z476,Z476⟩,⟨(R u57 Z1239 57),Z6020,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z6936,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3380,(R (R Z7639 u85 85) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z650,Z5193,Z650,Z650⟩,⟨(R u124 (R u76 Z1430 76) 124),Z6340,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R u126 Z2386 126),(R Z7091 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z878,(R Z5499 u115 115),Z878,Z878⟩,⟨(R u35 Z1766 35),Z6746,(R u35 Z1766 35),(R u35 Z1766 35)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7323,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4448 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,(R (R Z5639 u32 32) u96 96),Z1079,Z1079⟩,⟨Z1937,Z6854,Z1937,Z1937⟩,⟨(R u57 Z3034 57),(R (R Z7557 u104 104) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z519 u3 3),(R Z5061 u84 84),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6104,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6970,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3441,Z7697,Z3441,Z3441⟩⟩,⟨⟨Z685,(R (R (R Z5242 u32 32) u96 96) u115 115),Z685,Z685⟩,⟨(R u126 Z1535 126),(R Z6432 u104 104),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2440,(R Z7141 u108 108),Z2440,Z2440⟩,Z3633⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z4070 u32 32) u96 96),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z913 u84 84),Z5551,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u35 Z1825 35),(R Z6775 u108 108),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u126 Z2816 126),Z7409,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4632 u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1128,(R (R Z5744 u56 56) u115 115),Z1128,Z1128⟩,⟨(R u7 Z1981 7),Z6886,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3207 126),Z7580,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z586 76),(R Z5096 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1347,Z6192,Z1347,Z1347⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z7011 u104 104),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3491,Z7740,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5340 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6516 u104 104),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u57 Z2518 57),Z7202,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z754,Z5422,Z754,Z754⟩,⟨Z1723,Z6664,Z1723,Z1723⟩,⟨Z2605,Z7251,Z2605,Z2605⟩⟩,⟨⟨Z289,(R (R Z4264 u32 32) u96 96),Z289,Z289⟩,⟨Z974,(R (R Z5598 u32 32) u96 96),Z974,Z974⟩,⟨Z1871,(R Z6814 u108 108),Z1871,Z1871⟩,⟨Z2908,Z7492,Z2908,Z2908⟩⟩,⟨⟨Z450,(R Z4959 u48 48),Z450,Z450⟩,⟨(R Z1203 u32 32),Z5964,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2089 57),Z6918,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3339,(R Z7607 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z624,(R (R Z5131 u48 48) u84 84),Z624,Z624⟩,⟨Z1387,Z6288,Z1387,Z1387⟩,⟨Z2334,Z7069,Z2334,Z2334⟩,⟨Z3550,(R Z7813 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3789,Z35,Z35⟩,⟨(R u1 Z823 1),(R Z5447 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,Z6720,Z1753,Z1753⟩,⟨(R (R Z2687 u56 56) u60 60),(R Z7295 u85 85),(R (R Z2687 u56 56) u60 60),(R (R Z2687 u56 56) u60 60)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4412 u56 56),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z990,(R (R Z5621 u32 32) u96 96),Z990,Z990⟩,⟨Z1911,Z6838,Z1911,Z1911⟩,⟨(R u121 Z2959 121),Z7522,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z480 76),(R Z5014 u48 48),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1268 121),Z6036,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,(R Z6942 u108 108),Z2136,Z2136⟩,⟨Z3386,(R Z7651 u85 85),Z3386,Z3386⟩⟩,⟨⟨Z654,(R Z5205 u56 56),Z654,Z654⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6356 u85 85),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z7097,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z885,(R (R Z5510 u32 32) u96 96),Z885,Z885⟩,⟨(R u35 Z1779 35),(R Z6752 u85 85),(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R Z2767 u85 85),Z7329,(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4455 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1113,(R (R (R Z5647 u32 32) u56 56) u96 96),Z1113,Z1113⟩,⟨Z1957,Z6861,Z1957,Z1957⟩,⟨(R u124 Z3106 124),(R Z7561 u108 108),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u76 Z525 76),(R Z5069 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1316,Z6120,Z1316,Z1316⟩,⟨Z2189,Z6983,Z2189,Z2189⟩,⟨Z3449,(R Z7708 u108 108),Z3449,Z3449⟩⟩,⟨⟨Z690,(R Z5287 u115 115),Z690,Z690⟩,⟨(R u126 Z1546 126),(R Z6452 u85 85),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2451 u127 127),(R Z7158 u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3644⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4104 u115 115),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z919,(R Z5561 u115 115),Z919,Z919⟩,⟨Z1829,(R Z6794 u85 85),Z1829,Z1829⟩,⟨(R u63 Z2836 63),(R Z7419 u108 108),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z387,(R Z4712 u56 56),Z387,Z387⟩,⟨(R u7 Z1137 7),Z5792,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z6890,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u64 (R u63 Z3219 63) 64),Z7586,(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5107 u84 84),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1359,(R Z6216 u104 104),Z1359,Z1359⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z7033 u108 108),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3501,(R Z7754 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5344 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u127 127),Z6536,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2542 121),Z7206,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z783 u12 12) u32 32) u48 48),Z5427,(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨Z1734,(R Z6684 u104 104),Z1734,Z1734⟩,⟨(R Z2611 u122 122),Z7256,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z294,(R (R Z4320 u32 32) u96 96),Z294,Z294⟩,⟨Z978,(R (R Z5604 u32 32) u96 96),Z978,Z978⟩,⟨Z1888,(R Z6819 u85 85),Z1888,Z1888⟩,⟨(R Z2926 u128 128),Z7499,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z460,(R (R Z4979 u32 32) u96 96),Z460,Z460⟩,⟨Z1212,Z5980,Z1212,Z1212⟩,⟨(R u57 Z2100 57),Z6923,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3355,(R Z7624 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z632,(R Z5142 u84 84),Z632,Z632⟩,⟨Z1391,(R Z6304 u85 85),Z1391,Z1391⟩,⟨Z2344,Z7074,Z2344,Z2344⟩,⟨Z3566,(R Z7836 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),Z5473,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z6732,Z1757,Z1757⟩,⟨Z2704,(R Z7302 u104 104),Z2704,Z2704⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4432 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1032,(R (R (R Z5627 u32 32) u96 96) u115 115),Z1032,Z1032⟩,⟨Z1920,(R Z6843 u104 104),Z1920,Z1920⟩,⟨(R u121 Z2963 121),(R Z7534 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z485,(R (R Z5037 u48 48) u115 115),Z485,Z485⟩,⟨(R u121 Z1276 121),Z6052,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,(R Z6954 u104 104),Z2151,Z2151⟩,⟨Z3413,(R Z7666 u85 85),Z3413,Z3413⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5219 u56 56),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1479,Z6396,Z1479,Z1479⟩,⟨(R u63 Z2413 63),(R (R Z7113 u85 85) u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,(R (R (R Z5514 u32 32) u48 48) u96 96),Z897,Z897⟩,⟨(R u35 (R Z1791 u3 3) 35),Z6758,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R u126 Z2800 126),(R Z7365 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4460 u32 32) u56 56) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1118,(R Z5687 u48 48),Z1118,Z1118⟩,⟨Z1969,(R Z6875 u104 104),Z1969,Z1969⟩,⟨(R u124 (R (R Z3121 u108 108) u122 122) 124),Z7566,(R u124 (R (R Z3121 u108 108) u122 122) 124),(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩⟩,⟨⟨(R u76 Z573 76),(R Z5076 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1331,Z6148,Z1331,Z1331⟩,⟨(R u35 Z2198 35),Z6992,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3456,(R Z7726 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z696,(R (R Z5304 u56 56) u115 115),Z696,Z696⟩,⟨(R u63 Z1568 63),(R Z6472 u85 85),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z7166 u104 104),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4136 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z941 u3 3),(R Z5577 u115 115),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1833,Z6798,Z1833,Z1833⟩,⟨(R u63 Z2842 63),(R Z7448 u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1145 7),(R Z5804 u56 56),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u35 (R u7 Z1996 7) 35),Z6895,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7591,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z599,(R (R (R Z5116 u32 32) u84 84) u96 96),Z599,Z599⟩,⟨Z1368,Z6236,Z1368,Z1368⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),(R Z7048 u104 104),(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,⟨Z3509,(R Z7762 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5348 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u35 (R u1 Z1672 1) 35),Z6572,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2576,Z7217,Z2576,Z2576⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36817 ok36817)
