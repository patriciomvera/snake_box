import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s32072 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 1035951066443415592) (lf 12013887651) (lf 12013887651)) (node (lf 14966989007) (lf 1144040757645852748) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735787) (lf 87970996813846) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9740205152083120300038) (lf 14362402902) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228243499) (lf 1080981569856733270) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 9150621011627589025888) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114800375) (lf 8191246172719034187814) (lf 17114800375) (lf 17114800375))) (node (node (lf 14027071633) (lf 1035951068658057312) (lf 14027071633) (lf 14027071633)) (node (lf 12819194011) (lf 9150666024534118629430) (lf 12819194011) (lf 12819194011)) (node (lf 53332690034719) (lf 1103472079396962336) (lf 53332690034719) (lf 53332690034719)) (lf 3326223)) (node (node (lf 120407194837147) (lf 1026938373254447190) (lf 120407194837147) (lf 120407194837147)) (node (lf 98531217821735768159698950) (lf 139653681234026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909316706469) (lf 12349145096) (lf 125909316706469) (lf 125909316706469)) (lf 3375445))) (node (node (node (lf 1204359) (lf 109960223064104) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 1144046255204073512) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192777) (lf 8634112170965712289876) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855513644349823500462) (lf 7453250302382673575962) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887797105876965343236) (lf 15704342535) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695688745) (lf 1144039661221429348) (lf 62125695688745) (lf 62125695688745)) (node (lf 1761493) (lf 9150639029324633423974) (lf 1761493) (lf 1761493)) (node (lf 16712130745) (lf 8191246178216592326704) (lf 16712130745) (lf 16712130745))) (node (node (lf 7748434236364146507923) (lf 139648446742568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325167) (lf 15033172044) (lf 17114325167) (lf 17114325167)) (node (lf 122610245099679) (lf 1103490771497566246) (lf 122610245099679) (lf 122610245099679)) (lf 3244321)) (node (node (lf 990879889489084564) (lf 1144050655263965304) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1477224663142154308) (lf 8043744296414825070664) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 131407143297191) (lf 7231817308207136849932) (lf 131407143297191) (lf 131407143297191)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 119858310889483) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 15302230116) (lf 22542605918217) (lf 22542605918217)) (node (lf 1080987069898670224) (lf 8412724221582542372950) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132506990543024) (lf 999900283084193824) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1302673) (lf 1026930675263766600) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 128655075131446) (lf 12282388627) (lf 12282388627)) (node (lf 2040009) (lf 134702523547656) (lf 2040009) (lf 2040009)) (node (lf 140204243271902) (lf 936859785516154954) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10256777044239291965446) (lf 1026920781068402742) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 15235375299) (lf 119861129461846) (lf 15235375299) (lf 15235375299)) (node (lf 15101321437) (lf 16443293766) (lf 15101321437) (lf 15101321437)) (lf 3244337)) (node (node (lf 10805829783) (lf 14362001448) (lf 10805829783) (lf 10805829783)) (node (lf 99740291179273090748661770) (lf 9371972920119112007752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 882806691430170636) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3441003))) (node (node (node (lf 1105927) (lf 1035927978913873974) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 119858310889548) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 8486511200076538052698) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 107763145932836) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 1035944471588290644) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 8486466144289054965814) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253867210) (lf 1103473178103300116) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178761) (lf 114362363281476) (lf 3178761) (lf 3178761))) (node (node (lf 1515671) (lf 1035937875927810120) (lf 1515671) (lf 1515671)) (node (lf 117111478853765) (lf 126458870415456) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772459235) (lf 87970057289736) (lf 15772459235) (lf 15772459235)) (lf 3293511)) (node (node (lf 123705863938193) (lf 126450682921000) (lf 123705863938193) (lf 123705863938193)) (node (lf 1495239061920104460) (lf 1053959967663112268) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177901) (lf 82473304375316) (lf 16175177901) (lf 16175177901)) (lf 3506547)))) (node (node (node (node (lf 155659) (lf 9060319243) (lf 155659) (lf 155659)) (node (lf 55528088969251) (lf 1144037459110920232) (lf 55528088969251) (lf 55528088969251)) (node (lf 16040714443) (lf 1117024657037197388) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058063) (lf 882806692101259286) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1138699) (lf 14630838362) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 1026940573351444570) (lf 7449600047) (lf 7449600047)) (node (lf 12618104419007622332438) (lf 9150666047623862812768) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783975) (lf 130853024677926) (lf 17114783975) (lf 17114783975))) (node (node (lf 1543675923) (lf 1080990363466727526) (lf 1543675923) (lf 1543675923)) (node (lf 12752076954) (lf 117661166649416) (lf 12752076954) (lf 12752076954)) (node (lf 69825498701903) (lf 1103489671583268896) (lf 69825498701903) (lf 69825498701903)) (lf 3162391)) (node (node (lf 10671579283) (lf 1008926173768187994) (lf 10671579283) (lf 10671579283)) (node (lf 118211393151171) (lf 954873077803089992) (lf 118211393151171) (lf 118211393151171)) (node (lf 1099004218327990436) (lf 7453376393276635529224) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490133))) (node (node (node (lf 1335435) (lf 116557561364520) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 100067101474870) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 101553901283135817486237712) (lf 9150639019429028773972) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 882806692369694746) (lf 1974385) (lf 1974385))) (node (node (lf 95118293049477) (lf 16644104312) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030849709) (lf 1117021361992040554) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711868617) (lf 9150666053121420951658) (lf 16711868617) (lf 16711868617)) (node (lf 1941725) (lf 882809992917844030) (lf 1941725) (lf 1941725))) (node (node (lf 1243039678052057092) (lf 116559776546900) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1144019320927797406) (lf 16107044940) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699579551) (lf 1103489672657010736) (lf 140202699579551) (lf 140202699579551)) (lf 3162407)) (node (node (lf 1302559) (lf 126455380754472) (lf 1302559) (lf 1302559)) (node (lf 110514274869385) (lf 9150548940839411433544) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071983720075411622) (lf 8191048000041778364428) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 128654404313194) (lf 4630814725) (lf 4630814725)) (node (lf 1333091880732491784) (lf 16644407416) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5839167571) (lf 9150593984532266614870) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 108862389141536) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 116557292929100) (lf 1433739) (lf 1433739)) (node (lf 417813) (lf 900819986133090358) (lf 417813) (lf 417813)) (node (lf 1558297154224275530) (lf 1103492968507588616) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1148553160883421374) (lf 13960151120) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14429642899) (lf 1278028) (lf 14429642899) (lf 14429642899)) (node (lf 46734412161093) (lf 128657222615126) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025113761) (lf 16443490398) (lf 123710025113761) (lf 123710025113761)) (lf 3506485)) (node (node (lf 12819095707) (lf 15435874344) (lf 12819095707) (lf 12819095707)) (node (lf 129207314800843) (lf 8855491107652069310536) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962027) (lf 7453340366678639755276) (lf 131407411962027) (lf 131407411962027)) (lf 3285391))) (node (node (node (lf 581639) (lf 13422878792) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 131952938975308) (lf 130304007577741) (lf 130304007577741)) (node (lf 46734814781461) (lf 9371954915616207143002) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007253) (lf 114360215797796) (lf 2007253) (lf 2007253))) (node (node (lf 5435957257) (lf 1008923973335646294) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669479) (lf 9371927874227233570870) (lf 135802102669479) (lf 135802102669479)) (node (lf 999919527894007962) (lf 1103472078725873686) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293449) (lf 8191264204709729747014) (lf 3293449) (lf 3293449))) (node (node (lf 1220745) (lf 123155772080204) (lf 1220745) (lf 1220745)) (node (lf 954873085387358340) (lf 139653010145376) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15504007363) (lf 7305658325498614562824) (lf 15504007363) (lf 15504007363)) (lf 3490121)) (node (node (lf 2617548835) (lf 139646433067048) (lf 2617548835) (lf 2617548835)) (node (lf 5436465227) (lf 1080983764853276748) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929895) (lf 96766955749396) (lf 62129856929895) (lf 62129856929895)) (lf 3424633)))) (node (node (node (node (lf 548899) (lf 1277963) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 1144039658134208552) (lf 125905692565637) (lf 125905692565637)) (node (lf 8781650092566125297862) (lf 9150566961834990714964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407411994831) (lf 8191246163922941165590) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 614411) (lf 15033171979) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 1144034163663290458) (lf 16040468655) (lf 16040468655)) (node (lf 14967038151) (lf 8855473108646722584676) (lf 14967038151) (lf 14967038151)) (node (lf 16577781943) (lf 108863060230186) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 1144046255204073483) (lf 10134659219) (lf 10134659219)) (node (lf 69823216672815) (lf 126457259802696) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025195727) (lf 1103489671851704356) (lf 123710025195727) (lf 123710025195727)) (lf 3293463)) (node (node (lf 121506840682651) (lf 1144034162589548634) (lf 121506840682651) (lf 121506840682651)) (node (lf 8486466154191170060422) (lf 1117002666804346952) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 111059801817096) (lf 61029808136231) (lf 61029808136231)) (lf 3490135))) (node (node (node (lf 1597603) (lf 126452897726504) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 1053942379906416694) (lf 100617059360931) (lf 100617059360931)) (node (lf 132506252353743) (lf 9372062998708729348180) (lf 132506252353743) (lf 132506252353743)) (node (lf 202317723467824) (lf 107762474844186) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 774704907278172292) (lf 17046757502) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1080961229026328720) (lf 109963377180726) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711950549) (lf 1103463281693196296) (lf 16711950549) (lf 16711950549)) (node (lf 1720444884563640414) (lf 909834889216999492) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10537312389) (lf 125355869569124) (lf 10537312389) (lf 10537312389)) (node (lf 13356277955) (lf 119860995244116) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161129118) (lf 134703329247300) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326247)) (node (node (lf 6375612447) (lf 12214255656) (lf 6375612447) (lf 6375612447)) (node (lf 14027399365) (lf 8855419050058031251528) (lf 14027399365) (lf 14027399365)) (node (lf 1925227) (lf 6272631652368769122316) (lf 1925227) (lf 1925227)) (lf 3457381))) (node (node (node (lf 13221568645) (lf 12214255623) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 981894681473007688) (lf 11745468587) (lf 11745468587)) (node (lf 5839151171) (lf 9150621006130030886998) (lf 5839151171) (lf 5839151171)) (node (lf 2007267) (lf 7305658340891777351716) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 125351037075467) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 1008906378532192310) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 1103512759717183496) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 108864402407486) (lf 3260675) (lf 3260675))) (node (node (lf 118209782145171) (lf 15033663584) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042086981) (lf 123159932829786) (lf 55531042086981) (lf 55531042086981)) (node (lf 1013431976714698912) (lf 7305577260705321746440) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522871)) (node (node (lf 14966841503) (lf 17046683688) (lf 14966841503) (lf 14966841503)) (node (lf 1053962173398212746) (lf 9372026963314640552008) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1071986469458690218) (lf 7674755338759085572108) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3441009))) (node (node (node (lf 1630343) (lf 1105996) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 981901278542774356) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 186922681532436) (lf 9371981937213971415130) (lf 186922681532436) (lf 186922681532436)) (node (lf 8121147479) (lf 7305703377987562766374) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 1144031962157006934) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 8855446061760190873654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 1103486372377247766) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 130855172161606) (lf 3244301) (lf 3244301))) (node (node (lf 1515681) (lf 963886878959517780) (lf 1515681) (lf 1515681)) (node (lf 1026937276696404100) (lf 136354743648356) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8634112179769926238370) (lf 93467615510536) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375437)) (node (node (lf 6644097059) (lf 1035944469373550632) (lf 6644097059) (lf 6644097059)) (node (lf 5302214727) (lf 1144037459110920268) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574823) (lf 104463537258516) (lf 69826572574823) (lf 69826572574823)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 136349911933048) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 1144040757645852712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750395977) (lf 8634103163766457532500) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452495) (lf 6125039693076896153626) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1663115) (lf 15301959780) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 1117015864433901664) (lf 12819226791) (lf 12819226791)) (node (lf 9076798001593970114710) (lf 9150639028225121796196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25233924214) (lf 936849889374634032) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403111059) (lf 117658213859368) (lf 10403111059) (lf 10403111059)) (node (lf 11732696719070564040734) (lf 139651399532616) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862863) (lf 1103503965503078436) (lf 140202833862863) (lf 140202833862863)) (lf 3244315)) (node (node (lf 88521223348365) (lf 1144037461124431968) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453701) (lf 8634031099575349706824) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526567) (lf 81373255860236) (lf 131407143526567) (lf 131407143526567)) (lf 3473755))) (node (node (node (lf 1409359877) (lf 1409031) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 14228488276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132506252353681) (lf 8634058128869695373398) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124990160) (lf 90170691190816) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 385055) (lf 963880280480464968) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 119858981978166) (lf 1466419) (lf 1466419)) (node (lf 2040021) (lf 1103472077786349576) (lf 2040021) (lf 2040021)) (node (lf 140204310388959) (lf 909835988728627270) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 954848892909928580) (lf 12215091254) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624729795) (lf 128657088397396) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 16443228222) (lf 53332689952801) (lf 53332689952801)) (lf 3195179)) (node (node (lf 4228112407) (lf 1035927976698888232) (lf 4228112407) (lf 4228112407)) (node (lf 936859236700815496) (lf 9150593976835685220424) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1630363545429098570) (lf 91268860657676) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424615))) (node (node (node (lf 11074183301) (lf 900819990092513334) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 1117002670294368328) (lf 15772016811) (lf 15772016811)) (node (lf 14295916691) (lf 9150666042126304673878) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 891813892295540772) (lf 2023635) (lf 2023635))) (node (node (lf 7600842271574581133446) (lf 131950724382796) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578662) (lf 8486457137089800208438) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 134702523580428) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 130854635290686) (lf 3482023) (lf 3482023))) (node (node (lf 12416458903) (lf 16107405424) (lf 12416458903) (lf 12416458903)) (node (lf 117111478853827) (lf 131956025983066) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181492323) (lf 828747002958528520) (lf 7181492323) (lf 7181492323)) (lf 3227973)) (node (node (lf 10805829789) (lf 116553870311464) (lf 10805829789) (lf 10805829789)) (node (lf 44535388921869) (lf 1144030862041055308) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177963) (lf 8191291194421656813580) (lf 16175177963) (lf 16175177963)) (lf 3359091))) (node (node (node (lf 9740061023700435124228) (lf 14228185172) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719399) (lf 1080980470345105492) (lf 3288719399) (lf 3288719399)) (node (lf 14295802005) (lf 9372063002007264231514) (lf 14295802005) (lf 14295802005)) (node (lf 8523800631) (lf 12349390886) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715081) (lf 1080983766396960858) (lf 10805715081) (lf 10805715081)) (node (lf 16711622839) (lf 9150611981338590085174) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 16442900502) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 130855843250256) (lf 3211535) (lf 3211535))) (node (node (lf 1270031589404983306) (lf 1080980469271363668) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 56630687899719) (lf 136354877866086) (lf 56630687899719) (lf 56630687899719)) (node (lf 195719848542244) (lf 891813890416492552) (lf 195719848542244) (lf 195719848542244)) (lf 3490125)) (node (node (lf 15235063971) (lf 1035945568885194792) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 1144039658134208588) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 114359142055956) (lf 69826438291535) (lf 69826438291535)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 1053965465221333032) (lf 15235113123) (lf 15235113123)) (node (lf 16040730831) (lf 1080992560946430028) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090831) (lf 90170020102166) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13490004101) (lf 14362001419) (lf 13490004101) (lf 13490004101)) (node (lf 7449468971) (lf 1117010366875762774) (lf 7449468971) (lf 7449468971)) (node (lf 65426780905495) (lf 9371981940512506298464) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130791) (lf 108862791794726) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 1080987064931844192) (lf 14027202705) (lf 14027202705)) (node (lf 12013887643) (lf 9372062982216054931510) (lf 12013887643) (lf 12013887643)) (node (lf 53332690001999) (lf 1103473178908606496) (lf 53332690001999) (lf 53332690001999)) (lf 3227925)) (node (node (lf 10537361555) (lf 1053959971018719318) (lf 10537361555) (lf 10537361555)) (node (lf 118210990497987) (lf 136355548954736) (lf 118210990497987) (lf 118210990497987)) (node (lf 130307497435301) (lf 7305766411889671651336) (lf 130307497435301) (lf 130307497435301)) (lf 3391829))) (node (node (node (lf 1335431) (lf 5100601351) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 1144050653250650152) (lf 56628003282983) (lf 56628003282983)) (node (lf 53331750363153) (lf 8855473099850629562452) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372026984762365821102) (lf 7674611231267590848538) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 86321394720901) (lf 15704342539) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695639569) (lf 1053968768185483366) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101255881) (lf 9371999958209550696550) (lf 15101255881) (lf 15101255881)) (node (lf 136905708437688) (lf 108863462883376) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1220629) (lf 1409180) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 15301640268) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612367) (lf 1103496269055787046) (lf 140202699612367) (lf 140202699612367)) (lf 3277089)) (node (node (lf 990879889489084556) (lf 1409064) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1477220814650114056) (lf 8265105225299742343240) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 135805189808295) (lf 7305604284502109274124) (lf 135805189808295) (lf 135805189808295)) (lf 3440993))) (node (node (node (lf 4630618117) (lf 125355869110283) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 15436447846) (lf 26940786663433) (lf 26940786663433)) (node (lf 8855446076609906933904) (lf 8486511197877514797142) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974947) (lf 12349341728) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 1035937874518523976) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 131953610063926) (lf 1466531) (lf 1466531)) (node (lf 1117015867253227720) (lf 1103486371437723656) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 140204243271870) (lf 999910180299456586) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 84023517546408279781031942) (lf 1053942378832674870) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8338874188302428700867) (lf 123159664394326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212113) (lf 16443326538) (lf 123710025212113) (lf 123710025212113)) (lf 3391797)) (node (node (lf 12819112095) (lf 14630469672) (lf 12819112095) (lf 12819112095)) (node (lf 99740291233317385788735498) (lf 8634112164368642523208) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245347) (lf 909828289194442764) (lf 131407546245347) (lf 131407546245347)) (lf 3457387))) (node (node (node (lf 73735) (lf 1116992772475125814) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 123156845822028) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 8634085152666482901082) (lf 14698569875) (lf 14698569875)) (node (lf 1108019663920054450) (lf 8191246171619522560036) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957261) (lf 1080980467862077524) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 9150548930943806783542) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253867162) (lf 1103475377126588436) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211529) (lf 122058944790596) (lf 3211529) (lf 3211529))) (node (node (lf 12416458901) (lf 1053952274437324872) (lf 12416458901) (lf 12416458901)) (node (lf 125907571875973) (lf 128657893703776) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 7305649318299359805448) (lf 15369789635) (lf 15369789635)) (lf 3342663)) (node (node (lf 15100813457) (lf 128649974612008) (lf 15100813457) (lf 15100813457)) (node (lf 1495237412451287052) (lf 1117010363385823308) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676909) (lf 87970862596116) (lf 15906676909) (lf 15906676909)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 131950455947275) (lf 286731) (lf 286731)) (node (lf 6778331173) (lf 1035953265466703912) (lf 6778331173) (lf 6778331173)) (node (lf 14966972615) (lf 1144050653250650188) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735759) (lf 999900282413105174) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 106507) (lf 14630469643) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 1053962171115716698) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038389123694614) (lf 9372026976508780085344) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783959) (lf 999900283755282474) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812111379) (lf 1080992560946429963) (lf 1812111379) (lf 1812111379)) (node (lf 11946770586) (lf 119860189937736) (lf 11946770586) (lf 11946770586)) (node (lf 69825498701855) (lf 1103496268653133856) (lf 69825498701855) (lf 69825498701855)) (lf 3211543)) (node (node (lf 14698143899) (lf 1035947771532460122) (lf 14698143899) (lf 14698143899)) (node (lf 127008023044291) (lf 981894675969966152) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 8191246156226359771144) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359063))) (node (node (node (lf 1597579) (lf 117656804573224) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 954863188104085558) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 101553901350691461298454544) (lf 9371999948313946046548) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856716849) (lf 891813891624452122) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 702640716170477700) (lf 16643981323) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 132503030833297) (lf 1144042959756312682) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761481) (lf 9372063010803357253738) (lf 1761481) (lf 1761481)) (node (lf 16376496348) (lf 891817192172601406) (lf 16376496348) (lf 16376496348))) (node (node (lf 10537312403) (lf 117659288174678) (lf 10537312403) (lf 10537312403)) (node (lf 4765294659) (lf 16643981388) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161194702) (lf 1103496269726875696) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3227943)) (node (node (lf 2214846491) (lf 131952938975272) (lf 2214846491) (lf 2214846491)) (node (lf 14027399367) (lf 9371909869724328706120) (lf 14027399367) (lf 14027399367)) (node (lf 1108012517094375590) (lf 8781343810401557757964) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375461))) (node (node (node (lf 9463472261) (lf 131952938975243) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 17047060606) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 9371954913417183887446) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 114359947362336) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 119852807847947) (lf 1695883) (lf 1695883)) (node (lf 3422855189) (lf 8043681236124437119030) (lf 3422855189) (lf 3422855189)) (node (lf 1558297154224275482) (lf 1103496267042521096) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3187075) (lf 14899675230) (lf 3187075) (lf 3187075))) (node (node (lf 12282224791) (lf 14228357204) (lf 12282224791) (lf 12282224791)) (node (lf 55530505183301) (lf 131955757547606) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305041) (lf 16443621486) (lf 15101305041) (lf 15101305041)) (lf 3359031)) (node (node (lf 14966579355) (lf 15704342568) (lf 14966579355) (lf 14966579355)) (node (lf 129207314768067) (lf 9150639012831959007304) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 104463000387596) (lf 131407411765419) (lf 131407411765419)) (lf 3342703))) (node (node (node (lf 1122439) (lf 13422362635) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 136350985551948) (lf 130303739076749) (lf 130303739076749)) (node (lf 186922681647172) (lf 8855464095949909688410) (lf 186922681647172) (lf 186922681647172)) (node (lf 2023543) (lf 122056797306916) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 1035945571099918422) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 8412724203990356328502) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 1103473178237517846) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 111063962566726) (lf 3326217) (lf 3326217))) (node (node (lf 1515669) (lf 131951865233484) (lf 1515669) (lf 1515669)) (node (lf 1026930679425286276) (lf 126459138850916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15504007331) (lf 8191102041038283653128) (lf 15504007331) (lf 15504007331)) (lf 3162443)) (node (node (lf 2885984291) (lf 963886874261880872) (lf 2885984291) (lf 2885984291)) (node (lf 5436465223) (lf 1144034160575987788) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574827) (lf 891813891221798932) (lf 69826572574827) (lf 69826572574827)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116558702633044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 1053968763756265512) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712209) (lf 8412724220483030745172) (lf 1712209) (lf 1712209)) (node (lf 131407411994799) (lf 108861718052886) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1155211) (lf 15301640199) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 1035951071141085280) (lf 11745452199) (lf 11745452199)) (node (lf 16577716439) (lf 9150621013826612281444) (lf 16577716439) (lf 16577716439)) (node (lf 16577650871) (lf 111062083518506) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 11544002600) (lf 10403094675) (lf 10403094675)) (node (lf 69823216672799) (lf 128656283091016) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202833862875) (lf 1103490771363348516) (lf 140202833862875) (lf 140202833862875)) (lf 3326231)) (node (node (lf 86322065875085) (lf 1035951070067343456) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489772093574) (lf 1144024264971223112) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13208400242012121219142) (lf 114358336749576) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 128649974317063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1116992774689718326) (lf 127005875298467) (lf 127005875298467)) (node (lf 132506252353737) (lf 8265123247394833252438) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107185) (lf 108861986488346) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 139275) (lf 17046683659) (lf 139275) (lf 139275)) (node (lf 1080961229026328720) (lf 12214435894) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1843413) (lf 1103464381204840456) (lf 1843413) (lf 1843413)) (node (lf 1720444884563640382) (lf 936856486981271620) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14295474325) (lf 126455381196902) (lf 14295474325) (lf 14295474325)) (node (lf 13624713411) (lf 123159530176596) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918370892693662) (lf 134704134553680) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3375401)) (node (node (lf 2080595991) (lf 954863182198259752) (lf 2080595991) (lf 2080595991)) (node (lf 114912455598217) (lf 9150566955237920948296) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076801099) (lf 90169349013516) (lf 61030076801099) (lf 61030076801099)) (lf 3506533))) (node (node (node (lf 10000375941) (lf 12214919222) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 1008916279237279816) (lf 11611234467) (lf 11611234467)) (node (lf 14430150867) (lf 9371981935014948159574) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 91270471270436) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 128649974611979) (lf 1433759) (lf 1433759)) (node (lf 34638307680279) (lf 1080963973643862070) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610379350171) (lf 1103469879031496716) (lf 122610379350171) (lf 122610379350171)) (node (lf 3285391) (lf 8191291221909447508030) (lf 3285391) (lf 3285391))) (node (node (lf 7896026205551422750854) (lf 15302099044) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55530505150469) (lf 125358956118106) (lf 55530505150469) (lf 55530505150469)) (node (lf 1859683) (lf 81372987424776) (lf 1859683) (lf 1859683)) (lf 3162431)) (node (node (lf 1318945) (lf 109956263641128) (lf 1318945) (lf 1318945)) (node (lf 1053962173196812426) (lf 9372062992111659581512) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1071986469458493610) (lf 8191264172823892541452) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3457393))) (node (node (node (lf 1122313) (lf 622603) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 1008922876307046484) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916741) (lf 9371999951612480929882) (lf 14295916741) (lf 14295916741)) (node (lf 8121147447) (lf 96768163708966) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 1144031961552699403) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 9150593966940080570422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 1103489670912180246) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 8191291228506517274698) (lf 3260685) (lf 3260685))) (node (node (lf 1515657) (lf 981901277469032532) (lf 1515657) (lf 1515657)) (node (lf 1630279) (lf 139653278580836) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 7305703361494888349704) (lf 1876069) (lf 1876069)) (lf 3391821)) (node (node (lf 11208532131) (lf 1053958868151468072) (lf 11208532131) (lf 11208532131)) (node (lf 6375989323) (lf 1035953265466703948) (lf 6375989323) (lf 6375989323)) (node (lf 62129856897071) (lf 107762072190996) (lf 62129856897071) (lf 62129856897071)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 11543052299) (lf 1335429) (lf 1335429)) (node (lf 125355869642884) (lf 1080992560946429992) (lf 125355869642884) (lf 125355869642884)) (node (lf 62127843418185) (lf 8855464092651374805076) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452463) (lf 6272613645666841002010) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155085) (lf 15436144742) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1144037462198173792) (lf 16040452263) (lf 16040452263)) (node (lf 15101255893) (lf 9371999957110039068772) (lf 15101255893) (lf 15101255893)) (node (lf 25233924214) (lf 999900284157935664) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013723795) (lf 123155772080168) (lf 12013723795) (lf 12013723795)) (node (lf 12819292335) (lf 14227767372) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862815) (lf 16443015204) (lf 140202833862815) (lf 140202833862815)) (lf 3277083)) (node (node (lf 121506840682637) (lf 1117021360918298730) (lf 121506840682637) (lf 121506840682637)) (node (lf 40136939708425) (lf 8855392028460266979400) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 5682272791614206427148) (lf 127008828350631) (lf 127008828350631)) (lf 3490139))) (node (node (node (lf 2483101701) (lf 1409035) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652230) (lf 14362706006) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1080987069898670280) (lf 8855419057754612645974) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507124990128) (lf 91270202834976) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 81605370723245044590002182) (lf 981894678989979720) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 450611) (lf 123157516910646) (lf 450611) (lf 450611)) (node (lf 16711950537) (lf 1103473177297993736) (lf 16711950537) (lf 16711950537)) (node (lf 140204310388927) (lf 936857586492899398) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1237015) (lf 954863187030343734) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 131955623329876) (lf 14161600707) (lf 14161600707)) (node (lf 193520556818512) (lf 1103496271069052996) (lf 193520556818512) (lf 193520556818512)) (lf 3244331)) (node (node (lf 6375596055) (lf 13422362664) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 9371954905720602493000) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 828755799320117260) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3457383))) (node (node (node (lf 13221666949) (lf 954863185621057590) (lf 13221666949) (lf 13221666949)) (node (lf 15771984035) (lf 1144024268058640456) (lf 15771984035) (lf 15771984035)) (node (lf 14698602707) (lf 9372026971011221946454) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 12349374500) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 136348770959436) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 9150539923744552026166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 1103496267310956556) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 108864805060676) (lf 3514795) (lf 3514795))) (node (node (lf 1319063) (lf 16644276344) (lf 1319063) (lf 1319063)) (node (lf 125907571876035) (lf 136354072559706) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181459523) (lf 7305604282303086018568) (lf 7181459523) (lf 7181459523)) (lf 3162439)) (node (node (lf 123705863954589) (lf 119852807847976) (lf 123705863954589) (lf 123705863954589)) (node (lf 42336231399437) (lf 981902372551442508) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726117) (lf 114358605185036) (lf 15906726117) (lf 15906726117)) (lf 3391859))) (node (node (node (lf 9740205138888510980100) (lf 14227767307) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 1117009267364134996) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 8486529217773582450784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798679) (lf 104464745218086) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456905) (lf 1080983764853276683) (lf 11879456905) (lf 11879456905)) (node (lf 16644513974) (lf 9371972910223507357750) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034775) (lf 1103512760656707606) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 130856782774366) (lf 3244303) (lf 3244303))) (node (node (lf 10404368998033136959498) (lf 1117009266290393172) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98530627489893313900199942) (lf 139653412798566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1603336999258325028) (lf 909828288926007304) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178833)) (node (node (lf 11476983971) (lf 1053959967663112232) (lf 11476983971) (lf 11476983971)) (node (lf 7449862223) (lf 1053968763756265548) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567638062) (lf 122055723565076) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 10470088715) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 1080987063388209192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198023) (lf 1117021358502264908) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090799) (lf 91269531746326) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 13490069641) (lf 14362435670) (lf 13490069641) (lf 13490069641)) (node (lf 4228243495) (lf 1144031964640034902) (lf 4228243495) (lf 4228243495)) (node (lf 12618104422856248672326) (lf 9150639026026098540640) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130775) (lf 114360350015526) (lf 16712130775) (lf 16712130775))) (node (node (lf 7674638256168252833928) (lf 1144037459110920203) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12752142506) (lf 13422395464) (lf 12752142506) (lf 12752142506)) (node (lf 69825498701911) (lf 1103475377931894816) (lf 69825498701911) (lf 69825498701911)) (lf 3277077)) (node (node (lf 120407060603027) (lf 1117010365802020950) (lf 120407060603027) (lf 120407060603027)) (node (lf 127007486189767) (lf 139654083887216) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008066820260036) (lf 104462731952136) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424597))) (node (node (node (lf 1597575) (lf 5100601355) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 12215222326) (lf 56628540153895) (lf 56628540153895)) (node (lf 62128917192721) (lf 9371981933915436531796) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762097385646) (lf 8191120065332397817882) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 95117487743109) (lf 16107233392) (lf 95117487743109) (lf 95117487743109)) (node (lf 1369121227842846736) (lf 1144040760733057126) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16711950551) (lf 9150666050922397696102) (lf 16711950551) (lf 16711950551)) (node (lf 2007277) (lf 114361021104176) (lf 2007277) (lf 2007277))) (node (node (lf 5704425491) (lf 109962706780232) (lf 5704425491) (lf 5704425491)) (node (lf 140200551833775) (lf 15435874380) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612319) (lf 16443031590) (lf 140202699612319) (lf 140202699612319)) (lf 3227941)) (node (node (lf 990878240020267148) (lf 116559775957032) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 114912455614661) (lf 8486466154184659615816) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108016365720846534) (lf 7453178237092054122508) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473761))) (node (node (node (lf 2483200005) (lf 126455381057638) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 15704883306) (lf 26940786647049) (lf 26940786647049)) (node (lf 1080987069898621072) (lf 8634085150467459645526) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974931) (lf 104464342564896) (lf 974931) (lf 974931))) (node (node (lf 1695889) (lf 1144024264971190279) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 136351656640566) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 1103489669972656136) (lf 1794139) (lf 1794139)) (node (lf 140204243140798) (lf 13557497930) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10671546515) (lf 1116992773615976502) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 125358687682646) (lf 1613893) (lf 1613893)) (node (lf 15101321425) (lf 1103503968455868496) (lf 15101321425) (lf 15101321425)) (lf 3424565)) (node (node (lf 14966595743) (lf 15033172008) (lf 14966595743) (lf 14966595743)) (node (lf 120410416439491) (lf 8855473093253559795784) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407546245323) (lf 936849886958714892) (lf 131407546245323) (lf 131407546245323)) (lf 3506539))) (node (node (node (lf 188423) (lf 1144014369970962486) (lf 188423) (lf 188423)) (node (lf 130303739125901) (lf 126455380754508) (lf 130303739125901) (lf 130303739125901)) (node (lf 8043744303020015894674) (lf 8855446081551400173658) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040053) (lf 108862657576996) (lf 2040053) (lf 2040053))) (node (node (lf 2214731785) (lf 1080980466318344203) (lf 2214731785) (lf 2214731785)) (node (lf 135802505339063) (lf 9371909859828724056118) (lf 135802505339063) (lf 135802505339063)) (node (lf 999920078253801626) (lf 134702523645972) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227913) (lf 130855037943876) (lf 3227913) (lf 3227913))) (node (node (lf 1319061) (lf 1117002669220626504) (lf 1319061) (lf 1319061)) (node (lf 125908377182341) (lf 131956428636256) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 90169080578056) (lf 15369789603) (lf 15369789603)) (lf 3408201)) (node (node (lf 1008894837821505680) (lf 131948912148520) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1495239061920055308) (lf 1144031961552699468) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1080994218402152620) (lf 90169885884436) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3375481)))) (node (node (node (node (lf 286739) (lf 11544002571) (lf 286739) (lf 286739)) (node (lf 10773348921001831055364) (lf 1080989262411497512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16040714439) (lf 8412679184486756958292) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735727) (lf 12349259798) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 221195) (lf 14630871130) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 1080983768879988826) (lf 11879702695) (lf 11879702695)) (node (lf 14967038163) (lf 9372063005305799114848) (lf 14967038163) (lf 14967038163)) (node (lf 17114783927) (lf 12349423658) (lf 17114783927) (lf 17114783927))) (node (node (lf 1812127763) (lf 1117021359777448042) (lf 1812127763) (lf 1812127763)) (node (lf 104465551409306) (lf 123158724870216) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825364451415) (lf 16442982432) (lf 69825364451415) (lf 69825364451415)) (lf 3227927)) (node (node (lf 14698111123) (lf 1053962170041974874) (lf 14698111123) (lf 14698111123)) (node (lf 7896134315035445444742) (lf 1008916274136842312) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1099008066820014244) (lf 108860778528776) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408215))) (node (node (node (lf 1335443) (lf 123154362794024) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 981884785868357686) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 123709085573321) (lf 9150666041026793046100) (lf 123709085573321) (lf 123709085573321)) (node (lf 202317723713616) (lf 936849887898239002) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 774698310208405636) (lf 16644137080) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318457409680) (lf 1117024660526923888) (lf 97318457409680) (lf 97318457409680)) (node (lf 2040023) (lf 9372063014101892137072) (lf 2040023) (lf 2040023)) (node (lf 2089087) (lf 12752191550) (lf 2089087) (lf 2089087))) (node (node (lf 14295408787) (lf 119858311430234) (lf 14295408787) (lf 14295408787)) (node (lf 5033730115) (lf 17046683724) (lf 5033730115) (lf 5033730115)) (node (lf 8265145767599913156766) (lf 16443113520) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260711)) (node (node (lf 2214846487) (lf 136350985551912) (lf 2214846487) (lf 2214846487)) (node (lf 114912455614601) (lf 8265123239698251857992) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108016365720617126) (lf 7453205258689818394636) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391845))) (node (node (node (lf 10000343173) (lf 136350985707640) (lf 10000343173) (lf 10000343173)) (node (lf 1342097980609806346) (lf 109962706124872) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5704933443) (lf 8634103164865969160278) (lf 5704933443) (lf 5704933443)) (node (lf 1666396739890462770) (lf 122056528871456) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302663) (lf 123154362794060) (lf 1302663) (lf 1302663)) (node (lf 303125) (lf 8265042165009354391606) (lf 303125) (lf 303125)) (node (lf 1558297154224209946) (lf 1103503963624030216) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195139) (lf 15973417070) (lf 3195139) (lf 3195139))) (node (node (lf 14429708439) (lf 14362574934) (lf 14429708439) (lf 14429708439)) (node (lf 42336097181701) (lf 136353804124246) (lf 42336097181701) (lf 42336097181701)) (node (lf 15101304993) (lf 76974940848136) (lf 15101304993) (lf 15101304993)) (lf 3408183)) (node (node (lf 12819095703) (lf 16107044904) (lf 12819095703) (lf 12819095703)) (node (lf 981897982089117834) (lf 9371999941716876279880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 129207851638955) (lf 8191246158425383026700) (lf 129207851638955) (lf 129207851638955)) (lf 3375473))) (node (node (node (lf 1237127) (lf 13422911560) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 139649520484428) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922681647124) (lf 9371972930014716657754) (lf 186922681647124) (lf 186922681647124)) (node (lf 8523817079) (lf 130852890460196) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 1053959967663112203) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841239) (lf 8486511180285328752694) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853205) (lf 1103475377260806166) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 114362497499206) (lf 3178765) (lf 3178765))) (node (node (lf 12416458889) (lf 136349911810124) (lf 12416458889) (lf 12416458889)) (node (lf 8412670170696942895236) (lf 128658162139236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442819) (lf 91268592222216) (lf 15772442819) (lf 15772442819)) (lf 3195211)) (node (node (lf 2886000675) (lf 981901273039798312) (lf 2886000675) (lf 2886000675)) (node (lf 6376005711) (lf 1035951066443415628) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929871) (lf 936849887495585812) (lf 62129856929871) (lf 62129856929871)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 117658214260822) (lf 1106053) (lf 1106053)) (node (lf 125355869642914) (lf 1080990361923141672) (lf 125355869642914) (lf 125355869642914)) (node (lf 53331750412361) (lf 9150593983432754987092) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 114359276273686) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269899) (lf 15301927012) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 1053965469650600032) (lf 12819226795) (lf 12819226795)) (node (lf 14967038103) (lf 9371981942711529554020) (lf 14967038103) (lf 14967038103)) (node (lf 9372063017957162926262) (lf 122057199960106) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12013707411) (lf 1277992) (lf 12013707411) (lf 12013707411)) (node (lf 1432179319744348190) (lf 131954818023496) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123710025195679) (lf 1103492970386636836) (lf 123710025195679) (lf 123710025195679)) (lf 3162395)) (node (node (lf 121506572230805) (lf 1053965468576858208) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 8265096218100487585864) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012121219110) (lf 122054918258696) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391835))) (node (node (node (lf 1089541) (lf 136348770959400) (lf 1089541) (lf 1089541)) (node (lf 819750800901554310) (lf 13423181896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 123709085524113) (lf 8412697199984778100822) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507191877809) (lf 8191291202118238208026) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 253969) (lf 109960223096904) (lf 253969) (lf 253969)) (node (lf 131953275027600) (lf 116560447045686) (lf 131953275027600) (lf 131953275027600)) (node (lf 16711852233) (lf 1103466580228128776) (lf 16711852233) (lf 16711852233)) (node (lf 1720444884563509310) (lf 999906881764573252) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14295408773) (lf 128654404452458) (lf 14295408773) (lf 14295408773)) (node (lf 14161584323) (lf 125358553464916) (lf 14161584323) (lf 14161584323)) (node (lf 9371950412022486253726) (lf 134705074077790) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3408169)) (node (node (lf 4228112411) (lf 963870381587218472) (lf 4228112411) (lf 4228112411)) (node (lf 13490495625) (lf 9371927884122838220872) (lf 13490495625) (lf 13490495625)) (node (lf 61030076801067) (lf 7305658327697637818380) (lf 61030076801067) (lf 61030076801067)) (lf 3359079))) (node (node (node (lf 11074117765) (lf 12214255627) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498147) (lf 1053952275511066696) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698586323) (lf 9150639020528540401750) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 7305703376888051138596) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 131950455947340) (lf 1695903) (lf 1695903)) (node (lf 30239992635415) (lf 1116992771199696950) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439179) (lf 1103473177566429196) (lf 121510733439179) (lf 121510733439179)) (node (lf 3318163) (lf 114361960628286) (lf 3318163) (lf 3318163))) (node (node (lf 10805764245) (lf 15436316774) (lf 10805764245) (lf 10805764245)) (node (lf 97926090784102505085681668) (lf 126458467762266) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040483) (lf 7305586267904576503816) (lf 6913040483) (lf 6913040483)) (lf 3309887)) (node (node (lf 158331889238032) (lf 954873077803057192) (lf 158331889238032) (lf 158331889238032)) (node (lf 8634058124478159274122) (lf 1026937269984591948) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1062978719843958954) (lf 111060070252556) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3482023))) (node (node (node (lf 40134925950981) (lf 1138764) (lf 40134925950981) (lf 40134925950981)) (node (lf 1062946280693858444) (lf 1035944474071318612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 117112149942421) (lf 9150666044325327929434) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800679) (lf 936849888703545382) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456909) (lf 1008926169741606923) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 9371954895824997842998) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 1103496267982045206) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 122059347443786) (lf 3293453) (lf 3293453))) (node (node (lf 828750302433935496) (lf 1035944472997576788) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 47833655337027) (lf 128658296356966) (lf 47833655337027) (lf 47833655337027)) (node (lf 55531981545509) (lf 96766150443016) (lf 55531981545509) (lf 55531981545509)) (lf 3440973)) (node (node (lf 11476967587) (lf 1117009263874179112) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 1080989262411497548) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574799) (lf 108861583835156) (lf 69826572574799) (lf 69826572574799)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 1105960) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1117021358502264872) (lf 1368103) (lf 1368103)) (node (lf 62128917192781) (lf 9150611997831264501844) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017742) (lf 7453223280784909303834) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1206973497100812292) (lf 15435874315) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040583343) (lf 1053967668673855588) (lf 16040583343) (lf 16040583343)) (node (lf 14430150857) (lf 9150666049822886068324) (lf 14430150857) (lf 14430150857)) (node (lf 25233924214) (lf 12349472816) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013756563) (lf 126454307012648) (lf 12013756563) (lf 12013756563)) (node (lf 12819292319) (lf 14362001484) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099727) (lf 134702523793446) (lf 122610245099727) (lf 122610245099727)) (lf 3178785)) (node (node (lf 121506572181645) (lf 1144042958682570858) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453641) (lf 9150539933640156676168) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726941383) (lf 6125012663782550487052) (lf 135805726941383) (lf 135805726941383)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 11543347211) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 14631141466) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1008921229322158224) (lf 9150566962934502342742) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1085498367919390896) (lf 828759099197227040) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1187979) (lf 1008916274136809479) (lf 1187979) (lf 1187979)) (node (lf 1499315) (lf 125356540198966) (lf 1499315) (lf 1499315)) (node (lf 1843401) (lf 1103475376321282056) (lf 1843401) (lf 1843401)) (node (lf 140204310257855) (lf 999907981276201030) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10256632915856606773254) (lf 963870386285101110) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235342531) (lf 136353669906516) (lf 15235342531) (lf 15235342531)) (node (lf 193520556818464) (lf 16443277380) (lf 193520556818464) (lf 193520556818464)) (lf 3309867)) (node (node (lf 6375858207) (lf 622632) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 8486529204579442917448) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 7453250294686092181516) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359083))) (node (node (node (lf 13221798021) (lf 963870384875814966) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 116559775957068) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430134467) (lf 9372062999808240975958) (lf 14430134467) (lf 14430134467)) (node (lf 1859795) (lf 1071957877390688292) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 139646433067019) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 8043744286519220420662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 16442818572) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 7674755369545411149892) (lf 3547567) (lf 3547567))) (node (node (lf 12416376969) (lf 17046929534) (lf 12416376969) (lf 12416376969)) (node (lf 125908377182403) (lf 139652607492186) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181459491) (lf 84671522357256) (lf 7181459491) (lf 7181459491)) (lf 3211591)) (node (node (lf 10805813393) (lf 123151745384488) (lf 10805813393) (lf 10805813393)) (node (lf 44535388872717) (lf 1008923970718318668) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 122055186694156) (lf 15906726061) (lf 15906726061)) (lf 3424627))) (node (node (node (lf 79791760605864921497911300) (lf 14228217940) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 981902378054402134) (lf 7449485359) (lf 7449485359)) (node (lf 1761367) (lf 9371972933313251541088) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 107763280150566) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940553) (lf 1117012563684425818) (lf 14026940553) (lf 14026940553)) (node (lf 12819259563) (lf 9150620988537844842550) (lf 12819259563) (lf 12819259563)) (node (lf 53332690034767) (lf 1103473178505953306) (lf 53332690034767) (lf 53332690034767)) (lf 3260687)) (node (node (lf 87421711769747) (lf 981902376980660310) (lf 87421711769747) (lf 87421711769747)) (node (lf 98531217785703672605851654) (lf 131957099724906) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 195719848296484) (lf 936849886690279432) (lf 195719848296484) (lf 195719848296484)) (lf 3244369)) (node (node (lf 12013854883) (lf 1117010363385823272) (lf 12013854883) (lf 12013854883)) (node (lf 14027448523) (lf 1080990361923141708) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332299202606) (lf 6125012669280108625942) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 1105931) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1117015860944044072) (lf 1351717) (lf 1351717)) (node (lf 14966972619) (lf 1144042956669141068) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735783) (lf 96767089967126) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 900799099506311300) (lf 14630469639) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 1008926174841929818) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856248672278) (lf 9371999954911015813216) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 122056931524646) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 1080989262411497483) (lf 1204243) (lf 1204243)) (node (lf 12752142490) (lf 116561655005256) (lf 12752142490) (lf 12752142490)) (node (lf 53332690001951) (lf 134702523744288) (lf 53332690001951) (lf 53332690001951)) (lf 3293461)) (node (node (lf 14698127515) (lf 1144031963566293078) (lf 14698127515) (lf 14698127515)) (node (lf 127008023060679) (lf 139654620758136) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099008066820260004) (lf 107761266884616) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3473749))) (node (node (node (lf 1204363) (lf 116557292929064) (lf 1204363) (lf 1204363)) (node (lf 56628540137507) (lf 900819992575541302) (lf 56628540137507) (lf 56628540137507)) (node (lf 101553310987325458780586000) (lf 8855491114249139077204) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9372022478413690945710) (lf 7453277323980437848090) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 95118293082253) (lf 16107044875) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369155862660497424) (lf 1080992564973011050) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1843415) (lf 9372063008604333998182) (lf 1843415) (lf 1843415)) (node (lf 2007261) (lf 130853695766576) (lf 2007261) (lf 2007261))) (node (node (lf 5704425477) (lf 11544002636) (lf 5704425477) (lf 5704425477)) (node (lf 140200551833759) (lf 15704342604) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699579599) (lf 16443064362) (lf 140202699579599) (lf 140202699579599)) (lf 3309861)) (node (node (lf 990879889489035404) (lf 125355869110312) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13490512069) (lf 8634040106774604464200) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720846502) (lf 7674539165976971395084) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 128654404042763) (lf 4630683653) (lf 4630683653)) (node (lf 1333091880732508196) (lf 16107536496) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1728595) (lf 8855446079352376918102) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 107762877497376) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 1144024265575612488) (lf 1302667) (lf 1302667)) (node (lf 417829) (lf 139650191573046) (lf 417829) (lf 417829)) (node (lf 52232909840411) (lf 1103490769484300296) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203706269886) (lf 999913478834339920) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12282159251) (lf 13423050824) (lf 12282159251) (lf 12282159251)) (node (lf 46734143692867) (lf 126458199326806) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101321377) (lf 16443375696) (lf 15101321377) (lf 15101321377)) (lf 3473717)) (node (node (lf 10671579287) (lf 15301640232) (lf 10671579287) (lf 10671579287)) (node (lf 129206509461699) (lf 9371981927318366765128) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407411962059) (lf 12349177868) (lf 131407411962059) (lf 131407411962059)) (lf 3162479))) (node (node (node (lf 319495) (lf 13422362631) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 128654404042828) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 9150593986731289870426) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 111061680865316) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 1144030862041055243) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 9150566945342316298294) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 16442884116) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260681) (lf 7674755370644922777670) (lf 3260681) (lf 3260681))) (node (node (lf 12416360585) (lf 1144024266984898632) (lf 12416360585) (lf 12416360585)) (node (lf 1026937276696404162) (lf 136354475212896) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15772475619) (lf 6494001586253917896712) (lf 15772475619) (lf 15772475619)) (lf 3457353)) (node (node (lf 1335331) (lf 136347495530536) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 1008926169741606988) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 91269397528596) (lf 1957999) (lf 1957999)) (lf 3408249)))) (node (node (node (node (lf 548883) (lf 1278087) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 1117018059967332392) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 9150548947436481200212) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485287) (lf 107762206408726) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 352267) (lf 15033491552) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 1117012565899018330) (lf 12819243183) (lf 12819243183)) (node (lf 14430134471) (lf 8634112179761805312100) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 107763548586026) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570224147) (lf 1117024658043895920) (lf 5570224147) (lf 5570224147)) (node (lf 1564735) (lf 125357748158536) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 134702523777060) (lf 123710025195735) (lf 123710025195735)) (lf 3277079)) (node (node (lf 8043492070650799079562) (lf 1117012564825276506) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8486430125394151096454) (lf 1035937872303718472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 8781541966586139164680) (lf 1892455) (lf 1892455)) (lf 3424599))) (node (node (node (lf 1597587) (lf 125353386082344) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1008906383632629814) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 132505178595529) (lf 9372026969911710318676) (lf 132505178595529) (lf 132505178595529)) (node (lf 202317723713584) (lf 12349292570) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 774704907479523466) (lf 17046683655) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131953275027628) (lf 1144046258291196016) (lf 131953275027628) (lf 131953275027628)) (node (lf 15101239497) (lf 1103458883646619656) (lf 15101239497) (lf 15101239497)) (node (lf 69826438225983) (lf 891820490707484740) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108525670547) (lf 123156846313568) (lf 117108525670547) (lf 117108525670547)) (node (lf 5033746499) (lf 117661971955796) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161194654) (lf 134702926594110) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3309863)) (node (node (lf 4228128799) (lf 139649520484392) (lf 4228128799) (lf 4228128799)) (node (lf 13490512009) (lf 8634058121173113978952) (lf 13490512009) (lf 13490512009)) (node (lf 9076870067985174806694) (lf 87970325725196) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613))) (node (node (node (lf 11074084997) (lf 139649520590974) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 954873083708735560) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107619411) (lf 9371972927815693402198) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 828753601907441700) (lf 2023669) (lf 2023669))) (node (node (lf 1433735) (lf 125353386082380) (lf 1433735) (lf 1433735)) (node (lf 169328146415636) (lf 8633977046484216512566) (lf 169328146415636) (lf 169328146415636)) (node (lf 1558295504352788506) (lf 16442785800) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227907) (lf 107764890763326) (lf 3227907) (lf 3227907))) (node (node (lf 14429905047) (lf 14631010394) (lf 14429905047) (lf 14429905047)) (node (lf 55531042054213) (lf 139652339056726) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101206689) (lf 828743704423596040) (lf 15101206689) (lf 15101206689)) (lf 3424567)) (node (node (lf 14966579351) (lf 16643981352) (lf 14966579351) (lf 14966579351)) (node (lf 1053955576127045770) (lf 9150666034429723279432) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1071986469458690250) (lf 108861046964236) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3408241))) (node (node (node (lf 1368199) (lf 622599) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907620) (lf 963886880033259604) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1531270608053633044) (lf 9150621008329054142554) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147495) (lf 7231916401692590342182) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 1080981567373705302) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 8634085132875273601078) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853149) (lf 134702523662358) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 122059079008326) (lf 3195149) (lf 3195149))) (node (node (lf 1319049) (lf 139648446742604) (lf 1319049) (lf 1319049)) (node (lf 1026937276495052932) (lf 131956697071716) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442787) (lf 7305676339897124077576) (lf 15772442787) (lf 15772442787)) (lf 3244363)) (node (node (lf 3422871587) (lf 1026937269984591912) (lf 3422871587) (lf 3422871587)) (node (lf 7449747535) (lf 1117015860944044108) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929839) (lf 12349243412) (lf 62129856929839) (lf 62129856929839)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 131951865233419) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 1117019159478976552) (lf 125355399856260) (lf 125355399856260)) (node (lf 62127843434569) (lf 9371954912317672259668) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773485231) (lf 122055857782806) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1400971) (lf 15301640203) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 1080987067414872160) (lf 16040452267) (lf 16040452267)) (node (lf 14430036119) (lf 8855491123045232099428) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 909828291610361904) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 10469605416) (lf 14161191059) (lf 14161191059)) (node (lf 1432213954964602910) (lf 136352864600136) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 140202833862871) (lf 1103496268921569316) (lf 140202833862871) (lf 140202833862871)) (lf 3195163)) (node (node (lf 121506572230797) (lf 1080987066341130336) (lf 121506572230797) (lf 121506572230797)) (node (lf 1646665) (lf 8486457146985404858440) (lf 1646665) (lf 1646665)) (node (lf 13208400242012120989734) (lf 130851011411976) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3440987))) (node (node (node (lf 872488965) (lf 139646432772103) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 1409100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132505178546321) (lf 8486484176279750525014) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057660081) (lf 114359544709146) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 385035) (lf 954873081225707592) (lf 385035) (lf 385035)) (node (lf 131953275011216) (lf 117659958689846) (lf 131953275011216) (lf 131953275011216)) (node (lf 1745097) (lf 1103469878763061256) (lf 1745097) (lf 1745097)) (node (lf 1720444884026638398) (lf 13154844740) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 117108525670533) (lf 131952939335792) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235326147) (lf 126458065109076) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 2007224) (lf 1843297) (lf 1843297)) (lf 3457321)) (node (node (lf 6375596059) (lf 1008906378532012072) (lf 6375596059) (lf 6375596059)) (node (lf 14027399305) (lf 8486511190180933402696) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 8191102043237306908684) (lf 61030076604459) (lf 61030076604459)) (lf 3408231))) (node (node (node (lf 13221601413) (lf 12214951990) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 1080973873275338824) (lf 15772000427) (lf 15772000427)) (node (lf 14295916739) (lf 9371999949413457674326) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 96768029491236) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 131948912148491) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 8265096208204882935862) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 1103478675124649996) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326211) (lf 122058542137406) (lf 3326211) (lf 3326211))) (node (node (lf 1237141) (lf 15704752234) (lf 1237141) (lf 1237141)) (node (lf 97926681079912863791333380) (lf 128657491050586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181475939) (lf 82472499068936) (lf 7181475939) (lf 7181475939)) (lf 3350935)) (node (node (lf 1297089471455674384) (lf 1026930672914726952) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 44535388921925) (lf 1117009263874179148) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071985919098699946) (lf 8781559983183671934988) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506545))) (node (node (node (lf 40134926016521) (lf 14227767303) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719403) (lf 1053958872580833364) (lf 3288719403) (lf 3288719403)) (node (lf 14832804037) (lf 9372026973210245202010) (lf 14832804037) (lf 14832804037)) (node (lf 8523800663) (lf 999900283486847014) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940557) (lf 1053962166686400523) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 8855464076158700388406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008927827197329564) (lf 1103503964563554326) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162383) (lf 122059750096976) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 1053958871507091540) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 131956831289446) (lf 47834058006599) (lf 47834058006599)) (node (lf 195719848542276) (lf 882806691161735176) (lf 195719848542276) (lf 195719848542276)) (lf 3457357)) (node (node (lf 12013838499) (lf 981902372551442472) (lf 12013838499) (lf 12013838499)) (node (lf 6375989319) (lf 1117018059967332428) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 8191291198819703324692) (lf 69826438324327) (lf 69826438324327)) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 327691) (lf 1138823) (lf 1138823)) (node (lf 30239321546787) (lf 1144042956669141032) (lf 30239321546787) (lf 30239321546787)) (node (lf 53331750395921) (lf 9371972926716181774420) (lf 53331750395921) (lf 53331750395921)) (node (lf 9372026984762366017710) (lf 7453232287984164061210) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9887797105876965343236) (lf 15436177510) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450033) (lf 1117018063457157220) (lf 1450033) (lf 1450033)) (node (lf 16711868629) (lf 9372026978707803340900) (lf 16711868629) (lf 16711868629)) (node (lf 3080313) (lf 107763951239216) (lf 3080313) (lf 3080313))) (node (node (lf 14161240211) (lf 136349911810088) (lf 14161240211) (lf 14161240211)) (node (lf 17114325175) (lf 14630469708) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612375) (lf 1103489671985922086) (lf 140202699612375) (lf 140202699612375)) (lf 3211553)) (node (node (lf 720662262378037388) (lf 1117024659453182064) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535120437257) (lf 9371900862525073948744) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805726941351) (lf 6272586616372495335436) (lf 135805726941351) (lf 135805726941351)) (lf 3375457))) (node (node (node (lf 1409392645) (lf 116559775957003) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 15033794656) (lf 26940786663461) (lf 26940786663461)) (node (lf 1080978823360086160) (lf 9371927891819419615318) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507124760752) (lf 96767761055776) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1187975) (lf 1008916276754251848) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 126456051843126) (lf 12282388643) (lf 12282388643)) (node (lf 2040033) (lf 1103478674856214536) (lf 2040033) (lf 2040033)) (node (lf 140203773386943) (lf 13289062470) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256777031044682629126) (lf 1008906382558887990) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14161633475) (lf 139652204838996) (lf 14161633475) (lf 14161633475)) (node (lf 193520556703776) (lf 1103496271203270726) (lf 193520556703776) (lf 193520556703776)) (lf 3178801)) (node (node (lf 10805829787) (lf 14227767336) (lf 10805829787) (lf 10805829787)) (node (lf 99739700883462732043010058) (lf 9150611991234194735176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 96766418878476) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3391851))) (node (node (node (lf 7231862348606289805445) (lf 1008906381149601846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 117659287601228) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 8412724223781565628506) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 7674728330355460833316) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 1026937272333533268) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 8265105215404137693238) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 1103472078591655956) (lf 120410684874907) (lf 120410684874907)) (node (lf 3383707) (lf 111063828348996) (lf 3383707) (lf 3383707))) (node (node (lf 1237129) (lf 1008916278163537992) (lf 1237129) (lf 1237129)) (node (lf 125908377215173) (lf 125359358771296) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 7305631303900850290696) (lf 15504023779) (lf 15504023779)) (lf 3260743)) (node (node (lf 15100813469) (lf 125351037075496) (lf 15100813469) (lf 15100813469)) (node (lf 1495239061920104516) (lf 1026938369496236108) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177957) (lf 130851279847436) (lf 16175177957) (lf 16175177957)) (lf 3473779))) (node (node (node (lf 9740205152082650513412) (lf 14362001415) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154468903) (lf 1008923975818674262) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 8855473106447699329120) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 7674737338654227218470) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879587985) (lf 1144034160575987723) (lf 11879587985) (lf 11879587985)) (node (lf 12819259547) (lf 9150639002936354357302) (lf 12819259547) (lf 12819259547)) (node (lf 69825498701915) (lf 134702523695130) (lf 69825498701915) (lf 69825498701915)) (lf 3293455)) (node (node (lf 10671595675) (lf 1008923974744932438) (lf 10671595675) (lf 10671595675)) (node (lf 98531217821732469624815622) (lf 136355146301546) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497681093) (lf 999900281473581064) (lf 130307497681093) (lf 130307497681093)) (lf 3342673)) (node (node (lf 15235080355) (lf 1117012562409111592) (lf 15235080355) (lf 15235080355)) (node (lf 14027448519) (lf 1117019159478976588) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090855) (lf 6125039690877872898070) (lf 132507192090855) (lf 132507192090855)) (lf 3473791))))))
set_option maxRecDepth 524288 in
private def p32072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6e3d4879a8f231ea43c847898f521e223bcc7a90ef11da63d487688f7b1f543e147bb8faa1eea3bbc7d50eed1d9e3ea87668f631f543d846d78ff21b5a3dac7f90f791e763fc87b48eaf1d5c3e5477f8eae1dfa393c79d0e4d1c8e3e487228d9b1fcc366464d8fc219323ecc7df0c991b5e3ec864c80271b5c00946d18da2004a367c6cf00251b3636680129ef3019c7bc4f8d821a01947c64fed83563fb27a1c0971e853d0604b8f409e2301c478843cd81320f32058c093016102b604980ac8b0f199c2c3423580de08d21e7c099079d0f4e04c83d2847b01bc11e423980de08e211bc06f046d08ee037823a84bb025c12e438f80e20e3a0a9c06d02a502ae04980aa815f024c05745858cce16122c6c6670b19162633385888b17199c2c5447b8cd211ea043c06b010d1a8e33286a29e0b0254782418f812a063a1c8c07107210e4e0388392871b01c41c64f2786723c9a78ec04f1e393c060378f009fdb023408581789fd715b40194f9981ce3e627d7c1b500ce0b5c7d7439580e20e527f4c5310a663f9e22d84e69fcb17741384fe38c021b1a3aac79d0ea93f8637687158fe21c527efc10902790ece017801907660db27eec20b1e193f6e0f982169fb3051c0904fd7852e189a37ec06b009e021a05dc6fd01753f5608183ff01b13f4e081872988020362050c72901411c163e487049fa310cc3204fcf8eb61b8261ccc7318c6141461c422d845a02ea7bcc27f1ef13f363ae876d8fe61db27c9c097051603621e8c09907a1288615580d8943702ec7c9813e87ab02641ea4a15942a286c2fb8a20884f0e7c2134143836a02340a14fcb8a6e10aa7e4c4010a69000e16b80028287043416b81429f8f031415a4fc5806e02827c0c3e900c60cbc1ce837c8ef71dec21447018e0202ea18cc6af06311f6e031813e8efb1b943be46f78dee02ea3b0c7f50fb61932397c063048200ec03c47118dca1d02374c5390855003606080d30d5e17f431482b48007018c001879d0e5e08a400680051f01000e03186e90e22000a116c76104593f0e38687189f0f004c05d8f870d991cf63ce873c9f830a443134fbf81ae110a3acc7e30eb13ef60fa82708ec71d5c3b147298e5202ea7ddc05504c63ee60fa82128df31be405d4f8981763e240bc4fb7852218e27dac0f505591c6e0f9871a9f67018c06e809d00f63ec637286f09f5f043409e4fad889e13ec2654fab89f631f27b9c06f1ee53ea6225846a849b023c12646f58e7a1e7437a4fa781ea099c1564fa58cda13fc3a847378faa1cda36dc6db0f113dce1468f72888b111429e4fa38ff61e563fa87949f4314f4222869c8fd31fac3f446ff8dfe02ea3c1c7f50f053e7e33b85050d693e761d886408fef1fe43fb8f649f37100c06c472b8fc61caa372c7e30dc93e6603382431f31050e03280bb1f26050a7ccc03900f11bbe3f986ee9f233c1c3d54f8f8af23dee3268f7b0f551ce63f987388ec33e4439547298dee1fc437646d5809601340d246cb8e521cbc36586d50dc21d847c746fb8df602ea7c7cf8f00f9000e03c800302793e5e04c83fd01b13e567c980ba8da71b4c05d470d8fc61c327c9c70d1f231f8c37d46d38da61bf27c7c00706f91c263f887088e370a6403782e104691c3e3e4871a862f0c5c15246d38da61c3c09e4f7d9efa1ca27c6c1b302793e2e3f887288e2f1fcc38b475b8fe21d6a7c4c7171f0f1fcc37c471d8e3a075a7c2c0eb1eef075405d8f770e393e0e06082ac8e5b1c3c3e4872c9f0304f403c8f7f8e123df63f886e09ef71fe43ec47bf8ff6086e3fa87be842b085400d821a9ef307b4114473f854a02ec39f8f778fe21bda7bac06f05323dce0f982348fa71ffc31786d98db21f4a7b8c01d1edf00c41094f1580a23c52784c66d1e113db630386c28ea3108479e46dd8dba1d420ffc1fd03fe198a7b5c7890d3a1b6e36d87ee8dbf1b7c3fb4f69829e0bd27b3c66f0d313d9633686b48e871fd43a146df8dbe1f9434e4f638cf60de42424f618cda1a727afc6790d691d2e3fc874a9ebb14ec3c187f50f413d6e09981a09eb3113c2654f57882618e27aac44b08d93d4e15d822505b11f763ee864c8f0b1fac3c24f518d021b0a7a7c7810f271fe43c94f4d81fe0ab27a5c64d0f2e1fac3ee4f49890a1e043c5c7f90f153d1e1838309058609727a2c5710cc51d163f587448ae300b401785709e87080c14b825c9e830a4c12e4f3f8d6218b43fb87f90f993cf634c8f3b8a7611163f487eb0f4510ee21d80c508893ce6224846a9e6f006401783689e6b07dc0fa830a9e670c1c185809703ea0a5412e4f1986723c62798c099080a0ce41ea43178e521fc439f42a784f60a9c18b873f0ea71fc43a94f2f80e20e3c347838c9e5b1f243874f2b819603440194f2983ee07e43314f2780e210141c64f258c7219041488f23881e0362790c1c50a593c7e06981e49e3b01ac07d80869e370a443124f19813210141e64f178a861aaa297c3ff00e20e94198838e8a5714bc06a852a9e2b01ac07e83b3010d3c4e0e28549080214c2788c3ff075a0e32787c3bd0b793c3634d85791e171f9c3d6c7f50f5910d61de84ce885b10b421a80d89e131a6c35987e51e0f1fe43fb4f05823e063a781c6730d39116622b845900653c060fd829304793bfe27d844f09913bf620d842117dd) (ReplayFast.packedGroup 6 0xa410b8272a2bf024c04b827104da178c8af51778f621d1a8bac093012a13d409981a4a2e7155c2bc51718132025428984e4a2df0ef42dc516d877a13228b5c099012a13b48b35169877a16fa8b3c45509cd459635481a2a2c71784138516184e6457e00b8029042d457622d851f09d140a604c80972051456e27f84ca9fcf026404a8fe6a2b300dc03d8fb10f91455e049809522ab13cc8a9c1df034545463e187fca29f180431e514d852607ec11b514b9efe04f28a4c28d228127be02b80ac93ab27bc4ec834b13a9451e10082030cc5451633182030615450e04782770dfd45060f982369f9b0fc419783811f9a0f0a89fc103088144f614281bd0df544ee33a86b2a27303fc89bc1c301b144d607f81c501b144ce2068392a263371c01f8dee8fef1fdc3f2512f8896132a896cf0b0d3544ae22d90a8919f155c2bd48c1a23a036404a830a916b230445a834f119d23061a88349118144a684385baa24f18bc892c6d90fd9448e7d184caa2431034360511f9f62027288ec097052a036288dc2431b71446614c82349437019450d511780ba00ca88ac56922271a443315111838e04640a9510f892244362058392a1cb10148724f95835a3e540a0510b8b764426187910784960c12882c79b10021e643de85eb0b72190c35842b785fe4092134c26901ea02b2157c2b701860aba881c551097a10fa880c40f1e3543fe78386b0a1fb15542bc50fb889211b287cc7ad0af13e3e2aa8f8ea1ef1e9c40050f58f0a1ff2879c6870d4543c622d84e2a1df17ac35950ed8cba1612875c295065143a62ec86aaa1cf03dc22050e586720e3a871c5e30d5543862bb90df8f5e1f0286ec5df0c810dc62ee86aa86cf0d9c00e8370a1b7015c86cc33306d1435e3bb83e2a1ab13fc29e50d38fce3d82868c7830f5a15dc323846aa19f11243c1846aa19b115423d50cb8cce1aaa864c1870349431e0a78693093142de85b85bca18b19742c3858500ba0cd41b450c389f23d92860c693029e0bca85fc257061516f62f585bca17b15842e750bb8caa1aaa85cc5630b0942de3da8770a16b1e0c28290b38f4214ea858c4ff099942be3f7869ca15b1f9c34e50ab89de42a60c384e2a14f15942b18032a14b115427050a38cb21382510c2a91441428632786aaa13f10e42a8509d8c1a036284dc1e103b6036284cc6210b8a1aaa84bc2570ba142560b581a0a12715842c3509184ae0c12847c7770f314236048808b2109422e048808f20f142262df8699210f1fa43e05085883a0f82841c6bd060d42067d6907f8f2e41f63f4869ca0f7100421c80d8a0f3155c2df50778896133a83ac68b0d9141ce00c8212a0e30cc41d3838ca02b075480a809ca0df015c055454982021522836c37d1f9e01f2394c1c502021ca2835c03f00ca037c04e87db20d31c2437650678cce085a832c5670b9d418e13d90618dfe417e3aa8314a0bb13cc0d3505b809602aa82cc2910c6a415e2018620a0ab147422d84e0a0a7136c78250518d161b0a827c1b905ae04f2826c45b09d6143c270424f84fe07b4127504b81c6010c80350118bb64042824c54b0d553fae01d807c9dd315bc7f54ee79dd20fb41fb8ee69dd33bcc1f58ee8a08f19a4355504581260692821c4f50d550cf614782b286770cf419d86629f13023c1408f888e5b0b5c7d7872d0451410619b8368a07f0ffc1c7503d8f861e5c264503b8c161b0281cc44b099140de27d81d6a06b07a439790339efa08a2818c40b072940be34585170d891c76384871ca05b15842c2502b8bb240a630085d2a04f035c21e45498a920792812c32920470af418547178e2e1c7c0ea50218bc209ca80fc28f03a23f4a791c1d11e45407631286232037159c2ea501986560dea80bc60301b14056377871ea0270cdc1b6500b881e402a177c2ef05da198a791c29d1e4540462b085d4a01f1c0c378500d8bb21752805c6bf1fe1402601b80dd049d401e1ee809ea00b0dac801c031042d40061ff838c9fff04fc79686d09ffb0ffc21e4ffb8b061aaa7fcc33106d13fde018836a84d709ac3554ff58cca1aaa7f9c6f70e391dee37b877a9fe30a743124fef9e6a084a7e1c13f1f8605ea7efc3310729086679482189fab1034198838e9f8b1a2c3604fb38bba09ba3fcc6bf053a0ca23fac7910c991c563c984c882f31bb438a81788fd702743f586f08fe703dc05646f586620db2127c09d0dea093a0cdc19b0d550cde19b83350cc509ae02a826b01591fc634585170d811fae37280788fc71e9c29d47e1820210f23efc44b069211aa006c3fb0019028604580a0845b019c11646cb80d21b2a213c0e9084d1ba61f686e882870a140a147dd81163eca3edc1ad1fbd1f560388fd48f9706b43ed47c981163f1203ec06300f901e6031807880ff018c03f407b80c601ea040c063010105e604681788453019c114417b811a05ea1bfc06906fd0df6034837c813b022c04e43c181220f021bdc06906f50e060348380845f019c117422b80ce08aa09fc065027d05060328140827b019409e43bf81220efa04fc08b013d1f1e20e83de849f023c12743c381220f0a3e1c7eb0fb91ee63f587b88f1f1fac3c7474f8fd61d3a3d7c7eb0f5d1dce3fa87728d9f1f8c36747258fc61c92381c7e30e051bde3f886f68f531fc43e3476b8fe21daa3d3c7a90f4d)) (q (ReplayFast.packedGroup 6 0x1b6c34f4d6f80e201b432e865709311d5e3ab83a09a9f353c6afc3971abe23bc6b74d4f80e201ac6c184791a9e37ac1ce8dec9b070e5c0f84d6f91921aaa6afc3971ab7009400a847706d13546330890f8cb61262484c6710d3923e636d846a91df034405f91ed087d238e12090348fef1fdc7b048df802a1fcc46ac5e10d55232601280150cd2199c1b6482d830e3f82405c8b511920d2c46f41f1804a00541b441ef83e207bc36b48098d321b5c3f247f58abe161a3b4d1e31ad91d5e3b487ee80070a1400145ad80e237d22d4c5ad0cae16a2382c1ad1c3117f675b839b1d7d17ee1cd8eb288470e5c41642d580e2202c75f880b00e201b416a85fd1c210b56405816b00e237d42fd83970d42108c20c880b05aa130c2338071007204242fe91dd1b9a01bc0388e810072033c09487050dce1cbc7cc8e631f4e3a822fec5fb072e1a84210841902d6130c06880cd0a5a1154276847b004a00542fe836a8e031a7c37cc6db1e7117f633386ab0bbe23522fdc2d510161064211816b08fa01c4037806d002a008c7418e131bea05c40848e490f961c2c79686ef0dce1cbc7cc8e651d46084c13387c91b9d114633686b0877f0b5c1428f9485ab108420c880b00d601c46c5880900de35a40368d55082a108c06880cd00c200940b581711aa2357c08481ad11c611f42968533098a1ab447786d30df21c0416a82d70eda1d5c6c186bf1b1e17ec2fe85b10ab21fd422883bf079e3622477c06f00e201ac6b48287050a363c35f8d8291c701ac038806d1aaa06b4084806f1ad203440668a1b050e09fc1428d8f1ade360c35f8531098a0c047e18d5a90171a8421091f1121e1a7c3f38783073a1054211806b10c23604728816b1aa60424471806b00de0e746b68e51101603440668071094205c44778533105e0de40d6890923d61a242d6828523dd238e1cc8415083210841cb86a10986238c23e846b23d2112c47c51f187320e741cb806b004a00546c3836900d60e741cc8d8708ee0e5c8f68ccf0d5547be35f8d84a3db009400a85df06d547a61ce806b02d6354c728886123d205c441751e9835a13140848fc3027e357438584dd0eda47a46c851df8d12477a8f5c6ad00d601bc6b680610da61c0416b87571b0a17f435f8d96a3d30cbc1df51e789da1aaa8eec09f201f403c0944d7990ca35e2836c06b1b013bee008800520d93946036806b1aad20be0358d608d431a8477d8861105e39448f384ad05f2223c429881d1102108445291df113608948ee51e78d423bec43080d1019a12b429950ff8d021a8a77dc4c110d13946351882f1d9523c62ef858491d715542bb4865873a0e7c757486180e201ac777885f873a3652418c2bb10612176105889490b739441228e709063155487e867d1ef520be06880cd0d0a1a04299482d81a202fc21e48219d0e3bbc2c88efa8d4320b4038806f098212e4256882f0d420be4410883110b6226c2d6885d0bce23c4474867923c9217633f807100de16b42f388b123ca223a42dc07100de217c42e886510c219dc2d6853b0bce43fc3cf48318b1e20c442d482f895a12e426090f3230623ac417886091d720b48c180cd01a212b429984c123ce226c434867d06f20334068853300de23c447488eb0a761e7c78386b10b223a1a8f3c0711d791f8e3f186b4a3cb1ac43f1c7e31001478e11f8d74a3c313bc0c381a0a3bf01c403786070b5947568ea8d609cff097c15648e189de1aaa461c06f00d6364c74282411cd122fe1128e7e905b1a0435184ad0972130434080d1017e01c403782f9105a216c2d6860708863a1242dc06f00d6216c461890111c223ac43084490cfe14ec3d087a30f061e3c2358485073635b242dc88123ba22fc45b885b0a754776038806f06f23a0a42dc4490f461e3c7b1886890b3178c2c6482d904220b444d8831844a20be42c885f10ba476442d482d81a202fc038806f00d6005401185ad104e181c10b84431cd220ae1208d92904f01c403791da904301c4037882d1056208441384490a761e843d187830f1e3ce47b1834f106220bc8edc55f0b551fd633d87f51ec547662248f63200f14ec3c5879e8b9b172c2e685a48d971b2c1154fe1857a0c1a0dbc0e3036e131c8038fe1239d1dbe143822a86ab0fa41eb83bf06aa1d643b751d7881a0e3a8eace3f048638ea8e9c6110ace16928e8c3330799473e085817aa39b1a3436151cb83fe08d218cc1bd05120c628e4c3410cc5471e146826103f609727e1c1b3021a3f0a8e2c0f1010d470e33191c18812171c1a083cea37f1ef43cc51bd8fce1eb42bb51bb8c0e46e634486c0a36f1a4c33151b58c920b3a8d9c34f2363155c2bb51af89e615428d6c34b0aed46ae0e1911ca34f13fc8d386470c8a46a62dc87bf0d61469e27f9105233146961a790d0a347191c234857aa3431aa40d181a100a602b28cfc55f0b0946762aa857707be466e3bc87b2a1b3161c2c2805d21b143862ab90e10b71466627f84c8a32f155c3d587b50b7146562f485590b71464e1ad83630065406e04c80972035464614f862ea31f081c2bc518d8f5e1f428c5c2251cf13db63448f6ca31313bc0d15187883618b28c2c099012a13bc27251838d061a8a814c5d9205146061a8917f8c9a45f63c4846aa2f70ef477f51798bce1aca8b8c4eb22e100a60498017012e) (ReplayFast.packedGroup 6 0x2446ea480da02a23ec406884a90370f441e78455066611ea406c5df202a209447d88170d52022c047880d10360234045882f1b62035c204840504ba00c410183d3030e138c6ce8dab1b46196441f4db187a20f3c19f90a8901b4054406481b842a206c6d851bd803600748a1c25d01ae0f3a749c6a90d821b1c32c830109c51b2e2c886ca902f205c749883aa1e3061c2724e938122023c1328e92902f405441290f1018a0f441e7801d102e239448380b0902f17840538816a1e323ec05780ad003600741e983cf01ae0974483c6a91087061c27186610615206e40d820b108523ee2f088a691cb030c062825d108f00c41e74825a02a13e44124841881e0a5c06c483f8b2216bc44e4825908e2094406c8170bc22032412c8250d520234048808b11ca212c2ef884321161f143bc879b07c613341a28351108241b441f48e5904a1aa404680910116178c2f0890721161f143bc879b07c613341a2835111f62394836c455121704cc23d484792161784423505d883a14ea80ad0150bba20ea80ad015114523b604888ed1dfe23da81ac65b0609405680a85e31075405641280910116023c80a85bf0f8a1de484683e307c2106c44b90351121416e0c388cca06b0d4443584af10f540562ab889691a31a8c2d385a505320b84205849120e2162441ec1f30469209641285e310792096468883d0bba234c84585570f821ebc7e1882485e30af41784fc3841615e27ccc6711f0f41fc77f47d78ef21f5a7bfc6430b7d3d06146823a8e6b1eb439a4efb805a006410b4ea185be08e2740c1f3047139961e690109cc7197c2d54e558ac2176c2c34003835a000a728c631224a1a7a70cc0e70d9538467bf807a86ff0cac1bf4e0f88120a5c2e586208d973bec3654dcd881e074435f85309b6b147c8784d8f80b204e26c1cec51d9a16dc7464d5f86a2233a6adc67b0ce219dc6534d4f873a2012679cbc3178e17a45e64bc38be217ac5e149d38d22157c2d2490381f60ad2480c30b04be3cca477c351069e274a3f5c0370fd523a62be918d0c5d03c6078905a919b115427148c981c60fbc05048c38ad600ca0f8c66d03e12186198900090b7172c1e7482f83f63d023f5c0dd0fd50d1e42d8243068d206620384dd0a61202e489820b12611dbe15685e105691d3e27988d48e3f0734194461f83e608f230ec61d01ae187a383c25704dd0dde2f886b30ffa1d3c3dc82d90c92165216ac66f0aaa46f434d40238b221dba00ac2d5002a008c1bb8397073a01b406880bf087a385216ac01500460e5c16a837707361c1c2a5806d0d5623bc707470780da23246794377802a394216ac0151ca2008c00a806d073a3852135c6530c9e12620f8c6df0d6100561cb8377002a12cc0f8401586ee00542508d82802b09ac38f8171002a20ba135c023002a0ddc13580d1019a0b54474837909022404383841b120621848ef85328e0f00541bb826b05aa2332135c39704d61c1a39ec4c50a591c1e0358d928b5b13740c744898426162a1bbc01506ee0e5c06880bf087a152c25984890d5601ac6c78d86891301ac333880b1989108e0758d7486ef00546e64375849a1cf48a1421f81be405200ac015043e008c1cd871f02e2357c7234015843e008c1cd85ad072e108c0728025002a14dc2a284b306d206b4084871d102a3b8a135c8c90e0d088639081d6843f008c1ce85ad0e3e05c40378d4f1ab6087c7428221073a0e6c01c8109072e3b844618e6903d21222110c39707360e7440c80bf04d5087e1ce8ddb073a01bc742808b01ca00e40308e1100f2087c6da870a843f06b4072803902121f6c3e58221043e0dd41bb8f869c23039401c911e9b6b1bbc04e4d5b873a392a6a7c3971ab6008c1ce8d2187363b8246fc44b11f120664648d3a8e4f090c742471f80d61c7c6c0470791de034405f843d1bd61aaa244c025002a0dac24485730e0e1c9c106471f80460e741cb80d1017e3b2438f854f087920560dd8481027d008e03880231d7d204e23b86aa8913009400a848906d1008e0b88022900b3b6c1cf8eec8047008c0388e488913119c094402380460b546a7839f0b5a039401c839700e2009400a8489021206b40eb87210e0604a423383691db50b5629b82d48047008c0388eec8f2312143c890ae8e3f16b4091806d00d605d2011c023035a122603680711c25008e1cb80d1017e008c21e434784823952011cd4f1c221c841a386e500e20e5c03780231a421222011c0e5072e1cbc01184898a96237a011c071002a008c8338d12868f353c2d680390e3e1bbc209812300e201bc030905d100a12cc25384bf1026205440c84490ce21a643f687e50ece1e2c1d0848906920d1c084809f0d9a07bc6da4e118a6e353c07281d685ab14e416a409f81be027a6f9c69305ed37b601f81288e331c0c38c4deb804a00542788368836f011c0db4d4f80d601c46c645ad8b5a37ac0358d4e9bd716b48364dcd80e201ac6c68d870732364a46fc0d1017e237c21f4d8f872e034405f843f0bbe202e1cb880a9a9f05ac6a945fda24a18b22d6cd8f0bfa05ac2d645fd9a9e01c42fe4d8f8736353c03885fd02d637ca6a7c39701a202fc01280151a9e0da423c8d8f073a37e4259843c9b1f01ac1cb8025002a0da423c8d529a9f353c2d64d8b83d208a26a7c16b1a9d36262f885928db7))) (q (q (ReplayFast.packedGroup 6 0x4ec94c86a90d4a4a7c8e149078d52241c6d884091d25470e2f08a49237617849508a372386290a950c5df0bc2290294fc681217a481436083cf23820cfc27182ff0cc54a761259078a53304ec2f092990276178449149af841626ba94dc5050d614a663548201120d4a4e1bc9292a52f062c19184e30cb21b12949d2930d394a563ce87e4a5271fb43dd8592a5231554947c66f1e194a3615d867d0dad3ede7db86409f833f04320528b8cbe3cca26fc4df0cc54a1e41782f0a50b0a5c18252818d021b02101d19b236104ee09d82031246210e2778842a3930cfc8e4527f8fea16a431f89d31ee549c6244920f879e46f62049284891300c400e84888b6b035c06285b4926b15642fb85b89263040c1564927886618e226ac7af0aed080626a91bd102e20bc04c8db1030e068c06b80d5078a3cac27181a51e8e080432c815502c60bd419442038276080c93289289017068c0b281a4840704ec26a820304960eec932893524ca24c483c87c10f5e249c4058d5ea287102406c4e8b89d63fd22dac2ad23e51356016802f2285080e8de8203006212261a083330911080e1e782031e55071e02a80aa8277026493284d51d1604ec7fa84d706120c2c32f82c3057a071c2da9205079e009451080d9251a09c22dace8b0651071e06080d5079e007419980ab04e6161410b413b827649944a5413ba4ca255c932813b24ea46ec1dd895b12aa24e42ac866f05761a743f3821b0ec216e422485e71f8a253209dc13b24ca255a09dc13b24ca25744ad894912a249f4333928112a504ee932895709aa49949438e8b251649a44ae895b122a19b434e87e51e0e1d2c938893905f60aec2da894d038e0ca4182865b05860b1424c927f0276483c4aa4e8b8186035c15483cf04e2007405545b59e0e19b422485050dae11442da8e8aa51b03dc320528b8cc2137c185527192b619b415e830b060a137c1878f9f0d6625342fb927112a94a1e932895724ca256c9329286a51303dc0554f578bce3d5a943c95312ba2524940c55706a215dc7858f60a4ef19c45a752718d22053c24c5089a1a2434a26ad26524e213544ab895b2376092c1dd9088a4e349c4129928124ee097c2c3834123820f3c942c3fd0c714a0e04c91930b0a16341a0821100654a0693f87f5005e097c8f983cea11325542ac866f211149fe2af85870b0a08441998f2b079d49f627586aaa3e70ff48f9527b88c60634271505b8832416a93cc3fd079d49de320863b07fa3f5a8e1c35105a913563328681217a3fd436082fd09aa470a93ac31f24e71a343625271a4ca252c12592650776255c4a9894920f21f043d78d5f04162452937c3511e7149b634785a4a4d70af488a5269867210141e752678cc20c1a932c4ef23c7061c8f15263860a197c2c25035831e4092487d0350d89071e0e381c9039a243c18541c7860a0c2432d81c70931498615e831d0609497e185925d860a07240c7525b8d16198a92cc50d0991495e06a8328a4ab141461a4869802a21a2859c7952165494e15d82cea4930094924524d88964932928c17720ed493e0ec80d8a49b1a743f387830f2a11b483b812302ee0692925c6430d31492606883d4a47b0c7c91e52478202068a922d20b09fe490e3cd88010d614906510863ca47f15643378808a47b1a34364523b8d12157c2d752398f121eca91bc6890b5d48d61ea9233868248b2101c20303ea161a8ced19d0ff948c61a28584a45f071c08c818ea45b0ccc2c2522b8c9611b2914c3450b15489e0808442a44b1f9c34f5223a10e4652910c30f02ee0c1a90fc55f1d3548760bb830f0f860ae4183521b843648663e7862ca42f19d42f886b0a42b155c7e15213841643f2613d0fd0c5e08fc2ca40838106017a610cc21184d484608182b49d371a0c2d24c218be2308271ece991c7a14e474d4bc58bd617dc5e2520f844a0b72906c5eb0bee31fa611c5eb0bee308a905c44b233141fe22591990cda41fa904c033058a481e22f8662a40b1a0481d5203829212627a7c44b1e9e41da900c44b23323d3e7a7846aa143428481d4c438a1a310a8ffd0d10fcd1dee077877aa3fb13fc3fb51fb96ea2b048c589caa3f30bec0ba51f7803a085a8fac79320ed47ce204863ca3e33dac23851ef8bd230928f6c3790b2517062ac85f70b8147ae2f581f0a3d31e3c2424bc9869e3ce25e1cbc3179142be3c48671215d478e27186530d5547762f58f088dbf1b7c7cf51c58f7a1ffc35951a78422162a8cec7e91ec144f63e187c0a27317c489d4f9580ca3e52843d0871ecd44ae3368f0ca1e3021c0ba50bd8d021b12854c1130271424e14b86229f1306d47c4485b8812216a6c4c6751b110d561968354a0b70d2c8ce505380ce44f2396c2850e59405607f81e49a9f104c6a747078bba1c1a6f6c10b1bd93d0e2f591a69d430a3c89c4281807e0272126c28104991ba607686e88fbb00dc3ee4dd589de43c26d5c4ed20b536760fe8ea09033072c40c45ad839616b204fc03f013d1fe60e887f891f713bc8954549838a1522472c5df21251f6e03287da8f9303743e4484b8bb642f2025c04b238920fe0e59052904b17247a140b18bc2176440b80b1018a02bc0568907003a0f4a058c5e10bb2205c1e883cf120e0074058481791ca46f4056480da02a20342ec85dd1095203640b880d0116) (ReplayFast.packedGroup 6 0xac60e181a082b30a2c07a82b0817f13d452a890b017e11546d581870a462abc27340bf92160d941ae84f514aa432c33381590d021aac2bf84730cc611e424f8a85058a411405f8f2b25de3c845459280a5e70c1c184809725cd4bc604a809706112a2e06788270c41056627a8a55121604cc2508a3f1492432c545831f0d1a056436252efa5ce00cc0c18f30a50f03142964159857a4b040ac817f034e14b406289ee82b30c7c34692eb060a056494340bfa08a069c0d089ef030602fc01952e785860b140195045812a4112836c5650409242e27a906d1215451e34e8f878ce619c455b490b89ea3e1c4854a8b95162ae45598ab715862b0420e92e69f0f13d452a90cb08a6451c51f84b7097229249778a8b8ce629147c38a8b14794bbe5588ab915662adc5618ac108424b9e1de91e4a28f199c15e831f0d1a4b04182817f25de09749739146a5df0c7c15e830525d6035c14b923d092a14b2976c2970d854bae15e831f0d1a428417b52e9881e1b0a973c6610cb20c7c182882f259f0bdc0b082f0904b0c14412866294ab295422a84f5030e139c6d5840722d64b442508532955f0ccc1e74a918bd6114252aca55094214aa542c667058615943314a6d877a3d0a52aca55147e2aac9698aaf152229b420e83bd23ca128454251e589f642cc77f510b883a10645d84a8d8cee479252bc5590bee442c89d4a55947a295451f92cf25a6291452b8f4315170ef451b4a5789fe29a455683bd096a4b9a52ad2cf147e4b4c3368a5515162a3453085eb083a17f434e4a558cda13fc52a8a571e861d441de84b71499295e53483bd14d213fc9748ef3083212dc52b52e9896e10ea973ca5708764b9620c8ef294ab12dc52a52e38be23cfa970c50516814b7e2ef8ff4a5bb05dc21a528b8b0a4a2c2c652db8a1a1142893d1271ec14b662f8862ca5af16ac2d392d5881a0e32969c4f52197177c86552cf81324b3c20388190a624b4606981d11e8d4b3e6d584f507a60cfc199890aa59b14140f852cb889e143488284c8a593143435852c79e52084a92cc44f24b14b1609192c383a60682960c2bd063e0c1a95fc24b257b0af418f8304a57313bc10088429b130de46c4528386660f4a553c4850f1e1e5a52acaa715563e9452a40b1a5060f4c199833f0b6a02c49528956a56f08441078032a4ab13fc92a45b5816212e494183d306660cfc05892a50b69324e2ac8c928b6b16d44ad49ad841626b2954c50d09fe3122952c4f51215428641783049e630c2c183829504b916d694180b107a216d4259903b0d1619ac1dd8f3109ea42842f08f878d3a1f9c3ca8a3f147a3bfc51d4f31877625444a78f87129916d605884b325060f4c1a0833f07a2102406a80d71e6202c433483bb256e155c95492b90cda16d48568557006219a410d907904964a943ca87ad164a2d548d68eff162212745a352b9a57219ac3398663057a2b1a95ccfdd13a14ade94183d3016219a495b84f511aa4ae295dc4190a7539d673a82431af94ae62448a40a56f0f4420483fd1e620eec4a8895312ba253c2ef927f09fe0f544aa52a98aae2da433692a8a56b0c3c18452b38a1a3102958c65f06094abe1a58a9ca55b177c8cf52938ab24a4a955c68f0cc54a0e94180b11b56248a954cfdd13894a9e15e831b06094a0e05886690bc2479a938c4ed08aa493602e805908f5492627f87970ffa42c4910d2211ec912262ef8488a10f17dc49a87bf227529be2ef86388b83199415e86870cc504ee2278a6e816304ec05890d307a210242e08a388edf1dbc31f4f3b9e763d8281ac2bd06192a7689691b08b6b421c49a43d5926a1efc95040b1827616d405886670bbe0f5435583d107a6035481d91f3005e0d04199865b0b16097c81a8a9ca40b45f48d851c3869e46cc8bed17d0f6540d6279818f06152a962248c3c87ab177c1ea4a9d8b6a04ec54e920507a12a762ef85b5027649241e883d324e240ec018802f0d164a0c2614a958416268a058c5b502760eec1e883d301ae035481d9205006200bc32d866b206a1aa42f080b104ba0c2c0bb818f152a2a743f3869914d62a3c551c3511e9d2a763ca907714792a5654f924d1511299e0cb82728b83178431c45b5827640d435485e10b6a0f441fe855101ae0f4c018825d005e03540ef8e928b6b40d42f0813b07a20f4c2ef834108123cc41dd85c11d3616d454e8a67152a2a8c82d84c114a916d609d903507a60d041e884091e62170474d85e101ae00c412e83bb154a28f42da8a42954b17842ef83d306820f442048f311d360eec55084c11549170609d90350bc20eec2e08aab23862a2a2e0c13b206a17841e8840907a6035c52580d50d4a00c412e8341067e3cc42e092a5a4d60ca4182865b254708d42d74f578d623d5c29d51c3952a41fc5544aa59536296c552905b14d916d622585590bee19d449a85b50f821fec3e191c30d65434e1fe83d09527077c8d745c1877617045ad92a316cd17061dd92a516a219b454990d30b6b1564225879504361d8483b85b50b814a9683f8a3ca547482c27f879b10022de4950c5f70cea1ac2404c2bb10114a7e1a890d0a3870c3c15c83048b6b092c8e143d5891216d41ea52998c9e19442d25035827640d28e1c177237b0ae41855035a37a0f42749c18f206a0c2209dc13b1d264a64483894a9d27)) (q (ReplayFast.packedGroup 6 0x132a9b9c783102d467613d80ef0e7d45162248808908f46747cf46df8dbe28f40c3845b11f613bc79884e70a3a211a36fd145147a05540c38307061e19b436f8a3aa28b2aac51e8187060e19a422a8dab26b21af48a24f7f8ce219cc56e4aab82aa3dfc55589af1e154dc61dd84c8a6df0aec33c87c2815b13bc0c38f7f0cc20af49ac90ab09ce3f9c28e852120fa030c1e7801d01e602b40b281a2a6db11742b492aaa6d713fc8ad8fa31ebd1efe2f592c50f7e16ea975c30105ed3dfe05f92eb25fa28e40aa8f7f26d3291451e8a250aae112c40453678c0e46ec31d901f0c713c2e785869e86eb13e42f386c884ef09dc1ba48098ce620229b1c24b0bce16ea975d36714724d8c0aa50a1863e1a34975816121414d8e51d8a450ce24d8c9b2c2cd26c94d9e51c8155030e4b0451d8a45144a19c42248557101105560aa8a48a6cb1a64785cf0b22e523e61a888f8a6c71a743f3878321f611b42258b40a6c34d04467464d8cfe0aec326535fa472233a38ac7150f5545f61a8844922fa357a9adc3870b51428615e90a105e14d3e33b844f0a1a448c35a531da17a4d3c29641638d0206940b181a282ab055451f520da41a4c7464553458bd6471238bcfed035603b438b5323857619fc3e14f4b857619fc7a58efea53b1eb48b94f919f2245ca89ed2d10f7e1ada516d13d25a10556991935b02aa28b4254929d26894d7617c86a2945b292c27f8a37147629141de8eff0f2a1e84516853b096a106451a535b82aa28f261dc4ff0a0a30ea970c4ff25c147168e292d18aae16ea0aad323095a13bc0c393590cb21984798830b003620bc079820125a214cc87580c505f202b417a8155034545168a28f30840313bc0c3820109c94d6627781872156139c96892f6a6af0d3c7d45355a31a18c29a9c5590cfa17a49a8c2250b294d3e7a8840f21794d36203852ca69741dc9a4d1bf0b714d1e0188464817f02fc5205323a6464d128b3c4f5030e459a9a2c4b914714d0e1de83dea647130494e932314794a765228a37262628d27a7c3bd06a23ea47a7878702ee1ef494e830aa6831e4c3d5533f86760e5299ec3511f524cee91c857ca40b0d44902533988360f7a86bd0d70f314cde14d91caa66b161402e8212a667031429950818ce24202998c0d5087923462af88d0a65f179c27c9280a65b117492d50b588ba0e0c1a148178f421fec40b47cd8c5e1f3c85a87cca657101c1e8532988ba198a993c5eb224d4c961dd9076a4a30eec92850b584363c1c52b4f5da16a3ce27abc3490832289e7ae8fa8902f19dc2828f56817f289c40b80bf264713bc0c3909521fd4c1e20e841916292e6e20e8419173502fe5138a3f017e28b295cc0f32517015c0d24a2d9472291451e8a3708960ef451684c11469205e51380bf264613bc0c392b909f24b44350930721d6198432d84e701324a2c40b81710d454c1e0c38a2709de4ae415e86871e624c1c00d881701e6058e0b186a2a64728fc05f8a4b1472291451e84ff146e0ef49058f4307aa1e5c5238a430f0a4ab41a28fa8a643464c2c24f6f9ede0da298fc2e106094c661de9194a1d70c2c8758306a12b05c484a52f98f3a1f32945d2f925164c6298ec5e91905205e96881a32342024c06180c51e8e409440b8fe8a58b17ac33c86b0944f289c524507d86523d1a7b2c4ef219536d620383ce944f289c0c384ef017e3d946da90cb147e28e451b8a4714761074338869d20fa1f9c3d187830a7e4b1487d531b86923ce27b2ca27030e13bc95c84f926364c7451f931f061e292c7b28801146e291c3d3905ca63f061c9688309012e3d1c06b84ab0a654c7697c85df11e24c1c1b1835b0cc20b0c1628f2b079e139a98dc0bf144e4ae427c8a3f2636292c3368a350ea2291a95cc18709de4ae4272531b830e4be427785df2633436486284e6a62b1fb43dd8594a60713e429d52c382ee4b0a945d30725160b0c1629192944f289c524526da4da4bfe14d82349eff053c9754a27947a289c97f8a3f26063dfc51b93150f2e41f43398a24a62b29141de8eff095628ea7bfc44b25824af40bb824b148a28dc1de84350f2e1e6483e87bd1efd16262af8588a60b0e1c93651bd849646f27b5c5df0fe92a3e32d86c294b3177c2c64a27a60a4bfc7b58a27151e2aa45358a592627112c98a4a2d869210649894a27944e29845168a510ce60d2420c869d0fce1fbc3b987830f4e0f94238853b0a7e4c5e01f8a318362087a513ca37144e19cc34e87e70f063ea41a48a34944f112c5138a31262b0d2420c83bd262711ac1ef87770f0d3dae54c8a6314a628bc54383490ce63dac7d45311a11e0f7a982d305149103ce0d081a501e602b26f9c14f1be54c3e2258434a61b1074985c5eb0c594c2600d803106d14c1698292c102ee4bfc5228a37146a28f41de83491e9d4c1e97c8f330b0d444e333855f22254c1697f9303949628fc5228a37147a4c061de907ea2b7112c8ad52ff817e28e297ec51f11f544a6894869a95b319cc3378ad8a5f70b0c18243778cf20dda97cc65f0aca3cc2968c0c725a14bde2038532803f025400f92f2a5eb4b9c18252ef871a16a2557c407155d4b2e1de91e988324792859cfad09f642ca790c3d11517101c204928094ab15642f485ba921747a43d145fd883617f22bfc0cd0a6235ba23cc3bd2595) (q (ReplayFast.packedGroup 6 0x4fb202fc4f309864f8402f90b90422083c47884f309de197c2b18fd9280215fa8fdc03303064bca85cc05f14b13f6632f865d030604ac0a4405f89e6130c7ec833106664f849c8805f09e6033c2ef90b927ea097c78e914911be4fd48fd8d830c6a4e8285cc5df27723f662ef93e1019e0da41088273229a014402f8e791cb636046e382410fd5237e15e8f6880bf13bc46f93e127220bec9cb84f309de033c2ef88691fb242e402f52b78d264ca202fc2bd28024adc02f4fd99ec21fbc3d382bd030604ac0a38307033e048418781d308be3c24a0a93b680bf0af4a0082730b16094c8a6865d0cae017c019816d830605760958fd880bf0af4098805f02da0574975819ea72f199c9eb94129ab7356c9cb53d785f60af427984ef06620cdc349852b27ad5056970853ca8274f8427982fb019e177c1b48211026209cc8a684c3057a37cc0b894118602067aa07c1c321d5503658e83491611502e30285d0a8130de462e54078bbe4e6aa02c35d08ae11eaa01c5ff0ba1481e3479206a803025404b830aa7ff04c402f53fda79a18fa9f3c09927cd2066298881927f7074418353f9880214ca9ccc0bd01920ab20c2c185273146de22d91b6a5df4d8497753f79fd2139299ac0d726690a2e14582910ba14f869f090caa663030499853f5a7824f3431d53f3a79a4f029f7c30f1e114f3e2b0858727d24f3a7c1c0d31f054f8627784f3015a23949f093ef1f714fc67d48b50a7df15842ef93e8a7db177c2c35335818a0ab2839c65f03ee4cd262ac02d20e527de61e89f718a94fae3c990b0a7d301742c253e7866600ca9f2c33323e60f329efcc3127be32329f1c109027d4f862b085df0ba21754301848907993b9e1f98ee6a7bf32ac5e98c0b262631e29d5c33f0799436e9e382fa819f436c9d593910152029c2ef866727164ab404985850b1a197c2b1856504c6099c1858183019d3d3e330865f1e9d4eae2ef8667271602b42b0858b00aa084c9d58f34a6ef03049bb53c782c20bda9d8c299046d070614e862682fb05f40d081c102413bbe07a8eee91bf4ec446f40cf9e5600cc21e80cf278d15fe795857f00654f7681f91d70c7d05260a48120982313bc2318185182236d42734c1189de4e8c27183cf030a3caa552c907154a30429edc5df217106060c084e2a1b7177c333904321b5209e32d882725cd4f6609781830242056c0d053d58bfe212a86dc5df0cce4e2c9ea80ad21b6015c9e753d7866a4ebc17d53d580ae0da42ef86672716029c2b1858704ce4f069e08640a7a71a447c4d3cb0cc53bde01c807a8217042c7c44eefa79a18f242fceef10be3bda9e8c693240d4f3e2b085d51f72161a9e5c2bf27954f3606180c50c4d4f2e1608032a793100421e53c78c4e18fa9e2cd57090236329e1c29b046d4f0621e84030c754efe20c853ea77b141461e53bb86d24ee62b18586a76f2d8c2fb8b60a76b11ac7d4844918654ece6c08e9d048639e20ecc17d025607640cf4f579eae2d9a9d8cb19165a0d2459f4f698d263da29d7d0c709853d5e9d68f5691bf2e1c5bd8b3f16ba237c7b353ad96b613fc5b353ab832e1aaa9d4c4f31fe94e9e08a81170cc54e063369380a74b0714299524f83ba493a9aec68726b94e8e27784e0a7433afc6c08ec91b8e0e743ee4f5796562d6c59e8f57162d4e7e1bc8ebca73b13fc7ab4c81940e0894640539b8cce4e2a9ccc46309c54e5e3378c52971710848858b8aa72b029c138539382fe065c06c829104e14e462ee922d271f199c470522d84ae15842ee85d50ba2102491683cca71b17749c5c4f30d554e2623083cea70f17ac79f5369a70e43ba165c2cb08dd4d8634785a68b6b4cac2da535f8aae46b2079c0f3096602b296ec18709cd42869b08434a0fb030c06083289e9f0d0c9734a7786620e4252ec5570b7127de1de8be282ab11244fb40f3947203cc15e935f26d202b427986550d56198490c907c81e729140aa8a3901e63d3a515c28f065105569af8a2b214205549b44a2b94ee0554850935f015a28ac5384a4f863e3db2515c55714ba28ac1de8f030fce1eb43ca821b235a41e4527824b09460c2c09d92dca70f44249684f4f947a3d3c51b5385889611245a052ed86a24bb29afd385149141f615e8661015a13cc0c390ab09ce145404c907d0186077c8d052198a2642aa6d8c5e923d9080e1a5820307bd143e28788fa905f1eb490c4201a6be3ea2079c1871b6243ac05684f3030e3cc400d80f3061620bc01882010a220f3c0ab816b09ce196417a4db1815a13cc06a85151b6237529c2c4bf01594e0633b867915c5448e33b850d089e448c3585377818a14d29acc32302fe0c1a976c34f1721478e190860d0d8546fe22491808277112c09d49078896113c60746df86424bb41824155815a13cc2898dd5120e478a05fd1bf086902b605f8a4526b2128436f9359015a055415e9369147102b625080aca6b34d640aa85570dbe0af49bb8a3ca6b31b7c0568661030e4d64855852309de139c0999380a70716e48df84cca70313d440d537f8d1e198c461c56911854df60c38306a6f7112c555c50d24411b7e51f8a4502aa2aac36f53798cda488434e4aab8aae19b47ee89a28dbf2aac25086df02aa155c9bb8a4b258205dc8408a3aa6ef28ec227880914494dd622592218fce1f943ca8f072442) (ReplayFast.packedGroup 6 0xd948d354e384ae1c1c13980f50155538633390e2a9bf0c0c3314fc58a3e3f12a6ec3512361536e66794db1a8d3fc62048ff0a9970e741cf94cb1a81536e1ce8d40a9b307cca0e54d781d2039c69554d585f634da801c05d20060db28cdc3e5233615f2a69c26704295346333804f042e07d410a86a500963c7413854cf81ee0ff421f54cd859a4a427bdcf7b0aed532e69e805d0de953260f4822b84f208aaa63cfcf00fd53162aa928ca98703a4a0c540b8ca21a94a0554c18a4e40eaa5fc0bd019610f237ac6670cd21bd2a5ec0d50d4a100479254bb8caa5002a5cc3ad009552de2aa866f1fb94ee6353865301964ee429654b58d220bda9c1c3bd27053e467c890eea9671774a58c5670ba14d4633e9350a95b176430094ad0c7152be2ef8a6f295b527431d54aba8ce3d0431d54a99cf2383416b8eaca25315642f49128a94f159c30785d0a94b029c13a50438cd2410a868d0d12159528e129830a9fef006c7fb54a185320b848e553fb8bc609d29dec5e30b0d23467a888d125014ede9db8032a6ab103c9de5089a6aa15f272bc68b0a521b12729c34921113596207840720c935560e593fa8ed335543b48d649aab355412182411cad355672982451ce51c46031806500d2355203cc079048a1c42a4fc66923cd5276940901f1ea1526e27f8450a93319c427d8f3ca36713ac279818e8e2b112c2ab83510aee0ef438a512da25a46ca7a4cf3908923d22a4bc44f22d952562f585ba89bf137c18545ad8bba095c18483050cbe04742d685d48c47103c31154038ace500aa49c113022e138aa48c4f508f5523e2ff9064a91b1a9c0d046cb87f21b2aa45c0dd00f9522630e8621081e1b12a43c3ff0725521672d8e9d047e39e2892d1250c6101e601d8078a90700ec03d4623853a188a174c23b046e0ba40ff548189e2411a6facdf9073a37d2a3fcdfb090237d2a3ec4c5031d1c4638882a480f3091403c547b850a1bda430c3a510c151e601b807aa8ef023c0468d9ea8eb013c10b821328e7178c2c254718bba4ea27a7cf4f06090a4e49f891b044a264a0fdc1fb052608d2a37c40506720e52a36c103075a021aa35c2911f8e3c6aa34c3fb07de14eaa1dc5db28750b76032806705b917d6275851309c514262fa85090d61519e14d823aa8cb181c2d245698ad20e2c2d554638cba138c27383411b6945468a886b4a8c313bc7fa545f8d161b0428f945d880e0f32a2dc5eb105e45caa2cc41b0696515e316918d0aed51562b385a6a3e747cc30185cea33b0fb40de919ca8a71eec3ff54518eae1a62a27c3cb09c109de2f5866d0ab23d8478481f10fce1fb40de821b0f761b642c9806904ed513607783ed0e7d486e90d85b8a89701749f3544980da4bcc08c8032a88f164475f4e1984f23862a22c7ad0f0615f4166846ea887096412880aca8830cb402486d0a0d30fc4197837a813f027c83487daa87f0edc07e8545279150f62e59092a87715842e854358c0218ea933c6010ba1233627688cca1b71e0c3b24fa181ce01f2342c5f91f422204342888f116224243f28f070d2e01bc7cf830f05f60af486d4e7786be38462f1919e90a703943ed80391c211a1606880cd0a6639dc429888f12121f9478388b100de14143428f9e9cef01bc0368e76a107159c84b4fa1911e00544548fa10d4139de15e82f49c17061c93346859c1639da2fcc5f90d09418632d8659030e420c8554fa1898250b2342c88f11521a8434086851162141444045f98bf213e432c8fa1111e222427d94389f4342ac40745f9911e19ac030869d0fde1e9c7d082d10d221a34403889b11621fdc0f882890bf221c429d853d083e06bc8304fa1a872223c33588691f4212dc43c4fa18d2e1a743f3878300da01ac87d8fa1024650d2a1cc881286f12ac434543583a647e2a19c3bb0b9d50c646a80aca85f11242424e0b80da0b5c705542d91721414463542b86be23c2a14c4ff26e9509e3179125a24a1a6aa12c2bd2121508e125826ea843180442546f98df23d82613c5550ff61ff43ff87ad0f721b6461352d9a12e095c95842778be219bc8ca85590b764b6489383f30b2a07b413b50978bba425a13bc0ef04ed507e1af919ea83b16849e14ee789f23b9aa01c5d928054b7627792dc8503037c140418589de0612067c5e3019d0036144800c877f019c1df46d380ca1b4a831c1af20c5234634188d0a83706b49f15419873e00f403d5417a71602b29ddc4eb277550562b4838ca8271a04360829d21794fd63d6857ca7c31a2430d86c2a7b3177c9b38f6ca7af016c1b453d582023e6a9e8c25106114276305909ca77b0a4489a53bb8a2615427e0cfc10c714ee604a809909cd4ede9e593d085cb0b94331401f812a025c06380c9204a007a0a4d2e7006604ac0c1845f02914e862b1835d0b094e5e9dd858c9fb313bc7ec5393835e087a2cfc59f0cc54ca6225846ea5d70ff421e526b8d2216aa85cd2e721713e2634884591f1142e627a845927b200ca067c565041e161a02fd2d32196017c2af85df21b24f5495693e10fea08441b48331218a083c067866709e60094015926b217209c412882350b561a3c26150b98556097c7b985ab0b52196c304939312013f9e95493bd18cd3f667f38c110065017e2ef86670d5613cc27793e100be4e447ab93de80bf017c865457f8aca))))) (q (q (q (ReplayFast.packedGroup 6 0x193c332866905561784314803b1a1234fc0a681cf0c7201ec20686eb09321dfc7e584c29a7f0eb4039802f0032199c33485e11a1653d2684c3ad020e0aa4010802714420ecc21882ab0bc233d468486e10e12342c69f8815039e3512685c40d0c7134261d686d1829a520a218c0e901ca342c0b88d3287670084013864f0cca19a432987d51fa610bc218920309850eb61558019199e021c0108027055217841d686390766182406c81450352163c1cb81071a8e2f0467c82d1027a1c4c3b186d10b4235041f5837d06560ed469e46d18c9e195432994b505ea07240b3812087670aa4667802d0c9e195411b8bc1028e05cc17a43ad8032021c3338021004e00b4328864f0cd218d41d683b3085e169406c82370352051469e86671df6041c68d86510c9e16940248bc11a9633e46a08d2505a2019409e832b03d21644796889d0da1334e33282fb19811ba63338efb0dd200ec6ae46e981d201ec375877f1a920fb401780190cce19a4374842901560dbc66983dd1a11073e01080270caa194c79281cf039604826aec03919bd2f1e333866906cd2e968a6914904e52e3e32a86650cd2194c26193af297e407c860414d971e2e9432885e1029a018c1cd8d411a8e2f0431a82d11a6e05840b5817119f2339c68681090fb641ac7968cdd04c2099c2e88d271a3649a404781eb2882350a0a5c3ff092e052c1c6802b0fa905365d283970ca2193c32a85e11a8e333c5e0863529a2012c0a685a504e645340b9815f05e92f0633294d4829b2e941cb82ab05521784a68804b010e01341398017003a05325dec4a71ff9053602586510c9e351c66e8ce70c6a1f5481f9001029a169c67c81fb05a241ac0b78d0c974b2e3c1cf8b9f999e2e5e0b98d368deb34f402b86f4971f0e5c333866915d30d9c69e48b795ca13ec57448b58d061cce2ff9454801f003c1bd472b9cb639e41208d808df73d040fd940289630c2c0e48304828736fc88d8d4c802b52b42ec8665002a3c5c0a1448388d63c1c32286b088ff41cc10a42e981ee4f220a1c401095a050a117c2070e0d088629893f701b107be6f48d530486379a0a1d3310a6503366aa8532802b176400a85411fe900562ec8143205a005431c85ff0bce13e4a5684ad0a56527ca5685d903de033433a86b10ff61e0c5848b05161e49bc58340cd972e03345c78351177907be5cf8bc717562e4c5e0844906a2155423581798f0e1ec42bb41438bb218e43018fb70c8252b425f84b9095a14cc06088b706ce395473f9010819b2edc5d28bc7172e11249b9846a802b17643208221118e050c00a85d90c7217fc88780cd02f20e746ab40158bb218e41108deb0c063edc00a94ad039e125445a80d8828700542ec86390c0619042ff910f019a08846f58179073a52b40a18d851e4607446ce41438bb218e42ff910f019a05e41ce82210c823edc0a182d71ada0ba46c041438bb218e42ff910f019a05e41ce8d810bb2190431c85ff221e033400a86031f6e08846f5913502f20e746b081ad01da0fac034829f295a0ba46b68285028635740e584b101b2288407a8d4d1d16022c02d86fb1aa61c343ed4143850a01a404681430df60de423f84830e5608b411781e903de1ccc1244179802a176431c86031f6e19042ff82211bd644d46c98e4b01ca3b247198f251e4606a40e781cb1daa385471b8f6f1f1a3cb437381791bb63e9c734872f05d23a120bcc0e5006e05e404e4f6f85a20b5ca558e8482f304340bc4e338bb2190431c8603044252b40608d9d855612c4745805d1caa0d9a45ad377116a14ca110c5d90c7217fc88780cd04422014770839b1b2520161ce83991b0d08862ec86390bfe443c06681731d920e6475b40cd8bb218e42ff86031f6e190400a94ad1dda36746c688051bd644d425f84b9095a03342998e83039e07440e58e13044238ca258c4b1093e14ca745c3671ede39526f5c017005653948b5836c85d31994066847305d1088607481a91da23924086808d050a0b5c7d786d30e1a10541104d9d82e63afa463c0fb1177014404348b9897e12b429548b58bb218e43018641002a12c428a8a21116a22de8e085f8916b4f3c1b345f9a1b20d9a066d1491caa033411e801b00620db2066c6650d0e1a8c11b8d9d0036404a00ac0150bb222e42fc84a501a20334a568ff51bd613ac278902d0a6a22dc45a8ee2917317e425294ad1d16005446388b90a1a22ea745c5f90bb23a2a2fcd4ad0bf21a8427c888f00e201b400a88c7285a13fc24c845b117552b62ec90290c0252b4940863909f2151435043a5874a177c2af86070d1253f42d243a58abe181c34483a50b494aae22992aa805317840145503819202f40498097056a09c2a80c099012e4032a32c65d0cb25192a7fc41d0a7d4086049809720414d261de934909910e9605e92ad0bbe18e41d28ffca7ef032c0638099012a4fdaa7ec0cb0056181c3f8863908660e3280dc5dd203553ee32d865f0b4953e6049809722c5407680e85d2a2d7032c063916b0962127c2964e638cb6398aa7bc17321fd40d604b8095063e40d2811c097012a408aa7ac36f077153ce22d84e8a9e317847fa54ef889e0ef499187c10b7153b63388a9ca9d753a412992f4a9d300cc0c692f2a9cf15840178257058a425c808830b081206341e654e5812e026480851a78bc6) (ReplayFast.packedGroup 6 0xd7c3bf47a9889211ac1a2835115d61dfe2c285db0bc602b239dc6590cb61a24347873b0ef742ac96e8d5525ed1cee344873b18fa1dec7088a9a8e771a24634868f1896113c335873b0fca1a4457a82bb0dae1f9c3c1877f0c9e155c643837115351dee3448c690d1e312c227866b0e761f943488af505761b5c3f387830efe1eb43bd87d10eea0d147d48c170f96322c3ed8c7d0f5215f23edc34506be2eec5f8841b0c5a0f7c2f383bb0b66212c64347cb8d121a0c3e58c7d06be017a3e5c6890c9e155c8748c868f53082c504477f8d5213d45f88c171e720d141a8919f18f91dee3f4873b8d121a447818af48e73074429947318bba095c2ea472d9fce1ac2390c29d226d1c2e30e862508121752374c0c3046903a601e839f01d11b960fd8f7304e51b4e0ff82368d9b15842c5407f820601fa2d1c59b0b46198a2cfc5990b3d169636086570b9d10c61218fa080ff0a447cd40078e623e2c3b186e106fa001c03f442b83963f82214c40d07290eb60e6815285c70fa419683c085070a6c2068620849b18ac3bd422980d603ec06c41eb88061afc2a28532832708a47be808083030cdc88b40e981d201f20bdc0a7034d059e06c909d2076100431e414b9e062bea086c4ef030101ce2279348808b2cc458d9497165d0036039800d008a32dc0b88073198201160b9800d02de341a006c00d00430b445e0400d83a601cc0b3814b172e334c659800d02ea32c4170906b0fb6330c657870b04c2099c39c8cbd03d632e2006c073172e052c65980451996334c0b3806f001a193c32a82ab055217840b582f3004205ec5d28237021a00c41f3838f09560e520bdc233085100863278655029601cc5cb8cd302d60bcc65980451996059c037800d0556331c1f5810d02ce01cc5cb8cd30bc22e94022806f004104360d680ed0cd2024c130817b032632f465a808f021a3e34369870d05061c8466881d71e4614e466640218c72182418e8020829701cc0af82e2808b059c03986510c9e0aa431a80450296169411d815f05ce33020a5c49707560eb40a58cd2808b059c03982a9008a0934215946d199d10ae3278655003608d41798173199d0936039824d0756007480082ab17790936a368cd305c23302022c63502ce01cc328864f0caa0aac15485e10b4a45245d2914d046e08ec00d81e7008a0bcc12684bd010e333a022c17302d632cc6638711197232f46588045011e04243ed870b0d9a0cac1978cc5027a3322126c06f05c22e3c1db8cc083d707ac12643ad9e220074a36417d8cce3f6a0b3c07302ce32ec0b98d1c82cf01cc0b3817d05c70584660417d82be059e0398ccf02ce05cc039864f0caa0bd46698cd919de41ac0b48ce482cf074c327865502fa0b8c32a80730c9e19942f082fb05ee059c31c94b9199d059e0398071081a00840e48ccf02ce5234078417d84c201cc0be8635075a333c6938cf91a8e35040b3808f04fe06b407683eb029a339a1d6c64f0caa0b8e17a8bc082fb01cc2f08639199e0edc025414d82121b4a039c42b01ca34dc33282fb02fa0b8c17082d1075a0984039800d029a520c37087091f1610c41208f791a4d10c63348ceb0fb63e346708cfd032605ea215cd370cca0bec0be82e10dd20b441d6826100e600ec6828d0304823de47c586e1085505f63748d0d02fa199469b82fb02c205ac37482d1075a0984039803b19da338c68284310fb505f60728d3900e607ac01d824d0e761b940be46e982e234da368c519207510ae0a6807e876706b40a043ad829a06620e7c0dd22b101ce0a6807303331f7466e417b80a604e209ec0570cce19a409e414580ba0dba09fc05b027104f6199836e80e7099c68d40218cce0aac2f08a211f26024c8b0400d804205ac0064021801a0eb400c82ab0042039406e8d0719b206640554021801a044467783ad0cce3bec68780730042009c51081651a0e0f9c083802f0032199433482a90c520ecc6998d3f06da34c4368839f0dc21bac384877f0f9610ac23e8537098501ce06a800d0222044c67f86671df6343c1d6802d055201cc0e88d35075a008401382a9005a003408886671df6343c0898cff00e63a8468380e519de041c36886e703663cb43878723027e40dc0bd407399de193c32a82f31a5e08d468e824103d21cb2006c3ad00e6199c77d81070caa199432981cf0352051409081bf02ea0bec168800d19be33a46808039027a10c60728f2d0dce05f60a6807a801b0aa401681cf0caa194c0a281210392193c33283ad00e606fc0ba82fb05ee08dc2c782d10396041c01d817d0c6a053400686e129060394686400d83521c243d4813d19f633c40068cf682fb00b40e786550ca6051409081c90c9e19941d68073037e05d417d82f705a2072c0d481070d4e19a42f084310aa210a49d7839702fa01ec8a58cf48853507431c417d839e1954329814502420eb40df81cb0d4e05f41558629072e1ba20e7c6671df6073c0b08d0f059a33920e7c1070cce3bec1d682a90042009c51083b308620f9c01780190cd2178431481cf1a2e337c67480391a120e5c685807b1a261b8437587090efe20542148d19080e0dbc68a83d71a2134261f386670c9e1994334865306da34441cf94190dd61dfc214842b07ae14dc68a84c3080e101424c41cf8ca60eb41548021004e28841d9843107ce)) (q (ReplayFast.packedGroup 6 0x19c43368c3e9eff1a64a2887ed068a1b6423d862d0bd6259a7b7c65f0cc2173c6f586a915d611ec15e834515ba3dfca284be79fce31e256ec42108362f9a175c071094212dc1c680cb026a4b54793865f05d60bf42eb42eb80e2128425b8f2707220e342058e11097212cc32f8661187a2b747b7847b0d52259c2c2871905d63df67bc92550a0a0d2c5ed4f7998be0d2c5f34f6f868a0d941754add81964b9a175c65f0cb62b7417592d6987b128425b838d08160e4496a91b8826b04b409a803295bb30e46198f6f187e2b7461e8c350cf22a727b7c50518da53b463c4c3398be32cc61994ed18c53d1e9788f4699eb040467a45218cea14824b3c4f512cd07ae0e881ea9eb719dc94d4f178cd24aaa6cac5d923e530460168c10930f36547b642e387ae0b8a2a1c651130d056613081588507168414142e98a860ba2311c6bf0c453a2e06e94789cff031c9dc4e69806e522a2b4c68f0ad1399e1fe90e69c6f1024a1e4e338bb2499a00fc02b003d356e34b8d5a9c2313b48524e038bb640b26f6c68b298137ae2ec948e9bd3022ca3b4dbf81ee41ba40cc407103136760759062982300646084d95a3be4d9a00fc017003d356e3368d5a9af3149494b4ba18bbe49fa38ccba1176a14145d645a3a39e1c646f6448f880a4394793848f0b464bba56bc4dd15ad357602b833306d50e1621785df0c120e1493f4d459af23aea4c3c6570cbe261a69fc299047505e62aa81789a6b0d448684d1da5761e843d187ad0fd2492c8d64d198956017a68bd1ff0d3d345627794308fc714143f14d138bc2410a685c4f51eb5342611b91490aca161a222c4451211341e291903a9a0b1a0c90f91db0fea340e14d883c82f305e479c4105810a029c0824d01857a0c148a68df299ff08cc1024cfd8be2309c90b4cfba45e0c1a67bc55526a133d6201872099e30d440bc926e99db0c948e64ceb844a3a0a10cd2710431329666f8f01060932866508ca50bee32a2650c5eb0be23282656cca7195a17a465545218ab217dc2ca410d8a420432417c5eb105e46c2674c5d50b9e0a5c3124a2f8be228ba3f0c54f0fc1339632d8ce383f6338611d82990609337e14c823c817f0ef405f85b88aef15542bb46cd8bb61b32165c78305961d8266cc5530c8645e42e84cd1842a085c2f08fbc999b3ba48064ccb895a0bea04fcde51c7236cc7018e671cd20f6404f41d7835a075a4efc1d10d7e277c0d181871b9a103c253853493bf13bc2798dcc8c6718cc35549d58d12146430c86c091df23bc4ea89de93af0cec1c649d593aa23bc1a489d691df23bc4ea4cc98bd64b42663c6890d89330e1fe83cc997b068c02981a09977016402a81a4996f095ca73939124bd26767eb81c1060926460299288930f0cec1c8496f897232324b3c99d09e232dc4d0896f09da26441de89991976259c24e8f99130d32ee278896f09da26441de8999083247942508986996f25bc2768991077a13c44cc84b5093e259c8f4898697d318048284b8b9716442c5f44cb588124742659cfe7191932c628a810c995f17848d04c618bba095c1394c5b883a18b21a0c34107a5312e3d68743236a15e2472c5d911ca01748164c419d1239b41208d96905720ac71c8e6b0a7239a2415c82b1882090471d85391d0d31066b085391b2920ae4158e84986f180436145cd8bb2523ca018f190b99305e2ff90829827181480b457786a215da39ac73522e52ef65de866d16b92f761c391da977b2d443398bbd174a2ae25dec67116812e9628b9274972f0264037829b22852e3e27d8c5a95df30dc2828c6095d7319461d8c7695af072c9a6459786f2165a555c5e1087d2a1e1de9105099928be2aa94568fb70ef498894968e771154336847b068a2a7237cc5e90c59121e2f1858a85a7121c32c865b0d121a3c3bd873b05a62a1c32d86f885a7121c32d873b1ec2282439d86590cb61a3c16986890ef63d843f28f070fce086c3ed84f50c9e318c51788d518c928be32c865b0d121a3c3bd9401111e19ac32b90ef0bd60c3c182824b04a64b4462f91a723f60d749524a09889e2aaa37cc50d089e4de2243c68f0cb60b4c39d866b0c9e1a743f387e50436121c187830514fe092c27a825711aa311462385eb25a25384620448785a613d439d8f070cd61acc2f3868f0c9e29fc84188d5188a43bc62342d38d1e1a2432d86590ef62824169873b0cb6121c5178f60890f282439d8657090e178c2c283450df22cca539c1830616098c0cf448794121cec32d8f6114e611242434a2f98264dec62f4a098d1e2d0a3bfc5db04b6464c81642d38cd642b43478b330f2a1e0c3d68a0905a629fc619844b17ba0d44237877f188a0b346af477f8cae196c12b873124a20c2a169ca090e76196c2248f6105a6121e5558a8685a711243bf873b0cb61f6c169850d18c6155c40442d39ec21f943c584490cd6196c3fb848705a61d842ab922118c5282634786890cb61ea632c877a8eff1a4451786910efe2bac39d8f610fce1e0c3478adf0f522b5c9378ad08f5312dc3d447dba106095c2f393ef06091f2e2ee94b304de179c8c847a98d221dfc575866b159a410c2ee8aef255e2b423bfc7a90bc6410c3bf8691159a1a3c39d8f610fce1e0c56f8ad726362b423d4c691145d1dfe39d8f610fce1e0c348868f15be195c56887a915ae) (q (ReplayFast.packedGroup 6 0x1be40e9437110219c42b9855510ba3c32030ce3500de50dc030888f11522204338869b0fde1e9c82e887080df018443484bb0d410186434806100db1304454406180c2226c34288b10d1213e4038806f00da01ac2d491db0b56179c44a85531ade220433893c51e1a509c122881c80c321a403084bd111d018672685f307f619bc43484ab1102141c34d87ef0f4e201c030887129fe10747c291249c9b19bc34d87ed0db238d44478c5b10e121e61a2835f1e7221e271ac4bd10d11a16a1c86ad08fa21a425e86849c331984670825b0615380602d928a9bff177485d90be919b148c4664d21900a364c6908eec9a9f197c32d86610b564cdca7d48059a9e20146c64dfba29a0bc22f6c60f11a1105e2f684170c592fae5f5862c950b199c54292089bb715940f98586995b0c9c72b4cab8d16478c82886390c761b041918fd298d70c7c61b47c987b21f224ccc98912fe14344cc49d38d4a18e2374ce4b1bb641ac6fc459b9c2e39346ee906b1bf51666035804f03e605f463580870dd202f406180c5228216642cd8cab06624f2c6fe838c8b3301ac02781f302fa31ac3748087017a030c8a089d30b32085c6558cad0d22369615e9040995b0d747c449d383e6013c63586e9010e030c4e9914098f3022c0488da489b3136420393aa98d732b463c4bf5992e31ac60d930f17e937f695b93b69bef17a450f4dd9889e2cc26ccc66319c3118c2308032995b0ed40f98cab809e085c2af947498f307cc9d8914d009e31e41094ca18d8614d24e9c1f313a6085a642c04f042d31e60f9804f00d64bc497a8305042e00bc2b182bd0bc6202c3744ae5a422035c5724117822e363a63bcd8f027e162a639c31f257a4d8c3614c698cde44a2633c7310812425a632c055042d08be14f822e98c71c1c63086cd01ea41ba382c34b267106ce21c863c83571c140d581b31bfd1c163828dfc98af17742b782550ba131162a2843a80fb01f473480391b3130fe12b8fe4987b063423181209083025c4204c39873a3862576cacd15da0de456f4443818203542214c33a56631f25d5c4ff09f62eaa5f5c3d70b712f960588e1097c33b9474785b71dbd2f6e0d881bb1c0107f60fe8ce08dd31ba40434bbd8256067a5dacecd288e39e25d8c513237109361f7824c97534b9c87542e5a7960b925d3c6c326aa1b12572c10308852b766508cac904f178c41380cf23252a9e12b943a9537196c32f85a6953315548d64a838d1a144c3624a81864a4f8253fc67509fe1ad2175c68b06620bac1c74a53883a18c24fbc55f090d27be103848692df10241e6490b9b7e09d2413c8270b0904e6017801d027105460a88120904f429c108858c9017033c99047a39e6e04fa3c8cf0722751e3e32f82c12641175e59b85f7167112163008fc485d7149c890420382360eb209ac505257502be25084b70cbe02bc32d839103fa4b5a057c4a1096e3c9c1c680c501960e4496a84b90966197c330837300e204d41758c3d0406173c6f585dd0bae1aa4057830308f6202c15e83450f222a64541844f0b4613ec242878f0f4614ec4b6841912c91e463c88a7f1216209c584490b8ce619b45724827904e2a023c8c671089e1e4448586990fca1e2c242850d1535242e227867109f6209c242878f0f464aec4b54791889e19c43c88a52840730f41758071094212dc1c680cb026a12e42598202916f155c7bd45a3a70219fc58142039e4e0e342058e11019640041b9807112de168c4f7890b1c2219844fb896717562f9423d8419077a0d1477983df04061dd462787e906ca3c0c9e588b693ef2c7427f83bd1de6106458449ef86e6242c5d38c5717c213fc20c8f3a921719c4227879189f61e422d1c9ef089e13ec2d18c05179632ac95d8677121527be4fb8c5d17522f8c7f392e48b4713ec2d18c0b25962f4a2d1c6770b462caa4b7cf27071a102c708837313de32146248cb312de2fbc33b85a293df0dcc4f78c87188a1434336844f0f2127be5a183730ce2113c4f78bf10a1a1e424f7c67106e6168c3abc50d16d1168e2278aa7292d0bae61e82eb00e2128425b838d019604d4793840b1c22031406b839125aa400425c84b30eae2ed45d68bb30b4637ac5d78bb317b62ed22d1ce110b462ec48f58bae8eaf0bac03884a1096e0e3406581351e4e102c70880d707224b5480084b909660dcc3ab89ef18ce2ef45f58deb109631947bc8add28a12fae7088c6317d647ac6324beb98c62f6e0f8865f0cb6169c31f8ef50b6e3a5412e91c7057a178437249ef894212dc793838d0816384403884b30972400496a80cb026a0bac1c8875717b638445f540af93de4a940574beb9ec21fbc3d392bb163d2f6e7088b5a904f1084a2845a39c22197c33084670b9e17742eb86a9171611ec6fb82fd060627bc7698e351bb206d42d1475780e230fc63c8c690ce21d5c3a88c768eaf197c32d86611bd631cc4b3847b068a53b46368f6b06ca169c31f93cb1ee50bae03884a1096e0e3406581351e4e102c708839125aa12e4259865b06e60bac364871917ce3dbc5f38f8d18721c643308f7f15d61d5c4138beb083231a2413c71917b63df461992ad06ca209a7bec345255a3de25edc50508322f6a3abcc391f1a3dfc57587571ec21fb43b383a1068a4ab47be475792ce11ec34c83450ead3dfe56e8f7e9f1b) (ReplayFast.packedGroup 6 0x202a2ccc599046d499e06180d7088147ee2af836523f5242e485858ca4bf074429852518c0647422ccc28d04dd0ea61d4859923b511ce2398662a49f071c138524b9b7e18fa407c5df0cce203a179c65f05e541ce1b290a693f3197c4fc42f38cae0bca4fcd0730b0d0bd67ae89f885e70bd41798ddb2761439e06280d503c90c9e346832721cd2e6e2ec860117354906200863898bf33842744c339866317a086c45b0219488606080c50a6148260609332a4070c9c19291f2a3ff19a422a8662a3f719a422c90baa3e710bc21b80d8a3d717642ff8638a19f433c3fd4105a0a203645108104a3d305c40ad82f4a3bf0c6c18e80d8a3a71a9432051b39fb618e284fc0d92366427a8e7c5a90b4e102ca0a51c784de319413851b5801a3e0a2a5c6a90a9618e28d5c66d09fe3cf28d0c6a90c75464e05884e08433115410c519187fe275a8b5c1d101b145860f18720a2b333ec17b514b846649aa423c30f108d450e30d861901b108663348218a1a340ac3314d6f88ba4342528c4ff1b5629425cac30f19b12e265ca8b889103048ca48406d928e35bc5879135156219cc58a886b10ce28d48a18313062201b489b8b1280db3d843f686d90fce1eb42f591eb242a220403651378bba410a6b7cb0f226a2ac489b81870ce63d843f3821b162a28d48a1830f1ade0c241dd824b04ae41e458951439ec21f947838f09227243bc2f38b1121062c4a89bcf610fce2c2c583844b288a0d44582513582f22c625d1c71909fe14345d146118c22184c06c51298c22474c2029064a243113c81e511d84e23ca4632511b889e20c25f4cbe91f9521a6689866909ea21a288bc6010c71206e345851f0d8905e64a381791036344c51a510ba9121b0a882c7ab0f6a4b4278fc6a904e9206e40d89469d67030c78f4dc589660792639c68d18e5149e29380d89b8737146e183d907ae37026e1ceb107ba370a6e2cdc51d820f6c75950e78a361b127c4c2bd063e4d649be931c903705e425c881a919b03647f1817a903728d40bc84b3094204cc5868b1716122c1440d930729322c2a40dc4f5030e459c4668dff10353b8e0e684989c3309bc13980f581ea0ad2158c1c9056105e65838ee302f22c3c7c489470cca38645828b0b1c9a52b458950e1815a248a70cd4610bb23452012c0251c31210601288409b3300946cc4ce1804a3382655c025195537f60128dfc950b00945424ba7804a2e9a413c025104d0b9601282e4975300945d4480b804a202a3c7c0250f1d33d60128cf4999b0094666477f804a1dfa461c02511854346012937e982700946094f97804a3e5a0c0c02503014336012944a80ff009403f4721804a1c820b3c02502cd430601294eaa17700949e950b9804a53a2853c025214d08860128220a15f009490450ad804a52f2852c02527b1428e012949ca13b0094a57509b804a4bd27a7c0251e9d425601293d4a0f7009484e4fd9804a3f62831c02523f505260128148a0a300949275037804a42e2816c02527cd40ae01293caa03f00949735017804a4bca809c0252325403601291aa9f2700947c94fe5804a4472460c02511813a860128ea0944300945104fe3804a426a394c0250e513c8e0128f229fb7009480f4fd3804a3f4a792c0251e49036601280d8885b00942164033804a00ca22cc02508b13e6630082571f313f2e300909704ae197c32b902b06162b5c3604fc58bc2261a7d7c3d71e793e6e10d87b682f33e24587894710da2c141a884a7161205e47c68b110d4a261a7ccc89b0d813e36279874f21d203ca7c4cb071f122c341b3843b160a2c5420e8b0f06a23b827c4c4bf1dc53dfe0c392c09dc73b8c5874f7d91c6425a222c4fb08893de6857926e9ee7144c2fa938909c93bce7798b049edf18047f186c10cb2195c27183011c653bd685188a89de749bc5844ee98c02144c45485c71fc6196471983010be93786a3f8de09dc72c1470b8b169dbf41749978c5a9063082c4184ed3877637aa747c4910b51397601286d120f6490272cc0f50345226e815889b1c652e6e44a8b9b0c7135962ec85671bd6359478c83cd00624a8a727c3bd21c1169601285d90c0218e444a90290b4a173c80f8657186d2e6e012868d239a407c3604b9597362e52726c3bd06a2112c7d487870f021ef43c98a5d265e132271cc41d1d8138d621d8ee09c6300b49a34e17a53e4892705cee31dbe131c7184db184ae4ac43984d6f9c164b725dfc66125b92e765ce92ed177d24260128ce1289e00ca2e3c4eb0a26197432b84e10b8e22a2471c0251dd122c630790829153144c36048a586a22c1a44dc56d28b922562ec94349087009442190ab04a63382397c60f237102e606e88e30e5e02e48a545fd8bfa1a62447c5591b6122260bb90949103513431648799d0e0b5c70b4871807e087a1bbc22506ed21a687480ac90bb17742e8481d89a6243a407c4f70d55201e27590e88d4313b486646859c7235841208e3a8be73e2c370843081a313141e640b58bc6410a03dc4fb20b901c605a807a80df130417d406d8ce6509a035ce591c9e164472e40618aaa4c52012c0251c6a223a012c8690d0a22c403088a523be226c0369437110224243f787a70fce1e0c03088a510d20344038806b004a01bc44a85df10f216141dc8e030cba104c1e794990a76222427c93a3101d)))) (q (q (ReplayFast.packedGroup 6 0x2264929846d1eaa081c223864716a6043447d92dd0a3a0eec51094230b7d21ae33986990fce1eb49b9480ba77e4aec1a483e5036221c4238464589420112169c4f329c1074e09984f5280a43848ba81d306ca033c81b41d38bc643b4952404583a6011416986730d361f9c25e8783128e25344a5931b129117be2f591868a530ef41f14507a70a3762169c4b303a7074c02282d30ce61a643f2874b05760b7434c87ef0f4e1fb436c894712a22534408850712b10b4e16985290bdd17f627690ca8a5319cc34c87ef0f4e251c4a8894d1292106495d949909f22f944a742d38ce61a643f387ad128e14a44a941d3808a0b4c25b86730d361f9c49185e303a517be33986990fce177c0e9c6730576252c0e9894c85a719cc25b85ef05a6254a2f7c67326ca254a169c2d31295074e3c184491e7248c43b04045808a19cc34d87e70bde17f425e81d309e6077c0d081a721961e0c8ab8645146a47849c2846b0e770d2451b4645a222026c3b986970bc605ec054873b0c8a2c245a58b1d06924d52322c7831e721914914473b8dfa47e2322c183214d074e339869b0fce1e0c09181d28bfb12cc3339289147114fe098812b0a7e28e22f7c6730d361f9c02284b30bde1e0c2fe86448bdf12f402241358bde03ac9bb4045826a011434b84c283a743eca0691f0808b074c09a804516662d0c22486730d321f9c3c18f3900f70d1487082bb0bc648fc8cf8b60808b074c09a873b0ce61a643f787a70fce1e0c87085e3008a01ec44282bb262a4e14235923f068a467c5a3407b8bc619cc34c87e70f063ce42248345233e0aec03d923f164901ee2f1919f0ce61a643f787a70576202491f8553113e23c498a8b7700f62d52022c7ef0f4e1f9c3ca8b2f10fa4c5459884fb00891cee33986990fce1e0c09181310256438429f90fb23e222141a290a713de48aa29fc5e310fa429c40541d3826a074c29f4645966a2d14587931b164517f63c187ad0bfa191477945fd96364d7c583453f8ce62ccc5af8d351641074e29f81350ce61a643f787a70fce1e5407985fd11322d14591931503a517f633986990fde1e9c3f387ad0aae45cc166880905a62cbc43e844f262a2cc229fc1230ce604d434c87e70f061eb498891dd22e50b4e34c87e70f0634d487d8b1c83a745ec5a94135896e13d4339813516862c340e990cb16420b4c5b285fd0bd62da2169c4b7161a1a643f687bb09ea432c5b2888f16c20b4c09994050fce1e548ba8b210876106c2fe85e70a7e2d441e9844f077a10d44448ec08a7f157c27a8133280a19a422a8c110d4247fc1b280af006607fc91d41d3a6f22d7a09ac6970a7e04d402f81d2826b14fc33986990fde1e9c3f3879509ea04cc39d9379168a2dcc09a8b228e772c245878b051632141439d9497161514fe27a937b2196074e33986990fde1e9c3f686d90fce1dcc43381d310e62c744378b290a0f105c21087510c5a18c429f850726fd074e27a81330ce64efc98381d3034e026c1f283e1068a0ef495286a1088e2d6440485b30bf9219e433886b162a2c1498394ff18b6417431881b128d24dfe2f78f84a6f719cc34c87ef0f4e13d4099817926f22d140568d1316de10843a8853f293213e40e98b53034e1a846ae8e10a6f319cc2ab8a9d068a4a942238808a6ef14fc79e81b11eed04be09b812f214d4dce2ab867326e612747ee89bf1a6a26f29b9c5571fba26f49af89baa3bb082c16689bf21f627028cec5eb264e4774548919d0c594d9e2108a62a6c72c6c1de8b30a6ab106c1f2534d88421be29a3ca5716ed14a69af89488a4f14a4293533787363602965c0a701b1009e01392ca88570c742154843a30a210a2d1c6710b450bae1758a7699fb19d467e524b872e532a864c65b249542b627790c8874b0e948524c79818a42b2608c02f18210bb60468c7884070bb4101448f8672123a126c27d04993d3e9788f4e9a130a34684477f812e1dfa539c2c514e542e697890b8a6671774a71407981ce01e2365c2870d954cbe9789448a387176c9e750c1a5e24302856c0cb2159426e978909a911f19ec44740f381e62902896ceb71d7e0e647644645a25a19148e14ecf9da236141cd8ecea497198492585f480b70cdc02d836e88eb198c19b847527ad4c861c585ae91830c8c19088c09bb33764597531589de478486481d3015214f427c88429fdb3d5486a8fed22b54c465a290fb16694bde2f58f5aa4db1a24936420584a60812936c61b0b4d32562f58c9497bb0e1c067855f24da2f721afc35f14b14bd6330865b23962a6a92ad01f1aa930ce92a8c32a5e701640cf52efa5f6471a976c5e10c754b9e0c58c5ea5cb288412f84b0a59700bc00c909b202e09440c480d8a56702c42724d4f8caa353a72bc8f10cba1262621c3231cad2b863378ae095df2bbc27f8c42a2db112c8b64c3d858a30f25eec68f17b94256998909495c319c43398ae0a49f493c13752b1815a2492925c51305fe1b12823c4f10bc2411a133c2672495218631c88610b5111ce333858108e540c621490310d8116668a68598a55f015402c81a6a55741440d352a38abe476c19892d6a53700cc85392b6a52f0c9430691cca3f70d748fd4fd98cce46dc2b28fd8a463154c918528b99c21382944c5e3271549fe15e8a56a4571a743f387830e8648ac167526b8bc6) (ReplayFast.packedGroup 6 0x52644954e9f96562dfc1de8b5a9d23185c30a80d88a0317842804e7193d627cc4ec949713d939be2f483bd243538ce4e389bd1c2e26fa6fac5d9229d37662f483bd083a486a628c3bd1bb125ce2f080c305520a54927497198a225c422789729bb346547cd935282ab112c0aa4d8588924812628c44b089225f257ecc5115c619ec57e4c518cfa19fc6284d7d8bb6376c11c4d71820610f26b7c171277533ae1bc8cea982b30541a88bee88b7116c92d4bd3a8122f4a19ec33d0d8d337e2ad8178973b2fdc5ce4bc5978a3022636cc6d006525a6210841b12d10e0611e8cdf0701330e66186389a8b0d448504cf38cae38ca2b6c5d10ba615b41e64053a666014c6304c6d99c231b2659c40f19d130362258c0c992b17fc2b39304992737d46a9425d81a609742584c8b860a12c41944c71a1ca3f542e74c2f881e14d2615d133290e18e22e1c56f0b85308e87392268b87238c2e1809710e930868c28ce109c52f8606b925697572eac6118c208687196432b83428b93030c06286248b87187447185c90b8603245f042b385220aca5d5cc2f23de30aa577caef175531b61e5834298a748346434c479b0a3b541ce8ed0987730b42f58c3097ef30ec5fb8c1c95d70e0c5754bf786920d3c5fb4c3b86960d3c5eb48a59dfa229260dc4e309d21aa49074be79f5631b22dcca5d192616e25f2c65b0cc207447714be18ada21d4795862497a317a464a4bc9879241525e2c35118592f0e3178c1a95df2bbc63884fb18a52eae5778c8297473f9c6598be709f631725c7c44b0dad219e77888671b2d2bae0ab849895070e2c6a74a0584863a7a500ce4b073a39224f7d2071ade00ca4f2c9ef083210844f249ef940a106c4ee4935869e3d72452cbcf172210745dc48a189ea0d9a318c5df0aca162a20fc631083d22367648eb707ba371a385c70b0ba1222643a8f1b0e1615b479548758ba2174c04c88e290df1aec34a42f5940227c417a8a1890db0e6c74148659cde0e6c73845e58bca41222dbc5b717c20e6c432471997461c645d58bba90d7465c8b9463199e618c22dbcd911ae216dc6cb4867873a3be2432cef11dd616dc74845fb9d9236041cf8eb68a07351428185fb1af9156e6c08ec9073a3afa29fc53f0ab5202e8869133250120264f383bd13fd19162758f728c632f145e8455d883230222adcc4719161434575453f98762e3c575450390ca0e646bb445d869e4cec5e4441f97862f3220bd2950d350f9618f8a8287c31a3445443a5a22a230c85d421f8ce24a4a0a4cb2106a22cca009c0131582052410f801312720b4c512438185361b0a10fc013157624e4009869f0fce1e0c870821f02920e0434f87ef0f4e1f9c3ca885715662ad498a8ab9077a4c4c77f8ab109562ada1c0d0e102462ad47aa834d1571087e0a480131272004c25084f521961a7c3f687ef10a2215455d8ab3156e2b0c36c87a7043d05260098ab3157a385c55a84a11f0e12dc54e834b1561004e0a4801314890c4e323846e829305240098956862313bc0c394628293052425383108293004c0a48b7d16c619cc34c87ed0db2228445187ef0f4e2c9c0d8c41d18b653fc82e863128d209f40d88f848623004c5a4831116c60b4c0098b2716920c445b1867316da12cc69a8b388623004c0a48b7d1146228433986990fda1fbc36c87a7164e087ea7f841d20ba316c0d886310a0609f47c2414980262c9c33980130292128459c86990fce1e0c69a8b6d09562c4c865834909de3ea45ab41498bc2004c5a48149273612cc5b68b39164e19cc69a414980262c9c009869716c6178445188a102922e046898b391c2e2db41d28b7513960beca55918a829319cc34c87ef0f4e1f9478385051f3e3d6c79d853d06260c44a34841f1eed04d604b809304e5049e2ac85f726a1011659d8b1516521f7c5ac4013808a129c00941058696229203dd1f30209004e87086730d321fbc3d387e70f061dcc0098045129201ec4a389510942252c1a48471257610649df931707c904962f1949e80f712ac0224013808a04d41a686730d321f9c3a1877304361fbc3d3821f07c21e0c0098b51089601ec7d440138ce61a643f387430ee6086c3f687ef0f4e087c36c87830cce11f434b814910ea21cc4378b1f0576112c7aa8fa9101248fc0938125068a154c2ad855d164a121c009868f255a2f7410782110ec610ec4338b2905f642bc20b842107160e0475d41498ce61a643f787a70fda1b643f387830ee61a5c255845d00be05244369313111905262f18ded18861a2c8f185010422083c3338a2120a203640a480a70ac64cb40cf830304e114068108a21294a036222ec867260e202a1f0c7e70f061d0c091812b026211c47aa8345069a223492990a713dd0d362f1938e843f1284599887d1636117498a8b3126c614fc58392bb08324efc28083df07c20d3410f453f90fa178c5ee8b370ab2488c49a85b916762cfc2f38caa88bb128458d887d024604ac098853f24a6429c5838207090e4aec20c834527ae13e41ef845d21564d8a09ad0e1008a19cc322813512a6252c69a8948826b19cc34c87ef0f4e1fb436c886b16be225c4498b35164622245b78c5b29fe107489294690269222615d88990ce61a643f787a70fce086c3c187430bc22224091931516a64c042258b73247e261c5b548898bc2)) (q (ReplayFast.packedGroup 6 0x265a374c6e91c2947de2f18565041e162a8d3c65d234e11628d7c4fb2691465e4fe8a2313ce27fc8f88a1c82a30b040a851078ac21c2a87cc4550cd249c496350f78a0a433a53bc54314ee1612867c53b21ee485a839d073025d356e2c2858700ba37f25c5c4ff1715326e2f88c9a91130a2c44449838bb2260a527ca4f1ab51f4e2fb85bf221239721b0c7d3227504de09b836129213cee1b38d208f1f10843c74f0da19e3d6a6fdc2bd194e37ea768c4490cf645fa6e7c5051e912f3e605835118612296210945a8abb2294644855d179d329e15e831f2121009e8ef802697a72f4c6534cb38cda49da1d2c2bd0749242643a85d508121c82321c2551211117e32190f882a3117c0a84c6b84a64bea612c34f06962c6a54ec6552715266606980d50c4d26560c1830a931732cc2e7490989de06144844989830604ac0d04983982618e24bec03123ed25e674892d892ef1fbc3d387ed0db21f9c3b9908d036100960c384ef215632f4012492f925e418a380c701180125d66dc85911b9d258e76885911cf5258612b88d528161954645493384ae322a497c25b213524ae2b3860f294e0e1c0fd92369253526c8cb919883ef15cc0fb479184ae420c3098c8a8e03385c61245bfa1fa1e443d541f783ee25221aac5e7210507de0fb8053040e004c4ae929112aa22c449141f78cda014c10381f71ec23c343f386470aae1eb43a18795128615f4929929f068a0d2c091897712c61a8424e84af131a260c4ca949907ae46620fbc053040e4a4433686ad1ec23c343f387ed0fca154c32386490f5a1d0c3ca86d91e0e15f41a2835106960b3c09181f70d420d542df849d0e0224a477986ad1ec21f9c3ca870112561cc484b83bb0bce4664966897c925324cc4c58731124b0eec8cc4701925e26244cc93710e6116fe4928961182e01b21aac66909e212bc874806c83ef154c49489750bba095c84b8c1719b2179c4bc830f0c5e0c1414f81f7238d014e0e9805312a50d4e30087f080a725248d782bd124631ac4a686710e02251c7bc894b00a6255c2ab920512a22a7434c83530fce1fbc3ca821b0f4e3cec4ae92c1257a05dc1258fad0b7e253c1dd83552606384279dc7e51e0e1f9c10d850514123e7c79d8355061e441c83c52059ef212bc4a551f18a1a01ca380c923069653b4380895700a6252a635ce170942252a237c35108dd24de3468c6a925724bc495841d126d46be8d78948a3df17c467b51af8026248c2ee870704ae014c14f894b06a20b544aa94a72966305c4ae85e7224e25628bdc30f25b143ee1a787009b1315546c44c2189de30823f1c2430fc533fe2b58cfe8b4711f42d1509f812a427a6b2c5ff1ac9242e2f1890a85e7157c1795045a08a4aaa61cc0c725cd24262bf89088fc70fac61c478f8cee1f8a15fc2bf0f1d438e8d888eb194516b612b85ad121d3eae2ab934880a7095c9998fab00a6006400e86a1214e197c92e90bea14f1cc463383cca0af082c9fa502d861e179c96c4beb8bd62faa7e6ca991f9940862f891869f9b4aec20c834b26be13fc28283df1f9a0e8239dc3510af9166668d8d250482333a1e4c3c9016115fe04a809909c9074e022855f277a074c72a8487896643820e9ce551246074c102c4bd0159074e02290fb03a628e439d8a3483a71a7c3f3878323de111c15e9112810740b4945404583a643ec2bf8045040a020a0b6cb7d268e2e12041c4870cba408c15e808302da429a102c57f21f6074c81180450b3208140c182bd02ba19749de45998afe01140e990fb27da197c32e902102da209a022d0fb008a16642bf81d3069a0af418f92bd24ea4d648e68d011ca33aec42041d39caa166487040459caa15fc2cc81d30b32395487085e30b1a166472a90e122f6011220fc0a927fd011634b85990d3e1fb436c87e70f0643ec15e857f00be43841a685e30cce0d1482080a904ea0a7c022862f1ca22eac20f842127e1404e3609057235d166680990fb1caa47c47ec4083815204c4041423184621662809ce550afe13cc87d866721c64812102c5e3057a0d8c80990a704620812902c2bd14961a7c3f28f070fce086c5228a57148547c6a03857ea3df11ac51c51dda30e4ce48cbc5e728653f6634682bd1bf70c7c8e69285221535a62b085db0baa4944a1d4d5b8d1a0c7c6fd92bc8aff356c49190fb1fb215fc346831f257a0944885457f8cce43ec4918d5b0afe4a5c11b868d057a0c7c960927511aa134c8ac4d5ba32e356c87d8fd91ad21a6a8cbd0fb1fb2465c18f8d00a32f1a7c6b4c7e70fca086c783895712ba49fc4aa4d638b9e13643644347868e35a46b1412f8cba04bca485185a74e31da67fc2bf19fd0e2e4f780330cc20e2c24c517b8cae4ef28a7c24b18d1280e501841d13c544562ed939aa20b407ca5150fb9caa004a876c4031fad3e163f686d90fce1dcc7c250a1816253ca82ac5e30fe93f9e300943a9fb31b344918faba666015c6304f99839603627c3c68f215d3e163e38c5b07763e12118d14d046238627c2c5e710953dde33391b70ac63f627b9d14d263d3bf62ec85ff124d3bce2ff94031bd607ec78c85a89dc7029c9234ed59a420ee40bc41ff9c6207fa75dc0c1250d35ce87291d70ba535a61a38d69047e35ca72ed10522e533ce2f086bd0d7e3972496c25719e63e62495c92f125a) (q (ReplayFast.packedGroup 6 0x201e10a80528acb178440b454b83f63dd4137454388aa4312101c6670bbe49f41014541a3be004a21cd2e50c750976240871c840712f410184b30bbe195c2c29309258e09741a285870cb6431425f88070cce0bec10991130d1a1d3c21c869f0fca3c1c3f3821b0a8226344ae8a5712a9150634f87e70f063ea44a544398cce080c2ef86570b0e12cc25e858526124b1c109874f05df12fc4ad425d897e12f4101825d0d1a017c32d85df0966431488986570b0e161479b84391cca201c33385411332063c6c7817505de3f822a0c5df0cce150212ec5df0cce09742a0c54b0d55097625984bf094e12f42ef82030cae161c2c28f370cb610e4732825d0d12017c6c792bf02e9097625384b3097a177c10186570b0e161479b92c72612196c25f84391cca199c43782130e9e363c67d8174840712cc25e85df04ba080c25f90c50cce198c15e82fa8407177c12e8585096612f4963836906623cdc9848587218a129c25f84390a82399433382030d8a198c02f8d8f02ea084c15e88070cce054c6a788d51332152a101c5df04ba161425984bd0b0e431425384bd1e6e10e47328667280e363c0ba82030cc5097625984bd0bbe159412e93970a8613cca7082128a87157c2ef84bd04ba10e425986670cbe4104253854320922596690894684bb159432f88070bbe00644b2858d0422501c12e49658bbe199c9c5805d03a612f42af84a7097e201c5bc85430682266c4c7896d12ca39b2963d3e90b0d4afe91783ad060d10e625e85df0cce10e42c38a590cbe195c02884b3208110e625e85df1e3a013c3208439010d45664cd8985131e25b4a7789449b6736cc6dc82411a993f2615e9158985f10e483d463d985e3f2431e45418bbe199c2a086aaa55724c431c529b8bbe18ea732c54d219532d60e9895a8b17158c2c546278192032c31349279ee23ee47324347923e25941a34807900e177c2b08585219613cc27593e50e62248a403c5610bbe199c94d92ab124e23c44038cb4a5574a6c2b085df0b0a52042fc529b9caa177c2b085d504be470a550d3351b29148695094530a4126be4d78aa0a52b26b472d52938d564a2e32a8304a513004c4ad4ee38bc2061c27788d52582418432a800d1a0e49949be88c10ff23b8c31e5287830e17ac6648a5d04960eec5dfcbbf06154a1628e88fa8c2318448414713834632f407b87129c7f4b7c1b340e181be038471f5277844a0bec73c52718ac21cc4107821129ce0f2c01944278896109a92ec55718e5496e1878fe0a4af52ac9d94f158abe16148388d0486d701741b584b502891df678a877c92cb26141bc89648b2b4cd47c18f9288f719742c0847a882f19bc20b85948dd71bac50a5251815209c28e5c5e31df3467c3fa8d0500ba3fe2775c3a71a093a9e10892269cdb0ef47754de5a3e62aae51090dc951b13bc6f24839948e29245468a3f10721a7c4bb8a36951b290452484b30d3e1f9c51c91a5097a28d2509cfe3121b144c454829d0d8923f611d86892395236e7538d97048a39b240ac09905f6004c76288fd121a0ef446d47f385f62ed45bc47638cde2a323afce851df2164477646eb8be217ac5094071881e1afc0e04047808e40643af87631e5a1bac03893e28e272aac3f943eb87320fac40a84810e261d8c80c41d581d60752923c10910291df686e8f1d27d90fa6a61877d07d11c7638e941a9fcb376c97f4fb399ce1aaa6f2c1871bfd190e2ee82751f6602a43214ca19bca354c1208de690833f944208ca0a47f0a2c927523b84a2188240ccdcd1032174a91bc25104e146be2ee909104ae197c38543138af61e24189516b8cee17ac9644a8d8cfa19d4581437d89e6251a030c5051519008e200916a8023113c8d740078cde01847b3400587f21644003802300220014a63837ca463005c015836893bf3c8c04989de97ff13142954a9f97fe302490b8c0a935b26b454f4a8380562a0c4f7522983a23f92913c6672535487e0fd943aa01f113c286903c98c74e44631483d8abe1a0c96b883d01ae0a6c1c6921e8b5b16b488545bf8bee16fa2d6d3910b5931a600992bf18d13bce15e87d29d4725f48534da58d22199c8fd8da4950327541938a8101b1362e10890c09aff08441078032940328046b0403fa3aa07bc0a1803f201e0a026accea31b1a090c7414c6f84f208fc6c54a95952a29021d4c3a9233d30ce33484f5186612cca184c4f8416272a1d2d023074930ce33484f521d12f9e6bd8d7f098e35622e6c5cd0d223bca4ffcc6f15ce08944ff498397ce30cc627442f885e260a661ccc30b49475e8eb903f0c71330e2ec85cb1985463685f865f0e6113562ab843509aa1e5a8c3c34b230e46342be5223830e238432a830aa41f0d444174a8588a60d741b28a849e53097c10a44278fce1f943ca8f0712510fa61f483d7084d003e384875b09020fdc00788149c6338c47944be798662f9a906c0d324190cee19d9030a41b030415a455193ae46442a84fc781ae3f1a851c6352145409e8e492789e63503c18343cda3920f3212ec25d031e3cc27a8c0c3204d34fe69f94671ea1481e88691330d812a5e903841908362a5a903d36714d1465e20186249e8b0b047a24a1d812e360c48645518816154250bca17143a15648cb4cff84a633fa902d3b127863d424cbd14d27620c124b4c95f12d2) (ReplayFast.packedGroup 6 0x44741374aab98fe08945784a839f7a09d24b7c95b10c707dc4a94835906a462c431482985f62de46e189e723162b5212ac0310bba15bc12a41f98bba085c0fc825584aa15aa407d1050065108e07284228c63493410b456b8ba225bc2ea447f90a633e2175c2eb0a3e49d2175d03505d6177c23f88290c62040c07b856b0cce4fec1078581057a356a318d035195a37b455582eb08fe15ae25080ad101d11fe6f6848523a25082175ca59252e40d4852856b0bbe32b46f6831f05d6288423f8df285d740d494b90a50ad60bac86e456b846e450431842eb950637cc0a7903505d615ac7f3868d214a2b440388e5695a340d4414810325352a0e32f88f08ad742948a6868d057a0c7c96742eba06a42946f684ab05d64f6c1c7438798d602b21b1c36306b640ac33383870abe15ac4f745a3a702168c62e4a6783e6319246dcc411e82236a50ac1fb1e8209ba3a4c0c31f7d1d1e033947a8627082c1a882cf0e8e1d243d8831294273a845d349d592ae45cc103805293a31a34960831f257a49d40e58e510d85264611a911927c125d64608304922f08945684865922e106448d485d90ca359a306c2a90c1a18ea2e4c56110ba441c2e4923e925353c405884ef265524363548a669153061c5df488f95160f3a414cded195a4a5c06c4805937e3d843f387e50f5a1e5478385dd12963f0c54685530c8e24a459847f5884243da390d35d139a12e439084c1137620142ef85850aa61fd44df834913791fd64df89b108921fd479c4805868a11f408b89d1295a26fc4e489b11396112479c85590feb1e2432641178bbe4ab477581168e4312e439092ad068a14142ef847d102e1e0c3ca8f390fea4d7408b47f590524ab47b5805d0abe1a0c2ef8665070a0e9c1d88f150ad647ac15f8d991ce11c869ae84b90bbe19dc28288170f0626fc2248f39068a16142a986570ac61d8435184c123ae0aec0b989bb137220148ec43a989ea11548b390ab030e0ccc6da8dff257106fea7281be83ab06bc0ea42c187521fd20aec2c102b90f2620383c8822b04546c7456b8ad6452a37dc5d9222d194e5708afc87171a3c1c546458cb2358a2bfc51b19e5020e2bf80828c430b7c7b945c38ace170a30dc5552301185e2af86670bc6033c9638f8713de0af454141178bbe4ab408b835d1df117d69f991a08be700ec2f98c6e8bcb0b0c8e345c784ae1954a0589328b8b065c61f45b984be18ec876864088732f844ce94010871153e2b0873129ce4332289cc8115e511d62ac916e885b1b643bb87b1235a0d2c2a991dc87fb1a046fd43e58d06176c8948f1487c319ec8f642ef86b6467a136c4b71665078e1549236837f49c46314165942a1bac6fb413f841615f48bb82ce827317642ff88b50df618ea08bc83d0fe903fe28980ff0e5e045c93a8012822f0bbc08b80ff0d1245c44ea8a1323c1045e07f851309d6524c09c81171c22375409f8d8f0b1104e62758513292603fc5d8861b0e5e331c4ea91bb22e2059425993bb022e139427081c90602194c06c807f01ee061c6c7826d0bc9045e07f81652776144c3978689022e194c3309026822f03fc289872f243204e207fc4bf09d635e40f180ff277645c461780ff277613ac2538117037e144c1f286590d1a17d488883e087cb45c407f93bb09d6129c08b81bf0a26243406c80fd07ca49ec0a991f887c30bec0ba80fd22050d1e4ba8dde83c7144c940811701fe1b1c1f088a90cb217d40e487f1222213ac27093bb06423e5c07e91f8837f144c27583fd08063bd208bc3470a9e185c0df80ff2776264427585131ede171c86491711af201fc2168c3f0b72194c32c845508ea12fc08b81e28b730d1c2e390c90b72199434086628b7313ac2a783470a2613842e281bf01fe4eec4c891711af201fc61f8f6f0b8e524c2598c771071153e2758513068e3dbc2e3928111521b1c32c85f5060250ec42e8838868f06fc2758513292603fc9dd854f1152100c1a386448a9f4eec28984eb0cb2138409cc13924f10d1e07f85130d8a243445481c9213e188209cc4b3027106fe83080ff277605a42758513292645c448688a9080606fc27085f51962427c216901321ca0f2c2e2938b2902199c9eb8179067b333c159cd41073634f20dfc1870ca603fc9dd88a90806243428984eb09ca06fc80985c52715078e3668838837f3ba432240ff87ca03fa03ec0dd223e01f207fc0ff037e078c07f91710c1645820dfcee90a2613ac0df88a883c703fc774851309d61b140dfc659232503fe07f82b303c6144c85e86c70d8a19642fa81bf22e23a4400984eb09c22e5c81791110776179c25e8179067a05c4a54433d96f22b045808ae3111e3e6c2dc42b383c603fc8b882b30e4233d420684bd1ade05bc66f42b3838603fc19087f109d6144c454865909c251bc7cb90611b8a12f40b78f3b02f103fe28984eb04060d1c07f94e105660cf21a3c6670a2613ac7248e11209a1394270854f0cb2198423086c520620c040c3901124fa004c25f84bd02e205bc5bc8e652612160c65283469c93144c2758e49250222a436386590bea0c04a1d801329c22922732c503162d3926101866709d6102484c84eb29c2144ca0986171c8f004c5244d899c92391c1cd8d6099f717ac030498f9d223df24c6c561285525b62f88d8925f218b2437c28b01e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16446cb43df8d121a045bc868d0cb60bec671918a87a71a044cf43c58d0229221a0cb7913fe144c27d833f95c6462c4fe42ed966a2cfc67e8b36854b10047cc41518306054211fc35121ae4c3a093c1270f6e1eec10d87ff14ad08365d1819790422de2070cb9117662f2c0088bb8816f108c0708dae81674e848534091837e32da047c253234d023610589cc81131344058400984ae1722000c83b102202dc05988a700020244047820d0fce1f9410d8f07011222cc2de88a3284a0c3c78491390011022610687e704361e5405b80b3114e0004044808d01220af465392bd1efe228c63482531116422c44e9077112e21ec8d39112816f20ec0008013016e225c9c88810816f000442a86730026023404881f70d361f9c3ca8a8d111641dc267887b089e128444140b3811a024440880b30a6e080c44b88731076344c05b887b15460f7a05bc0010d5a02cc05b8013102213cc4b040b7816620442798089016e176441d8371153a19440068d95187e424405391de816f02cc10188970a6e2044000808d0122228c845883b0f821f1468987e90f3621ec7b0907707bd02ce05b81970166225a0cbc20703a6000205bc0b71146065c44b820d0fce1e540008013102202240468091015a0af4969887b03a641dc107821111163ddc6708ee30ef5083634f8000832f45cc86f908a816f22444088001016e225c16a883b057a24dc54690911166222c18791fc816f20449c8883a8167082c40f408ba582134c93a400b84ae177485f909109ae0c3c8bc85d280030004408400986aa2272000c8ab101a20ec0008009001602cc0458091011e36f4176830102fe22e4256931c81670024048808b0002374c0478dbd04ae0bb418090bd016653c4256819681670024048808b0002374c0478dbd05da0c0485e8dc9032222cc05980b71b59065e005853f0ee2232c448400980160004004808d01163c640cb82572656434c1a0928307a60f44058802f067e03542e084ad02a608346d18da91b42369c1f58d9a841b002c79082a4832f002c0008de902fe08fc10681971e424cac05884ad054b224447688d6841b0bfc1068a8b17c108fe045808f05f236ea106c66507a20f3461f86870d0228aa0cbcc6127224b648e08ea2816f024404586af1bae100c6e88539112102ce000808b01220bb40bf800b0a62374c459888b09fe2242005c00101120234045808f09de061c8568a8d05da068c6cf825304a230448288131078a3caa000c3e3032e029c05486650166002c00080b701120234048808f2582234c46e8f211c42098c130872f1c3a415471385731e02387c11f820d0e4a1d04152472f811219940cb83e311ba1cbc44b48dd814e02a42778d7911c2210c132852306120c8406c472f811202a405388d3011a02440478f211c420994821872e91a742fc12b82c506120c8c4c7472f90e6222c43d8e4d11450f8e0cb872f0bc2344ca3088b311a621cc1f1889691a7344c2f080a9011a02440479391125238841318261272e3e7442c43e3811a024404583e311ea2ccc83b835121ad0f8e445808d0122022c85887990eee0f8c1a8887a8e5f1cbc45388d30ee30234048890511fe2374479908d09421dc48fa88e691a7065c39788a7014e02a44488089011a023c46590bf0bba463412b865f058a399c43a8e23061224247918e1b0a723892465c09111ee232c7a188d28e5f224439788a691f30744110472f951a21cc451872f116523de046809101164214397877127d623da2e1c5c30e6123b647988ed114d23ce04680910116244447f88f3210a423c7d648ed8122022c842872f0ee21e4c4764889814e02a4546817f0306095c383861104aa170c44448d78122235c46e88d31e86061c4654197832e23e2406c80d275123e64068ff48e5f0244045808f216e42121efc88b116603fc44842d583ee004c082866909ea0dc451f83df020a127451281f70ae619cc16a8d1d186601b216ac4f903ee004c16a872f14a2296a397c69b0fce1fb43f787ad0ee61d9c3d38fcd14950b562b9817906960b543978a4287bf07dc08283df14c623e427c8dab14c213ec2508a5e91f307dc00983df093a29345148a63020a19cc27a86691e7a43a454b43df83ee041427a866906e2004a0a4c65d08aa115c8534105893a004c0a488f9163628e455a8b07020a1774339841905aa1a7459b87e70fda1dcc21683df1da62cea47cce17160a309468b41498292345c599449d893a12dc47c91470fce2b645788a371ef228e2578c795002607dc5788b97951a201458f4af18f2a004c0fb8f79151a20145984ad9896e23e45908f791665201684088051dfd23e624e801303ee28ec47c8a8d168123e624e8b1d098a12dc597850711f2451a402c1770776463224ec4a115b212744028e17167d20160098af11666201451c4af19c2e2b6624e801303ee2cb45908a3709422c6c7b0892b8bba2a3458f84ff084e197c9ba449d802615cc34b892b094212740a482d516c11276009849d09421a5c2b9892b15e2004c2428e1700262b6459d8b37083a4a44117912495fb3f1c2b64af19566128434b8573002624ac0fb86730d361f9c3c18b1b164a4bf458f94cd1ea91216242892c893b28dc70b849d147124ae4958c950d43177441c43a987521a821bac62d06ea14ea570c09701320324065901c95a3) (ReplayFast.packedGroup 6 0x1eec8f789be8413130459e8b35156a19cc34d87e505aa03fc251850705761b5c51c855504122cda192d083167104360868325166e26fc4148b350afe13043b5457f8afe2ad44df8829166a0c9459b8b3d05f6004c6be918a8aff04342bf89bf10522cd4175853e821b28e42bf8b3f1666175c27c84ff166204341038621166a0844421894a821b15fc5998b3f0bae141459784ff166213e440f8b3d10fa043432181d31669190e1928b3f1672207c59e857f166e0b547b387e70fca086c783927e821b014c32184ef021a2f2451045d7903e2cf459f832503e21fdc2f3917b0bad207e4df881f166a20a61058620903f2cfc2bf8b33103e14142568b2e903f205c59c86650afe2cfc1928b3712960f5468a9362902f28e43e9d391129518863108ab5064a2cdc2aa87d3167215e43d5874b0f3a28e44df867d1ea640b49a847d3947217842bf862105aa2cf43328ab5064a2cdc46a87d3167e252c15d84ef103e20a23e9c57f22e61eac7838b33064a2cdc95084f909fe252c9328b308c430c9459b85550c424a3c59e4621902e2ce41928b37057a18843e98b3e8c430af43438325149e0c7c31093c6902f28e41928b37102e2cf433285550afe2ccc2bc87ab1e0e0af449b942511aa2cfc187867514fe002c5984817864a4a4459b457f937e15fc59e8203166a0c94a5b8b368aff28e42f086652716252a247c83b22e50c9640b8b3d091e080c59a887d137e082c51c8325167e3d843f38c170f5a45cc59c43259eda46ec2bf83250411205e25f848f90fa123c4c385e11471123e40b8b39182e28e216fc5671bd6500c2ff8665230622d474d91eb03f60b7c1d5848e902f28e459f8855166a155c40b883b10d9205e40b89be90db44ac59e48558b6221f44df8617102e2cf415f80129077082c4df481794722cfc59991830bc20be42568117165e2cd440b820b2539204625f84ad102120a65998b1b160e1dac59a905b26c62ce44968a388ed726fc2c78b0710fa177c84e876b26ba12b48998ab519d62cba40fcb31166612a4a568b2f0a0e2ce433d84fb0ab24d8c81e48119f12252a19fc2fb067d20361018629136a1c844db48078d72036483d863b051e1b0a391c2030c521c8448d41d5835e09ec0ea872301751dc6955863a8edf080c59986290e4227aa3b5cddb24091d4e00988288e8f3c74463858c8d73182c920903a8633081418c45fd8d121a045bc868d0d160bec7408bb51cf21ae41a08eca891339f44368d6c840b0814a1084891fce17f46614205a8421224300945f04091ce67dc8e54840b5394300909d0ac2080c26188f107621bea012c2bf004a4df440340258e8e0afc34b8205100e20e418f801f06360c746f585ff1dfa47cc1e4863f0e723d3401242058e8e0afc102880688cb3dc462a8464857f199c2af8691057a198c15f875320461d663a091a68ea70afc25990e1057e176c8218922857f0f3415f87478d3e1f9c3c18a37147228ec98d8a348e83083c67f43cd8d22157c15e8667057e178c862866285df199c12b8c670e62137c1e642bf896e0afc2af81d30d220af48898f7118aa11941778f33030e248a177c66723861dfc26f42bfa046178c2af9473068a0bbc0e9820f0e4a39dc34f87e70cce1e0c85d926b19c20afc223811f08d62cc459792c114122cfa322c60f0bb6157c15e831f0c8a444a39fc5e321c11cbe34b88388e4b08440e9436386c6467a37bc0ed0ded1c763339184800300043a3470380023ffa0a6c00102991bfe000919c836300040d846f780023fca126c00104990efe00083be8de7000482946f180023e52367c00114351a3e0008d9c8177000405d464b80021bda324c0010dfd08b6000822c8b93000439f45bd841626ea2cfceb7266e3afa189c35104160c4c324864b0af648e4237453f8406432c04589d0867f0cfc5bc45319d022852286c40f2749135ea588b7889a32f8439c44cf8726521c8998c2b01ae03143b7449d89fe143456f445d8c0e46ec747845c839307240e590bc88bb1a048dd8607239d0e1e3568357938604a425c8b31041611742568b408633080c870412996ba28f4094831906ae2c2c4a79391002612ac4e843578bc6199c9c5894e865b004c3468327063e0af496091cd1f923c142cf8fd886332d740948179097a2d4c0bc849d163e385c59884a113a10a064bb869e825304a45ad425da3a2380a104c8b10025075e1c3906282531304585404d82d2013407c8e4301f63a7406d804b1b8e44c46f782810de21bcc381870d0e460754756815f1c1a042483581d7283604a4168853708fa119c83e90ff098506de0d6853904b901360258dc7010e01346f782091d9606dc75f832d0de205bc1408e42836f08247658087009a37bc45d8eb7003a012c6e3815f02de38345ed8e4306ae0e347938f1106323b1476481b71c5d0d5e06f847d094e1c7429c8ffd1d910826043801d06ae082475f849107190826104943f1d910d5e20584011d7e0824764432d8e1a057c9238e0c8413000445d8eb7065601a4043804d1bde1bf472d80350096371c1ee904b07321bc44dd875906ae057c706820902121b3a18cc00107ce3adc6e38405081a102c1ff8ec51d9a3b2c764888d065a038c82586ed0ea61dac1e08d8306023ab40de83190e8e0b440fd8e7888471a3c8ed43eb950632121f1cd6d1b1a)) (q (ReplayFast.packedGroup 6 0xc0c40e41c78e4624620aac955044a250c2ac82331da22ada0a3c81b08b60bfc8ae412d8dfa07940ba40e181c2273a090c7e51e0e1f9c10d895512ba295c4ab41079b7e3bbc83740e196f2089456240b7a9ca189a01fc03f0c6a12842f193a1096e4b5437e85e70406199c31984771c0651cc69089670aa62c2438c81f101c100fe2f184b704064f02013c5e705a2083c10185e322be0af4142846709424e848d381550a5635fc8898107028e04b401393c3085212dc09083e70c06439c20186fd249e071c1808711007e26ec50b8a01188e217c4e5868f15de02dc10f8e07077e39ca18bc97108d61e043c48f070fde1a7c39689a0850b080c0dbc66709ee23520aac2030bc612d49e040dd8bc61584a738257202249ac86c409d86e60d142ef8203013a21a4a308c8b1ad20ae4256876f101a055433e917f0ab2272a04ecfa70bbe1d1ca558203013a518455884ad1172089438c8db70fba35aa04ec4ad0bbe199c35583730b023e9c2ef8747064a0c5ca55820309ea13bc2fc852b0002156c42f8ee7037a05840b8816b0e2228046498037050a089437485390ded00de6b68db91d06381474280dd036d000631a8d7110420d1c1f183e7037a018c01b80dd013a1bb4325800105123a221b9c5df24c50c9618b85df2956080c25690cb09de14ac76b8aef0e32311c4b186351db10c5e2ef8203099e43948eb8389202235c47e042eb8a7e080c17542f1a9e2080c27b42ef8e82157c15e90230cce0f343928dfc841321f410482ed166e28e41198b3d021a199c2af83cd03a61c9410782bd13dd04360868b3b163608241198b3d0d3e1fb436c87e7043628e41768b37166a252c1788b3318b6179c1779083167e2ce495e8f7f04964d8c83c42f1966a08cc59e869f0fce1eb41788b2f062e123c59c4317841228e418b8ca7167d0c5e51c8317151a2cc218bc233167a1a7c3f28f0705de4b6a178c10d167608241198b3d0d3e1fb436c82d110ee2e9459f82ef224e18b478481f104f603be07783ed037a1292177ca3905da2cdc0868b3b0bce17ac19242338982082417c8209102212fc1768b3704122cfc178823314720af40868b3b137e2c1c3328691166610841778b35041622944a58b390ace319c3988a8d2756198a177c209057a199451c82ed166e1a440868b3b10fa157c2f182ef1ab62ce467d8b2e85e312fc10482ed166e1a44178830f057a2c1c0868b3b16661e3c7b48b2e85db28e40868b3b062e17a459c82ed0fa62cd218bca3904120af420b8b3d0d0e0c5c59f810d05da2cd459d861322761fec3fe87ff04361ee436c859316720dcc3e645938ac20bba1b9c29f05da2cd42f18417167a0c5c59f8675021a163c59d85b10ab2295430e824b04e2164c37c837308261304583804b10cd184e10482bd061e424459c862104f6184a310c10d1676082415e83170f9a2cfa309c20905a2043459d8317167e0af4187909116721564182824b0b761ef43ff9217037a0c543aa821b0f9e21dc316859781de0fb43244417862e2cfc104810d16763c2418782bd14724244182914f16710c5e2cb8b3d147208240868b3b194e31a459c42ed84120b440868b3b0aaa184c59e869f0cde4a447ee87ed0db20bb420b862f0c5a03bc6378279062d0bb61768b3f021a2cec1048a390bd2329c59c461385da2cfc2cbc209021a163c1fe8a3885db043459d85730b1e1ab4309859705da26fa309c10d167619d42f8913b184e26fa2cbc10d167617c42cb86130c59165e0868b3b0be2165c31786138f9e1eb490989be8b2f0fb40de820905a221dc13d80ef094b417c3244209956a04fc59b867d04122c1c0868b3b1636106c3098b3f25c613e42528b330fea13fc5978b3111f6252a252c13f166e2ad42528225137d129658d813f166e0824583810d1676184c59f90210fa21ee455a867d0be215fc59e8597094a2cba309c10d167608245838b1b083615fc59e813f166e2ad44df8d3f044a12fc21d8e848aff184c2bf8b348c270824583813f166e2ad433e869b0fce1eb461288ea885b1f4c009413f9472043459d8613166a0824583813f167a2ad43398b1b0d361fb400985dd0859184e09f857f167904fe4df8a390c422cd43098b33027e2cfc3218b390cca17743b588e112951dae3108b350c262ccc09f8b3f0c862ce455a867904122c1c0868b3b08422cc427f83551e7d190e1048b07021a2cec2108c25105d04fe1048b07021a2cec3098b330842188459a8ab512960aec1058b1b08760d9c61291872336397c09f85e71472026c4be81232106223c8568b3926c63b72309ca390c42184c59f89bf01fe2cd44588b39021a2cec1048b07242a1ecc3bc8b1b184a4d8c99c46138c422cd434186650c862ce451c85dd28e21dac309927d0bba0434356893304ae19841628ad1241a3a4a3b5c621166a190c59c90831471190e0868b3b04122c1c2ab85eb28b22c6a310c62121fe234466586191e2a178c51c462184122c1c0868b3b097e2ccc2108ab510fa2cfc33c862116724e1c2828b2f0c2e28e2310c55f0d0608242ed8e03258e175c7f28ff923b5175e2af921f0b4d082610484c116790826104857f902e004a104cb3509822cf40098209167e15fc59b8567021a2cec55a86730d361fb436c81f714722a3412b90a712fa1f2a2bfc10d16762ad4339869b0fda) (ReplayFast.packedGroup 6 0x41c08992f102324e8426192df0b721df42fa830506120aa47d3865b22221a8c0b58171023e027417881c7187228841f380df1cf6379c71d8e87000200da06fc22504462ac42cd8bdb031204b46e58df11c8a037c0a641899c260de449e412d8b3604b46a98d4d20d63582096cbdb00ee1bcc0a6870d1bc637841d9411f9f4e080c4aa8dd5064a2bbc43c859a8233178c96385870b72426a089c107004e02245f081c120fa2f84101843d14dd041e013803f28e6178c0448203020e044c9d083350b82130a089c31d057a408c2f192c728e6161c10186671afe06241858183023e046408982e5025a0aac9e6826704e106262f185b90b0d041e15e85e3007e161c04485b9060901ee067807b04720af44cb407b8bc64b1ca3980cf00f644640fd830521360cc46a7407b8bc6161ca3980cf0406199c81182bd0d22444c8fd8181023e0c1c38d91830985009e01f947306b6178c9638587016202240678027070a01ec0838d8b187225cc6f290230651055693d8082820f01ec01f8203285606da03dc03f004e178c2c3947306b64b1c044801f203e209c0c1830b04c609440ec838500f5009e01f947306b6178c96385870112009c00f8827203e060c2dc830a804f00fca39835b2856178c96380b10112033c1018107004e2f8483e839520de078c19480c71872407c1788154804f00fca1585e3258e02c40679023104e062417880268313063462f4027a046022401f810706360c748f98827057a178c2c386670312198c08f8901004d06262f1803f0b0e50ac1018089041213dc811831b063a47cc15e9473068a02c43338189032e4b9431983a70821065e9fe924e831319ac12f863f0bce0c5a083d47306b650ac2f192c70b0e199c97890172136362c413901f04a2097c178811f0312198c8f98695004f18fc9e68026807f02242f1865f0abe00fc18285b90cae158c01f81970cce157c32e865f060a094408386d305d20c1ca008827031a0d7c178895a820f022432f855f007e065c10f86570ac6199c32e830504a21b4c174828526ba1a8c0b98391060e178c2dc858d02e212e496f940104060bc49cb85f5020e062c01a8a21041a0bac0f78ed685d70bac17b420d8c520832175c82b08060bac46d42f7968e14144ae42eb8002258a174c0131f92362c0e94285819e080c2f18285042216341b284c2850b2de41c8932f21820bdc5d182fb067e4e7c58b421f8ac6157c1c881970cbe00fc18282510cae197404480cf0406178c33386d3043e4cbc17b8013050a16e425c9396850b2de45dc8a07189233ac579421f8406178c108858d06ca130c9ae89930406257c48d897f19d624fa0cbc65f007e0c14128830702ee50042af85630cae154c32e8089019e080c2f186670ef6418c0c18035042202a441390730b1a1b4c1c8805f068a38fc028935d0322065c0f78b6116664ed45a8878108961e4c94684cb093a2bd20f7c629041a1a149c98db2832f080c2f1858d068a017c314819703de083639089c083df3b5c3428a311b65065e59993b50f0e1eec5b08b0d1686258c1f0411196ba321c641847517e100fe044811117c2031432f94010ac6197405885e326ba065c01f84e9031a0c046bf827320de16320cbc65f2802197402f88270306057201fc66711aa080c01f84b709ed00fe32b86670abe197408880d70da602245f0935d11aa031418785630162080c2f191d70986259c23b93c114b21d1c2dc803f032e1c642db92e116c5065e3fb81968223197c2af86570cce4cfc0884155933a5004060831d0a82329410641118abe022432f899d2802080c2f18fc10c760aac6848a2123be150499884c10fe5022610185e30cce183417588d5002602240aa865d0aa6197c32b85630abe500435c81ab0bce07bc36283231182379451091d721ba425407b827504e235fc1808111043e344c25c9158843f080c5de84f68223128424c84f70222067a0f7d4010cce23542f1860d019e080c6aa8dcd1bca288429690dd09420ba427b82750422418a0aac08905d6004c2f1860d040651cc0aa8ccb188637b487f923503de087c3038dcd25e23794510877d24ae273a10fd0ff143a32aa0f7c2eb199643fc6f6868b1886178c30680cf046a4b1ca3986670d8a46ec5bc8835100e288485790dd066e03dc17e827082ab022417580130406178c0aa832303de1af435c852c83df0bac009808902aa0c8c2f192c728e6161c333860d019e080c8dd81ef0d721b0410f905922be059c6f280f704e20bf433191a72081087e8dd94730bc6080c17580130112161c0aa81ef0d720c8c96386411442087c015881509720da210fc4c1102907be2fe86bb0a5e18e20aad4730bc6161c30682031eda055436386c50c163f7c2fe4155a5e2178c96394730b0e080c75d8147202e0c241ad825f2781051e15281cb1e49022633388d5011207bc0a3815483df199c46a865f0cae07bc18384d30d8907be2f186570cbe50040d58d070abe158c32e834d064601c45108c1b21ba06346bf890a835718ec36191b30d81055617585e30c1a033c11a947302aa181c4304155a8e60d142f18587258e0bac30680cf0cce23541a68235293e022494484c10d0243fca7b81610a861e8c1b48d070cc605c401582b9213a071c0aa821f09d206ac292807114420c248ea81ef04c621c40a1421f85fe))) (q (q (ReplayFast.packedGroup 6 0x2904a668a4281230384008864f0bb64e2c070865b0122248a06fc0e101be196c04883c481c31a340098105002203fc340868b154a1a2403d866b023e004c5b8801316f2045c07f811505763dec1a880e11809047e008868d00261a0407f81050d162a94335811f025a32a464e8b01178a0aec45b412d8022193c3a786810d1a004c082896e823f1a043468e46822b004c5624105820a1a040088203155a080c16983d2820b0044340810515520b4c4cd41058d02004407f868b154a1a245bc868d0cd6156407f811514660b4c4a240e18ab20aec3ec87bd1d3e465203dca3900f61a34216801100f60b4c340897a80f7004407f86810d1a1a24345807b16f22a9456d8c1d106227d203dc68d0afd0046008868d0afe0044346810501c22d7c008868d020a0384335869d0fce1e543c1868b00f6047c7d4407b80221a3408280e10d1601ec61a9061130101ee008868d020a038403d866b0d3a1f9c59187830d5a4c6c094812d20c22502096c7e50e960aec16e897681c30044335807b0d3a1f943a587e70f2a1e0c34680130d16196c070846d025a0b240aa814d05ba25dc0488a3e82ab2c844a48b97146d05364288977157504b65a18b1d10fe25da070c1d3040e1124915846916863e1458e407b80221a34082807b01c22d4c830895281c31a3400980e116b241844ac407b8d1a004c345866b025a03840e98207245601ec5b2412d88961a2c335869d0fce1e0c3ca846b16be047e5918b4509f63ebc77f407b80f62d2a070c0e1040904667018012820f195c32d8106822f15542ac8c9882271e04166846c820f424435d909680231a04346801115e60f7c5034011878a1a043468113020e037c340868916f21a34345866b0cb602448308aa516fe17a42ac8011022b0aec3e187610f821edc8ca9353101100465718ae700222b52089c94507be247a083c0df0d02041c61681130c022a9c10241138d02000453d410781be1a043448b790d1a1a2c335865b020e27345808c59057611240898ca90ab21f0c3b087c10e9a3d4c187899f060a41841258c7522d23022089c6810d1a2c044e6868916f235f493b410781be0c64070c68b1f96000206fc68101be283c34683df15f1037e06f80e10d0227d434589fd0576279c340868916f2155433591be81c31a043448b790d1620c4552906112f611244c240df8d021a245bc85550d1a1a2c56d8ae319e22b52066c001063103260ff8380816f27944dd40b39cea3a6204ec215252901ee22290810e2e5262030d2e90d89015e2b092c70e71009e9ae801904064384013801911ca177c7c18319145639544fc8fb90609009e00c83190bbe18ec9ae84ad022e190420189f9133a00642ef863b0c82100c18c935d095a045c01390110ac212e426090d8804f3f5c2e591c28033009c2f1866711aa006400084ed016500fe2f190430031009e2b080008033000400bd4e501b900063338203019e02240008017007e006401380570cbe0b14413807a80af033c1018d55019a4fe4205840f1742265a013c6670406033c00b80270cbe157c4cb4027819e178c2c38617229a08dc9538e80802f025c00b802b0192408c0138060807f007c01f8f131eca152201fc03f095a07141018057244234640f24057807e0714101851d1eca28840f2863f0c2e4f3201fc1c5040614349fc8a6e8033000404480cf0406178c01f92090a56015c0308827003200bc1628c11015642e46aa81e300463c92030c0c7019614ca02bc2030112000401f8057016e178c03080cb013902de73185a9081e033204ec0010406022401f92092792178c03080d51e490186101920927923f0202bc2030bc6102c29980cd018e196c32f82c5104e51cc9518a76807f0004044803f095a178c24884ab02e6108c46f801316f22ed405b8999279a103c06c804b03c500fe2568001011200fc24884950956128402f805702d60bec15e8df3196a199c06785e3057a408c6ad856306360004044805f040616046bf8c3d2442008c4b240578e564ecc0ba8211022a42a4480403f895a000404485e30926125425584a100be00fc38e816b05e6004c4e7403f800212540ba84ab000212442118089095a017c00084f905f6340418789cf0fee248201bc1bb0d9d000606786670bc600dc15e80012046356c2af85630cba431c25591d6806f00040678037223208e49788616806f004c0008089019e178c01b8f6b09564ef42c6865d0cae158c01f874723ae126425681610e56273a01fc26f04ea4f74128805709321c7c99740378026000404482030bc600dc8af8617007e030c12881e300c200bc2b1882728e617d48378ff500bd01868af82110112178c80f8439213500fe0008089002600dc8af86170bc616e4000915f0c2e084404480cf0406178c3338c8b004e198432d865f058a4e84a3988271ff217d424c8ff502aa1c7c02f922f061100de10880cf0cce0aa412f8c8b0cc2196c32f9473006e009c198849902c212b40708e78804f322c32f865b004e42ba01bc5690c2e009e84d80c70651000604482030bc600fc2c39473004e01ec00092a30cb61a0c348803706620e3496a900101ae18fc12f8c8a806f0bec00994010b1e16a42f3860925ca39e40268e9d1d7e4ecc6c087e3140e288c03089fc800300fc013807b28e6178c2c392c701620224067820314ee) (ReplayFast.packedGroup 6 0x33e408480b880db0034036828d046e006c01884ab0cce19a4352800b06da34f466791d707363502036c28d01f60ab2005c00b06fa04b2005c06d26ba002c4a3413f8abe1a0c1ae8a851079002e0058179027e13d4096c12d1fea01b20bccab1161a05e458c800b031a2c3c51a82bb0cf206243a281b68313065c3cb87c103662c2c0c4920b22b60c3c1dd8177061236c41258b1322d22c120dbc679146a065c3d7936f0b7a468c92941978aa6155c5898a8d21061cc458585e7077649120c6c46702f22c64005855f146a01b40138b15025a4e440db90c521b24b720c4c4ff031905e60bc84ad00d905e60368179004e1a04096800b233e341446885ed05064a8a005cb11128e01b40e38027161e065c4dd820b001606247798b12838f01b40058189162a04b49d4866511c206da0cbc06d025a4ea40058197162a06240d981b6838b1f040e0c44b26dd06de5898b0b161a29b458241b3825a51840364197831204b4036946103662b2c0cb84ff097e2b320cbc06d025a51840d98acb0312065c2fb8027161e155433a91a9077a2b220d9c189032e01b44dd812d28c208942908b0b275213fc586419780da28d400589bb004e2c3c0969461159e2ebc6898b99089620c2005c00b0313062458c410ba7220022005c00b162a17c451a810b22721fec4a387ad27222c3c87e822f06c1042e0058b150be228d40c4858f061e04b4570806d04ae46bc84892d91b620c24148865f058a0b0c87281770e0e30fc866805518da2c2c256810a801701b40968665146a1aac0138b0f1376065c103867521fa1eac78381b3284a0af41be830f00162c3453f8b0a83671e743a5806d004e2c3c51a8ab119ee179c8bd8f52832f26ec0368027161e28d409686652426251c3d58ff528e2238412b8f07161a2c2c48692b514fd06362259150831301b40bc8189004e163c1fe8a34831328d40368179004e2c5435689bb128e0d34094939115622c146288b12825b1aa40968b0f29c228d2096ca350ae644d42ee8b1300da1aa4a788b150bd62c144dd820b1cba21ac125894707760ef44548b0a8217448c584406d821601b42ee8a3480db2c5c34f87e51e0e1f9c3d68a35025a1ab44a3810b003e095c9c88b0f00da0336a12814d061e318466c918e80db251c0858a35272204b43568b1700da171c066414d814e02a4a1282bd23be42fc633818311c504b64a3810b146a4e4489a410b825a2c5c085869f0fce1eb42b98179179a16f48b9412d82162c5c58985570cda3f744dd410b9626251c58b812d25622c3c2f180010026540c0aa810b029905560e98211041e178c03081150ac640da0a6cb17025a4ac45878001162a2eec5c988c50501042e58b812d25622c3c0008b1503a6084410782071376199c7b093270bd609dc3f387ed053e0a8c78481f10e861e5410d86d922be0c3c27c930b20c6210c1f6871909422e245c588bd171a2edc5d6936d1e1e4c3c15c810b059d04b65878a3505a6251a08fc5eb02090456392866700c21a340e9820f08b24e8486841058f821ff49b440cd961e0b549c581f680c3024408a80610ae6047a030c12d00c20454870807b022a03340098105063e0af436f85ac825b02444a9411581221a5c096811482771a5c6538937107104b6096809100f60b0c2c98922825b02442b085db1caa16142a7892280af176c02b410581220414096860f154e248a096c10500c2004c17790e0822b04544b741058122041408fc0130d3e1f9c10d895724ba254a082c091020a04566538922820b1a5c4b780918122041408a86971072004c03d85db0ac2199c7018e55258e27e48e18c551f7221d426f861523a1045600985b10d2e17749c88a8d04ae22c40838c3f04e6452417d897d1d1a371c73c827f03da40246c0804f03f1041e04980a70152234c0c1817f131d0416048801300f6180481485d9035503ce546892c812303cc49b809081e7024434b8ca71072024495e806128863dfc65392c1057a0c7c03d86670ac2537c0e98645228237cc232409181e6024206fca210209024604880df05de3f62048c69f0fde1e9c3f686d90fce1e54030807b01e60c7c9608f7f02ee02445fa8b5f06ea1074591409184121a7c3f387830d5a4a7c0488b271eaa0b3478540f381be018407941058bc24e540b340f39dc60c7c4e88f6d1a01037e03090e0812304a48d28b5280c312f404880f322ae041427994e101be05e40ef8061020e2a040b5817a820f329c7ec4105812203cc279801317820dc2030c4f3094e0e5ca70807b1a6e0d9c18f9275057a01842a289d7225903ce2538a3901e628ec7bc8a3681e702440798013222a2902079c0ff0d3e1f9c3c18795174a49d496084f902ee1ab4079812914e229f498d8a6081e704ec26540df812201ec07980df252e0c9c03d86d1040613cc280874f005200347f180d9255e029c66840f38da213cc07f801306a6180461b85d90d8215b428d83011082078472c81b281bf080c048893701e502464918091194e037a070c1730099037e06f8091064e03fc19692c10cce063c77d805281bf080c01485e101224a5c03d86d1064e03fc51080d90366181c0299141063e3f22048c863002622c46be869705f624e44aa918b122901ee07081070122037c03d868d0d121a2c3358105148234d468b8a5f145215d48a24105a456)) (q (ReplayFast.packedGroup 6 0x3c00385991a3600ec2c7800529923e2c3708431072e02346a3807f01d21bd2007c007000a00346678d2d1a8e349412189cd0c56352c0968397001e383c6a1803d0042346a01ecfbb19ba39a47d887c8801f0034696824304f2535c69381ed17820b440c94007800a003433386650d4a087401e914d199e34b46a3800f1a3609bc12289ad135626a44d3862b000d003e00686670d4a07cc007403d807a01e4031408d800a536a031c6650cce20e201ec049000a199c2d08ccf1a8e352c031862b139a091469b8d1b249600f4533871b01c634f466e8d39011a33e203ccccf00f23502046c3dd0372093203cc0490b1e001400686a51a8e536c00583b9007a09d468d813d0076053c6a18fcf1f0101260068d2c807b01740be4023854a0c1a002c005001a012403c839707560ec401e8d3d199e34b468d8d41029e1b843ad802308fa0dfc80c858f07ee0fe46a4900b1a95008e03c8397199e00141d8803d001a34b468d814f0dc21d6c12280e70756350402481590a8a07ac73f8d4b0d96349414c802301ee02320acc3ab1a820ec469e832b072e35241fb837b090233e40b08d36829f09147d04021804217ca03fc00d0cce19943528275107101e6002800d0cce19a46678d2d1a3609145e388ef1a7901266678049001a34b469c827b00f101260028d1a808330ec614403d807a33140248cb8800b010403f83ab00fe0e5c69b86a70d4a333c0b58fb3000a058467c40e3801a199c35281f305ce07ec007d1c70429001600282d110a605c468640059a82038c0028e811a4900160068d2d01ce3bdc370800f1a921c240848243000a413c6a5900b1a71038e328864f2532340c2d5407f80160cf469b800d0cce1a941ff8ccf1a5a039c10a897d071e0e342c7847d0922125c6a48cf9037601fc2d08d250486038c1f98d43299e216c13840e384f208b41688cca80ff06ec0068d2d01ce018c35386510c9e1a946a585a704fa0fec07180bb1f663cb49f1404180ba199c334897d06dd00365cf814f00fe0104328864f02b2040ca4383ff087e003431a85a7051a24c20acc04100fe053c79386670cca19a41b384c30a6e350c6a383e91a79053e03f81418016199c3348367056500f601e803b1a21038e02c817c81731cd4123408d8332333a03fc3970d4e1a945e082d11a6e05cc0b8816b02c2333c686847f1f6501b606a80c5085d010603f86650cd201b4071804100c22b12036c07f017200347e386a52a0602341478229242201b2020c07f01720034352866505f6010469780e3198e4f8407a86e51cf20b5c24a8cee81c701fc05c800d1f8e010432a90910d4e1944352929303f6424c9b040b98cca0bec3338215152a343a03fc07f011b46d4906407f8caa01fc147828d1be501fe03f800d12624e6499a8229095602347da86a702d64114491408d8016199c3348d3319820e7c1b38d3080ff4844481806d8956199c334800b1a8e333c1cf8ae8808301b4a5d847d0c9e3f1c9068bc11a6e0b440a78cf90082284c68681ad02823cb4373808d052201fc48180f5025a333c66e83971d150236168847d0c9e352c36186c119da0b847e985271a4a351c06d828707de1bc2020c66500da0104524865128d6425c332861d15ba352a020c06d0172010404686510cd20184352828b0e16038c12b8a7481c719a403086510d4a0a2c385866900c21c043368d3504ae2992046c06d00820a7c3338c910d3e1fb436c84a718f6294c5f9404180821944334806100da02e4352828b0e16023471b8d4b229a34942c88d4121ca0eac33480611c6e352c2c88d41050e199c0718159044a199c0bc85f1141905e63338a1082b32bec2f88af681c7351c1cb82d102b2337407181891a3605e41d78cce8313199c794417983d209048198fea811b199c334806100da010433786510d4a02e414585b108fa0a7c4c58ce91a86173c1f385e7232e10346a3826b1a820cbc04686990eba1f9c3f6876d0f061b641e182e31f522f0a020c6510cd2018403680b90d4a0a2c38585b108fa01046a591970c4a440420684091a8e0f9c1358d411a860cbc046875d0eda0f041ec815919b902366a0906902be536a020c5550ca219a4030806d01721a94145870b29760a7c0208f670fce1fb43d686d902f202342f88bd8811b19a453c825f011a346a0bcc669235a002c2518b3314a62cea020c66f1a6a489435286510bce173c337866900c20a2c385829f02f2098412f8cdd1a3601048a68d2500ce0a1c2c88d41080a02342f89125119206a4114859913d105e63d68a690cd2018433385f1135e43f205cc06d0cd2018430e8d4b17560a7c33380b902f2323c6518f610fce4a7c5fd41798cd20184333817917a232420bcc66900c22eac34f87e70f5a5374600932717f902e633480610cce02e42fb85e9193e1a7c3f387ad2426273205cc66900c2199c05c869f0fce4a7c60185f1180d02e664d8c9680db1944334800d00da540405c80610c4e212442788450bee352a036c06d01f61a9c35291b5031205e41148f93051e4a4a0bcc0d718f205e4135418982be01b20bcc7d5081a274a096cd47199e002ca6d8fd5073e34f205cc00d0cca2132036c0b900da00343338665042a0bec6698e791a1e09044d140b9801a19540368df3051e3da47da8667042a053c168816b1a4a333c6738d1b19ba) (q (ReplayFast.packedGroup 6 0x17748418b4b169e32cc2f38f09284e0c3c14f92ee819303fc0384005800a03220e5c00515a1071e00288fc837b00141d241b9800a46420dbc0050aa106ce0028e308353001419d419b800a3d120ccc0050da5065e0028370832700141c5418d800a4e3202dc00500b5062600291c88303001497a417d800a34520bcc00511c105660028d98829f00144eb414b800a43a20a0c0050c6504f600281808277001426f412d800a5282094c0050335046600292b6822b00148db410d800a2092082c00511a903a600286628107132c961853c808b01340408209002602442b0810501020114005810d258e0d1407480711ff2156c79b9309087631142758082821b002c2c285fb0b3e158c2af903e820b02442ed8012815f109c0384081810202ba073c0050d5502be022810d08760244073810506ba1a5c0058013015e04a408a8118825302440098697008a10ec07385810b06002c6388118815f1a5c1ae8473015e046617d855a822b3cbc2ce84051095043600284f10122039c7fd810582320242074c6db1f51039e0e98090808b004c048804503a6039c02e8369002e3dc2073ce030121011604885df008a4ab40028812808b02440738045002600142ef85611c064b1c7dc91e71ad1039e00c8091801e0b54259800b001e082416a809101fe039c0fb8d350a1e43ec58e40e78cda19cc56340918016003c038809100c208249ab87890fde3d847818ac68123003c25982d4801f024400784a11689003e55e86730016039c5af869d0fca1e2c3f38795001e0244009813301d20ea403840e989f6113c77f8f630ea20eec5b58deb16dd039e259809081c71804360409180161a5c0308013166a25bc5208a8d012201c43f387830fbe2c8a066ca8d00e102467b0814a811f061c038408d800a1d3a040c69705f60132003c5db1fca001a038c0710122023c29b808d00e2009c21d8071095a0014046800b00e2023c0138b590842038c0408ab9168203345aa87f506f22d743409207019222fc4e140cd81c6023c038808d0102472c51e408f80e20234005808f097e2d4420c8b1e811f2d4c0478b5900e2038c11984ad0199038e25c8070819b00145a08071070e2d74046800b129e24d47c68b50811f2d4c0478b4100e20e1c5ae808d001612e41198935012312fc5a8408f96a6023c5aa8071070e2d74046800b094208cc1a7882f16ae159c4e1820b21120a7c51e90a712fa1c1a047c071070e2d74046800b12da023c0488b40812b140c0054091893e08ca047c08d001601c41ab834f145d0236260807081034d74038407f8bba095c066407d9f3e43d49374079829a3182038c94f00e201e45ae8b5b1866024203cc07100fa01e42d8800116a601e45ad869f0fce1eb4038894f18660434a6e8b1e80fb001403c85b116b61a7c3f387ad00e2253ca0b85df14c22a24a6e8c3314e101e651e800500f201c44a784f521d22d5a03cc00500f22d6c34f8071129e1d3c5a98b5704122d4470b892a80f301c401f894e80e301c45ab807900fa2d6203cc07916b6253c51e81d30bc6540c038801316ba024408a8581025d01f65ad807100261a7c3f28f070fda1b64168866d264e2a44877930b04f606f444383150eaa165a03ccb5b00e21a7c3f387ad00f21ab40948b5316ae4d7c58f407996b22d6c5ae866d00e2004c34f87e916a62d5c2f582bd020901c603c807116a620e40028b5b0bba253c9c582d480e301c45a98079929e4e4451e40718ae620e40388079226e253a03ccb5b0d3e1f9c10589db253e27b2038c573107217745ad869f0fca3c1c3f387ad0af204ec12b9425172a2d72031c005271501262b085db202215ac19983c7003a249c3664047857a477c182830704b205fc06c403d8bce17c426b403b8836002a01ac34f0015008e1128e8880430184431831f24e64734346842b0c16014c2598021094214b2010c00509da235410c400f85a2218a006c005057a1a3495e808f0cc5001e0fd94b0800b34dc0b98007006a0084002800d0d4e1a94320863b18f23f4421b803c800f195418380230042001c26e8407039600d4002800d0d4a2b5c31e84331bea0f42003c007012a00d40108005001a1a94320863b086e0a5c15240078caa00ec328864f000e16ac01086a50baa003c0388304804712ac01a4007800a0034352863b000a00d40038433086e008420086a70caa0a6c01e8047012e008a023c6a70042001c2008005006a10cc21b928b007b1afc14e88f88077001c1d58035999e05040108005001a00d42a291d2806b199433484910985008601086670cd20d9c0108ccf000a34f4334866700160e6c00686a5009218ec6a088ef0486091469294d91a35008669b8ccf000e35241d883ab072e05840b586a70d4a350469e8cf91f660fdc2408046801f003400286a50c75001e002800d23a500160068d2d007600d40078007000a00846678d47001a535c92586a5001a199c10a91c703ce163c04086e11f1608ac692403b800e012466782431a4900d6002800d007607d47dd906700ba00d46958cbf19ae00f46944035806a00ec0fa906700ba3eec0038005199e090c6918cd51a3e00f61ee839f039d00d601d8fbb000a07d4833805d00b200d466786670cd200f466d8d3b11de0e5c03e403d9a7a03a437186ef2096337201dc00d1a5a008666780071a4a) (ReplayFast.packedGroup 6 0x1fc9a68a1902aa2472076c04300022734041807f00c220dc34f897713d102be0218001139a01fc29b84a1015e280c4fd9499024a01c2057c043000227342f1807f283e1a7c3f686d9015e107437c89c8815f020c4f48c6913c1020e021807f010603b40df80011ec227343f687e50db23c1c0578c5b13c6208c37f40af8106010c07681bf0002273405785e30d5a1bac2f589f3283e078c04040ed815e010c04185e30cda1ab403f807109fe48b400081f1139a1bac2f5875113e6507c00540bb98ce097439840af8086020c2f1807f1ec202ec2b081bf015d02ee021807f1ec21fbc3d387ed0db2020c00089cd017620cc0d889e2817719b403f8f610fca3c1c04180430002273428487ed0db24c34548930b21de4c9c411850b084a09ec2e4408380fe020c7b087e70fca1fbc3c187951e0e1e9c08f807109fe3ea47f6915b20fe46aca4d90d50fee1c3c0da83f507ae0a2407688230175047e02181d300d2244a041c04303a6315403f85370106244c05680690efe0122034c4ef030e01a2041c00b010601c44d2804303a61ab403f85370102115487c82bd0d261dec489408380fe3d843f787a7008614dc27f8fa523564aec4e6886525a6276203fc9150042271c4e284f329c2268a034ccbb1fdd010e4e38021808601a403f865d08ae1154853869f0fce1eb44ea80210d3e01a403f804302921f9422984470106155c6274083858e01b433886d6804301fc03484530086052427a869f0fde1e9c3f387950f5a11540388447004245cc2be834b1896002c09184af00da2d8c27d808281431774137886f04e501fe050805300d204cc08f807f00d20284029869f0fce1eb4a4883452362313a08fc0430142014c89b806881431a7c3f387ad004201a4103857d069612dc005407f8d3e1f9c3d6857d068a01a48b98c4b1102255a010c0210142004c34f82bd0fce1fa410d811f0aae01fc6398b2c823f2c9c050c06909422c7402185dd00d2520402185dd00d20b5465382bd284a42fc187949f02ee01c49a7908116d100860348043004202840fb80530d3e128410387e70f5a45cc5949047165a2c745938b21108e5092050cb2900d2344c021402180d22ca402185731a260082034c06903ee004c021818d05a901a603482090142010c2ee869f0fca3c1c3f387950f5a0af4a128257217e0c3c0bb8f0919b2179c2e983bb20ee01c4546918f00a501a6034869f0412385c3f482bd164e2ca4050807f8cda047a034c69f0fce1eb4034820704121cec34f87e70f5a45cc3f28f07008615cc4a480a1005201fc59340698d3e1f9c3c180690016050c03893570411050e021817900a501a625e8053014219b434f8573041238cc70b8fdd0aae01a2050c0610412385c5964069808620a4590892b164d017627080708087010c51c8e17146d010e49185730d2e30cc41c401580ba35d46b682791ab2002c6908d870a8a10ec20093c90fc203dc013801501b647540a1804300d24ecc3b4897d24f236441f883db014206b40b08d5680bb35640058769073606042a2843b004e0174502848880bb01748024181873a1c9c752412d8d02460c22e8f6d2376181c14c82e1025a060424694650816053a102c349001507fe5808aff14da2b520fcd41104e104466298110808330a45eb80411f5507d62278f5b22461fec0bb8795124a46320f9c14b107107be8f0807083d7060c12b85c30e62174c928856728d505e62f0817883d3041c63041e7883a4b040bb90b300e23dfc4a9412f801a1604811868d001a0c7c0978fc883cb178c15e820f04a608c483641e3a0460af43ac9112839f3ad475884c71c5101b60368b4903b2073c0138b451476178458e894d02f2018c6898071168608241de83511c9a48045a7406d83b2073c0138b451476178458e888505be2d1c2aa894d02f2018c07982571a2601c42838b43169e082427f867506a24e74005806d0ada179c35887fb0f5a0b2c2bd41cf929a07945a281e71692155c5a58b1d1382073c90a87cf0f561ed40f18b4f0bd64a1c5f58e4f00e1078e0f38b4903ca2d145a581cf0f9e1e8458e81d903c63b7c5a141e383ca2d145a592150f661de458e81e301fe002c03883bd0e09079e51d81d90bba51c45a18257151a09540f28b45169628ec58e89c1238e073c14f87cf14a5079651d81e5272225320f2c94d03b2130458e8b4b03ca2d0c20e8b4914760764442800b027e2d1c2ac934d0bd239bc3e7921b00e2086c1dd85bb049622a209fc5e30abe41548cf80cf258e369409f8ff91a09079651d85e3275207620f1c4bb03b325340f287e703c62d344428b1d03b213d4099808103ce2d3c0f48b4503a611ec0068a3a83d3073c4e041e783c607640f287ef0f4e1fb43b387e70ee61eb400581e7168a3f342598b4283cf1ab45a681e303b202040f287ed0db2002c02f82bf169640845a341d983c6002c5a6820900c22d3c72981d91689079634f8b4c83c712dc5a681e3168a08240308b4f1ec21f9c94f8b1c83c72d340ec8b4f03c312dc03041d994762d344a6803f27222d2c5a4801304ee0afc5a341cf8f5a073c9098b46839f073c5a1820b0f2a1eb48b98b491476095c2b388b10bba17545a78fc30776191c8cc80cd1299073e0e78b4d04161eb48b98b49147651c44a641cf84161eb42b99173169228ec60b82571162))))) (q (q (q (ReplayFast.packedGroup 6 0x1c624411f800e2d9a08cc007170504560038bd6821b001c56a40ef800e29aa076c00717c503ae0038b2a81bb001c60440bb800e2fba057c00716fd028e0038ac48143001c5034091800e3222045c007170d020e0038c0a8103001c62e407f800e323203bc007160501d60038c3080d3001c5804061800e273a02fc00713e9015e0038c2c80931b54700841e808f1a3418f927308563db415e83070112041441f808b0336063a021d3d101b1003e279800f06460c84466400f921e1b1c663923a801b0614038400988aa01c2003c00903c2001a004c00d0012001c03084f502961a5c04180811072015c95e400780860034007800703a600249c8804918aa1dfa021c00d000e074c004939100d100860fd81fd0471001e05d8697000e008400685dd008e14c402182fb16d6462c55e40478012001c0069023008e13cc0a5807500ee2a3412b814d00be30fa03bc6970012003402384f303e501d634b8009001a011c279814b0d41011e00680470bba17643974047801a00840038009001e1a7c3f387950176408c15e8a8d04ae053485f807124c230fc0bb818300be28843018c671efa174c32e8137077641dc2668c1f008b13fc599400f8012001c006804300421a5c005800f01221a7c15e90230fda1cdc02285dd151a095c03c814d284a081c4be8c3f1ae60a7c123824900ee01d402f808d1032011c85384a10cba4eba02fd46b15f9011e2d8881913063a541278ddc808b003c04882bd001a001c02386570ade265c9678045001e024400686971072176418d8770808b011c32b865d001e024415e85e7021a0c3c02240478012003400780910d2e20e42ec80630d3e1f9c3ca9023057a001c010805f0036265c03f85e70c0a180c0228047061e028c9be83071be605dc098904509ea028203fc00f001a1a5c41c85d900fd017e006800f0d2e20e42ec805f00ff174412c877080bf0024006800f01221a5c41c85d900c6085481182bd0042179c3018047008a0c3c9be892f244204644c181f1135e39aa022c0211e122dca007c009000e003434b85db0ac24e4402f804500ae441ca1d92c7053a426a004c007001a248c05780090106003a004c0af12460034a728009131a0372004c00d1246177400380af00fe12bc004407f815e0034491807f09421a7c3f38795037e01c44a88805129901fe057800d12461774003800980c20022029c601205206aa012c0eb03a900660258f1d07d5003e2ee80190011001e0068021000e0094007807f00a63bf4397405380fe001c0108025001e00340298c950e5d014e0038021004a003c25b807f000e08540308025001a014c07694030bfe17340fd873315361ea2076c07f023d0286038898309963d64606407f801a159c60b825700fe0084003897d214e2a344a9407f81420032012c2bd000e0454397811500fe001c00685d9004a08540318052804b1a442b380e91bd6136407183bb088e1a7c3f38795004200948ff80ec804b1a442b380e91bd6136407185d9088e1a7c01280ee81db03b4038411f800e1cba08ac00d0ace1a44088c0e918ce1cc49d5873104ae04ea077c7ef0f4e1f9478387e70f2a0084038898309920eec6f590650bce114463e8bf920ba327a076c983099101fe0068567022a0464853800d0ace045434880e9000e00342b38697107237ac55093aa800f00342b394e50bb6001c15f869106c601fc78b90c501d101fe15e8006808b3dc40e94007800e1a5c17d8044802710ec7644007801a53942b3800729ce49aa003c00d0bb6004c8cf800700861a5c15782fb076a4eca009c00d0bb6159c7b59403258e305c7dc400d801a03b403f800121c1003600680ed00fe03bc09081110026047c4ae895704ee2552088c0b5069a004c34f820900e2047c15e8111285204945b141118d3e1fbc3d387ed0db21f9c10d8111165a22bc0d841258fca3c1c3f3821b2852295c5b0412180fe03bc00680130d3e1f9478387e70436047c15e816c81df4384076c0ed09d601fca7080ee81db004c03f80ed0406003409082bf165a01c434f87e704362e145bd93191701048603f81d301de084410780ed024200344ae412180fe455c15e922702560542077c0ed001a292a076c0ed002601fc0778f61001a0af4090811f83c60bba077c07f05a603b652280ef01da01fc13b80131486128c15f40ef81da3d843f686d9001629142f78a3681db01fc1018a4680ff02bc006802116e619b403f80130d3e1f9478387ed0db20b44010804316da224c5b79327261643bc54882a101dd01fe03f84f3020a02ee0108a4080ff004c00680bb0d3e0af43f28f0701da01fc038882d09de061c18790c3256503b60108b7280ff1fa401084ff141249249ba807f09422f7c1de8c4c80ff30641de8bd4801b0184006807f096602ee0108b5e801b004c03080bb09420afc00680ed00a502ee491800d8026018415e831f206a0c1c0c19073001a121a03fc06100fe128400980bb057e074c076c20f057a40d40928997025d02ee0308013004202ec5b784a1168a079c59140bb80c201fc68980af8042254a03fc53721c1010e4d1804300fe15840df80ba81070184653808080ff010c041800101da02bc04082bd2046078c0f2899700fe287c346831f02aa04947e4407f81da02bc040869f0fda1b6402181e32046002c00089cd0106) (ReplayFast.packedGroup 6 0x1bec870400180de017c0008003000a1a3494b8319206a0c7c15e8b9b24ea0c1c056842b013a136c0cc4005800201bc00291e304750016000806f19c9000e00085e10c1a000c32c868d038d000e00185e10c1a02c4000806f00a606ac02386351e02187c13740038bc21834082800100de017c277886900f61ae40018c4322821402001c07b13a20012000c06f00be000c621832300222fa4000801526b205f4434817f26620ae432d82bd06121b0c12585e7098202f605780b983ca07dc08b8653030228b200ac0110006017c00a933100be0c8c5f48047000212d44b7401580be000c1918011020a01ec362852509ed004600183230182034c06380110c6e18d40d586c70cb60a942ca830c8023000c19180d3112a04ec0e48f468007017c0018f5123c6017c25b80108007017c05c91f301be02f42f08089020a038c9e0863b01b6040407b80fd0bce458c78f824b040e03bc00180af1cba07da001c20701d201bc85e910f0016017c356862902fa228498e8d891d9e005424a80f310ba35d40018e0681e706bc15340ef820a178402f93c101ee3c7c103916304962a0c31d85e7020202240b380e992ae39744a940e380de3f4c82c90a3002e1b1a06fc8950b4a040c7cb40bd80be438204ec18f1e0a047404e40b980be40a487080b1a0520224014409d8ae203a204bc80b02e63b5203cc51f00e101be303807925364bb402f806f20524382037c06f23060272037c0791eda181c31f806f025a0c7c17d406fa40601ba03cc079098206d47e2813a80f301e42f0812d027501e67b691bb00f23f6c303863880f3181c02f80bd019610f431c902900be1784870405f897e017c07784bf041901ae03d86c480bf12fc03580ff00e212fc05783bd012e01e40c0807b01621b0427c84c90f2e1ebc10181f70e2a017c8b940b1897e03fc03880af077a080c0fb85e70c0e29740f287c10f5e2a6425e800a80bf082c02f4079897e080c0fb84a300f1025e25f94810bc204ea035c0970c020d4c07f8203126e02c403d80e30d86226c19082fd04b6359411e81a903ca08540f182fb00d502c62ec9480812f03fc4964079815e002c2b980ff0fe2126c03885e700f205b472780ee80f3005c817404f9abe4d048b64017802e08340fe4017841a013c0a4804f02662a3404b804f2806079400b8c6303ee15542f0826f055209cc09a820d061e056403c80a9199a322c5158f1917ca02e2027c5e1012e005c137827301360aa41558135041a02bc00081f7009e02c406f80710b6a04cc05480f3063a40940bb81bf01d60ef411f40f380e2322c5f08a2b05f6197c17f925f17ca407c19890b5030a073a06fc0f3191628ac17f81d1214102c602785e1012e005c13782a9055604d410680df01e6322c268866105fe02c427440f3a3be04cc1e488a881bf04cc106804f012e0c3c00080af03ee155c05c830b002e243408240b985720af40a1808a809f178404b801704de0aac09a820d01e5005e04b820d0172005c1918321063e00440a4800101be04cc2f081592446054c0d9821705f60164027817481bf00a40088ded01be04ca0a8c419001505262428fca802f025c106830f02a2005c045940303ca07dc2aa82070cea03ac17683510af604cc3d58a8d1e0e052435a41518266025c2f09223040e02bc00081f700e205440bb81bf01d605e62258d4482a304cc04b80b90616054405492f282b30b144ca415180020b0c10b414380e205e40a581f122a1025e04b826104ae0c0405c800103ee04cc0d1819f09ea048c03080eb06260822079c3230022201a04bc13301e601c40ec8301017213bc04b81a281e7083407981d9098a04cc434814281e70764079830101720544099809784ae000417e825306020a5404b820d06223b8c2778c11014e02a443492b3101e05641b381d10442101c205834282a3462409940f3826601c412b80af03b200040fb8557052a092c10680b90bc205441918d1301e6061406280a70a0207e41038123119e1eac3d987b50f1245a4994811482a321a40a841d98266095c057800103ee094c1808295012e092c10680b9061e17840b38275014e02a4079886903b20c748ef91f30c7e179c4ef860925a230840f287c10f7a047c03887af0ffe29fc0e990e283b317842a582fb290a01820b3c263042e01640fc40f38646059a05cc1c303fe02e451581050a9a0aa4155901510d200fc07981f7005202bc06c8ded00c20824075806d041645f205cc1c303fe0aa4155902301b20c7c14f830f041a405405c82bd2046095c609940318ae319c4cb865723d102e601f81f7015e21a4045811f00c20824075807d041602e40ec85bf043a4a140f281430c124d6a106c5e100c604ca0ffc5e10c8253e467a863a82cf53e42f083211a2600440b341fd90d204ca0fdcdab00e1001e00381fe8083001c02041f7800e2dc201ec0070079045e0038116813b001c04e41f3800e0d020f8c0070b45079e003851283cb001c5bc41e3800e26b20f0c007153d07560038bd283a7001c5e741bf800e2cf20dac007115906b60038c148337001c2ae4187800e2f120c2c007173906060038aa482f3001c5d1416d800e2fda0aac00715b9054600393de8297001c4834149800e4eb20a1c0071ead04ee0038a48826f001c9544133800e256a097c007181d04960038c588243)) (q (ReplayFast.packedGroup 6 0x297409087c109421ebc3c281ad1666357c1669328800f02bc2f5803f03ee155c27f8a6d008e03b425081150896001c12587bf227a496c086400789fe18a4184830b061e0ae415e91510cf2001a023ca6d0c52113c33b80470ff6086c3b091bd292900f604580510bba095c8c690bf061200f432f82bd18ce425c068829d0ff2047c19c871f03ea3544036405180ea028401f808b02ee04f403a81a9012207dc05d8051094201fc0908a8719fa448c057835503c9014605d81ad1666415c2be81790ff61eac0578793264a014203ac13d02ee022c01f81f700ea04440578557015e13fc0038679057603bc53685eb258a448c3fd80ed0f2a1284897811481df03741de903d01de112c09284a100ad044603a808b09fe05dc0888db125b20eec2f390b10f36200435886790145044609e8075011605fc07581971456171203ac11100ea1e543d0808b027a13fc82e8118832f04640cb8a6d015d01d6088813d02ee022c8588075077602bc2ee81ea8223022c27f813d02ee044425080ed008e3e8c7ac4111827a05dc045803f03ee0af427f8115225e1e643cd87bd100207843488199015e159c088419981ba06cc66491090d6d04f60bb80eb002e022c01f81f7023e04f4057855700ea1e5c3cc87bd22d2092c1828d13057a06fc0e080a2827b13fc00b8c171b624b64a1281e50776179c3b19243216101d61de90b124b24c3c09084a1166501a6041807503a60662029c25702b217743168a530bce0a7c9288f7c807f078c034803f003e4e4405780530279060e08c85eb0115014e0758119011611e40368053007607242508205037d04f60f18069007e4e4402fc0af03ca05540758559011647c402f80b2816b4e0c075407386160c240e882b6808b0ef402f804507a901a60f1807324ea0bec03440b3841212840364069816600fc0f18073016a178c0319391015e04f406280d51f8e09bc0c181e51e0201a20c1d143237104f605985e3027a060c13a413d8bc6078c03980b3027a4e440a4803f016a018c05480a7088203640bf8323202e162c1ad819b035f06bc76041838bc600fc0f193910292018c057913f01d60ef408c8e39023d04f603180c328860c8413789750522196c36440b383c601cc2f18063007e4e44057820f0166035ca2192a702920bec03081f30146079411c918a8167083c01f81e300e602d42f18063272202bc05980c50292079c2af868903e60af49608183027a51ca0f9c2fb01d6047c1de8ec309f601b45ee8119083a10ec76041e7841e078c03981e5046e49d417d80612316028a059c20f007e078c03980b50bc6018c9c880af0166079411b927500d30bec030806923160432059c0630d1202cc15e923d26b2450a059c2b505f6018411a80b305824eca059c43b03361bf4059406985f639e40f281e70ab2462c6ec8068816b178ca814073807e178c039834509f2018c9c880af016a03ac0e3c3bd023206fc81c8799023e1ddc3e340cb889606fa039d391015e00fc07581c70bc6032c06b80c500e6467c0f241c7a72202bc07583bd23ee071c2f18063007e07cc04980a9014e11040fc819b1dba08140df8459254907e6031919f03ca01cc069944306421cf47a78383213507ce0759391038e178c03180af007e07e41de81f283f347dc2f18063007e540c17d81f9057a4b0421589f703063a9c39e41f985f60c7c2158d010e7907ce8fb85e31b86499c89f8441233e08dc74b80fd1cf235ec121806083c703cca70407389f2149c03981d98bd20462039c55900e601b20a3c08f01e6051a0e4d3430fae4c2a0e3c407029106ce06e85eb010506be76384c71c5906ae3bb93428353082c0fb413782fa3b2203fc13700fe13ec040419988961352005c3a30015064e1d0800a831f0e64005418b882a002a0c0c39b001505f61ce800a82db0e7c00541678842002a0b2c379001505362628534829313141e8407189c601c20a3c4e500e1050e2738070826b062c038412d879601c208ec51100e1045e28a80708217149403841038a4601c2080c46100e103fe231807081e713bc03840f189da01c2077c677201d03a62ed810a81c722c43c840df8002442a06dc0930299031e80d8610817b230c0c9406580ca1c0a05cc6a90e2502c62c78164813b1ab43754089a5e225e2037c41d18b63cfc22f87ce80d741743d0879f0f06120a02fc5590cea11d41de844b0f824d2c90e908680a7178c1b18bdc80a31cc46d88567061e44e40f2404781ba020c2828f5b25ee07842f39083015d00460aa861d1de100161db80e080070d2c00540018002000c2f08105016218e4320860b14420c8c00284ed0a4a01aa002c003016200042f086390c1619045108c430df60224082806f00a2001423b8ed5096e30aa002c001000602c42f086390c1619045108c4300be274419182ab0bce3edc37d808900de01ec00880050572051c184824b008e02f2028c05f000602c400085e10c72182c3208a211886274419182ab0bce3edc37d808900de014403d8011000a05cc15c81470d460c24057824b0171014600180010bc21904037805f016218e43058a211886274429882ab0df621a425c80af05f616d40788e790ea607cc02888bb06b2495476540478d46130400a8ccb012d005625c84c106cd00460028d5520f5001636086c5064641ea001c05f0002) (q (ReplayFast.packedGroup 6 0x2602380091a16011c250800f007e07dc00885570086023a004c0470942003c006800700320c8c008803f03ee010439e808f0011010602081028013001c8ba83210e5213d42508323002216c401f873d01b2002407c8143155e49a476a4047800e0064007800d06460c8401f80110002014404780f30206011c0d181b520a1011e04992ca801f001c00c800d0d7a0c8c190803f09e6145c28c800f0966455c06c80a702f6068c17f805b0a8a12f4279817b036e05a476a400f8a3206d47f1400d801a12cc003800d00f61b042f384f322ae00fc03180c9003207dc00885570b62000425381df097a2a4c0a58989030a0d9c20183ad0172003c0bb82ff02d602fc0dc8eaf1d6a382424080ec801b001c0088001007e011c028808f01e601c40a3800d020202644078cbb009101460fb80eb077a046408f820908960d443e387750f5e1e146af82cd08dd011e01f81f70022128402081fa808701b407583bd089e028c7a5811e8083010c08f803d89f601b200cc011000e00fc0fb803d00320104023808f151e0c1a023c001008e1b2434481d903c9011e0fb84f90087155c05180eb00da0aec1de867f2241010600084a10fe241d427c807901d608241a881c6803300fc0fb80110aae006412585bb0f821ebc90a8060807b0064125803f03ee00442ab85e70b761f143cd804102ee023c05180eb29de00f2020c03f03ee004400c85e704a24bc42d88007060e196c36280df09f20104079810b01ce450c13281dd22c901062ab824b0b761f143cd80a301d653bc8b680b2807b4c3c0594019860a196c184808f02ee00fc0fb80110aae001c36280178d8613e42f380b48023001c000803f015e177445881e9194e095c0838531187e483417d8e791d1a371c13f81ed2012360400c8903010a0c840444007800e00440c680ae80230044003808f011a005c250803d00ae112c02f403d802e128401f81f70aae0044047817700d217ac07583bd269606fa00bc06d002e0c3c008808f02ee4d3c0454017802e1284008808f0082001c00b84a10022023c0bb84f3011a00fc0fb8043060a4bec33082b9057a07c402380af0c6200f2023c5570f86011a021c007094200440478177011a00fc0fb824b04ae02bc2ab80430f8a1ef43cd87ff086a03b4041916b01b9005e008808f002e4244057805100bf00fc0fb85570022023c0bb8007011a060c05f80ea80a3112c10440178022023c06580070022023c0bb808d002e1e5c02380af0bba07ac1dd90770411011e3cb843501d5005e01f82bd03ee011c0578557002d011e3d78745000e00fc15c801102fe13cc04681f7007a081c167812321fa07940ef817b018d00f62ee801f1112318200bc08b26de028a008c00709e6023401f81f7002e00441848fe1060e092c12b82b9015e155c02187c10f0a011c25081df007a0682023c1f10f860106227806c807b048c0df844b08de03aa008c007007a011c01f81f709e637fc0578557011a13e400b801f0022111c330830b0496094c02184590f8a01043cd916d01d50046003803d008e074400f8011005e05745d4404789e6151c65e4011800e023401f84f3007a37fc0e8862309f20c3c00b801f03ee203c008804721d62f84194865b0cbe053414c932100bd011e0578557057a06f418581e502aa092c021913d0f82074c3d788ea8023001c279803d1bfe02bc0e884f9061e005c046803f03ee1284257814d01ae2f842058073037a00441258155227a075201ec0070966001c0ef8051061e001c2798cbd03460684091803d00ea43ac16284a7008d01d604d8007007e005c04681f7057a036c18580af0496155c02187c10f8a1e143bc93290a520452021c5bb22d206ca01ec00709e6068409181a3061e005c046803f03ee074c0c28187007a0af406d830b015e092c66480430f82128c33b87851eaa04ba01ec00709e606840918cbd00a200f4187801f21d62ea432d82c515d6011a028c30f000e007c27980d301aa076c18e81cd056232f40288989101d014600384f3197a005c00f808d007e00c40178051094202f42518625030a0d9c7be81491c1501460178123000e13cc65e8d0b008f07c401f8017003e07dc0a58047217e3df415c85e701161acc3fd87430f061d841678575265206fa023c017029607c4003808d007e07dc0578557008e0ae43b087fb023243bc0454047807e07dc0578557002e052c0f88007011a0c2c12580470b7647143e08081264601da023c183015d010e0e99345030d00f63308007061613cc8aa826501cd005e00384f322a6001c00f84f30152029c01e811d002e045c0214017800e13cc00f80a9007a029c00b403d801a01c4080880e802f001c2798dff023a48a401e808a800f001c079808f003e039c00b8309060e094413286610346050c038840720a1005e00b800701e6023c045830f007a094c13282fd0346069479881c300a2051c0a18fe9020203fc0234051815e0eec84381e50d2206246da83cf001a011e0988f2a807b0c3c05780f3011e0c2c330865b0cbe0af40a18071077649a403987f9210e0a642d781e4802f0334003c051000e00f412b8309002e046201ec051011600fc0fb80af007a005c6898047077a03aa023c30904963f842ab907901460714104403d8232001e0458051007e07dc01e80af0bd6001c05d83bd08f2) (ReplayFast.packedGroup 6 0x82410584ff009d01760018a4280af17845214039957a00e40018abf01a602140448ac1041201b46c28ab28073179c56185eb144a1ab4560800b98ae177412b800b25b1000e00185f10042021405580030112009c33a806d02ca08240458093157a2aec01a8dce8043022c561400b80ea471a001c0210b2201c42aa82bb05a219d42c780030d5e0b5c00587610f1a122c043400b8016082422480868017111c250806d0106113c078805d007e384a001c0210b22089c1128071012e1d343b287fb0cea0aec16d8f5f03760214104805700da0254001810f089a1ecc0528789006a002c238803900c902562aa8675012a3dea02bc555057619d4224805702263e3a04bc675057601c42aa87610f5a0084112800391d6025404180031379025625080a5006a0822010c07105760b44010808504120204043c04d00d9020601a85551da100860388555057617dc2f38021061e029404194c50f5602042bb8b2725b228da041c06d089202060588208804319d416c874d0dba1d8440180a500da3e7c224802080ef0c3c5be92d9148d01c62fb85f10bce163c3568071004e2df40748a4680e30b443568b6f11322db452080678bb24b6484b825700c22f8432e865f0cae4b940e540618e0e4b6484b82571456197c2584005812e0012026cccb0009012e0b98004809305ac002403f82c20012016c1710009005e1dc8016804b186420580ba804302e41364019841225244a9802112a60d444aa801912ae45f40534021857619e402480a68033001449182570bba02bc06d908301c625642f385e5053e23a200bc07701cd001606480ab0032005c0388005011200b4888815b02ae057c04280270042067c07040218e56534c9d94019802e01c40028089005a44440ad815702be024c0428019004e000448a819f007e2ffc01280210c6a104c5da82f5141600d44f8403f800a056c0ab81ee804b022400b800101262ffc002911102b6055c0af80710032009c0cf802101ee32bc9e040218042025200cc497003100866ae803e802f022400280ab0126005c22181530236020c88890ea802f001405580710032005c0af80048037059c0a88b2880330e441c9802f01aa054a008c08f0021004e0798104800b01c40558005009a024c00980191346009c2f08d13020a0d9c4778d77003606743f58dc0803735dc3f581750252370200cc093009a001400980270036009410a897d020a4ecc079802701a20aac010903f25d64f2400c8191032a05d2010c0210129009604980050026009c00d872a804302241c8401b847608e406b8f5100623fdc040401388763b2400980211cf100160428093009a02ac044816902de006c0138367000a01840f74005800a3b240008151004a021c00e8391000a3b2400081ef17fe2c740758ebd031e3ad2012cec902a2062c06180c501f641f4904823b072638f40778e79163a019c0f780eb004a390200dc01b018603f411d8ec91cf2004e02580a90026059c48b8bec815327345fe822515a5012e0a8803b1556273200dc04b033e05fc043801b04721bf4025819f0152521400989cc81533f1c1578f93121a02a2026c08501fe009c4ac809301fe2454055802700e201340b480f91d922b949d98749047503e6055816712a1013604980ab00e203e40268e791d92059c149404d812603fc0558027184601340ba40ff80e2022448a8939129601b422489551062254a070ce7901fe24ec4a0803501c23adc801872a81ff08944aa40f9812608ec11c80c31d66006c87840ef9d52063c7554075a41a28aa009c07500250176793910d00b903b64b4815102ce25aa075c4fb0ead039e03c8ee08147028c6fc40df8412005601a82051645001e00a8006812f025c00340dd827e001a06dc2df000d009e013800681b30f9400340d38272001a068c36b000d033677c8006819734fc00340c9a1e6001a063c80b000d03067268006817f341400340bd82c6001a05dd281000d02e625d8006816b1a0c00340b38d02001a058c4b5000d02be17c80068153069c07380a904d102ae2608006814f001c256806c814b12a400340a382d63b22050c08f0611027649781d681334dac0474093897e001a048c4fb144d022e9ae800680b702245b48b85041201b44578b2d040a016c79c4089895a001a042c4b9000d020e87f800681030e3c04a407f82ce13ec33d8165200e50ba03dc167219d01de03b8d87031e363203cceed0302364a03bc16d02fa3b6a00cc019039d01d60b3803b13b9005e00b8ebe80e74bc42ee81e904ae318496c8707061224340a08888805b08ec11c80d3005a054a038d183000d01be04e80b1143101a6742817d1d05017e003805f06cd00665f38181003101860368b5f138a2aec88d8b6080bf009c21d405b8f0e1e0c36c87a10361015e22486770dad010e2f18043002248cc0a14007800e04ca028cf3921b605940c940498892186a023c1ab0f0d010e2f1865d01fe49ac8624041840a3ea201fc1af17ce05f400ccebd1c56131c75c4017826e3602008c1431b6a01c2007c25725b236c420483090bba2b840078011026a02ac00e80d08023095c96c8db1081217740638f1b249d003e12b8305058a0c246d880c1014a51f4096901e801b13fc037400988120342003c13b000e0024960808f02ee1a3418f803f03ee00442ab801724e9)))) (q (q (ReplayFast.packedGroup 6 0x24c00d8015001e001400589a3002225f400685e70bd6420c4e5400b8006002604589b0800f021400180930036003c0458005000e01bc0048915001625f400689b7137226cc33a801c801b021433c8209003a2712005c0850116003c0498003000e245400480050c3a3a042f180cf0422540c00f802f0ac649aca3980b700be3fe43af89c88013000c4d140078006001400380e91345001e007808b000a085477d80088007003c0458005002e085477d8007000600262ee8257001651ac61f85e500aa0c147f885c280070214001808b001e001c740801712fa0854049801b000a1874004895504122afc5b0867900390026042808b0cea3a2411282091576007449c4003800e003c00b8215002a006c04580050bce000c2f5800b16e9001e042800f002e08544be8093002a081c00d808b000a082400485e70bd6420c5b18b6d12ae008c0478177000e00dc8ad4009810a024c00782070036003410482bb0cf2005c10a897d000a00645af89510046023c0bb8b21028a112c0bc83511ef62d8c772855300121cc200cc085001e081c00d800d041219e400b897d042a001400c801d8046023c0bb84ff2486456a006c08b0036005c01c800f042a25f40498015040e001455e8abb1272008c047800d1565005e0428017002202d4049801b0116082451f801d1c06175c04483450bce00ae786806c803b024c8704017810a024c00d8015000a005c01583770412290c44f8b6101d22dd44aa801d164a29b40798042805700b400b809300360054045800322721ffc55d86d918b62aca00bc08b061e00ac0188a250116215c0498abb0036005400785e3042224e404e802f0ac648cc935801700f500c6015802d81162afa015c085061e024c00d8015001e0014104802b16c2290c44f80e90bc608445ba85eb12aa0274017856324662c949358017040a01aa015c0850412022c0078e810126006c0028003044a3a2430e80e91c0628fc04483451e1a28ea008c011001d008e79a801f00b20154016819e803f007c045803320c604ac539815920fa2f84806401d82ee026200ac0851676013c044801b001e291c00a820700da2ca41a8807d22fa3c342f38076802b022c561895916de022c00780111d02273400d800527222ddc30e80030045004604282110bc6022c8cf80bf066202ac1b4400f810a00540078959148e00ac00d8b6f20aa4ef41698b7d16522ddc32e8563000601140798010802b02140078959148e00ac4e68b3b0036022c1058ac316fa19e415d855716520c4c6af81230f5600b45c781ee801f005400780850ae62a541048a3706a200ea007c08504120054045801b003a003c018800706a215cc105803b9cc202ac1b34037a6821cea003c08504122acc593820b242a19e415d85eb0aae39743d88f910fb2092c18780068063022c00285dd04ae018438382911c3100ae383808b000a01d4039400f810a0054104801b011600144a4802b12ae31843838075001d00ae90780ab007500560188015003a006c0458b231caa41549de8b27164a00ac55940319482248c72a80930159005600a801d0036022c0498b5f1576395482a93bd16c62d84015c65f024d00560428209003614dc20e802b015600541b38e34805702141048859068a00967ae80a6803b021400d8005122a268c00f801d138e395416989cb137a271453680f3011e010a00ec093138a02141048005122a007c4d1801b137a0d4494f841d0f9e20bc02989ca8037021400280ab0126016a00bc4f909fe051a003c44b014100160558089000e007400d8005002e021415d809300da082433f802516be082c99e8b20804b0214036844f0412059c018807f09f647945208b6b005622c43d087a516da1d8436c85b30c59005e0428089000e007400d8093138a059c036820911de0242002c08b1362021400e802d0096012401f8089012602cc21d8367000a005c7938025029e0e3432f82c312fa01343b48ca124da03d4166809e8063059c01a803d144d006e0428b3b00620074003809316ca13ec01b801b144d00de01a8b6e806302245a5401d810a014401b80070112024c045806d04120084594801b09f619fc00e87db1e922df40b280d916ed0076049843b006e012c0448345040a005c46c80c7004a0e34018801d00ad014601b804f81262d9201bc0070112022c049805100ba10ec01b804f018e032c0318eed1d0a2bb41128b6080c7024c00d404f810a024c003805100ba10ec01b808b019a178c51f4037810a00b4025803f0112024c0458167014638546c98e4b021203940278d930116031c065807900d2289c27e84fb006e088c5a3405d80a2001c044809300da271427d8167144e08144de4051810a0822027c0cd01b21cfa026c08b132100ae0b3853a800f00b4024802b03de013404280930876012c00b83452462001c04480ed12460374036805112a900ae01680490112031c0129071071a07bc018802b003a013c02bc58901ba084a027c04d012610ec0768953006a3b82026c0851295006e00d8b2100762d92014c0390052024c06980ab009a0214027806d041200d42248f390f121e0c3268557148a15945b1404f8126021402680ab16be01b4104804f002a3d72027c151164500a60018b6b0006272402e80030bce015c3568955005204140338063208603cc5ba8b2516c2) (ReplayFast.packedGroup 3 0x2140458209000602ac01480930112037c0158b5e800300240088007001602ac0428209000600040098b73011a2d7c59180df02a20032008c0110017009c00b800a8023001c4a9400b800e000c01389c68013268c003800b1481001e04282090116004449c800700320024008855500060b245129213158e004c3d8867508961f62003c0090416004404980010116484c3d687cf1272289400a8abb0042215c20e800700a62b0200cc00900220c4c00ac08b1565002600480118156029c15d8080801f009c001400d89fe289a002c0010009002e0138016800f0d448cd80c1013603cc04780bc8007000c48a80070006)) (q (ReplayFast.packedGroup 2 0x179c7274005810a001c1048035000200145b08b2101b62d8c87089510026011c7d44005810a001c1048035000a002406d800b010a08240128b2c801743840428209006a002406d800b002600944ae400b810a082402087870eee4d0c0068b8080130214104800116f63d740448b46800f001c0028b72800f) (q (ReplayFast.packedGroup 1 0xd40008003000a104c0048151164a036c593894921c202141048013137a082c1004009810a082401a800116c22c8406d8b6321c217844a886390026) (ReplayFast.packedGroup 0 0xf0156024c04280070412)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32072 : (runProg 6 (evenMask 217) (s32072,get4 s32072 0) p32072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h64 h76 h84 h90 h93 h96 h102 h108 h116 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32072 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z5173 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2012 71),(R Z5746 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2853,(R (R Z7200 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4434 u32 32) u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5282 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z5845,Z2207,Z2207⟩,⟨(R u121 Z3045 121),Z7615,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4654,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1487 93),Z5506,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2405,Z6294,Z2405,Z2405⟩,Z3390⟩,⟨⟨Z629,(R Z5023 u14 14),Z629,Z629⟩,⟨Z1791,(R (R Z5649 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2596,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2596,Z2596⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4142 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R Z5191 u84 84),Z922,Z922⟩,⟨Z2047,Z5779,Z2047,Z2047⟩,⟨Z2874,Z7337,Z2874,Z2874⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4453 u32 32) u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1189,(R Z5302 u22 22),Z1189,Z1189⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5864,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u108 Z3107 108),Z7715,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z436,(R (R Z4920 u14 14) u84 84),Z436,Z436⟩,⟨(R u93 Z1594 93),(R (R (R Z5601 u32 32) u96 96) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2440,Z6422,Z2440,Z2440⟩,Z3471⟩,⟨⟨(R Z701 u94 94),(R Z5056 u14 14),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5672,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2658,Z6924,Z2658,Z2658⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4223 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R (R (R Z5241 u22 22) u32 32) u96 96),Z973,Z973⟩,⟨(R Z2080 u102 102),Z5796,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7450 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4490,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R (R Z5439 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z5990 u28 28),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7754 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4960 u14 14),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1704 65),(R (R Z5617 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2481 108),(R (R Z6646 u52 52) u116 116),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3547⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1894,Z5697,Z1894,Z1894⟩,⟨(R Z2745 u61 61),(R Z6993 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3805⟩⟩,⟨⟨⟨Z88,Z4350,Z88,Z88⟩,⟨Z1105,(R (R Z5260 u22 22) u102 102),Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z5818,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2963 121),(R (R Z7544 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4570,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,Z5476,Z1372,Z1372⟩,⟨(R Z2342 u125 125),Z6118,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3351,(R (R Z7810 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4997 u14 14),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1753,(R (R Z5633 u32 32) u96 96),Z1753,Z1753⟩,⟨(R u121 Z2538 121),(R (R Z6791 u52 52) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3649⟩,⟨⟨Z799,(R (R Z5143 u84 84) u102 102),Z799,Z799⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5721 u102 102),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),(R (R Z7051 u52 52) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3931 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z868,(R Z5177 u84 84),Z868,Z868⟩,⟨(R u71 Z2019 71),(R Z5750 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2857,(R Z7249 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z194,(R (R Z4438 u32 32) u96 96),Z194,Z194⟩,⟨(R u7 Z1149 7),(R Z5286 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2213 u44 44),Z5850,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3055 121),(R (R Z7632 u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4698,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5589 u32 32) u96 96),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2409,Z6318,Z2409,Z2409⟩,Z3422⟩,⟨⟨(R u93 Z637 93),(R Z5029 u14 14),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1802,(R Z5653 u102 102),Z1802,Z1802⟩,⟨(R Z2610 u116 116),Z6863,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4152 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R (R Z5211 u22 22) u102 102),Z938,Z938⟩,⟨Z2053,Z5784,Z2053,Z2053⟩,⟨Z2878,(R Z7354 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z290,(R (R Z4462 u32 32) u96 96),Z290,Z290⟩,⟨Z1212,(R Z5308 u22 22),Z1212,Z1212⟩,⟨(R u108 Z2276 108),Z5869,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u126 Z3207 126),(R Z7733 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z4927 u14 14) u22 22),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R Z1604 u96 96),(R (R (R Z5605 u32 32) u96 96) u102 102),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2446,Z6502,Z2446,Z2446⟩,Z3498⟩,⟨⟨Z705,(R (R Z5068 u22 22) u84 84),Z705,Z705⟩,⟨Z1848,Z5678,Z1848,Z1848⟩,⟨(R Z2662 u116 116),Z6929,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4240 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5245 u22 22) u32 32) u96 96),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),Z5800,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),(R (R Z7472 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4514 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R Z5443 u102 102),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6006,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3263 u125 125),(R (R (R Z7761 u28 28) u52 52) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u76 Z523 76),(R (R (R (R Z4980 u14 14) u32 32) u96 96) u102 102),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1723,(R (R Z5621 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2489,(R (R Z6702 u52 52) u116 116),Z2489,Z2489⟩,Z3569⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1911,Z5702,Z1911,Z1911⟩,⟨Z2758,Z7003,Z2758,Z2758⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4422 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R (R Z5265 u22 22) u102 102),Z1118,Z1118⟩,⟨Z2145,Z5822,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7559 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4594,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1376,Z5487,Z1376,Z1376⟩,⟨(R Z2347 u125 125),Z6178,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3357,Z7820,Z3357,Z3357⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5005 u14 14) u102 102),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R Z1760 u102 102),(R (R Z5637 u32 32) u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2547 121),Z6811,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3658⟩,⟨⟨(R u1 Z814 1),(R (R Z5147 u84 84) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1981 7),(R Z5729 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2826,(R (R Z7126 u52 52) u116 116),Z2826,Z2826⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4071 u14 14) u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R Z5182 u84 84),Z909,Z909⟩,⟨Z2024,Z5766,Z2024,Z2024⟩,⟨Z2863,Z7275,Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4443 u32 32) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5291 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2220 108),Z5854,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z3059 121),(R (R Z7671 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4727,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1571,(R (R Z5593 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2429,Z6370,Z2429,Z2429⟩,Z3428⟩,⟨⟨Z682,(R Z5035 u14 14),Z682,Z682⟩,⟨Z1815,(R Z5661 u102 102),Z1815,Z1815⟩,⟨Z2632,(R (R Z6872 u52 52) u116 116),Z2632,Z2632⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4170 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,(R Z5218 u22 22),Z954,Z954⟩,⟨Z2064,Z5788,Z2064,Z2064⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7375 u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4466 u32 32) u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1231 u84 84),(R (R Z5431 u32 32) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 Z2280 108),Z5958,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7742 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4931 u14 14) u22 22),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1689 65),(R (R Z5609 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2451,(R Z6538 u28 28),Z2451,Z2451⟩,Z3506⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u108 Z1855 108),Z5684,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2719,Z6947,Z2719,Z2719⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4317 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1051 93),(R Z5250 u22 22),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2097 57),Z5809,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2951 121),Z7494,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4531 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R Z5457 u102 102),Z1341,Z1341⟩,⟨Z2323,Z6026,Z2323,Z2323⟩,⟨Z3323,(R (R Z7780 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z535,(R (R (R Z4984 u14 14) u32 32) u96 96),Z535,Z535⟩,⟨Z1729,(R (R Z5625 u32 32) u96 96),Z1729,Z1729⟩,⟨(R Z2504 u128 128),Z6741,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3579⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1921 u102 102),Z5706,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2767 u125 125),Z7022,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4426 u32 32) u96 96) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5269 u22 22),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5831,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3021 57),Z7581,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4618,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1389,Z5491,Z1389,Z1389⟩,⟨(R u126 Z2386 126),Z6198,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,(R (R Z7832 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5012 u14 14),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R Z1764 u102 102),(R (R Z5641 u32 32) u96 96),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2556,(R (R Z6827 u52 52) u116 116),Z2556,Z2556⟩,Z3671⟩,⟨⟨(R u1 Z827 1),(R Z5152 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1990 7),(R Z5737 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2830,(R (R Z7143 u52 52) u116 116),Z2830,Z2830⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4114 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R Z5186 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2041,Z5775,Z2041,Z2041⟩,⟨Z2868,Z7294,Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4448 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5296 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2241,Z5858,Z2241,Z2241⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7692 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4912 u14 14) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1579 u29 29),(R (R Z5597 u32 32) u96 96),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2435,Z6390,Z2435,Z2435⟩,Z3445⟩,⟨⟨Z689,(R Z5041 u14 14),Z689,Z689⟩,⟨Z1819,Z5668,Z1819,Z1819⟩,⟨Z2652,(R (R Z6899 u52 52) u116 116),Z2652,Z2652⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4201 u22 22) u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5237 u22 22) u32 32) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2076,Z5792,Z2076,Z2076⟩,⟨(R (R Z2925 u116 116) u128 128),(R (R Z7409 u52 52) u116 116),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4478,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,(R (R Z5435 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5974,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3254,(R Z7748 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4953 u14 14) u32 32) u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1698 65),(R (R Z5613 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,(R (R Z6594 u52 52) u116 116),Z2463,Z2463⟩,Z3519⟩,⟨⟨(R u7 Z722 7),(R Z5097 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1867 u116 116),Z5691,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6969 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4322,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1064 93),(R Z5256 u22 22),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2119 121),Z5814,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),(R Z7524 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4544 u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1363 u28 28),Z5468,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R Z6062 u28 28),Z2332,Z2332⟩,⟨Z3335,(R (R Z7796 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4988 u14 14) u32 32) u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1740,(R (R Z5629 u32 32) u96 96),Z1740,Z1740⟩,⟨(R u57 Z2518 57),(R Z6769 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3635⟩,⟨⟨(R u76 Z785 76),(R (R Z5138 u84 84) u102 102),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1928,(R Z5716 u102 102),Z1928,Z1928⟩,⟨(R u126 Z2800 126),Z7028,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3833⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4430 u32 32) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1135 7),(R Z5274 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2177 108),Z5837,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3031 57),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4638,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u76 Z1430 76),Z5497,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,(R (R Z6226 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3384,(R (R Z7848 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5018 u14 14),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1773,(R (R Z5645 u32 32) u96 96),Z1773,Z1773⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6841 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3677⟩,⟨⟨(R u65 Z847 65),(R Z5160 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1996 7),(R Z5742 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2842,(R (R Z7165 u52 52) u116 116),Z2842,Z2842⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5174 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2013 71),(R Z5747 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2854,(R (R Z7213 u52 52) u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4435 u32 32) u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1145 7),(R Z5283 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2209,Z5846,Z2209,Z2209⟩,⟨(R u121 Z3046 121),(R (R Z7616 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4662,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1490 93),Z5508,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2406,Z6298,Z2406,Z2406⟩,Z3415⟩,⟨⟨(R u93 Z631 93),(R Z5025 u14 14),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1793,(R (R Z5650 u32 32) u96 96),Z1793,Z1793⟩,⟨Z2605,Z6849,Z2605,Z2605⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4145 u84 84) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R Z5192 u84 84),Z924,Z924⟩,⟨Z2048,Z5780,Z2048,Z2048⟩,⟨Z2875,Z7338,Z2875,Z2875⟩⟩,⟨⟨Z284,(R (R Z4455 u32 32) u96 96),Z284,Z284⟩,⟨Z1201,(R Z5303 u22 22),Z1201,Z1201⟩,⟨(R u108 Z2273 108),Z5865,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7716 u52 52) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z440,(R (R (R (R Z4924 u14 14) u22 22) u32 32) u96 96),Z440,Z440⟩,⟨(R u93 Z1595 93),(R (R (R Z5602 u32 32) u96 96) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2441,Z6430,Z2441,Z2441⟩,Z3472⟩,⟨⟨(R Z702 u94 94),(R (R (R (R Z5060 u22 22) u32 32) u84 84) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5673,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2659,Z6925,Z2659,Z2659⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4231 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,(R (R (R Z5242 u22 22) u32 32) u96 96),Z976,Z976⟩,⟨Z2081,Z5797,Z2081,Z2081⟩,⟨(R u57 Z2939 57),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4494,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5440 u32 32) u96 96),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u108 Z2289 108),Z5994,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7756 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z519,(R Z4962 u14 14),Z519,Z519⟩,⟨Z1706,(R (R Z5618 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2482,(R (R Z6666 u52 52) u116 116),Z2482,Z2482⟩,Z3564⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5119 u32 32) u84 84) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1897,Z5698,Z1897,Z1897⟩,⟨Z2746,(R Z6995 u28 28),Z2746,Z2746⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4364,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z5261 u22 22) u102 102),Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z5819,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7549,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4578,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,Z5479,Z1373,Z1373⟩,⟨(R Z2344 u125 125),Z6122,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3352,(R (R Z7815 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z584 76),(R Z4998 u14 14),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1754,(R (R Z5634 u32 32) u96 96),Z1754,Z1754⟩,⟨(R u121 Z2541 121),Z6799,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩,⟨⟨(R u76 Z802 76),(R (R Z5144 u84 84) u102 102),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5723 u102 102),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),(R (R Z7080 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3963,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z879 26),(R Z5178 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2021 71),(R Z5752 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2859,(R Z7254 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4439 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5288 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2215,Z5851,Z2215,Z2215⟩,⟨(R u121 Z3056 121),(R Z7649 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4711,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5590 u32 32) u96 96),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2411,Z6330,Z2411,Z2411⟩,Z3424⟩,⟨⟨(R u93 Z641 93),(R Z5031 u14 14),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1805,(R Z5655 u102 102),Z1805,Z1805⟩,⟨Z2611,Z6866,Z2611,Z2611⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4154 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R Z5212 u22 22),Z940,Z940⟩,⟨Z2055,Z5785,Z2055,Z2055⟩,⟨Z2888,(R Z7355 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4463 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1224,(R Z5309 u22 22),Z1224,Z1224⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5871,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7734 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4928 u14 14) u22 22),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u1 Z1663 1),(R (R (R Z5606 u32 32) u96 96) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2448,Z6514,Z2448,Z2448⟩,Z3501⟩,⟨⟨(R u7 Z707 7),(R (R Z5070 u22 22) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u108 Z1849 108),Z5679,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2663 u116 116),Z6931,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4243 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R (R Z5246 u22 22) u32 32) u96 96),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z5801,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R (R Z7481 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4523 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u26 Z1296 26),Z5446,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6010,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3318,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4981 u14 14) u32 32) u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1724,(R (R Z5622 u32 32) u96 96),Z1724,Z1724⟩,⟨(R u108 Z2491 108),(R (R Z6710 u52 52) u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3572⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1914,Z5703,Z1914,Z1914⟩,⟨Z2761,(R (R Z7007 u52 52) u116 116),Z2761,Z2761⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4423 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R (R Z5266 u22 22) u102 102),Z1121,Z1121⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5825,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3018,(R (R Z7564 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),Z4602,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1378,Z5488,Z1378,Z1378⟩,⟨(R u126 Z2377 126),Z6182,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,(R (R Z7821 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5009 u14 14) u102 102),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R Z1761 u102 102),(R (R Z5638 u32 32) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2548 121),Z6815,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩,⟨⟨(R u1 Z817 1),(R Z5148 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1984 7),(R Z5731 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2827,(R Z7130 u28 28),Z2827,Z2827⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4082 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5183 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2030,Z5768,Z2030,Z2030⟩,⟨Z2864,(R (R Z7276 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4445 u32 32) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5293 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2221 108),Z5855,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z3060 121),(R (R Z7676 u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1572,(R (R Z5594 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2430,Z6374,Z2430,Z2430⟩,Z3430⟩,⟨⟨Z683,(R Z5037 u14 14),Z683,Z683⟩,⟨Z1816,(R Z5662 u102 102),Z1816,Z1816⟩,⟨(R Z2634 u52 52),(R (R Z6876 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4173 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R Z5220 u22 22),Z958,Z958⟩,⟨Z2073,Z5789,Z2073,Z2073⟩,⟨Z2908,(R (R Z7381 u52 52) u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4467 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1232 u96 96),(R (R (R Z5432 u32 32) u96 96) u102 102),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5962,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7743 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4932 u14 14) u22 22),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1692 65),(R (R Z5610 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2452,(R Z6550 u28 28),Z2452,Z2452⟩,Z3508⟩,⟨⟨(R u7 Z716 7),(R Z5092 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1857,Z5685,Z1857,Z1857⟩,⟨Z2731,(R (R Z6957 u52 52) u116 116),Z2731,Z2731⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4318 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1054 93),(R Z5251 u22 22),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2112 121),Z5810,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2952 121),(R (R Z7499 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4539 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1353,(R Z5461 u102 102),Z1353,Z1353⟩,⟨Z2325,Z6042,Z2325,Z2325⟩,⟨Z3324,Z7788,Z3324,Z3324⟩⟩,⟨⟨Z545,(R (R (R Z4985 u14 14) u32 32) u96 96),Z545,Z545⟩,⟨Z1731,(R (R Z5626 u32 32) u96 96),Z1731,Z1731⟩,⟨Z2507,(R (R Z6746 u52 52) u116 116),Z2507,Z2507⟩,Z3606⟩,⟨⟨Z758,(R (R Z5127 u84 84) u102 102),Z758,Z758⟩,⟨(R Z1922 u102 102),Z5707,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2769 u125 125),Z7024,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3829⟩⟩,⟨⟨⟨Z141,(R (R (R Z4427 u32 32) u96 96) u102 102),Z141,Z141⟩,⟨(R Z1127 u94 94),(R Z5270 u22 22),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u108 Z2164 108),Z5834,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3022 57),(R (R Z7586 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4619,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1390,Z5492,Z1390,Z1390⟩,⟨(R u126 Z2390 126),Z6202,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3376,Z7834,Z3376,Z3376⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5013 u14 14),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1765,(R (R Z5642 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2560,Z6832,Z2560,Z2560⟩,Z3672⟩,⟨⟨(R u65 Z840 65),(R Z5153 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1992 7),(R Z5738 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2832,(R (R Z7150 u52 52) u116 116),Z2832,Z2832⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4123 u22 22) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5187 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2042,Z5776,Z2042,Z2042⟩,⟨Z2869,Z7295,Z2869,Z2869⟩⟩,⟨⟨Z247,(R (R Z4450 u32 32) u96 96),Z247,Z247⟩,⟨(R u71 Z1174 71),(R Z5297 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2269 108),Z5859,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7694 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4914 u14 14) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1590 93),(R (R (R Z5598 u32 32) u96 96) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2437,(R (R Z6394 u52 52) u116 116),Z2437,Z2437⟩,Z3446⟩,⟨⟨Z693,(R Z5052 u14 14),Z693,Z693⟩,⟨Z1822,Z5669,Z1822,Z1822⟩,⟨Z2655,Z6901,Z2655,Z2655⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4203 u22 22) u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5238 u22 22) u32 32) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2077 u102 102),Z5793,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7421 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4482,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5436 u32 32) u96 96),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u108 Z2285 108),Z5978,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3255,(R Z7749 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z493,(R Z4956 u14 14),Z493,Z493⟩,⟨(R u65 Z1700 65),(R (R Z5614 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6610,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3521⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5115 u32 32) u84 84) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,Z5692,Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6972 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4330,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1067 93),(R Z5257 u22 22),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2121 121),Z5815,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2957 121),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R Z4548 u102 102),Z334,Z334⟩,⟨(R Z1364 u28 28),Z5471,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,Z6082,Z2334,Z2334⟩,⟨Z3337,(R (R Z7801 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R (R Z4989 u14 14) u32 32) u96 96),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1741,(R (R Z5630 u32 32) u96 96),Z1741,Z1741⟩,⟨(R u57 Z2524 57),Z6772,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3642⟩,⟨⟨Z788,(R (R Z5140 u84 84) u102 102),Z788,Z788⟩,⟨Z1931,(R Z5717 u102 102),Z1931,Z1931⟩,⟨(R u126 Z2803 126),(R (R Z7029 u52 52) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3835⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4431 u32 32) u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1137 7),(R Z5275 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,Z5838,Z2187,Z2187⟩,⟨(R u57 Z3032 57),(R (R Z7603 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4639,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5498,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2402,Z6230,Z2402,Z2402⟩,⟨Z3385,(R (R Z7852 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z621 u14 14),(R Z5019 u14 14),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1787,(R (R Z5646 u32 32) u96 96),Z1787,Z1787⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6842 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3689⟩,⟨⟨(R u65 Z849 65),(R Z5161 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1997 7),(R Z5743 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2849,(R (R Z7170 u52 52) u116 116),Z2849,Z2849⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3899 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z5175 u84 84),Z859,Z859⟩,⟨(R u71 Z2016 71),(R Z5748 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2855,(R (R Z7225 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4436 u32 32) u96 96),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1146 7),(R Z5284 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2210 u44 44),Z5848,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3047 121),(R (R Z7625 u52 52) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z386,Z4671,Z386,Z386⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R Z5587 u32 32) u96 96) u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2407,Z6302,Z2407,Z2407⟩,Z3417⟩,⟨⟨Z632,(R Z5027 u14 14),Z632,Z632⟩,⟨Z1797,(R (R Z5651 u32 32) u96 96),Z1797,Z1797⟩,⟨(R Z2607 u116 116),(R (R Z6854 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4147 u84 84) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R (R (R Z5209 u22 22) u32 32) u96 96),Z926,Z926⟩,⟨Z2050,Z5782,Z2050,Z2050⟩,⟨Z2876,Z7340,Z2876,Z2876⟩⟩,⟨⟨Z285,(R (R Z4458 u32 32) u96 96),Z285,Z285⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5306 u22 22),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u108 Z2274 108),Z5866,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3204 126),(R (R Z7725 u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4925 u14 14) u22 22),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1597,(R (R (R Z5603 u32 32) u96 96) u102 102),Z1597,Z1597⟩,⟨Z2443,(R (R Z6442 u52 52) u116 116),Z2443,Z2443⟩,Z3491⟩,⟨⟨(R Z703 u94 94),(R (R Z5063 u22 22) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1845,Z5675,Z1845,Z1845⟩,⟨(R Z2660 u116 116),Z6926,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4236 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,(R (R (R Z5243 u22 22) u32 32) u96 96),Z982,Z982⟩,⟨(R Z2082 u102 102),Z5798,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2940 57),(R (R Z7459 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4509,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5441 u32 32) u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2295,Z5998,Z2295,Z2295⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R (R Z7757 u28 28) u52 52) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4964 u14 14),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1712,(R (R Z5619 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u108 Z2485 108),Z6678,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3566⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1908,Z5699,Z1908,Z1908⟩,⟨Z2748,(R Z6996 u28 28),Z2748,Z2748⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4366,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,(R (R Z5263 u22 22) u102 102),Z1112,Z1112⟩,⟨Z2131,Z5820,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7550 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4579,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1374,Z5480,Z1374,Z1374⟩,⟨(R Z2345 u125 125),(R Z6130 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3353,(R (R Z7817 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5000 u14 14),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1758,(R (R Z5635 u32 32) u96 96),Z1758,Z1758⟩,⟨(R u121 Z2542 121),(R (R Z6804 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3653⟩,⟨⟨(R Z808 u96 96),(R (R Z5145 u84 84) u102 102),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5724 u102 102),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2821 u102 102),(R (R Z7093 u52 52) u116 116),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4055 u14 14) u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u22 22),(R Z5180 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u71 Z2022 71),Z5755,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2860,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4440 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5289 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2216 108),Z5852,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z3057 121),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4716,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5591 u32 32) u96 96),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2413,(R (R Z6342 u52 52) u116 116),Z2413,Z2413⟩,Z3425⟩,⟨⟨(R u93 Z644 93),(R Z5032 u14 14),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1813,(R Z5656 u102 102),Z1813,Z1813⟩,⟨(R Z2612 u116 116),(R (R Z6867 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4162 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,(R Z5214 u22 22),Z942,Z942⟩,⟨Z2061,Z5786,Z2061,Z2061⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7357 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4464 u32 32) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5310 u22 22),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5872,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3211,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4929 u14 14) u22 22),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u1 Z1666 1),(R (R (R Z5607 u32 32) u96 96) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2449,(R (R Z6526 u52 52) u116 116),Z2449,Z2449⟩,Z3503⟩,⟨⟨(R u7 Z710 7),(R (R Z5071 u22 22) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1851,Z5680,Z1851,Z1851⟩,⟨(R Z2664 u116 116),Z6940,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4248 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5247 u22 22) u102 102),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u57 Z2091 57),Z5803,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7486 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4526 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),Z5447,(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6018,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3319,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z526 76),(R (R (R Z4982 u14 14) u32 32) u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1725,(R (R Z5623 u32 32) u96 96),Z1725,Z1725⟩,⟨(R u108 Z2493 108),(R (R Z6729 u52 52) u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3574⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1919 u102 102),Z5704,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2764,Z7019,Z2764,Z2764⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4424 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5267 u22 22) u102 102),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5827,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3019 57),(R (R Z7566 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4607,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1379,Z5489,Z1379,Z1379⟩,⟨(R u126 Z2380 126),Z6186,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,(R (R Z7825 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5010 u14 14) u102 102),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1762,(R (R Z5639 u32 32) u96 96),Z1762,Z1762⟩,⟨(R u121 Z2550 121),(R (R Z6816 u52 52) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3663⟩,⟨⟨(R u1 Z823 1),(R Z5149 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1986 7),(R Z5733 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2828,(R Z7132 u28 28),Z2828,Z2828⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4086 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5184 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2035,Z5772,Z2035,Z2035⟩,⟨Z2865,(R (R Z7285 u52 52) u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4446 u32 32) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5294 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2222 108),Z5856,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3069,(R (R Z7685 u52 52) u116 116),Z3069,Z3069⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4908 u14 14) u32 32) u84 84) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5595 u32 32) u96 96),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2431,Z6378,Z2431,Z2431⟩,Z3441⟩,⟨⟨Z685,(R Z5038 u14 14),Z685,Z685⟩,⟨Z1817,Z5665,Z1817,Z1817⟩,⟨(R Z2635 u52 52),(R (R Z6881 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3735⟩⟩,⟨⟨⟨Z35,(R Z4184 u84 84),Z35,Z35⟩,⟨(R Z964 u84 84),(R (R (R Z5235 u22 22) u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2074,Z5790,Z2074,Z2074⟩,⟨Z2914,Z7389,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z304 7),(R Z4470 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5433 u32 32) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u108 Z2282 108),Z5966,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7745 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4933 u14 14) u22 22),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1694 65),(R (R Z5611 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2453,(R Z6558 u28 28),Z2453,Z2453⟩,Z3509⟩,⟨⟨(R u7 Z719 7),(R Z5093 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u108 Z1859 108),Z5686,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2732,Z6964,Z2732,Z2732⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4319 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1056,(R Z5254 u22 22),Z1056,Z1056⟩,⟨(R u121 Z2115 121),Z5812,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z7515,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4542 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1355,(R Z5462 u102 102),Z1355,Z1355⟩,⟨Z2326,Z6050,Z2326,Z2326⟩,⟨Z3326,(R (R Z7789 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z4986 u14 14) u32 32) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1734,(R (R Z5627 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u57 Z2509 57),Z6757,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3611⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R Z5128 u84 84),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨Z1923,(R Z5711 u102 102),Z1923,Z1923⟩,⟨(R Z2770 u125 125),(R (R Z7025 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3830⟩⟩,⟨⟨⟨Z157,(R (R (R Z4428 u32 32) u96 96) u102 102),Z157,Z157⟩,⟨(R Z1128 u94 94),(R Z5272 u22 22),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2171,Z5835,Z2171,Z2171⟩,⟨(R u57 Z3029 57),(R Z7592 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4623,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1391,Z5493,Z1391,Z1391⟩,⟨(R u126 Z2393 126),Z6214,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,(R (R Z7840 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z593 76),(R Z5016 u14 14),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1767,(R (R Z5643 u32 32) u96 96),Z1767,Z1767⟩,⟨Z2570,(R (R Z6837 u52 52) u116 116),Z2570,Z2570⟩,Z3674⟩,⟨⟨(R u65 Z843 65),(R Z5155 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),(R Z5740 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2833,(R (R Z7156 u52 52) u116 116),Z2833,Z2833⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4138 u32 32) u84 84) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5188 u84 84),Z917,Z917⟩,⟨Z2044,Z5777,Z2044,Z2044⟩,⟨Z2872,Z7314,Z2872,Z2872⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4451 u32 32) u96 96),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1175 71),(R Z5299 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2270 108),Z5860,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z7695 u28 28) u52 52) u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4916 u14 14) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1591 93),(R (R (R Z5599 u32 32) u96 96) u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2438,(R Z6410 u28 28),Z2438,Z2438⟩,Z3469⟩,⟨⟨Z696,(R Z5053 u14 14),Z696,Z696⟩,⟨Z1825,Z5670,Z1825,Z1825⟩,⟨Z2656,Z6919,Z2656,Z2656⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4211 u22 22) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R (R (R Z5239 u22 22) u32 32) u96 96),Z969,Z969⟩,⟨(R Z2078 u102 102),Z5794,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2928 u128 128),(R Z7434 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4485,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5437 u32 32) u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5982,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3256,(R Z7751 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R Z514 u12 12),(R Z4957 u14 14),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1701 65),(R (R Z5615 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6622 u52 52) u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3524⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5116 u32 32) u84 84) u96 96) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,Z5693,Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),Z6976,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4334,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1072,(R (R Z5258 u22 22) u102 102),Z1072,Z1072⟩,⟨(R u121 Z2123 121),Z5816,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2961 121),(R Z7530 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4551 u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),Z5473,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,(R (R Z6094 u52 52) u116 116),Z2336,Z2336⟩,⟨Z3339,Z7803,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z4990 u14 14) u32 32) u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1746,(R (R Z5631 u32 32) u96 96),Z1746,Z1746⟩,⟨(R u57 Z2525 57),(R (R Z6777 u52 52) u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3644⟩,⟨⟨(R u76 Z795 76),(R (R Z5141 u84 84) u102 102),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1937,(R Z5718 u102 102),Z1937,Z1937⟩,⟨(R u126 Z2807 126),(R (R Z7034 u52 52) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3837⟩⟩,⟨⟨⟨Z164,(R (R Z4432 u32 32) u96 96),Z164,Z164⟩,⟨(R u7 Z1139 7),(R Z5277 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2189,Z5842,Z2189,Z2189⟩,⟨(R u57 Z3033 57),(R (R Z7610 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4644,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1484 93),Z5501,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2403,Z6242,Z2403,Z2403⟩,Z3386⟩,⟨⟨Z626,(R Z5021 u14 14),Z626,Z626⟩,⟨Z1788,(R (R Z5647 u32 32) u96 96),Z1788,Z1788⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6843 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3691⟩,⟨⟨(R u65 Z851 65),(R Z5163 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2007 71),(R Z5744 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2850,Z7175,Z2850,Z2850⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3923 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z5176 u84 84),Z864,Z864⟩,⟨(R u71 Z2018 71),(R Z5749 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2856,(R (R Z7246 u52 52) u116 116),Z2856,Z2856⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4437 u32 32) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1148 7),(R Z5285 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2212 u44 44),Z5849,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3048 121),(R (R Z7630 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,Z4683,Z387,Z387⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5588 u32 32) u96 96),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2408,(R Z6310 u28 28),Z2408,Z2408⟩,Z3418⟩,⟨⟨(R u93 Z635 93),(R Z5028 u14 14),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1799,(R (R Z5652 u32 32) u96 96),Z1799,Z1799⟩,⟨(R Z2608 u116 116),(R (R Z6861 u52 52) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4150 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R Z5210 u22 22),Z932,Z932⟩,⟨Z2052,Z5783,Z2052,Z2052⟩,⟨Z2877,Z7347,Z2877,Z2877⟩⟩,⟨⟨Z287,(R (R Z4459 u32 32) u96 96),Z287,Z287⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5307 u22 22),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5868,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u126 Z3205 126),(R (R Z7732 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4926 u14 14) u22 22) u102 102),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1598,(R (R (R Z5604 u32 32) u96 96) u102 102),Z1598,Z1598⟩,⟨Z2444,(R (R Z6486 u52 52) u116 116),Z2444,Z2444⟩,Z3495⟩,⟨⟨(R Z704 u94 94),(R (R Z5067 u22 22) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u108 Z1846 108),Z5676,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2661 u116 116),Z6927,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4239 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5244 u22 22) u32 32) u96 96),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2083,Z5799,Z2083,Z2083⟩,⟨(R u57 Z2945 57),(R (R Z7466 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4510,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5442 u32 32) u96 96),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2310,Z6002,Z2310,Z2310⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7760 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z4979 u14 14) u32 32) u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1714,(R (R Z5620 u32 32) u96 96),Z1714,Z1714⟩,⟨(R u108 Z2487 108),(R (R Z6682 u52 52) u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3568⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1909,Z5701,Z1909,Z1909⟩,⟨Z2757,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2757,Z2757⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4421 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R (R Z5264 u22 22) u102 102),Z1114,Z1114⟩,⟨Z2136,Z5821,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7555 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4587,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,Z5486,Z1375,Z1375⟩,⟨(R Z2346 u125 125),(R (R Z6162 u52 52) u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3355,Z7818,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z586 76),(R Z5001 u14 14),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1759 u102 102),(R (R Z5636 u32 32) u96 96),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2544 121),Z6807,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3656⟩,⟨⟨Z811,(R (R Z5146 u84 84) u102 102),Z811,Z811⟩,⟨Z1977,(R Z5725 u102 102),Z1977,Z1977⟩,⟨Z2825,(R (R Z7105 u52 52) u116 116),Z2825,Z2825⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4070 u14 14) u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z5181 u84 84),Z897,Z897⟩,⟨(R u71 Z2023 71),Z5759,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2862,(R (R Z7270 u52 52) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4442 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5290 u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u108 Z2217 108),Z5853,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z3058 121),(R (R Z7665 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4722,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1553,(R (R Z5592 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2428,(R Z6362 u28 28),Z2428,Z2428⟩,Z3427⟩,⟨⟨Z647,(R Z5034 u14 14),Z647,Z647⟩,⟨Z1814,(R Z5658 u102 102),Z1814,Z1814⟩,⟨Z2613,Z6868,Z2613,Z2613⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4166 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R Z5215 u22 22),Z943,Z943⟩,⟨Z2062,Z5787,Z2062,Z2062⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z7360 u28 28) u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4465 u32 32) u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5311 u22 22),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u108 Z2279 108),Z5954,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3231,(R Z7741 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z473,(R (R Z4930 u14 14) u22 22),Z473,Z473⟩,⟨(R u1 Z1672 1),(R (R Z5608 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2450,(R Z6534 u28 28),Z2450,Z2450⟩,Z3505⟩,⟨⟨(R u7 Z713 7),(R (R Z5072 u22 22) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u108 Z1853 108),Z5683,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2665,(R (R Z6944 u52 52) u116 116),Z2665,Z2665⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4252 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1049 u29 29),(R Z5248 u22 22),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2095 57),Z5806,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2949 121),(R Z7491 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4530 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5450,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6022 u52 52) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3321,(R (R Z7774 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z529 76),(R (R (R Z4983 u14 14) u32 32) u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1726,(R (R Z5624 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u108 Z2498 108),(R Z6738 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3575⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1920 u102 102),Z5705,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2766 u125 125),(R (R Z7020 u52 52) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4425 u32 32) u96 96) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5268 u22 22),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5830,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3020 57),Z7580,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4610,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,Z5490,Z1386,Z1386⟩,⟨(R u126 Z2384 126),(R Z6194 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,(R (R Z7830 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5011 u14 14) u102 102),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R Z1763 u102 102),(R (R Z5640 u32 32) u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2551 121),Z6822,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3665⟩,⟨⟨(R u1 Z825 1),(R Z5151 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1987 7),(R Z5736 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2829,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2829,Z2829⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4111 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5185 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2036,Z5773,Z2036,Z2036⟩,⟨Z2866,(R (R Z7290 u52 52) u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4447 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5295 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2224 108),Z5857,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3071,(R Z7691 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4910 u14 14) u84 84) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5596 u32 32) u96 96),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2433,Z6382,Z2433,Z2433⟩,Z3443⟩,⟨⟨Z687,(R Z5039 u14 14),Z687,Z687⟩,⟨Z1818,Z5667,Z1818,Z1818⟩,⟨(R Z2638 u52 52),(R (R Z6883 u52 52) u116 116),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4185 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R (R (R (R Z5236 u22 22) u32 32) u96 96) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2075,Z5791,Z2075,Z2075⟩,⟨Z2920,(R (R Z7390 u52 52) u116 116),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z309 7),Z4474,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5434 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5970,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4934 u14 14) u22 22),Z484,Z484⟩,⟨(R u65 Z1695 65),(R (R Z5612 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2454,Z2454⟩,Z3512⟩,⟨⟨(R u7 Z720 7),(R Z5095 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u108 Z1862 108),Z5688,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2735,Z6968,Z2735,Z2735⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4320 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1058 93),(R Z5255 u22 22),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2117 121),Z5813,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),(R (R Z7520 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4543 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,Z5466,Z1358,Z1358⟩,⟨Z2330,Z6058,Z2330,Z2330⟩,⟨Z3327,(R (R Z7794 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R (R Z4987 u14 14) u32 32) u96 96),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1735,(R (R Z5628 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u57 Z2512 57),(R (R Z6762 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3613⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5132 u84 84),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1925,(R Z5715 u102 102),Z1925,Z1925⟩,⟨(R Z2771 u125 125),Z7026,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3831⟩⟩,⟨⟨⟨Z160,(R (R Z4429 u32 32) u96 96),Z160,Z160⟩,⟨(R u7 Z1132 7),(R Z5273 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2173 108),Z5836,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u57 Z3030 57),(R Z7594 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4635,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,Z5496,Z1393,Z1393⟩,⟨(R Z2396 u102 102),Z6222,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3382,(R (R Z7846 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z599,(R Z5017 u14 14),Z599,Z599⟩,⟨Z1770,(R (R Z5644 u32 32) u96 96),Z1770,Z1770⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6840 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3675⟩,⟨⟨(R u65 Z845 65),(R Z5157 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1995 7),(R Z5741 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2836,Z7164,Z2836,Z2836⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4139 u32 32) u84 84) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z919,(R Z5189 u84 84),Z919,Z919⟩,⟨Z2045,Z5778,Z2045,Z2045⟩,⟨Z2873,Z7326,Z2873,Z2873⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4452 u32 32) u96 96),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1182,(R Z5301 u22 22),Z1182,Z1182⟩,⟨(R u108 Z2271 108),Z5861,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z7710 u52 52) u116 116),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4919 u14 14) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1592 93),(R (R (R Z5600 u32 32) u96 96) u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2439,Z6418,Z2439,Z2439⟩,Z3470⟩,⟨⟨(R Z699 u94 94),(R Z5054 u14 14),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1831,Z5671,Z1831,Z1831⟩,⟨Z2657,Z6920,Z2657,Z2657⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4215 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R (R (R Z5240 u22 22) u32 32) u96 96),Z971,Z971⟩,⟨(R Z2079 u102 102),Z5795,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z7442 u52 52) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4486,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R Z5438 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5986,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3257,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R Z515 u12 12),(R Z4959 u14 14),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1703 65),(R (R Z5616 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6634,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3545⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1893,Z5696,Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6990 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3803⟩⟩,⟨⟨⟨Z87,Z4342,Z87,Z87⟩,⟨Z1103,(R (R Z5259 u22 22) u102 102),Z1103,Z1103⟩,⟨(R u121 Z2125 121),Z5817,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2962 121),Z7541,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4566,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,Z5474,Z1369,Z1369⟩,⟨Z2339,Z6114,Z2339,Z2339⟩,⟨Z3341,(R (R Z7806 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4995 u14 14),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1752,(R (R Z5632 u32 32) u96 96),Z1752,Z1752⟩,⟨(R u121 Z2535 121),Z6786,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3647⟩,⟨⟨(R u76 Z797 76),(R (R Z5142 u84 84) u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5719 u102 102),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),(R (R Z7036 u52 52) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3839⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4433 u32 32) u96 96),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1141 7),(R Z5278 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,Z5844,Z2204,Z2204⟩,⟨(R u57 Z3034 57),Z7613,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4647,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1485 93),Z5504,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2404,(R Z6254 u28 28),Z2404,Z2404⟩,Z3388⟩,⟨⟨(R u93 Z628 93),(R Z5022 u14 14),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1789,(R (R Z5648 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2592,(R Z6845 u28 28),Z2592,Z2592⟩,Z3696⟩,⟨⟨(R u65 Z853 65),(R Z5170 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2010 71),(R Z5745 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2852,Z7189,Z2852,Z2852⟩,Z3884⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32072 ok32072)
