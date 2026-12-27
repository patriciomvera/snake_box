import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s29527 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8043600165833586163756) (lf 155653) (lf 155653)) (node (lf 531458844581576742) (lf 8855464088253328293964) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 51683154083866) (lf 104465953177612) (lf 51683154083866) (lf 51683154083866)) (lf 3227941)) (node (node (lf 12147990677) (lf 9150449850652492824628) (lf 12147990677) (lf 12147990677)) (node (lf 141300197630113) (lf 134700912082956) (lf 141300197630113) (lf 141300197630113)) (node (lf 57181383196708) (lf 792716002755739670) (lf 57181383196708) (lf 57181383196708)) (lf 125354795368476)) (node (node (lf 4228112411) (lf 8043735279319965663286) (lf 4228112411) (lf 4228112411)) (node (lf 119311039013063) (lf 747672307484426248) (lf 119311039013063) (lf 119311039013063)) (node (lf 13503521126143398363182) (lf 101166075953188) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 116561118134336)) (node (node (lf 10994736881380318601250) (lf 8412670166292385923136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 123159329734856) (lf 882780298721918984) (lf 123159329734856) (lf 123159329734856)) (node (lf 1941725) (lf 1071953475720003632) (lf 1941725) (lf 1941725)) (lf 7379472334386467536924))) (node (node (node (lf 4630814725) (lf 8855337969871575646252) (lf 4630814725) (lf 4630814725)) (node (lf 12953526455) (lf 8486529211176512684116) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 972891874627551244) (lf 14832738461) (lf 14832738461)) (lf 3195187)) (node (node (lf 14563942551) (lf 8412670159695316156468) (lf 14563942551) (lf 14563942551)) (node (lf 42336097181701) (lf 1103489671583268896) (lf 42336097181701) (lf 42336097181701)) (node (lf 127008828350631) (lf 101166075904026) (lf 127008828350631) (lf 127008828350631)) (lf 125355869110316)) (node (node (lf 123158188531868) (lf 9150593966940080570422) (lf 123158188531868) (lf 123158188531868)) (node (lf 58829979639883) (lf 720650709317664776) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192107185) (lf 891803990382428198) (lf 132507192107185) (lf 132507192107185)) (lf 128656283091016)) (node (node (lf 3288719399) (lf 9150639008433912496192) (lf 3288719399) (lf 3288719399)) (node (lf 48384216547348) (lf 855765297221763084) (lf 48384216547348) (lf 48384216547348)) (node (lf 17249018081) (lf 882809987549134910) (lf 17249018081) (lf 17249018081)) (lf 8486322014807327686684))) (node (node (node (lf 42334217674757) (lf 8486511174787770613804) (lf 42334217674757) (lf 42334217674757)) (node (lf 34088820293658) (lf 9150621008329054142554) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332622901280) (lf 7969714097152671875092) (lf 53332622901280) (lf 53332622901280)) (lf 3342667)) (node (node (lf 972878685320429704) (lf 8855473082258443518004) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 125358554316997) (lf 16443179050) (lf 125358554316997) (lf 125358554316997)) (node (lf 66528037642313) (lf 104465953177626) (lf 66528037642313) (lf 66528037642313)) (lf 131953475846196)) (node (node (lf 125356406571173) (lf 8412616119798322495546) (lf 125356406571173) (lf 125356406571173)) (node (lf 120960239378628) (lf 738665110645800968) (lf 120960239378628) (lf 120960239378628)) (node (lf 679987) (lf 855780690384781354) (lf 679987) (lf 679987)) (lf 125358553464916)) (node (node (lf 11216124835161333678096) (lf 9150539933640156676168) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966907031) (lf 12348243980) (lf 14966907031) (lf 14966907031)) (node (lf 3260681) (lf 999907975236239430) (lf 3260681) (lf 3260681)) (lf 8855337961075482624028))) (node (node (node (lf 3288604689) (lf 8486322028001467220020) (lf 3288604689) (lf 3288604689)) (node (lf 11732412989545260630046) (lf 9150639029324633423974) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 891794095046443028) (lf 1859683) (lf 1859683)) (lf 12080021511)) (node (node (lf 18143888187405) (lf 7527172402059630149686) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729796874311) (lf 134702925938750) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726061) (lf 87965896622112) (lf 15906726061) (lf 15906726061)) (lf 1116992771199516679)) (node (node (lf 12416589961) (lf 8855464078357723643962) (lf 12416589961) (lf 12416589961)) (node (lf 62128917192783) (lf 74771757088776) (lf 62128917192783) (lf 62128917192783)) (node (lf 2039929) (lf 972885277557686314) (lf 2039929) (lf 2039929)) (lf 128657893703776)) (node (node (lf 12550840499) (lf 8634112164368642523208) (lf 12550840499) (lf 12550840499)) (node (lf 15101272265) (lf 90164919828492) (lf 15101272265) (lf 15101272265)) (lf 3211543) (lf 8634103132980131954716)))) (node (node (node (node (lf 548883) (lf 8855256905078282829868) (lf 548883) (lf 548883)) (node (lf 105015777091751) (lf 9150639015030982262860) (lf 105015777091751) (lf 105015777091751)) (node (lf 14899970267) (lf 118759604551692) (lf 14899970267) (lf 14899970267)) (lf 3260711)) (node (node (lf 116560313417877) (lf 8265042163909842763828) (lf 116560313417877) (lf 116560313417877)) (node (lf 1153027620231053472) (lf 16443179020) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099004218327990436) (lf 855766397539041302) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 136349911810076)) (node (node (lf 6375858207) (lf 8634031089679745056822) (lf 6375858207) (lf 6375858207)) (node (lf 119310502109321) (lf 891787497707765768) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194343) (lf 972867685371428900) (lf 16175194343) (lf 16175194343)) (lf 126456722931776)) (node (node (lf 24741897609229) (lf 9150566950839874437184) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 8781532959386884407304) (lf 1728595) (lf 1728595)) (node (lf 17248805055) (lf 104465953521726) (lf 17248805055) (lf 17248805055)) (lf 7379508363183486566428))) (node (node (node (lf 581639) (lf 9150503889449974857772) (lf 581639) (lf 581639)) (node (lf 12953526453) (lf 8855473099850629562452) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034719) (lf 81366679240724) (lf 53332690034719) (lf 53332690034719)) (lf 3309887)) (node (node (lf 12416458901) (lf 9150539922645040398388) (lf 12416458901) (lf 12416458901)) (node (lf 55531042021381) (lf 134700912672800) (lf 55531042021381) (lf 55531042021381)) (node (lf 127008761233574) (lf 855775192826560538) (lf 127008761233574) (lf 127008761233574)) (lf 136350985551916)) (node (node (lf 1351717) (lf 9150611981338590085174) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 792708304429334536) (lf 1679437) (lf 1679437)) (node (lf 141303419117745) (lf 8781442903887011250214) (lf 141303419117745) (lf 141303419117745)) (lf 136352864600136)) (node (node (lf 4228243499) (lf 8265060189303468556360) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 936830091722391564) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248821441) (lf 1071961172301398078) (lf 17248821441) (lf 17248821441)) (lf 7379535384781250838556))) (node (node (node (lf 9887797121270329483268) (lf 8855464070661142249516) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1556667) (lf 8634103170363527299168) (lf 1556667) (lf 1556667)) (node (lf 123710025179345) (lf 792714901499232276) (lf 123710025179345) (lf 123710025179345)) (lf 3277145)) (node (node (lf 50031738724379) (lf 8412553067204515938358) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630151028807) (lf 1103489672657010736) (lf 56630151028807) (lf 56630151028807)) (node (lf 58830516477995) (lf 114361557975066) (lf 58830516477995) (lf 58830516477995)) (lf 900819985864507399)) (node (node (lf 10847144907794593103878) (lf 9150485882748046737466) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465227) (lf 828753600028393480) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 96764002959402) (lf 2007219) (lf 2007219)) (lf 1117009263874179079)) (node (node (lf 16174817457) (lf 8634058121173113978952) (lf 16174817457) (lf 16174817457)) (node (lf 122060287819926) (lf 4966268940) (lf 122060287819926) (lf 122060287819926)) (node (lf 3195149) (lf 999913472794427466) (lf 3195149) (lf 3195149)) (lf 8855355975473992138780))) (node (node (node (lf 1812127763) (lf 7084387492795500675124) (lf 1812127763) (lf 1812127763)) (node (lf 12819325111) (lf 1103469878763061256) (lf 12819325111) (lf 12819325111)) (node (lf 6913024067) (lf 936830093333495828) (lf 6913024067) (lf 6913024067)) (lf 15301640199)) (node (node (lf 17594132365324) (lf 8412616117599299239990) (lf 17594132365324) (lf 17594132365324)) (node (lf 57729259986953) (lf 1103503967650562116) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676941) (lf 101165807779872) (lf 15906676941) (lf 15906676941)) (lf 112162668904506)) (node (node (lf 101166882275464) (lf 9150666026733141884986) (lf 101166882275464) (lf 101166882275464)) (node (lf 62127843418129) (lf 7010555456314998652936) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121139288) (lf 1071965570347876394) (lf 8121139288) (lf 8121139288)) (lf 126459138850916)) (node (node (lf 3557179428) (lf 9150639012831959007304) (lf 3557179428) (lf 3557179428)) (node (lf 1777865) (lf 96760244813836) (lf 1777865) (lf 1777865)) (lf 3326231) (lf 9150666010240467468316)))) (node (node (node (node (lf 1409359877) (lf 9150422824656682041388) (lf 1409359877) (lf 1409359877)) (node (lf 855785096552530070) (lf 8486484175180238897236) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14832853205) (lf 936853181466918924) (lf 14832853205) (lf 14832853205)) (lf 3195179)) (node (node (lf 10256632915856606773254) (lf 9150485879449511854132) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033746499) (lf 1103489670777962516) (lf 5033746499) (lf 5033746499)) (node (lf 65428391796839) (lf 87963749056538) (lf 65428391796839) (lf 65428391796839)) (lf 105564659515436)) (node (node (lf 53330676293661) (lf 8412697182392592056374) (lf 53330676293661) (lf 53330676293661)) (node (lf 936859236700815496) (lf 5903624711100845686792) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129856913489) (lf 7969786163542802956324) (lf 62129856913489) (lf 62129856913489)) (lf 112163608428616)) (node (node (lf 24741830492172) (lf 8855446067257749012544) (lf 24741830492172) (lf 24741830492172)) (node (lf 6107586627) (lf 936823494653067272) (lf 6107586627) (lf 6107586627)) (node (lf 17181687998) (lf 108864000032838) (lf 17181687998) (lf 17181687998)) (lf 8486313007608072929308))) (node (node (node (lf 9740205138888510980100) (lf 8634031084182186917932) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1581241) (lf 8412724223781565628506) (lf 1581241) (lf 1581241)) (node (lf 1843423) (lf 81368826724372) (lf 1843423) (lf 1843423)) (lf 3162439)) (node (node (lf 14564139157) (lf 9150566944242804670516) (lf 14564139157) (lf 14564139157)) (node (lf 117111747322053) (lf 1103490771363348516) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755045) (lf 108856349114394) (lf 66527500755045) (lf 66527500755045)) (lf 109963242962996)) (node (node (lf 55528894341157) (lf 9150639002936354357302) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 891787497707880456) (lf 44535388872717) (lf 44535388872717)) (node (lf 9445818464107209818288) (lf 855775193632063526) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 125358016593996)) (node (node (lf 1450033) (lf 8855355999663247949896) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 82465117093900) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 107759119450180) (lf 3252619) (lf 3252619)) (lf 9150449837458353291292))) (node (node (node (lf 9961593105864873607174) (lf 9150666019036560490540) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 35738356244527) (lf 9150621011627589025888) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709890896033) (lf 8781442893991406600212) (lf 123709890896033) (lf 123709890896033)) (lf 3342697)) (node (node (lf 10404224882845128286226) (lf 7822284278442500816950) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12027736546106405347334) (lf 134703329247300) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 58830449360938) (lf 104458571202586) (lf 58830449360938) (lf 58830449360938)) (lf 116560447045686)) (node (node (lf 12416508069) (lf 8486457139288823463994) (lf 12416508069) (lf 12416508069)) (node (lf 6375989323) (lf 7969741112153366380552) (lf 6375989323) (lf 6375989323)) (node (lf 134155586912434) (lf 12348637226) (lf 134155586912434) (lf 134155586912434)) (lf 125358956118106)) (node (node (lf 3959857203) (lf 8486511190180933402696) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 101165807435788) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 1071975465952673866) (lf 3211535) (lf 3211535)) (lf 9150539909450900865052))) (node (node (node (lf 46731190509587) (lf 8486340042399976734772) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362584112) (lf 1103486371437723656) (lf 4362584112) (lf 4362584112)) (node (lf 15772459235) (lf 82468338352150) (lf 15772459235) (lf 15772459235)) (lf 100066027552796)) (node (node (lf 14765260957) (lf 9150485880549023481910) (lf 14765260957) (lf 14765260957)) (node (lf 57730333745221) (lf 16442523722) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856929895) (lf 891800692116209696) (lf 62129856929895) (lf 62129856929895)) (lf 125356808634426)) (node (node (lf 32438613270563) (lf 8265042170506912530496) (lf 32438613270563) (lf 32438613270563)) (node (lf 101553901283135817486237712) (lf 891813890416492552) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1153058410180837560) (lf 972891874627551274) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 128658296356966)) (node (node (lf 1098979476296319140) (lf 8486457149184428113996) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564368585) (lf 4966400012) (lf 14564368585) (lf 14564368585)) (lf 3277083) (lf 7822230229749414133804)))) (node (node (node (node (lf 2483134469) (lf 8265042159511796252716) (lf 2483134469) (lf 2483134469)) (node (lf 106115288719541) (lf 8486511196778003169364) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 108856617779212) (lf 15101305037) (lf 15101305037)) (lf 3178801)) (node (node (lf 12416376981) (lf 8855355988668131672116) (lf 12416376981) (lf 12416376981)) (node (lf 46734412128323) (lf 134700241584150) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 87965896540186) (lf 61029808136231) (lf 61029808136231)) (lf 954857684640038919)) (node (node (lf 12953329821) (lf 8412724203990356328502) (lf 12953329821) (lf 12953329821)) (node (lf 50033081294923) (lf 6124994647185017716744) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129789796432) (lf 855774094120435748) (lf 62129789796432) (lf 62129789796432)) (lf 123158724870216)) (node (node (lf 15839133869) (lf 8855464081656258527296) (lf 15839133869) (lf 15839133869)) (node (lf 1794259) (lf 936823496263729160) (lf 1794259) (lf 1794259)) (node (lf 2105585) (lf 114361558171728) (lf 2105585) (lf 2105585)) (lf 7822239228152575868956))) (node (node (node (lf 24740957921293) (lf 8412697176895033917484) (lf 24740957921293) (lf 24740957921293)) (node (lf 1531963) (lf 8634103167064992415834) (lf 1531963) (lf 1531963)) (node (lf 53332690018337) (lf 828750302298767380) (lf 53332690018337) (lf 53332690018337)) (lf 3293511)) (node (node (lf 828750302433935496) (lf 8855446060660679245876) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1026937276964864197) (lf 1103490771497566246) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 66527500755017) (lf 855780690384781338) (lf 66527500755017) (lf 66527500755017)) (lf 123157382692916)) (node (node (lf 12148121765) (lf 9150449853951027707962) (lf 12148121765) (lf 12148121765)) (node (lf 43985633050636) (lf 6125057697579801018376) (lf 43985633050636) (lf 43985633050636)) (node (lf 974931) (lf 91266445033510) (lf 974931) (lf 974931)) (lf 1117004865827602439)) (node (node (lf 62126769446957) (lf 8412670170690432434248) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564253847) (lf 90162369609740) (lf 14564253847) (lf 14564253847)) (node (lf 3350935) (lf 8781623064364780814404) (lf 3350935) (lf 3350935)) (lf 8265042150715703230492))) (node (node (node (lf 5435957261) (lf 7822239241346715402292) (lf 5435957261) (lf 5435957261)) (node (lf 34638576148527) (lf 9150621013826612281444) (lf 34638576148527) (lf 34638576148527)) (node (lf 8302034753247350751392) (lf 855765298027413524) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3252619)) (node (node (lf 1286173) (lf 8486367065097252634678) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 134706147819630) (lf 1646665) (lf 1646665)) (node (lf 15973834978) (lf 6979928090) (lf 15973834978) (lf 15973834978)) (lf 125356540198966)) (node (node (lf 12416508041) (lf 8855419042361449857082) (lf 12416508041) (lf 12416508041)) (node (lf 7449862223) (lf 101164196904968) (lf 7449862223) (lf 7449862223)) (node (lf 2007221) (lf 891817184522125354) (lf 2007221) (lf 2007221)) (lf 1117012562409111559)) (node (node (lf 3959840803) (lf 8486529204579442917448) (lf 3959840803) (lf 3959840803)) (node (lf 15101272277) (lf 936836688792256524) (lf 15101272277) (lf 15101272277)) (lf 3326223) (lf 8412724189696705167388))) (node (node (node (lf 46732801187861) (lf 8043645206227906461748) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362469408) (lf 1103500665089097736) (lf 4362469408) (lf 4362469408)) (node (lf 57731139018789) (lf 792716001010860054) (lf 57731139018789) (lf 57731139018789)) (lf 112160655638556)) (node (node (lf 2214846487) (lf 8412634131997808754742) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852041) (lf 134706147213416) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856897071) (lf 1071944679626981408) (lf 62129856897071) (lf 62129856897071)) (lf 1116994970222804999)) (node (node (lf 58827831861283) (lf 8855337980866691924032) (lf 58827831861283) (lf 58827831861283)) (node (lf 132505178579145) (lf 1071957875511640072) (lf 132505178579145) (lf 132505178579145)) (node (lf 2105581) (lf 855780691190202416) (lf 2105581) (lf 2105581)) (lf 131957099724906)) (node (node (lf 1098979476296204436) (lf 9150566957436944203852) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1794139) (lf 96761989693452) (lf 1794139) (lf 1794139)) (lf 3211553) (lf 7084369473998944649260))))) (node (node (node (node (node (lf 286725) (lf 8264961094718503436332) (lf 286725) (lf 286725)) (node (lf 531458844581576726) (lf 9150611993433217990732) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 51683154018330) (lf 107764488110092) (lf 51683154018330) (lf 51683154018330)) (lf 3162407)) (node (node (lf 14295474325) (lf 7527172400960118521908) (lf 14295474325) (lf 14295474325)) (node (lf 869299194036617376) (lf 134701180551180) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 130307497435301) (lf 8781442895090918227990) (lf 130307497435301) (lf 130307497435301)) (lf 126454307012636)) (node (node (lf 6375596059) (lf 8265096208204882935862) (lf 6375596059) (lf 6375596059)) (node (lf 114912455614601) (lf 74769609359368) (lf 114912455614601) (lf 114912455614601)) (node (lf 13503516619794991923246) (lf 855774093314965540) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 119859653066816)) (node (node (lf 1417261) (lf 8486457142587358347328) (lf 1417261) (lf 1417261)) (node (lf 131955422757064) (lf 7674728314962298044424) (lf 131955422757064) (lf 131955422757064)) (node (lf 140753864851676) (lf 891817192172601406) (lf 140753864851676) (lf 140753864851676)) (lf 8043555121041219354652))) (node (node (node (lf 73735) (lf 9150485875051465343020) (lf 73735) (lf 73735)) (node (lf 136902151184567) (lf 8634103163766457532500) (lf 136902151184567) (lf 136902151184567)) (node (lf 8265136760400524181660) (lf 999913472794427404) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162431)) (node (node (lf 12416376969) (lf 8486457135990288580660) (lf 12416376969) (lf 12416376969)) (node (lf 55531042054213) (lf 1103490771094913056) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 90164919828506) (lf 131407143297191) (lf 131407143297191)) (lf 126455380754476)) (node (node (lf 2617548835) (lf 8486529194683838267446) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 738665108095582216) (lf 58829979607107) (lf 58829979607107)) (node (lf 141303419363505) (lf 91264431505446) (lf 141303419363505) (lf 141303419363505)) (lf 1080973869248479239)) (node (node (lf 4228259887) (lf 9150666030031676768320) (lf 4228259887) (lf 4228259887)) (node (lf 46734747664404) (lf 882786895388639244) (lf 46734747664404) (lf 46734747664404)) (node (lf 17249018049) (lf 891817184790626366) (lf 17249018049) (lf 17249018049)) (lf 8633895967397272535068))) (node (node (node (lf 42334217805837) (lf 8634085127377715462188) (lf 42334217805837) (lf 42334217805837)) (node (lf 34088820228122) (lf 9150639022727563657306) (lf 34088820228122) (lf 34088820228122)) (node (lf 53332622835744) (lf 8781370836397368541204) (lf 53332622835744) (lf 53332622835744)) (lf 3178833)) (node (node (lf 972878685320413320) (lf 9150639001836842729524) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1630279) (lf 134702925594666) (lf 1630279) (lf 1630279)) (node (lf 13282196226605860028488) (lf 107764488110106) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 136351522422836)) (node (node (lf 1368103) (lf 8486403096093294919738) (lf 1368103) (lf 1368103)) (node (lf 129756332400836) (lf 8191093033839028895752) (lf 129756332400836) (lf 129756332400836)) (node (lf 64877763379250) (lf 882802288551657514) (lf 64877763379250) (lf 64877763379250)) (lf 126458065109076)) (node (node (lf 12953460909) (lf 8265123239698251857992) (lf 12953460909) (lf 12953460909)) (node (lf 122060287918278) (lf 104457765601292) (lf 122060287918278) (lf 122060287918278)) (node (lf 3293449) (lf 1071965570347909190) (lf 3293449) (lf 3293449)) (lf 9150485866255372320796))) (node (node (node (lf 5436088337) (lf 8633895980591412068404) (lf 5436088337) (lf 5436088337)) (node (lf 106115691405495) (lf 9150666050922397696102) (lf 106115691405495) (lf 106115691405495)) (node (lf 6913040483) (lf 936830091722833940) (lf 6913040483) (lf 6913040483)) (lf 12214255623)) (node (node (lf 17594132414484) (lf 7822320307239519846454) (lf 17594132414484) (lf 17594132414484)) (node (lf 44535120453641) (lf 1103490773510832196) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177957) (lf 792721500313878560) (lf 16175177957) (lf 16175177957)) (lf 136351656640566)) (node (node (lf 101166882275492) (lf 9150611983537613340730) (lf 101166882275492) (lf 101166882275492)) (node (lf 53331750395977) (lf 936823494652805128) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528440295513) (lf 107759119401002) (lf 66528440295513) (lf 66528440295513)) (lf 131956428636256)) (node (node (lf 12550856883) (lf 8855473093253559795784) (lf 12550856883) (lf 12550856883)) (node (lf 16711950553) (lf 972867685371379724) (lf 16711950553) (lf 16711950553)) (lf 3227927) (lf 8855464061865049227292)))) (node (node (node (node (lf 548899) (lf 9150404810258172526636) (lf 548899) (lf 548899)) (node (lf 105015777091735) (lf 9150666036628746534988) (lf 105015777091735) (lf 105015777091735)) (node (lf 14765744338) (lf 12348882956) (lf 14765744338) (lf 14765744338)) (lf 3309863)) (node (node (lf 1237015) (lf 8412616116499787612212) (lf 1237015) (lf 1237015)) (node (lf 1153027619828400288) (lf 134703462531084) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9003074083391570215076) (lf 936831191234461718) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 98967589650476)) (node (node (lf 1318945) (lf 8855392018564662329398) (lf 1318945) (lf 1318945)) (node (lf 119311039013001) (lf 74771756843016) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943847) (lf 90166933143588) (lf 16040943847) (lf 16040943847)) (lf 128655746220096)) (node (node (lf 26941055082509) (lf 8412724209487914467392) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 891787497976676360) (lf 6107603027) (lf 6107603027)) (node (lf 16040845503) (lf 107764488159300) (lf 16040845503) (lf 16040845503)) (lf 7527082315773431414812))) (node (node (node (lf 1122313) (lf 8043735273822407524396) (lf 1122313) (lf 1122313)) (node (lf 12953526453) (lf 9150621005030519259220) (lf 12953526453) (lf 12953526453)) (node (lf 1576312102422429726) (lf 101165002080276) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3350935)) (node (node (lf 14563942549) (lf 8265123228703135580212) (lf 14563942549) (lf 14563942549)) (node (lf 97926090784102505085681668) (lf 134701180600356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130857387475110) (lf 91264431472666) (lf 130857387475110) (lf 130857387475110)) (lf 100067638165556)) (node (node (lf 29140078338083) (lf 8855473083357955145782) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535388921925) (lf 101164196773896) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153054011731837136) (lf 855785095410728998) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 116561923440716)) (node (node (lf 7449468971) (lf 8412634141893413404744) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 972858889278226444) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162371) (lf 7969930293024530235454) (lf 3162371) (lf 3162371)) (lf 9150422815860589019164))) (node (node (node (lf 9887797121271134814221) (lf 9150611975841031946284) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1532082) (lf 8855464099248444571744) (lf 1532082) (lf 1532082)) (node (lf 123710025113761) (lf 81368826855444) (lf 123710025113761) (lf 123710025113761)) (lf 3244383)) (node (node (lf 32437673615379) (lf 9150422830154240180278) (lf 32437673615379) (lf 32437673615379)) (node (lf 56630151012419) (lf 1103490772168654896) (lf 56630151012419) (lf 56630151012419)) (node (lf 60480320979018) (lf 118759604551706) (lf 60480320979018) (lf 60480320979018)) (lf 109963377180726)) (node (node (lf 15503646887) (lf 9150503897146556252218) (lf 15503646887) (lf 15503646887)) (node (lf 5436465223) (lf 7010510420318724866056) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 1071953475719790634) (lf 1859795) (lf 1859795)) (lf 136353669906516)) (node (node (lf 131954281685164) (lf 8855419050058031251528) (lf 131954281685164) (lf 131954281685164)) (node (lf 122059885166742) (lf 114354578210828) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244301) (lf 114356189265994) (lf 3244301) (lf 3244301)) (lf 9150503880653881835548))) (node (node (node (lf 5570256915) (lf 7379535397975390371892) (lf 5570256915) (lf 5570256915)) (node (lf 105565935583414) (lf 1103472077786349576) (lf 105565935583414) (lf 105565935583414)) (node (lf 7181459523) (lf 972858890352525332) (lf 7181459523) (lf 7181459523)) (lf 16643981319)) (node (node (lf 121506840682645) (lf 8486403093894271664182) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933703852101) (lf 134703328591940) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 972878685319921696) (lf 15906676909) (lf 15906676909)) (lf 116560715481146)) (node (node (lf 101166882259080) (lf 7527172407557188288576) (lf 101166882259080) (lf 101166882259080)) (node (lf 62128917192777) (lf 792708306174345224) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121024600) (lf 114354578604074) (lf 8121024600) (lf 8121024600)) (lf 128658162139236)) (node (node (lf 3557179412) (lf 9150666034429723279432) (lf 3557179412) (lf 3557179412)) (node (lf 2040025) (lf 12348375052) (lf 2040025) (lf 2040025)) (lf 3162395) (lf 6715425585324827770924)))) (node (node (node (node (lf 2483101701) (lf 9150449846254446313516) (lf 2483101701) (lf 2483101701)) (node (lf 828762948696850582) (lf 8855419056655101018196) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14832853197) (lf 972881979022753804) (lf 14832853197) (lf 14832853197)) (lf 3244331)) (node (node (lf 1499287) (lf 7822338320538517733428) (lf 1499287) (lf 1499287)) (node (lf 3615931174303144902723) (lf 1103490770289606676) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 61029942616135) (lf 101165807435802) (lf 61029942616135) (lf 61029942616135)) (lf 900814488306286599)) (node (node (lf 53330676293649) (lf 8486484158687564480566) (lf 53330676293649) (lf 53330676293649)) (node (lf 972888033719779464) (lf 6124985639985762959368) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856913457) (lf 792723701350400036) (lf 62129856913457) (lf 62129856913457)) (lf 116561655005256)) (node (node (lf 26391299260428) (lf 9150593972437638709312) (lf 26391299260428) (lf 26391299260428)) (node (lf 6107586579) (lf 999873890375778312) (lf 6107586579) (lf 6107586579)) (node (lf 140753462083774) (lf 114361557975114) (lf 140753462083774) (lf 140753462083774)) (lf 9150395794262824747036))) (node (node (node (lf 1188989884648439812) (lf 8855392013067104190508) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16711688377) (lf 8855446081551400173658) (lf 16711688377) (lf 16711688377)) (node (lf 1827035) (lf 972858889278275604) (lf 1827035) (lf 1827035)) (lf 3211591)) (node (node (lf 12416458889) (lf 8412724202890844700724) (lf 12416458889) (lf 12416458889)) (node (lf 125907840344261) (lf 1103500666968145956) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 4966400026) (lf 57731273498697) (lf 57731273498697)) (lf 112162266251316)) (node (node (lf 55528894275589) (lf 9150666024534118629430) (lf 55528894275589) (lf 55528894275589)) (node (lf 43985633099844) (lf 74771756957704) (lf 43985633099844) (lf 43985633099844)) (node (lf 1153054011731607728) (lf 891803990651093030) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 126457528238156)) (node (node (lf 35737416622125) (lf 9150503904843137646664) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834291348) (lf 882787994900283404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260675) (lf 7969930296323065118788) (lf 3260675) (lf 3260675)) (lf 7527172387765978988572))) (node (node (node (lf 1140957193) (lf 7084369478396991160372) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244511) (lf 9150639026026098540640) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709622460577) (lf 101165002473492) (lf 123709622460577) (lf 123709622460577)) (lf 3244399)) (node (node (lf 10404368998033204142098) (lf 8043645207327418089526) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12027736546106338197510) (lf 134703463465030) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130857723322594) (lf 972881979022753818) (lf 130857723322594) (lf 130857723322594)) (lf 119858981978166)) (node (node (lf 11208532105) (lf 9150539925943575281722) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 8191102041038283653128) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 114361557975082) (lf 2040053) (lf 2040053)) (lf 126458467762266)) (node (node (lf 3557187619) (lf 8634085142770878251080) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865737) (lf 855771894291628044) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244303) (lf 972891875701358672) (lf 3244303) (lf 3244303)) (lf 8412697168098940895260))) (node (node (node (lf 46732801122323) (lf 9150422829054728552500) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362584096) (lf 1103489669972656136) (lf 4362584096) (lf 4362584096)) (node (lf 15772475619) (lf 720658408717680662) (lf 15772475619) (lf 15772475619)) (lf 102265050841116)) (node (node (lf 14765236372) (lf 7822338321638029361206) (lf 14765236372) (lf 14765236372)) (node (lf 48933166948361) (lf 134704133898320) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929871) (lf 936836688792600608) (lf 62129856929871) (lf 62129856929871)) (lf 126456320278586)) (node (node (lf 58826892337187) (lf 8412616123096857378880) (lf 58826892337187) (lf 58826892337187)) (node (lf 101553901350691461298454544) (lf 101164197167112) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136905573990584) (lf 101166881521712) (lf 136905573990584) (lf 136905573990584)) (lf 131956831289446)) (node (node (lf 1098979476296319124) (lf 8855392030659290234956) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711885013) (lf 118753161723916) (lf 16711885013) (lf 16711885013)) (lf 3293467) (lf 8264952087519248678956)))) (node (node (node (node (lf 4630618117) (lf 8412616112101741101100) (lf 4630618117) (lf 4630618117)) (node (lf 12416639157) (lf 8634085149367948017748) (lf 12416639157) (lf 12416639157)) (node (lf 15101304989) (lf 114354578604044) (lf 15101304989) (lf 15101304989)) (lf 3211569)) (node (node (lf 14563860629) (lf 9150503893848021368884) (lf 14563860629) (lf 14563860629)) (node (lf 55530505150531) (lf 134700912082970) (lf 55530505150531) (lf 55530505150531)) (node (lf 4353927054535982596166) (lf 972865486348091418) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 116559775957036)) (node (node (lf 15100813469) (lf 8486511180285328752694) (lf 15100813469) (lf 15100813469)) (node (lf 58829174317131) (lf 675614713715015688) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129789796400) (lf 855774096133701668) (lf 62129789796400) (lf 62129789796400)) (lf 1026930672914726919)) (node (node (lf 15839109284) (lf 9150611986836148224064) (lf 15839109284) (lf 15839109284)) (node (lf 48933972369429) (lf 972852293282758664) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105569) (lf 118759604682840) (lf 2105569) (lf 2105569)) (lf 8043600157037493141532))) (node (node (node (lf 42334217707533) (lf 8486484153190006341676) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638576050203) (lf 8855464095949909688410) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 7010483405318030360596) (lf 53332689952801) (lf 53332689952801)) (lf 3342663)) (node (node (lf 972865490509791368) (lf 9150593965840568942644) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 116561924391109) (lf 134701315325990) (lf 116561924391109) (lf 116561924391109)) (node (lf 66528037642341) (lf 96761989693466) (lf 66528037642341) (lf 66528037642341)) (lf 125356405981236)) (node (node (lf 15369347237) (lf 7822320309438543102010) (lf 15369347237) (lf 15369347237)) (node (lf 121510062301381) (lf 738665108498317320) (lf 121510062301381) (lf 121510062301381)) (node (lf 974899) (lf 1071947978161864742) (lf 974899) (lf 974899)) (lf 136353133035596)) (node (node (lf 62126769446929) (lf 8486457146985404858440) (lf 62126769446929) (lf 62126769446929)) (node (lf 14967005383) (lf 91262015455244) (lf 14967005383) (lf 14967005383)) (node (lf 3178761) (lf 999906876395864132) (lf 3178761) (lf 3178761)) (lf 8412616103305648078876))) (node (node (node (lf 2214731785) (lf 8043600170231632674868) (lf 2214731785) (lf 2214731785)) (node (lf 34638576148511) (lf 8855491123045232099428) (lf 34638576148511) (lf 34638576148511)) (node (lf 9445746397716005191840) (lf 7969849205141493235732) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3187075)) (node (node (lf 18143888236565) (lf 8633941017687197483062) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166964805) (lf 1103489673596534846) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177963) (lf 972891874627551258) (lf 16175177963) (lf 16175177963)) (lf 126456051843126)) (node (node (lf 12416589989) (lf 9150566947541339553850) (lf 12416589989) (lf 12416589989)) (node (lf 1712209) (lf 855758700152176648) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 104458571202602) (lf 8121147495) (lf 8121147495)) (lf 136354072559706)) (node (node (lf 3959840787) (lf 8634103157169387765832) (lf 3959840787) (lf 3959840787)) (node (lf 14564368585) (lf 972865486348091404) (lf 14564368585) (lf 14564368585)) (lf 3195157) (lf 8486511165991677591580))) (node (node (node (lf 46732801122309) (lf 8265006135112823734324) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691389105) (lf 1103503963624030216) (lf 106115691389105) (lf 106115691389105)) (node (lf 57181383442500) (lf 101165136429078) (lf 57181383442500) (lf 57181383442500)) (lf 116558702215196)) (node (node (lf 4228128799) (lf 8486421108292781178934) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874249) (lf 74768535617544) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076833871) (lf 828753601907441700) (lf 61030076833871) (lf 61030076833871)) (lf 136351925076026)) (node (node (lf 10994520702001000833058) (lf 9150485886046581620800) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 132506252353741) (lf 7305766411889671651336) (lf 132506252353741) (lf 132506252353741)) (node (lf 2105565) (lf 891809488209231920) (lf 2105565) (lf 2105565)) (lf 136355146301546)) (node (node (lf 1499191) (lf 8486511192379956658252) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 972874282441244684) (lf 52232909840411) (lf 52232909840411)) (lf 3244321) (lf 7379517379178834346028))))) (node (node (node (node (node (lf 548869) (lf 8412535047308448284716) (lf 548869) (lf 548869)) (node (lf 531454995955236886) (lf 8855473095452583051340) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 50033282596890) (lf 12348637196) (lf 50033282596890) (lf 50033282596890)) (lf 3211559)) (node (node (lf 14295670933) (lf 7822320306140008218676) (lf 14295670933) (lf 14295670933)) (node (lf 1153027620231119024) (lf 16442015756) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099008066820260036) (lf 101165136691222) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 128653330300956)) (node (node (lf 4228112407) (lf 8412670160794827784246) (lf 4228112407) (lf 4228112407)) (node (lf 119311039013061) (lf 792708304429219848) (lf 119311039013061) (lf 119311039013061)) (node (lf 132507192090855) (lf 891802890870800420) (lf 132507192090855) (lf 132507192090855)) (lf 123158187999296)) (node (node (lf 26941055131685) (lf 9150539929242110165056) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429430988) (lf 7969876220142187741192) (lf 131956429430988) (lf 131956429430988)) (node (lf 17248936159) (lf 104465953275966) (lf 17248936159) (lf 17248936159)) (lf 9150359765465805717532))) (node (node (node (lf 188423) (lf 8043699245025388494892) (lf 188423) (lf 188423)) (node (lf 1515703) (lf 8855464092651374805076) (lf 1515703) (lf 1515703)) (node (lf 1826911) (lf 675621312932266004) (lf 1826911) (lf 1826911)) (lf 3211583)) (node (node (lf 14564139159) (lf 8634031088580233429044) (lf 14564139159) (lf 14564139159)) (node (lf 55531042086981) (lf 134700912427040) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857387704518) (lf 972867685371379738) (lf 130857387704518) (lf 130857387704518)) (lf 128654404042796)) (node (node (lf 2885984291) (lf 8634103147273783115830) (lf 2885984291) (lf 2885984291)) (node (lf 12175256455500821782594) (lf 747672307484540936) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 132507191877809) (lf 1071947978161602598) (lf 132507191877809) (lf 132507191877809)) (lf 131954818023496)) (node (node (lf 7449485359) (lf 7822338331533634011208) (lf 7449485359) (lf 7449485359)) (node (lf 48384216432660) (lf 891794094777597964) (lf 48384216432660) (lf 48384216432660)) (node (lf 17248952545) (lf 936853181467017278) (lf 17248952545) (lf 17248952545)) (lf 8855256896282189807644))) (node (node (node (lf 9887652997286160605188) (lf 9150593961442522431532) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 32438948806682) (lf 9150666044325327929434) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332220182560) (lf 738671707715567636) (lf 53332220182560) (lf 53332220182560)) (lf 3244369)) (node (node (lf 32437673631771) (lf 9150666023434607001652) (lf 32437673631771) (lf 32437673631771)) (node (lf 43435608825923) (lf 16442523690) (lf 43435608825923) (lf 43435608825923)) (node (lf 1925227) (lf 108863999754266) (lf 1925227) (lf 1925227)) (lf 102266795671606)) (node (node (lf 56628540137507) (lf 8633977048683239768122) (lf 56628540137507) (lf 56628540137507)) (node (lf 129757137731789) (lf 8781388844198808289288) (lf 129757137731789) (lf 129757137731789)) (node (lf 2007267) (lf 96761989693482) (lf 2007267) (lf 2007267)) (lf 128657088397396)) (node (node (lf 16174686381) (lf 8412697192288196706376) (lf 16174686381) (lf 16174686381)) (node (lf 122060287918230) (lf 107756703137804) (lf 122060287918230) (lf 122060287918230)) (node (lf 3326217) (lf 8781650087062056714310) (lf 3326217) (lf 3326217)) (lf 7822338307344378200092))) (node (node (node (lf 1543675923) (lf 8855256909476329340980) (lf 1543675923) (lf 1543675923)) (node (lf 12953575611) (lf 9150666053121420951658) (lf 12953575611) (lf 12953575611)) (node (lf 7181475939) (lf 972858889278668820) (lf 7181475939) (lf 7181475939)) (lf 12482723847)) (node (node (lf 17594132414476) (lf 8043681236124437119030) (lf 17594132414476) (lf 17594132414476)) (node (lf 57730333745223) (lf 1103496271069052996) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177933) (lf 855785095008075808) (lf 16175177933) (lf 16175177933)) (lf 105565599039546)) (node (node (lf 96768164659336) (lf 8855473085556978401338) (lf 96768164659336) (lf 96768164659336)) (node (lf 62127843418185) (lf 999873890375516168) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528373178456) (lf 108856617779242) (lf 66528373178456) (lf 66528373178456)) (lf 1117015860944044039)) (node (node (lf 102266796671155) (lf 9150620998433449492552) (lf 102266796671155) (lf 102266796671155)) (node (lf 1843417) (lf 90166933094412) (lf 1843417) (lf 1843417)) (lf 3277079) (lf 9150611967044938924060)))) (node (node (node (node (lf 9518817198302440767492) (lf 7379535393577343860780) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 105015642742935) (lf 8265123246295321624660) (lf 105015642742935) (lf 105015642742935)) (node (lf 14899962066) (lf 882809985133166604) (lf 14899962066) (lf 14899962066)) (lf 3326247)) (node (node (lf 10256632915856606773254) (lf 8486403092794760036404) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4765294659) (lf 16442277900) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820014244) (lf 82470352011286) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 100067101294636)) (node (node (lf 35736342749213) (lf 9150539923744552026166) (lf 35736342749213) (lf 35736342749213)) (node (lf 972891882211819716) (lf 999873890375270408) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131957436268774) (lf 7010555471708161441828) (lf 131957436268774) (lf 131957436268774)) (lf 131954281152576)) (node (node (lf 26391299309604) (lf 8486511185782886891584) (lf 26391299309604) (lf 26391299309604)) (node (lf 5704933443) (lf 8191246156226359771144) (lf 5704933443) (lf 5704933443)) (node (lf 17181819102) (lf 936856486981271620) (lf 17181819102) (lf 17181819102)) (lf 7822230220953321111580))) (node (node (node (lf 1188959098322862084) (lf 8265096202707324796972) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1515701) (lf 9150639019429028773972) (lf 1515701) (lf 1515701)) (node (lf 15101321435) (lf 855765297221812244) (lf 15101321435) (lf 15101321435)) (lf 3178821)) (node (node (lf 12416360585) (lf 8486484157588052852788) (lf 12416360585) (lf 12416360585)) (node (lf 97926681079912863791333380) (lf 1103478676735262756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071983720075411622) (lf 96760244813850) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 102266661453876)) (node (node (lf 55528894275619) (lf 9150620988537844842550) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921869) (lf 855758700152045576) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153054011731837104) (lf 101166210433062) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 119860458373196)) (node (node (lf 4228243495) (lf 8486421118188385828936) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 81370839941132) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195139) (lf 936856480001900612) (lf 3195139) (lf 3195139)) (lf 7379562406379015110684))) (node (node (node (lf 385041) (lf 8855473077860397006892) (lf 385041) (lf 385041)) (node (lf 1564735) (lf 9150612004428334268512) (lf 1564735) (lf 1564735)) (node (lf 141302345490593) (lf 972858889278406676) (lf 141302345490593) (lf 141302345490593)) (lf 3318163)) (node (node (lf 50031738740763) (lf 7379562420672666271798) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027628456416746422278) (lf 1103503966308384816) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 60480320978986) (lf 12348882970) (lf 60480320978986) (lf 60480320978986)) (lf 112162400469046)) (node (node (lf 15436529831) (lf 8043735281518988918842) (lf 15436529831) (lf 15436529831)) (node (lf 6376005711) (lf 7231871349203642138632) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 104465953177642) (lf 1859763) (lf 1859763)) (lf 123159932829786)) (node (node (lf 1466419) (lf 9150566955237920948296) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 118753161592844) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 1071971067906097226) (lf 3293453) (lf 3293453)) (lf 8412670146501176623132))) (node (node (node (lf 1220629) (lf 7822257255745224917044) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 1103478674856214536) (lf 1581121) (lf 1581121)) (node (lf 7181459491) (lf 82466190868502) (lf 7181459491) (lf 7181459491)) (lf 94568469331996)) (node (node (lf 10738704532) (lf 8633977046484216512566) (lf 10738704532) (lf 10738704532)) (node (lf 57729796874309) (lf 134703462809670) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906480301) (lf 999900283084193824) (lf 15906480301) (lf 15906480301)) (lf 119859250413626)) (node (node (lf 32438747504683) (lf 7822320312737077985344) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843385361) (lf 8191147077034557440008) (lf 62127843385361) (lf 62127843385361)) (node (lf 140754200461528) (lf 118753161986090) (lf 140754200461528) (lf 140754200461528)) (lf 131956697071716)) (node (node (lf 29140413874196) (lf 8043735291414593568844) (lf 29140413874196) (lf 29140413874196)) (node (lf 123709622493385) (lf 104457765732364) (lf 123709622493385) (lf 123709622493385)) (lf 3195163) (lf 7084360466799689891884)))) (node (node (node (node (lf 4630585349) (lf 7822320301741961707564) (lf 4630585349) (lf 4630585349)) (node (lf 855785096552431766) (lf 9150566961834990714964) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832853149) (lf 104460584468492) (lf 14832853149) (lf 14832853149)) (lf 3260715)) (node (node (lf 10805764245) (lf 8265060178308352278580) (lf 10805764245) (lf 10805764245)) (node (lf 1613893) (lf 134700107366420) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 855771894291628058) (lf 61029942616103) (lf 61029942616103)) (lf 109962706092076)) (node (node (lf 10625612834976808796176) (lf 8855419040162426601526) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 972891882211819656) (lf 666607516607741960) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129856716849) (lf 101166076215332) (lf 62129856716849) (lf 62129856716849)) (lf 119860189937736)) (node (node (lf 11812577444) (lf 8486529200181396406336) (lf 11812577444) (lf 11812577444)) (node (lf 1745107) (lf 1071931485487448072) (lf 1745107) (lf 1745107)) (node (lf 15973728446) (lf 118759604551754) (lf 15973728446) (lf 15973728446)) (lf 7379517370382741323804))) (node (node (node (lf 1188989885118226438) (lf 9150539918246993887276) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 16711688377) (lf 9150593986731289870426) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 1071938082556821524) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 14564139169) (lf 8486511179185817124916) (lf 14564139169) (lf 14564139169)) (node (lf 125908377215173) (lf 134701181108260) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642343) (lf 118753161723930) (lf 66528037642343) (lf 66528037642343)) (lf 116560312827956)) (node (node (lf 10773132750418740527108) (lf 7379562422871689527354) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 43985633099788) (lf 828750301493461000) (lf 43985633099788) (lf 43985633099788)) (node (lf 1153054011597390000) (lf 936839987327483942) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 128656551526476)) (node (node (lf 62126769446959) (lf 8043735289215570313288) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967054535) (lf 82468338319372) (lf 14967054535) (lf 14967054535)) (node (lf 3293443) (lf 936856481612562500) (lf 3293443) (lf 3293443)) (lf 7822320292945868685340))) (node (node (node (lf 2214731789) (lf 7379517383576880857140) (lf 2214731789) (lf 2214731789)) (node (lf 35738356211759) (lf 9150666047623862812768) (lf 35738356211759) (lf 35738356211759)) (node (lf 141302345375905) (lf 972878684514615316) (lf 141302345375905) (lf 141302345375905)) (lf 3285391)) (node (node (lf 10404369013426501156891) (lf 8265006136212335362102) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 15503794375) (lf 16443179082) (lf 15503794375) (lf 15503794375)) (node (lf 15973843179) (lf 107759119400986) (lf 15973843179) (lf 15973843179)) (lf 123157516910646)) (node (node (lf 12416589991) (lf 8412697184591615311930) (lf 12416589991) (lf 12416589991)) (node (lf 6375989319) (lf 8781397851398063046664) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 118759604551722) (lf 2007269) (lf 2007269)) (lf 128657491050586)) (node (node (lf 3557187603) (lf 8855446071655795523656) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 891800691847462924) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260687) (lf 8781623070961850581072) (lf 3260687) (lf 3260687)) (lf 8855419025868775440412))) (node (node (node (lf 29139004465157) (lf 7379562419573154644020) (lf 29139004465157) (lf 29139004465157)) (node (lf 35738289045536) (lf 1103490769484300296) (lf 35738289045536) (lf 35738289045536)) (node (lf 128658297356515) (lf 738672807227195414) (lf 128658297356515) (lf 128658297356515)) (lf 105563585773596)) (node (node (lf 120957017759892) (lf 8043699250522946633782) (lf 120957017759892) (lf 120957017759892)) (node (lf 57729259970569) (lf 134704670769240) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929839) (lf 972865486348435488) (lf 62129856929839) (lf 62129856929839)) (lf 128655343566906)) (node (node (lf 58827831877675) (lf 8486403099391829803072) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901350691461164236816) (lf 999900281473581064) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1153058410180837560) (lf 101166881767472) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 1117019159478976519)) (node (node (lf 9002839869819446395028) (lf 9150539935839179931724) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272265) (lf 6979665932) (lf 15101272265) (lf 15101272265)) (lf 3326235) (lf 8486313016404165951532)))) (node (node (node (node (lf 2483200005) (lf 8486403088396713525292) (lf 2483200005) (lf 2483200005)) (node (lf 12416639157) (lf 8855446078252865290324) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 118753161986060) (lf 14832804045) (lf 14832804045)) (lf 3244337)) (node (node (lf 10805764233) (lf 8043735278220454035508) (lf 10805764233) (lf 10805764233)) (node (lf 46734412161093) (lf 134703328296986) (lf 46734412161093) (lf 46734412161093)) (node (lf 4353927054535982596134) (lf 90162772344858) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 119858310889516)) (node (node (lf 123708011454621) (lf 8634085132875273601078) (lf 123708011454621) (lf 123708011454621)) (node (lf 50032947060803) (lf 7010438362724686807048) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129789599792) (lf 101166210170918) (lf 62129789599792) (lf 62129789599792)) (lf 125357748158536)) (node (node (lf 129754184655012) (lf 8855473088855513284672) (lf 129754184655012) (lf 129754184655012)) (node (lf 48933972254741) (lf 720657306387382284) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105537) (lf 122058139566174) (lf 2105537) (lf 2105537)) (lf 8264961085922410414108))) (node (node (node (lf 24740957888517) (lf 8855419034664868462636) (lf 24740957888517) (lf 24740957888517)) (node (lf 32439015923739) (lf 9150612001129799385178) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287299617) (lf 7305631310497920057364) (lf 53332287299617) (lf 53332287299617)) (lf 3195211)) (node (node (lf 972878685320429716) (lf 8486529193584326639668) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 125358017413317) (lf 1103512761730449446) (lf 125358017413317) (lf 125358017413317)) (node (lf 62129454227529) (lf 972874282441244698) (lf 62129454227529) (lf 62129454227529)) (lf 126455917625396)) (node (node (lf 15369412773) (lf 8043681238323460374586) (lf 15369412773) (lf 15369412773)) (node (lf 130306155323589) (lf 6493992579054663139336) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 7969930279830390702118) (lf 811091) (lf 811091)) (lf 119860995244116)) (node (node (lf 11215908654132681342992) (lf 8634031099575349706824) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14967005335) (lf 2818785292) (lf 14967005335) (lf 14967005335)) (node (lf 3211529) (lf 936857579513528390) (lf 3211529) (lf 3211529)) (lf 8486403079600620503068))) (node (node (node (lf 3288473609) (lf 8264961099116549947444) (lf 3288473609) (lf 3288473609)) (node (lf 96111964126363120197550110) (lf 9150639028225121796196) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9445746397715736690848) (lf 882786895791685652) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3219847)) (node (node (lf 18143888236557) (lf 8855301946572114755638) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729259987013) (lf 1103490773108179006) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726117) (lf 747685504040091680) (lf 15906726117) (lf 15906726117)) (lf 128655075131446)) (node (node (lf 11879620745) (lf 9150593969139103825978) (lf 11879620745) (lf 11879620745)) (node (lf 53331750412365) (lf 882780298319052808) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 104460584468522) (lf 8121147447) (lf 8121147447)) (lf 125359358771296)) (node (node (lf 92484965266054652776169490) (lf 8855464086054305038408) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16711885013) (lf 101166075904012) (lf 16711885013) (lf 16711885013)) (lf 3277077) (lf 9150593952646429409308))) (node (node (node (lf 10182836931262867980292) (lf 8412580087702768582708) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115691323553) (lf 134699302060040) (lf 106115691323553) (lf 106115691323553)) (node (lf 57181383442468) (lf 82468338483222) (lf 57181383442468) (lf 57181383442468)) (lf 119857237147676)) (node (node (lf 6375612447) (lf 8855355989767643299894) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745161) (lf 720650709317550088) (lf 57730333745161) (lf 57730333745161)) (node (lf 110620845065368920025317422) (lf 747687703063347236) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 109964048269376)) (node (node (lf 10994736874783114616866) (lf 9150503900445091135552) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 132506252353737) (lf 855758700957646856) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007277) (lf 8781541988576371720240) (lf 2007277) (lf 2007277)) (lf 136355548954736)) (node (node (lf 34638307581975) (lf 9150593979034708475980) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 96764002959372) (lf 50033349713947) (lf 50033349713947)) (lf 3277089) (lf 7527091331768779194412))))) (node (node (node (node (node (lf 286739) (lf 8486322023603420708908) (lf 286739) (lf 286739)) (node (lf 531458844581478422) (lf 9150621000632472748108) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 122060556427474) (lf 114361557975052) (lf 122060556427474) (lf 122060556427474)) (lf 3227943)) (node (node (lf 117110136348821) (lf 8043681235024925491252) (lf 117110136348821) (lf 117110136348821)) (node (lf 1153027620231119008) (lf 134701985955852) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1099008066820260004) (lf 101165136936982) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 131951865233436)) (node (node (lf 6375596055) (lf 8486457137089800208438) (lf 6375596055) (lf 6375596055)) (node (lf 114912455598217) (lf 855758700151930888) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175194347) (lf 90164919877668) (lf 16175194347) (lf 16175194347)) (lf 125357211287616)) (node (node (lf 26941055131661) (lf 8412697187890150195264) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429430984) (lf 882780300735184904) (lf 131956429430984) (lf 131956429430984)) (node (lf 17248936127) (lf 972881985465417790) (lf 17248936127) (lf 17248936127)) (lf 6715425576528734748700))) (node (node (node (lf 319495) (lf 8486421102795223040044) (lf 319495) (lf 319495)) (node (lf 16711622839) (lf 9150611997831264501844) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034767) (lf 720657306387431444) (lf 53332690034767) (lf 53332690034767)) (lf 3244351)) (node (node (lf 10805747849) (lf 8855392017465150701620) (lf 10805747849) (lf 10805747849)) (node (lf 46734412128261) (lf 1103503965234642976) (lf 46734412128261) (lf 46734412128261)) (node (lf 130857387704486) (lf 101166210138138) (lf 130857387704486) (lf 130857387704486)) (lf 131952938975276)) (node (node (lf 2886000675) (lf 8855464076158700388406) (lf 2886000675) (lf 2886000675)) (node (lf 12175328513094859710530) (lf 74769609474056) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 132507057660081) (lf 792724798848761894) (lf 132507057660081) (lf 132507057660081)) (lf 1117002666804314119)) (node (node (lf 3154468903) (lf 8043699260418551283784) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 81368826675212) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248952513) (lf 104460584566846) (lf 17248952513) (lf 17248952513)) (lf 9150404801462079504412))) (node (node (node (lf 9887797112474236461060) (lf 8486529189186280128556) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12752216242) (lf 8486529217773582450784) (lf 12752216242) (lf 12752216242)) (node (lf 123710025212065) (lf 747678906970325012) (lf 123710025212065) (lf 123710025212065)) (lf 3342673)) (node (node (lf 50029859676187) (lf 8043618185729653817398) (lf 50029859676187) (lf 50029859676187)) (node (lf 56629748359235) (lf 134702523875376) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076604459) (lf 12348637210) (lf 61030076604459) (lf 61030076604459)) (lf 105565330604086)) (node (node (lf 10846928735012479320070) (lf 8855337977568157040698) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129757137707204) (lf 747672307753074696) (lf 129757137707204) (lf 129757137707204)) (node (lf 2007251) (lf 972874282441244714) (lf 2007251) (lf 2007251)) (lf 131955623329876)) (node (node (lf 132504104607917) (lf 8486484168583169130568) (lf 132504104607917) (lf 132504104607917)) (node (lf 118761350283414) (lf 108856348983308) (lf 118761350283414) (lf 118761350283414)) (node (lf 3178765) (lf 972891874627551306) (lf 3178765) (lf 3178765)) (lf 8633995046589074866204))) (node (node (node (lf 1812111379) (lf 9150404814656219037748) (lf 1812111379) (lf 1812111379)) (node (lf 12953575607) (lf 134699301306376) (lf 12953575607) (lf 12953575607)) (node (lf 7181492323) (lf 81370840383508) (lf 7181492323) (lf 7181492323)) (lf 14227767303)) (node (node (lf 15944663597068) (lf 8265042165009354391606) (lf 15944663597068) (lf 15944663597068)) (node (lf 48933166964745) (lf 1103500669115629636) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177901) (lf 891813892027105312) (lf 16175177901) (lf 16175177901)) (lf 109963645616186)) (node (node (lf 101166211170440) (lf 9150620990736868098106) (lf 101166211170440) (lf 101166211170440)) (node (lf 62128917192781) (lf 1071931485487185928) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121139304) (lf 936857579513495594) (lf 8121139304) (lf 8121139304)) (lf 136354475212896)) (node (node (lf 1482805) (lf 8855491107652069310536) (lf 1482805) (lf 1482805)) (node (lf 16711885001) (lf 91264431472652) (lf 16711885001) (lf 16711885001)) (lf 3293463) (lf 9150620974244193681436)))) (node (node (node (node (lf 872488965) (lf 8043618180232095678508) (lf 872488965) (lf 872488965)) (node (lf 855785096552530086) (lf 8412697198885266473044) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 15101305051) (lf 104458571202572) (lf 15101305051) (lf 15101305051)) (lf 3162411)) (node (node (lf 1252017190627065862) (lf 8855337974269622157364) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 5033730115) (lf 16442523660) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 7969930271034297679894) (lf 1892455) (lf 1892455)) (lf 102266124582956)) (node (node (lf 53330676293663) (lf 8265123229802647207990) (lf 53330676293663) (lf 53330676293663)) (node (lf 7969930299079227113608) (lf 1071931485486940168) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1974385) (lf 792723699337134116) (lf 1974385) (lf 1974385)) (lf 136352327729216)) (node (node (lf 26391299309580) (lf 8634085138372831739968) (lf 26391299309580) (lf 26391299309580)) (node (lf 5704933395) (lf 8781541966586139164680) (lf 5704933395) (lf 5704933395)) (node (lf 17181819070) (lf 108863999787078) (lf 17181819070) (lf 17181819070)) (lf 8412526031313100505116))) (node (node (node (lf 9740205138888510980100) (lf 8486457131592242069548) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16711622837) (lf 9150666041026793046100) (lf 16711622837) (lf 16711622837)) (node (lf 15101321435) (lf 891794094777647124) (lf 15101321435) (lf 15101321435)) (lf 3227973)) (node (node (lf 14563844233) (lf 8855419039062914973748) (lf 14563844233) (lf 14563844233)) (node (lf 97926681115941660810297348) (lf 1103489671851704356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 12348375066) (lf 62129454243941) (lf 62129454243941)) (lf 105565196386356)) (node (node (lf 29140078338053) (lf 8855491097756464660534) (lf 29140078338053) (lf 29140078338053)) (node (lf 42336231399437) (lf 882780298318921736) (lf 42336231399437) (lf 42336231399437)) (node (lf 1085498367919390896) (lf 101166210678822) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 123158993305676)) (node (node (lf 7449468967) (lf 8633995070778330677320) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 1071938082556772364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 972885277557735492) (lf 3227907) (lf 3227907)) (lf 8412580074508629049372))) (node (node (node (lf 385055) (lf 9150620983040286703660) (lf 385055) (lf 385055)) (node (lf 35738356244535) (lf 8855473106447699329120) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709890961569) (lf 792714903244111892) (lf 123709890961569) (lf 123709890961569)) (lf 3342687)) (node (node (lf 50031738707987) (lf 7527136373262611120182) (lf 50031738707987) (lf 50031738707987)) (node (lf 98531217785703672605851654) (lf 134701986414640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 60480320782378) (lf 891817184522125338) (lf 60480320782378) (lf 60480320782378)) (lf 954863182198259719)) (node (node (lf 11879637157) (lf 8265096210403906191418) (lf 11879637157) (lf 11879637157)) (node (lf 5302214727) (lf 747672309900558344) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 108863999754282) (lf 1728691) (lf 1728691)) (lf 1026940568519524359)) (node (node (lf 3691421747) (lf 8412724213885960978504) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 87963749056524) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 999917870841004106) (lf 3162383) (lf 3162383)) (lf 8486457122796149047324))) (node (node (node (lf 29139004465171) (lf 8043618184630142189620) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356162593) (lf 134702523547656) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 101165136298006) (lf 15504023779) (lf 15504023779)) (lf 98966515908636)) (node (node (lf 120957017759892) (lf 8855337975369133785142) (lf 120957017759892) (lf 120957017759892)) (node (lf 44535120437257) (lf 1103512763877933126) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 855771895097180192) (lf 1957999) (lf 1957999)) (lf 123157785346106)) (node (node (lf 58827026571307) (lf 8043681241621995257920) (lf 58827026571307) (lf 58827026571307)) (node (lf 62128917192721) (lf 8781442887394336833544) (lf 62128917192721) (lf 62128917192721)) (node (lf 140754200461496) (lf 6979928106) (lf 140754200461496) (lf 140754200461496)) (lf 136354743648356)) (node (node (lf 3557064724) (lf 8265096220299510841420) (lf 3557064724) (lf 3557064724)) (node (lf 15101272277) (lf 107756703268876) (lf 15101272277) (lf 15101272277)) (lf 3244315) (lf 7379508371979579588652)))) (node (node (node (node (lf 1409392645) (lf 8043681230626878980140) (lf 1409392645) (lf 1409392645)) (node (lf 855784546461073558) (lf 8412724220483030745172) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 107757106135052) (lf 15101305045) (lf 15101305045)) (lf 3309867)) (node (node (lf 10134659209) (lf 8486421107193269551156) (lf 10134659209) (lf 10134659209)) (node (lf 42336097181763) (lf 1103489670912180246) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731273252903) (lf 891800691847462938) (lf 57731273252903) (lf 57731273252903)) (lf 112161729380396)) (node (node (lf 10625756950164884652048) (lf 9150566945342316298294) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 972891882211803272) (lf 666607518621007880) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 62129454063665) (lf 7305766427282834440228) (lf 62129454063665) (lf 62129454063665)) (lf 1008916274136809479)) (node (node (lf 129754184655012) (lf 8634103152771341254720) (lf 129754184655012) (lf 129754184655012)) (node (lf 14698586323) (lf 7969930263337716285448) (lf 14698586323) (lf 14698586323)) (node (lf 2105593) (lf 12348883018) (lf 2105593) (lf 2105593)) (lf 7527091322972686172188))) (node (node (node (lf 1646729) (lf 8265123224305089069100) (lf 1646729) (lf 1646729)) (node (lf 2039993) (lf 8486529214475047567450) (lf 2039993) (lf 2039993)) (node (lf 53332690018385) (lf 720657307058569236) (lf 53332690018385) (lf 53332690018385)) (lf 3260743)) (node (node (lf 14564139145) (lf 8634085131775761973300) (lf 14564139145) (lf 14564139145)) (node (lf 125908377247941) (lf 1103489671985922086) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454243913) (lf 101166881308698) (lf 62129454243913) (lf 62129454243913)) (lf 119858847760436)) (node (node (lf 10773348923200854310916) (lf 8486367067296275890234) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 42336164282380) (lf 720650712136286216) (lf 42336164282380) (lf 42336164282380)) (node (lf 974947) (lf 999890383050194982) (lf 974947) (lf 974947)) (lf 131955086458956)) (node (node (lf 35737416605713) (lf 8265096218100487585864) (lf 35737416605713) (lf 35737416605713)) (node (lf 14967054487) (lf 87963077918732) (lf 14967054487) (lf 14967054487)) (node (lf 3318163) (lf 972885278631592004) (lf 3318163) (lf 3318163)) (lf 8043681221830785957916))) (node (node (node (lf 3288473613) (lf 7527091336166825705524) (lf 3288473613) (lf 3288473613)) (node (lf 35738356211743) (lf 8855473108646722584676) (lf 35738356211743) (lf 35738356211743)) (node (lf 9445746397716005191888) (lf 101165002719252) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3309935)) (node (node (lf 10404369013426501148690) (lf 8412580088802280210486) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 15436677319) (lf 16443179112) (lf 15436677319) (lf 15436677319)) (node (lf 15839617250) (lf 114354578604058) (lf 15839617250) (lf 15839617250)) (lf 1026920777309929479)) (node (node (lf 11879637129) (lf 8486484160886587736122) (lf 11879637129) (lf 11879637129)) (node (lf 7449731143) (lf 792708304429465608) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 12348882986) (lf 2007253) (lf 2007253)) (lf 131956025983066)) (node (node (lf 3959873587) (lf 9150593976835685220424) (lf 3959873587) (lf 3959873587)) (node (lf 1549291054346960968) (lf 87965896540172) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3293455) (lf 9150566931048665137180))) (node (node (node (lf 46731190509573) (lf 7822284277342989189172) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738289045536) (lf 134699301814280) (lf 35738289045536) (lf 35738289045536)) (node (lf 1876069) (lf 747680006481952790) (lf 1876069) (lf 1876069)) (lf 109961632350236)) (node (node (lf 2214846491) (lf 8265060179407863906358) (lf 2214846491) (lf 2214846491)) (node (lf 57730333810761) (lf 134705073422430) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856897103) (lf 999887084515311648) (lf 62129856897103) (lf 62129856897103)) (lf 131953878499386)) (node (node (lf 58827831894059) (lf 8633977051981774651456) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085556937) (lf 101164197412872) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105589) (lf 7305766433879904206896) (lf 2105589) (lf 2105589)) (lf 136354877866086)) (node (node (lf 1098977826827436180) (lf 8412697194487219961932) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885001) (lf 855780690384781324) (lf 16711885001) (lf 16711885001)) (lf 3178785) (lf 9150395803058917769260)))) (node (node (node (node (lf 4630683653) (lf 8633977040986658373676) (lf 4630683653) (lf 4630683653)) (node (lf 12953526455) (lf 9150593983432754987092) (lf 12953526455) (lf 12953526455)) (node (lf 14832803997) (lf 6979928076) (lf 14832803997) (lf 14832803997)) (lf 3309873)) (node (node (lf 12416458903) (lf 8265096207105371308084) (lf 12416458903) (lf 12416458903)) (node (lf 55530505183301) (lf 16442523674) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526599) (lf 792723697592205338) (lf 131407143526599) (lf 131407143526599)) (lf 123156845821996)) (node (node (lf 15101075617) (lf 8855446061760190873654) (lf 15101075617) (lf 15101075617)) (node (lf 58829979623499) (lf 675614715862499336) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129386946608) (lf 882796790993469478) (lf 62129386946608) (lf 62129386946608)) (lf 126457259802696)) (node (node (lf 3288719403) (lf 9150620994035402981440) (lf 3288719403) (lf 3288719403)) (node (lf 48384216547396) (lf 81366679191564) (lf 48384216547396) (lf 48384216547396)) (node (lf 17249018097) (lf 882809985535868990) (lf 17249018097) (lf 17249018097)) (lf 8412535038512355262492))) (node (node (node (lf 42333143932933) (lf 9150566939844758159404) (lf 42333143932933) (lf 42333143932933)) (node (lf 34088820293674) (lf 8855473103149164445786) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332622901328) (lf 720657309206052884) (lf 53332622901328) (lf 53332622901328)) (lf 3244363)) (node (node (lf 972878684649324680) (lf 8855464075059188760628) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125358554284229) (lf 134701985955882) (lf 125358554284229) (lf 125358554284229)) (node (lf 66527500738633) (lf 1071953475719790618) (lf 66527500738633) (lf 66527500738633)) (lf 128654940913716)) (node (node (lf 125906229502117) (lf 8265042167208377647162) (lf 125906229502117) (lf 125906229502117)) (node (lf 1062970472298815684) (lf 7305649318299359805448) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 811059) (lf 101166881308714) (lf 811059) (lf 811059)) (lf 123159530176596)) (node (node (lf 11216124826914795126800) (lf 8855392028460266979400) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14161600663) (lf 96760244682764) (lf 14161600663) (lf 14161600663)) (node (lf 3227913) (lf 972886377069363270) (lf 3227913) (lf 3227913)) (lf 8633977032190565351452))) (node (node (node (lf 5435957257) (lf 8412535051706494795828) (lf 5435957257) (lf 5435957257)) (node (lf 11732417495893935505438) (lf 9150666049822886068324) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 9445746396616225063072) (lf 7674728321559367811092) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 11543085063)) (node (node (lf 15944730714125) (lf 9150449851752004452406) (lf 15944730714125) (lf 15944730714125)) (node (lf 40136939708425) (lf 1103503967247908926) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726093) (lf 101165807517728) (lf 15906726093) (lf 15906726093)) (lf 131953610063926)) (node (node (lf 12416491657) (lf 8486529196882861523002) (lf 12416491657) (lf 12416491657)) (node (lf 62127843434569) (lf 891787497708011528) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 891820483057057834) (lf 7986798647) (lf 7986798647)) (lf 126458870415456)) (node (node (lf 12282405043) (lf 9150611991234194735176) (lf 12282405043) (lf 12282405043)) (node (lf 1777877) (lf 855774093314916364) (lf 1777877) (lf 1777877)) (lf 3162391) (lf 8486529180390187106332))) (node (node (node (lf 10182981046450943836164) (lf 8486367063997741006900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288670369) (lf 16441884684) (lf 106115288670369) (lf 106115288670369)) (node (lf 55531914428452) (lf 7010555464011580047382) (lf 55531914428452) (lf 55531914428452)) (lf 123155772080156)) (node (node (lf 2080595991) (lf 9150503894947532996662) (lf 2080595991) (lf 2080595991)) (node (lf 114912455614661) (lf 738665108095467528) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503521126143666798638) (lf 792723697592254500) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 112163071557696)) (node (node (lf 10994736881380318609451) (lf 8265096213702441074752) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1080987069898653896) (lf 7305793433487435923464) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007261) (lf 972874282441457712) (lf 2007261) (lf 2007261)) (lf 6715389547731715719196)) (node (node (lf 279253416822489110) (lf 8486529206778466173004) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 51683154083914) (lf 1071953475719790604) (lf 51683154083914) (lf 51683154083914)) (lf 3195173) (lf 7822239236948668891180))))))
set_option maxRecDepth 524288 in
private def p29527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ec0c086170c9a17346cf8001008906f60d181bc9cd333a406d8c52837b018413781bc9b3f040411d85f99d8603422e8cd231956027466e826f00c208ec0d185d11a5917b62fe85f90caa197430a85ed1d4117460af8cfd024a0614307818081233a0c0bf405180a202446988d791ab6303c2e88c719a32057c6c245d18342049c0c3817d0c22197430d86130cb2180402b80191cd606fc09b84af1b4d02460488cbb1a4e35146408101047601a401381ad024e07f46cf409183463a2404881a3024e17446388bb50476060430986110cb2197430086070c3632140c38057024e009c0af8c75003239640df8137095e32322e8c1fd024e009c0d185d11792061c73445d183fa049c01381a304761742744c1a31a4632ac63b8be7020208ec034818702fe185c32685f301a2037406f8cdd014e311a048ccb318fa04040fe80911aa139fe276833e812301a40138091004e057c7558d069b47040401381fd1d11177e67e85b182be34b2162c06901fe017401385df0c3d014602882c51d7616c46938d23169e32ac5f381a304760174007818702fe185c32685cd008a037406f8cdd0152311a2d8c1fd1d7e31c2162c0511cfe014408082c51a4e348c5a78c7717ce068c11d802300d2061c2d8817e858b040401381ad058a3514640823b024e01a46cfc1810b6316c430942c5835a009c162823b024e17460c086130cb2181c71a42c5835a04047608c7c80a334c46bc8cd11ab62df46448c0f004e0684093805d01fe01a4007818702fa39ac30986110c2e123c32c865d0c9a16bc2df85d10c361734006803100a206fc0248297058a0d7c6cf8da31be2369273fccab19762f246598027035a061c73f4ec38be20602760cb6100ba38f2743c4e1033117c674385f09d7f040401381ad03fa320458f8c7d176a017411d8127001e061c0c086130c22185c32c865d0c9a16fc2e8861b0b9a00c402881bf00920b64287835f06520e0c6454ebd8af60a12313c1ad020208ec71a82610c0e19643134ebb9a5a07f464246418c56190275cc379067d3ade32d85ea8293196432e86010c0e186c09b81490c1712bc0df45b5801a16d43054eb580ca0232759c1d10a853ac616a83c69d5f0ff42a14ead804e05222eac5d500a13a460138e909cc339840244eab8246051a2eec6550bb93aa61be85349d4f18c42dd4ea5844a083a31ec023005918d60d38e348ba7197431e45cf80a2173c2e9865b0cb216ec31a82cd000a00c2751c1fd1c793a860c0800701a13a7e00780488c8739b430943718c860dc22ecc5d900a13a7602885cf0cb616ec0184e9b8046023a322ce6d0c893a6611e85429d2f173c02840918c1619342f380909d27008c7494e959cda18722efc5bb0cb6177c0474035804600d2749c0130059395e02d81a11c79070613781c09c7b008c72b864d0c16051c00380031c79395e01185c30bce395a748c06901fe08ec0fe80d11d1239442f74e43801a014472185ac9d1f193430b462f8cb218ba31dc62b0c7518a6314864d0be5398673080509d1b174402841158bf60452745ce6d0b953a26034808c9d0f195430a4e8582fa3a0e02286170c9a17322dac64d0b693a0672886128baf175c028461983a207aa307c60f0c3206f273fc1271cd339a471a4e7d843e0a1273dc14f041d39e625885669cef06c40b44e7583a207a2739c17d00a2390c3084e718cb6183a737c6590c0d17ee2fd8e6d8cb216fa30fc0271cd9178e012861e8b6316c42f180909ca7184472981be9cdb004401645c98cba1722735c027024e3964734c17d0c0a399e32e86109ccb009c72c4e6381ee037402880471cc3173c32d85c69cbf015c0c581be8b7318ec02885b90bb139762e980509cb7196431a4e59824e052272bc02d0002023272ac5c91ca7197430d461f8c3e0142728c6590bc5187e2ea8dff011916de2db861e9c9f196c2ef4e41804a3902726c0250026016c0168e3380a238cc2dd4e4b8caa17c271dce3b0c05392607f808c9c8f196c30146318cb618c2722c0510ba616c431a82cc9c8719742e845f78bee045a720c0691c7f01442e985b10bc6023a2f2c5e50caa182271ec08d005a177c71dc65b0b75176e32e85da9c7316dc3054e3788ca132a71ac127028d38ce32d85ce9c631664284858e9c5f0f5426085649c5b155c158841d075515c62ab83dd0ae138ae04982129c53156c25c85649c4f03240714e238ab2388a712c1b104e1388e0ef81f29c43154c2cf856e9c3f154c2cf856c9c3b0e2c2004e1b8aae0e541ef841f01060eb270cc08b0175385e03681ea9c2b04441394e11845a3842709c037062938462ab81e1010a07ca707c4130b0538362a9856c9c17107427482b7067d0aae1c58393055618b6006862d0cb616aa704c555090a16041d54e078b2e15ba702c559045207c2500ca011c07380c25784bb140d380e50584b1140928065018a01096a27fa2bac5a10ae9186632d86188c47196c3114e018b3a160a6ffc6550bc937f612586ea9bf710641a24df98a960f126fbc5530ae937d6225838688ab115422885829be7156409e848c9be30bfc16b4def86060b5a6f6c4210b0537ae18f83fe9bd30c7c2674de78a9e08940a582129bcb0c7c2024de38aba15a26f0c5691bbf14ec0f44ddd8372147a6edc1d7049e08fa6ecc1b90319375e1b2836b13f9) (ReplayFast.packedGroup 6 0x6040c48c60806300c42d881a1172a018403e8cb31792049c0c3817d0c2639b474d80611966049c0d08bc9030e05f40af8ca30032052466c407d826e06f45f8800f01ba03dc030824d005a18f42dd85bd1d6e176c03e8c4b013231f403486251bb6034203ec067058e01f42e5c1d1047d06f60d08127037a003c75a41bd837a2e9c04c80b1183a01845da80690c86307a09bc0610c422fc45b080dd02be04dc00c8d06826f06840af8d6f1a0e048c0c580450b9617343008e6f0b6e04dc3058eac988b02645d3462180c2042c3108ebf188a2c2c58f801701322c52310c12700c2042c0d080271d7e1884622c0ad03423a847608e89002e057c622462180d20184585818701ba18840be4ec1830a393400e8ba69d7f049c03081a11d6a2c2c7448127034206140be8149183d3ad603080dd030e3a125cac5b103422e546598bc91932049c0c3805702fa184c73680b31d372ccc6cfc00f0c792e561628bf119c202cc5b08057172a027c63e4b95801e18f42dd8e4f1d0516c665585b11a451976034865c972737fc006465b8cb63a4a321c2fd0c5600d22fbc6170bed0dc630b83708c4303dc30986151cce394472585f31d1a034c08b84271726162c5ca8357011e2e2c1e08b1e8bbb01fc2e8c5dd00190b162d88127006209342e8805d058a367a30dc63d001e30122dfc1271c8e39c40a3818103f608e413542c58ba201742d88127033e0b140548c05030e003c32142c58ba216c42df809f016a186c0c38ba7058a2ed230dc127033e18840be848f0c2639b430d45bf824e067c60285bf18a5319671d85f098c339d403e461b80ba186c01a8e9b18ca0be41738c631be2318274dc05d0c3618f400a8c5c9d2f365c24b8d8e8ba3174402b8bd71616015c0598c049c0f13840cb45d18b62049c018824d0ba2367e5eb81871b3d1746093819f0ba22c2c0c3817d0c263a3c72885cd1c0e025458f8e8381fe01a40474e079616181c7418b148ba309342e8815f180a061c0938d9e8ba3093409382731c0e17440c38be09d07005c0224e6b86f214d2729c19f1ca605f2731c4df0b05179607f808e8bbf17c42f285ea8b6316c466e80610bbe2d3c5f3818701ba003c72cc0450b9639b431e462b8b76393c315464382fa190c31e4e57884e0ffa2efc5b119ba01840cf8be7030e03742ef8e4d803204947424e499ca2023a703c185024a17422d8c03117ce015c0c3824d1c0e33f43278c4701be005c02285cb1cda16c431e8b4e9c6b190c0174e0780ae061c08581251b3f09cc2e84c3f8b3610c42c6465d8c7a196e2dd8e4f011d196606f86508caf0d94199465587160a741cf465180ce191a327c0a91a5917460cf85d08c9b015473142ab87220aaa324c0f91c99191e0d48d9e8c4f009c31341c18346070231ac0f91d6918ae07c8e9a8c4b03e472b4621834e39aa019c023006500be011802e828f009c0a342cf80520b3a166c02905990b4e01482d285a300a4168408f804a023a046c0250119187e1b3833287cf154c1f345af8cb216ba300c6590c01185e32d8e968b57196c2d546118c561942307c62b0c9d180e31586468bff193432b45fd8caa19222f9c6550bf9077632e81dc8b5b19742d645b38cba17fa0eec62103b900362d9800c8b5f16bc00645ad8b5a00322d5c5ab001900b602d80230059097611d8101035209722f8c0270c6917ae03480251c910b1e07b82c68aeb154c70345738aa615d2243c555090d07d62ac81f483ef15640fb43ad8aae0eb2242c555090912362aa848c89131554244448b8aaa122a1d9c55707650ebe2ab83ae8757155c1d543b18aae0ec20f9c55903e507e62ac81f883e315640f8456f8aa615ba12fc5530ae501462cd8582806301440188d311af233446ad81a1024e097c6778061181e061c06e817d0c2e19342e68045001e00646388b7c8ba3183c0be41bd80c203dc09381a1004e019c06d80110c3e16ec32d85ab0bd6180c00681bd058d097e6ad812719a235e40d0809518b2303c02b8187002e037c74241bd81a6396471a8469072208f408ac55f0a8502462748582806301442e880311976349c6a28101035a08ec09381810c2e19342f98d73013e338c1638099189d00c60d1825f006232ac5e48cb31932061c09381bc80630404048802700622d845f88ce100ba003c13780dd005b045401640918346348c5a78cdd17ce08ec02e80dd001e061c048425f84be02540d185f1186232ac5998bc9024e16fe0c3817d0c2619642df861a8be302540d18101047617c409381810c26196404f8e828c0f2c5406f8b0a8be32f9c623818700ce037c0bf85f101a10b1e03380db01a1097e04f8d508063049c0d18101047600c40c086110cba1894163809904be33a2163c23b0202068c61f825f84de097a018c1a3024e08ec0c086130cb2181c2df85af004e019c6cf80db166e01740088e59001a00c424782c705b20b5c6784e838b7e2dcc629861b80ba187a2e8c0510ba232ec6938d45035a049c5fc809d19c6015406e8e830312343c0af8d728ba301442e8861b01463542755c4ed032d15b621080ee87cf0f9c2b64149804e184c0a486108c37068c093809d1d562f2464c8187037b05f4308865d0c3606f2755c1270346028c6028ce900ae061c06e8e829d433a8406e80db174d3a865eb80df187d3a260af8be09d07)) (q (ReplayFast.packedGroup 6 0x27c06541499d76361209bc2810b05035601880d5006a00040188137029209ec5858055166e2dcc04c8b95163d09ee0b080a704f509761ca83aa8293049c02681490c0e2c2c02a8b3704ba18520a4c161029209ee602805519d105260b0809d180a193c12e8c84826f00d40008031026e09ec0a48b0b00aa2cda0a4c161024e013411d81810c2639bc0268e65091e33a40318e971bde364a09bc1370062000401a8149014e2dca0a4c04d02c202540a4427b981e01546774137800200c409b827f0002049c018813702c22df43288b148293049c5be8b1f0476368c7408180826f052409b8e68829305240b08b1501b62cda0a4c09f02c22df458f806b83fa177a01ac031006a01ac0a4827b1aa10b1e1c583fe84f732cc13d8c4b013231f403480ff02b6196c683427b9966004431e85bb1d6e0b1c13d8c7c858f191c11c82c7013e338213dc0110c7a16ec72780670bc9052601a8d51006a000403580311966356c5f8800f0c7a16f42ed85c90202009c0d685bb0c2e391c7518c7d02b6341c0918ead0592026462540f783be07c2035c03500622d84022c1611aa100d6000803100d600d40228bc9001e069c093863d0b7639c42344045808a040c07b81a7029217b45eb8cf7001e18f42dd8e471cca162c67c8499078233c20a4c149008a03fc0d3827b0b7e16ec31e800f002231145da404586ba011412681b1180a33a413885cc86bb01140a4c1a704fa16fc2dd861a808b09ec0ad81a702923a4c31e800f17c100d60358001008a334401a85ab06ba16ea2d5cd9f179100d60358045006200045e481a7024e00d4234c17d0312328c0ad8cc686bb069c0938e471ce217c412d81808597166c218859082ff00bc7458046819705fc602404f976a1964612404580d600040d38127004e00c402782cb02020114607800f0c7a16ec2de8e471ce217242ed8e65030203140658095008e16ac62c846900fe0e3414c8293092e369a165c031000201ac02781a7024e009c01a81810476303c007863d0b7616f42e08e470c2e17242ed85f31cca0b2462c809519de03740238117065210d41ae8da5070a14946d484951b4d0b2675b82ca806b069c01386131cce39b47378e8d0c7a00d4732800f05b20b2424782d71831180626f84d68597019c06f85ab01a6011c03f846905960e4414c829282ff1964629404f834e049c0278c89047606043098e6d0c7a003c5da404f834e013c71e81fd1b0a01a432d815b1a3101ae000803100d603540d3812702fe180430acb1f16e602643238b150472060430a8e4b058e027c59b460196e6069c5858b95166e0374300815b16812e5612e80a90c0d05fe0bf8b95034e05846238be698c311c42424c4781ba33a25cac161013a2e525f3c60102ba34525cac1a70c9e180412e8b948c9f037c0538c528c8f09ec105826a8c07136c2fcc50709a917b607b80ff18e5097613e81a7024e03fc03485f9047209ac0fd85de80d700c403580d596660584663406b8002069c09380270062097430180450c9e2f9c5be8b370476191c2f6818100d6045c30a8e671c963a3472b80d497cf069c300815d02c234525cac15d18e9193e0d3812701ba3a8459b8cef047606043098e511b46025c6394603824e04dc3018b7d0cb23a443278b148c07069c300860318e104de0d38127026e2df4303823b0302184c7288da30c9f025458f4137826e180e0d38127047606043098e6f013a058475d85f084ff3614093864700ce314a12ec031161605fe0b08c04826f05846c2404f820203fc6444045820203dc6774001806232ac6918137169e2f9c000817f009e337413f825d035634ec07b8053001e18f42dd85bd0b823adc2e485f3008a045c0c1816d0396034406a852500d634d421d83fe84ff09ec696404f806232ac6918137169e2f9c0bf8053001e09fc12e804f0c7a16ec2de8eb70b9201140b680d100d2025463b425d8062348c09b825d17cd14a629485270b0509fe6558b4f02fe014c0078c4700ce0974027827f0c790976655825d169d0dd60298d9e84ff16ec2de8eb70b9203440b6804484bb05fc029860119fa056c696417f81ba037c66e864f188d000609b8b4f17ce014c6918cab1a6200046558d23026e2d3c5f38053001e00c431e80dd19ba037c62380d91a62040411d81a900a6008c2dd85c51ce2188c30b860302fe060c021825d0396143c69c827f1a6a149469d83591a6e112c090427f85f60dd421a812084bb09b413f825d012a3aea003c41d0b05000600385bb0c7a00040018646800f08ec0d48eb71ce22dac003818096d708ec08080d08cbb078c125464389ce066a09bc1371a59189623984d68c430f6c1ca8e2c8c170a34166413782c200c60188d73006204dc6a845cd801e037401645b188e2135a162c4db09ad04de0188cc70b62049c0d0860b030e05f474785cd0c2a17cc02b802700620b1407b80dd1d6a045c2eb81370096006c21a832906ba362c5b98d93060e0e02305c031180906f61dc8d8e80fb37441ac8dce806300c46938cbb1a8a2fe40de8ce301ee01543058b6b001e01f462780990cba3202305cbf91a4e069c65d8ce301ba0154300815f1a1d18060c48e4c837b351465d8bf901662dac03e80a9189d05262df85ba826f003c0298e8480fb037c033800f00a6049c0d3863d0b7616f473885db02fa) (ReplayFast.packedGroup 6 0x167416587049b0f0b2c36a4ce5812a02640368ec30a620c3c67280851b0e3b143684d87886a3b0c6c34bd7849e2f5a761c3990815361e6c3859d1c8a332a74dc59d0ce9361e59a867b07a2332a672c095013214c4044839508163394355866f166a16743574ce580da18641874bd78b3a1c0a298c30f011614c46728bd71d86361c2bd8e9a9d872f5c70d830f04d604646f780ed01e201b404084151d861b4436a8ec598421b4a761cebf1d831ad435c8c210d6d3afe0eb81ea9d771cbc1e8872a9d6f1cf41e8874c9d6b1d141e887609b0f361c751c119050d3a6e078809501e5361e6658e1b1bde39146c38e978da20f4436a4e458e020f443824def8836046c0784d878aba075c6aac24f040533ae67483d10e02093c3684ce98e0a093c36a4ccb9996355411d8d8699cb027c04c80ec97af14c41878bd70216046404a809f01e615ec6fb86e30e1e309e127827297af14c407680f100da020404c857b1bee1864361430f861e19cc2988bd70132025461386fb1bee15ec0784c27861e19cc5eb809500da386c37580f1082a106c3768c210ddd308e1e883a097af0c3c33985311c361bac36280ed013e046c37780f30af6185c6fb86fa8c2f0f446f1453181360284076430f8d8a185c6728bdb0df6157418783cd0ad10c3e30b8ce50b3a1b1430b8ce519d214c41878def0d1d0c3e5eb86f7061e1bbc61f843109de09fc1ad828b03621472187cbdb0df62f5c14586f70aba06c41878c2319d6309c3744ceb8aba0d1427486f11c8a12ec2b24c23886a1bdc1ad8387070a00dc061806d18461634277851c98470ef42198e2d0dda1bac610c3d117b30e2c1d0430f836210d437b80d917b216341e084331c5e1b9c01b80c3061e0e1419d8312861f10d474b830f0752108a5ecc6f709de162c6758e970dd2010c1b38c2317b210e46104e978b02107420983430dd61bb414a8e9387a23a461c5839e99d71bdc1ad851c9813332c60480dd19d53916378818307aa0f4437386eb072a38b437480431c8a0214356814102622f72722c3d519021b9a298cce90c2e33945ed86fb023e025413e86ef18aa0f541e886e70dd633f41ca8cd9075a1bb471682950b021ba40cc868f00860ce419b835b06ce0c7c37b86f50a0e14c2674c61719ca0a1c30b8ce517b61bec08f80950dde31541ea83d10dce1bac1ca83ad1c5a3af437481c903861bdc1c2868f184f0d9c0218c0697b70fac2d18df68c2f185c11b86fa8c2f08b435686c5039e022c2ae82310c2e080a5d0cc2d01c22f0a5cec0db01ba2e82332c0df17b5185e372826b0d8a0b2c377811104ae095467282370df6157404c80a3013e029433281e50d5a073c5ce8bb7193632646138b2107aa0f4400b80530dce00cc37585bb19fa336415886170dda0c643744b9d9d4233a45408b9d00f21bac67e83950dda15441fe8ced88c2150a674c0df03d5339667285750df5339637286c504d6339459a8ce7873210cc2064ce581b209ac1658120966b3a4461c824f166a1bb261ccc0101ba339259ace91018e199412a82cb0dde04445e88ce901be0fec61c8ced012e026c1e08b3519d6339c02983d505220d3c7224e9199263304088824f05961bba62acc551996037c6044dcf82ea08fa67bc19f0bad33d62098408887733dc6e7843b19e933de21b843d19ed315e605801718ad3a2625f84bb13c53a1625a84b9096227726d6c4bb09013146232847e989f092c1354c498a9612a25d1c32d06562e8a2d8c31f1b590d2e0dc827085a3313c62884c71891081e1a582e30b620b420ffc1ff0a76081a740c4a3029939a61f18e689ce30e2c6f544ff898e13fa737c41501e538fe0128e3e9c9303fc72485ef01a139a62d08e0c9caf067c092818502f9098e1318e4d83c6091a71ec32b087d38ee231847c9bdf070c1454dd1810207ca6e4c13903e136a6042822b03e5369e20b85829b47105c1d54d9f856612126c7c54b090934e612682869a6f0e5c1d54d3589b6160a698c3cf074934b627185349a4f073c0f44cfd88220e5c1d64cf98a7e11ea678c1e1049533be15b83b099c7169c0e4852c99bb0ad466cc395075d32ee09e816a99570ad41d94c89827a07e2642c5a50b05320601b80c298ef16941be845e98eb0e541d641f583be07d2639c2b7091531c6049821098b312ec2b34c5388e2134a625c24d048d311e04983df0789311615a8e08984b00dc18b4be78b4e2f5e0e4828a976b0e845cac5390ad12d0629b847a966f0a5423d4b1f872e101a58ac1b9031d196e09e81f08cb315542c1465188e2121a327c5570b05191e0e882448c37070c142461586ce0cd2303c11101c917ce1c584048be3108407845ed8826102a2e6c23b04c116fe14882e9059e16c6753802e8b57005402e82f5005d11a623984d288bb106c07a44598a4a14321aec4ed068d0b261fa827f88ba15ec22c427b820a07f404641818732103c216840681ab13742d840cb8b6a3ab2054c013005d013e027834d06aa36f2027cdc906963702026c4750aa100d620f8582806310c422b4001806a00040188b6100a62fc2022c2e9092e00cc71d8eac806300c40228001806a03540298bc9006a0354029805b009a00040188bd7009e02a4602404f974e013c607827d002216fc2dd8033180a307c17e80b51839013e093823b0302184c7288da3009e))) (q (q (ReplayFast.packedGroup 6 0x9342c78591077a08c4143809d1db206c461c857f09de0f043be82350ede03546448ebe846b146c28e84bd06b60c5439442078ce21a2412783eb0cea3a6c0a2c2351bed026e3ad86d317ae0fac1278df7046a1c0a022c531061e199c2bd809b049a316c0a28ed7008a08ec064820719ce0b2c2c88d55076e30e476c8c1303623adc20e818f00861cb2103cce70d39011662d824d0af60b2c2c8858f076e13bc02281cb0242081c20e8ceb197a32d45e68c9b030e09bc348420799d20e1476a8207049e1c343488bcb86ce010c5e542078dbe1a3436381b906ce1472022c57b049a163c2778591076e0f04165808b18723b6461581b104620a1c085809d008a1b7c36a851b0a3a038c07284b506de005c595820719890116277858104b2096c62a8edd008a32cc5de8b27196200f401c80231c6618f2022c4ef1db605c402287630ef20f4406a84d708e61d1c3b684610ee633642588b36808b157428d80e301ca005c5958cc5008a081276ec6a70d3e0f4434d841d0a3a0d9c34b4edb89de05d43538c910a3a0d6c18a4ed78cce026c1268ed703923b662bd8ebd013e0a22648c69f07aa1a52614cbbd192203846144ed7828a0c3c29886670136316c126857b0b02339c165858f1c6217e46aa812119d213bc0648ed7049e1c2c3848c090d213b5e34686c70dba04440ba8c90828b199c2c08199038a051276ac6ff1d93093c3664145861e14c4333809b18b6339c64a8d550192199c2bd809b049a163c0a2850d091e14c42c883c1084a0b2c6738581033606646aa81210802056c0ae84030a72159c5e08b2b198a324c02a8ec5801e16fe1a785be828b199c2bd809b049a16441db83c10596339c2c0819b03320c3c2988c5b098a135c2398c95029a3554090800102b604e40ae80c9018601b45e08b2b198a329c6498ccd1d8a0154007834f0b7e06b40a280449d7f14340f2846f0aa132562c08c3a98b709342bd85810ce2093c33a8ce70596163c33e867f18b613bc2ae824d192a1a1c71786771d7e0354763cc590d013afe277868502ea37a4266867908c211946cf8680992b38c42fc86830d0a30262338ba182ea133204dc6670a620c3c5d0809b0ce215742c08c0918b730ec3364c098ce2075c6e7868509ae11cc1208461029a150c0008ce707fa19f204dcba10cce15ec2c0830f19ce325404c809501360a2c60485f9038e3afc0648ecf0dba316c3464ebf8da61d5434e8cd383ae373a604c06d0af60a2c0d88ce719a6302476486d29813032460480850482075c0e886aa98133b3c74b8c0899a7339c61f843109de09fc1ad851d0dbe3b3c3ab4c95861e32545d04cc181921d5264acc2b19ce022c12080c91daa1b4a615c1d703a230ac11586aa98b705d41214c4d8d3a060434f4c3b8386066261cc57b01322f4e04a8286974314c41358ba10ce22f4c3634c2d8272066a5e9c27302162e7404c8c3919812e86187808b1dad2e765ce8ba0966b19c436386d50192044464a466797a6199c05280a1013614c41878b351db619c259ac30f0cce2cd45e980a50142026c298808b1db63b1a59ac667076e029404d8531061e022c2ce8c2b185a2cd43384c2d861e199c04d80a517a6028476d4c2b839a075c0e881f30d552f4e33383b71d860c3c04586d31aaa16740eb8b359daa09342c846679d8614c4187808b166a30ac369867d03ae3554333824d1da9199e76186d318ea2f4c165874d1d6e304c3338ebe982708ec5f980df18992f4e6168b9d023e3adc62d80df18252e765ce8c3b01be2f4a616ccd3185a2f0c75b80e1023e32526aac30f0da615740eb808b1aaa1c0a615cb3518ea14c41878c2b04d63b6416581211db93b6676c8ee1059633aa770c08b1d9e3b1a76fc1d704813b1e2ae81d71d8d3b662ae81d701163b1c0648ebf013e3152615cc2b1a7316a408f8e4497432e8464a4c2b966a31d4298830f011634e404f8edf18563a5c62a4c2b811631d404f8edf01923b8439f8ed918aa30ac1ce8cc3195e2f040fc8559191204e4160869f030e05d465b876109be04da770c1d701920904333c09d013e31d4126825904b631541e883d50cce16742c883c11656331c5e08c2b198a0044029802f1c670d3c7194edf8ce219fc33d83d11dae332e1268cca9a732cd463a8531061e3b742ce8d389dbb19c474b80c91d7d34e604582311a713afe75f8c329a7334e476b4edb8192324c5e080e118553b6633f873f0d72032403c8c2a9daf075c76ac55d04053b3e0eb8ecc9d9715642c14ebf993603845e64b359d8614c4187806d0132025459a824d04d616747228ecb1d9e021475f86710d560324769c1d104813afe0eb8ebf1d9a19ba767c06d1d9e3a5c0eb8ed11d9a19fa768c3d11d9a19ea767cecf17b21b42767c1d71d9a2f6433d4ecd81920902765c06d0da619f4764cebf0d6e021475b8c089c8b10c422d4ce5870e0d1259acce50a62025404c806d061e0a1c72280851d8a2cd475f866e966b075c7618b3503d61aba762c6190d5539167618ec5012a02640368531061e391433886d10d8e03241c580e308020444212845b0da9391604581d70aba3914763cd550ce939167618b350e020e2c1658e4507413b1604a80990a621b4c762867c9b0f15642ab808899cb3b0c6728d869d8b2cd43814d87812a02642988d871d8a0b2c33f4ec5966a) (ReplayFast.packedGroup 6 0xce460b8bc502da01a41a48369018a38fa000c4d509ae152c205850700010ff6118867f0b3a19ec1fe86790b261a14609c0d509be3b8a2c9c1d71dca373a1fec1d707fa1a140ba8dcf049a2efc33e838b1bd637a421284ef0b250ff606a8681054a346c33785590b06136c34384bb090211ec094853d03f201b41d1425b8462038c12c848318b6103c20c825b02ea0ff433e8c130cf10ff60eb81751b9e09141268d551965096e07182590462120c62d8419081e16040eb855d04b600043018735193e330a12dc67b0cfa1a141c58cb48003075c0008735193e096a000c55d01aa135c2308473029a000465e80430a862f041fe873d0eae1d4425d8ccb854a11ea65ec72b0a860e2c3964c5b8b02075c2ae867f0e7e316c209874d071603246528761196b33b426b4ca583ae08d262dc2310cfe1cbc021873f17d62f040ba8ce901aa1d745e1c2c1054a300a241cc9d0daa120c5e14c5582ea304e18f8d50966f138c2c14483993a107c079806d010e186435c425984b2304c24d80e304b201141188b371826167424186811a3619bc0428de3079a0f5405f80370ced120e0eb80d50d0a373c62d855718aa19bc6d480850b06153c0fc8483076131562ae86190ad201b41e683d5195619da609cb37182610d45e14c4d88420d12609cb370c2e19ea5ebc1c90a692f0e0eb811901e203b420a806d010207ac7604b37886a19c424d8e970da2046407880ed082a01b4609449b883e0464078425981c608c40228c4d04b21b4404e86d301920e5424d83df166e32d40ba86dc966f155c1ef8bcd196a010c0c381890d9a32f4652841d09be04dc0ae80c089370f341ea86cb1c5a1b3402180e701ca01b408580bc84b3313406c843501c608c402281d704b2315424d8de319ce3adc0648ccb1da1126e022823101c6313462a825903ae157404e8bc30482032424d8de3079a0f5438a8395078a0f1c2c582d509b213543a984610b0212c459b83aa893702741ca83df0b3a126a5e1c09d008a08c40718c4d18aa09642ae824d178603245eb839507be126e1e3858f058613bc283850b0eae1d4c25d846309352f0e126809d008a08c40718c4d18aa09640eb82451c822f5c1ca83df078e163c74085070a162f0c3ab8753031212ec71d4e41808a08c40718c4d18aa0964665c24d01c6075c12280450b3a163c2c8850b084a05342008bc30a7a062423e84bb09623b9a62ac25903ae157406c84351c82027475a8c9f04820f7c66583d518a93ad60eb817508ca373c12284cd049a03242778bd70b1d39063a2817508ca373c1228543049a03241c4873d0bda102c3958d559d7a31ee02181b1031d09662ae84350ad20f341ea825918aa03543a0871d013a0e543a88e2d01921cc412dc043178109660eb81751b9e32bc63d8beb1aa2096c12c803901ba39041a48351088531561e680d91d6a1c8404e8395193e38b46aa8bc0989b08c41e88c4d1bc60f4436c8c7d00da15ac62a84bf07d21b2a775c03707d23ba616a83129dcf180c3b98e0588e6142c26c4c4d87a2313403c8bb4989b0f446f186ab191204f40368e05074a153414a848881c71a340718c4c9dbb04f42434cc987d20f12626c69b1dd219b42ae869b1dba3132661cbc1198e0cbc1968cc319920df415d4c4d8d3e3b9c0648c4c9dd3157464e869f1dbb0f442b440e38d1a08c40228edd01c619b404180f281c7027434e80c91dba075c2ae8241049a15a407182cb0d3d324601b869481c70f3421a8c91006e31d4060806d0216038a76ec09d0d3a075c2bd841f082e19b434f80c9048209341438285072a0f7c1e2858f021606c40e4842509de3b742204ee783ae0904772c24d059530de2728c369dc70d1c1a28377057d3b862ab82b10b06169c1c34edb80da31f276cc4ef0b1d3b5e1f683aa9dab04ec0ca4ebf838e0ef274dc1cf03d538ce03680f28baf105c1ec8c748a030d4c28085ff0bad355602187349a3704c473a4d0d86320c747214c15982a062468d4bc397622eec0fe8bc299d715742ad86da99d31b7464f855d0822103c75a8568998306240c28bf6996719e4064872c99632f7c0c38d0c986f0dec1a24c2988ca11f25dfc42f08112e7e6148b9f01ba037c61b4b9f98522e7c06d8bce8a6303240218531177e06145de4c9f99821a1264ec41b023a03c263ec3d1176930e618f84ca98270e841c586d2813b104404e4bcb80f207aa5cec175063e356c63e81fd1a452cd62328175063e1342298cbb9193a061c64f430f825239d204ec3970815026e2c080f0808b0274118809d061e14c4022809b19ce2f6c34486e31d9e1d6a333c1c303290ede2ce8590813b026c0228531061e09ac1db8667013a08dc34446678aea1a240eb824101921686673875a876f19c437183eb013a37dc2bd85a11d86048459a86d2813b027c04c8b9c81370114187809b013a081e1f581458b2e383204ec6e3049e1c3a04dc24d0b3a026c1db859081370c3c0228ce7013614c410380c9049a051437181d70596163c277809d0cce1df460986a9048a05d43bd850b0eee2f2c06a84df0ede0d142578c2b86b614625e5c77d0ece1cec1c28bca98271df43b38c130ef630ec276873b070a0c7c1b38cd69827138426b85451c01199e37181d70a0e1dec0e482350d520ef62738198846b05d4122409d849a3b640e48045028a)) (q (ReplayFast.packedGroup 6 0x39962a583b08093062c0244e4189c63152307c60f0bd138fe0ba8dda9c5f069c7324e2d883a09726fbc53b03d536a623784869b3f152c1e34cef8ab237b264bc5a70b052f5620e8c74978f2f1c64b80df17a92f1e07080db178d2c861ca841d19dd2bf66cf8afd01be2c826cfc0e101b62bea10bc58b042d35d60e78bc49aab138c2424d5388c611ea5edc22317b5350e27585829a1b3a540df4cf989ce14b2676c1b102c918fe23784a8835f06bc756462f8c5e18fa299c47309b114be29785790a651f263e486f70596157413486de8f93156c3b987c9187e142c3bc47c983020b2c61f84ef049a33b43ab841908361f2429d8ecc99db164c165853b049a373c0c08c3f09de10c42cd86a70eae33b439b8cf906ba13b41bb8659057d1f263ea8ced0f9133e629c8457079a37ec1a084ed052a0e7c41945938b360f642eb8e45012a164a676c537187133a6064840099bf010c0744cc38a12163265ec55b0ac932d61ca855099670a8c653c46508f5329610e8e22876f099c1db4c9f853e12fc23d4c6f897631b623e8c5b8a6e159a62ac46f090930de0218338982f33e40f54bef89e2119c2654beb89da06625e1c22d006e02fa5dfc6350001193e275813f033518d60e18139032901de09c81f8808304640764001800201c437d80410dee08c4362855d00ee159c26084b509761b9c37986f10c9e11bc126855d0c6a0802327c1cd039e196c356463582860da616a84a880ef000403886fb00821bdc362855d00ee1bcc25a856680ef157416586ef1c5e1b9c16a855d0ace15a425d83cd07a200dc37886eb056a0c4a020c041029a16741b4807683fb0f542b4407783fa0724118828b0a12338c2c684e500ed0da61188001039201040a681fd06b616741be86ef0516042c284858d04b3109422141d9806e05aa020c1c90462000436281630252010409e8d270d5901060e4823102d2000403886fb0b3a1a3c14580410de607f42848ce309561634272830300ef112c1c040418de2072425880399aae302c0c38d74800308c402085a90072010464e8077000208c4354868903b2106412c8bbf0eb509663548c9d0d12075c0648259046a1dea12cc4190b52137c3278c1283b31cec021818106d21d6a020c07703ae000411880710d52076404e875b04b21cec0208c550ef501060008071046201dc0eb81d904b21cec04e875b0d5219ac06a876f0c6a1a2420f80f3010e1b0c0a0813119422f7468a8d01019a033c020803b02da05c468646358e76010c1b4c0c91781096620e82590ef6137c1a38ee1068909663548175083a02743ad85571b9e0914126859d01921a240798583050a021c27481b10d861dbc098818c83b3000403886a900ee075c118874b03b20da431a8bc30ef605d46e7824d0b3a163c27784cd08c211943b784e90efa1d9c12c8d9f070d09661a1825905660dac3944bc58abe119c2a14bc389be135c23084730a86157c3bb4635800201c40ec87670d5201dc11884e50c6a0d1420984210eb61a240648ca5090518d63a583790c6a1ca25d8c24d1c61198e126858e8c6b0f3c2728369073e0e8414a82a300da0d1c3b78c890842168e361852780f21a221b4c389071617b43ad41d9800201c4354807703b20e14301877b02ea075c11883690a4e06c40c645278b4e0a14126823e86d300041b484838c061dea1b4c0010e761d2c354823102ea0da467184e30a4e1dbc16082a51a86062c5f743698a4a34fc18ec18b17d50766118800100ee01c4354876703ae0c743be81c90b4e08c429a84db050a07643bd431d8e761d2c1b382590ef603543b782c1054a363212cc1751aa507f62d381c90a1214ca0edc5a30ae107661268dce81cf118c2a140e5882a1022071c367087d01de00086e300e308c45ed403d8b4608c401cc3e31bed0006118804501c6096424180010ce21b540fe803903021b4a01cc6d10cc603241c585f3080200e43668043063a2ef45d880e701ca05c403b8071172618d201cc3510192198c12d84190dbe304c36e817506462ef46368245007200f4083853f03b6076426685ad09ea3a3212dc419186d07f62d48557013a105c36980c9195e2f040ba80430dba398c3664001808a08c40718259090600042ab809d04b60da40fe874d0b52369a5d9c11f017907f606481d703f90da60718259008a08c4241800104b6075c1b480c903fb09145e08c6f030e06241208cb7194207f40a78ca686d30964000809d0e9a047c1b44593872a0ff621883c486d316042bc83d91c89096e04e867f0b3a19f420b825b0aba08c41b486790ace0ff434080d518aa1a121fec4bb166a12c4773868486d330dc2748ec70d0d096e20b864e818b047c145400181c60964118848304b60ff4000817503ae09140628beb01ba047c66f40c583ae05d412280c919ce1d32000c0e304b208c4241825b07fa00043b080d50eba346c35c8559018a1cbc26f8e00818b1cfc3b080d50eba0ca40218bc28003038c12c82310906096c1fe80010e8a304c3958043178203245df873c8003038c12c82310906096c1fe8001018a1cd40218bc1177e327a062c55d0ad216a41e683d30e42047c1bb845e8003038c12c82310906096c1fe855d01aa304c00084db018a1cdc62c8730818b035460982c10462010c5e080c9177e010c06a80450eae1d441528bef1766) (ReplayFast.packedGroup 6 0x275c81f8a3514a6294414e8deb204e10162128cc2854341341e98f61207626a44e188190e2e0c7c0e7855d071617cc0f581e91bd6150c033807b0256040c235800c852f386c506900d121a28544e08a2d0e9220d44fa81cf06c60c7c199833505420a5c0f581e90256062420280670ba23a5280bc90d039e111408581eb00da03b2806d017201a240480589b4a01b40341ea88e3102a26f40e7831f03d204a47a88295091a1224271846f137e2fbc8214f51863e0ccc19b843703123d441ff500d9bc6242447187ff063e0d8c7148333087e241c14a84251c8240ac48588d10372403280bc8f320162692506c9ef143e240c4db8a0d1436157418f8569202e159a006c0d11c960032826cde311ee239c32a890ea02f0bc480b504b93fa40fc51a8de514a541261c58de4a08f0c7c202504588660392814c4e920520acc2108346a053108481484e919c9410e4dd83d5143135d62ae855b120d29464908a51207e35d4529504192420f3c478503d839e1574100497fa07a25fa81fca350716287a78fcf1f112222ec1e788a89e3f40fc78f83d5110940fe44483d3113d40f61ea896ca077240c1e988e6a0730d9c1b58882a06f119c27884cca06b10948155027a04e28d2819c31f0c3d40c646e88db17de2362817c265049140b62bc858ea05716741328590a05315542718ee2a04f29544fe89d7063e195a812c41f01060fc41d95023829611bc2535021879a0eca80fc1cd03d1407623782d6986b30d4244501b9f6a121280cc06d1e79405e17b8332a02b0adc1a34f5b89d23d6a809c53f03d140460f19003048d403e0dc836b201b130428f500b87aa378a804c1290911401e0218334a00b06e428e5003849a09c2800c1291fff11bc2444ffd831607ba7fdc5970b19296e52d84bb0982276a52dca5b097e279a7fcc4e909093fde0988d2712393fd60368c749fe720fc7f8cf95122d3fbe08882749fdb155c272841d192d37de6fb85689e1708947854feb87e20eb27f4c9051fa21ffa7f3c24d04913e9e0d88fa69fcb17fc31c4fe3854a0e7a7f0c10b04fd3f7e2ad85689fbb0a741e78e909e17052c7854fdb826237827ecc3d113853f5e094819a9fab037c19b4fd387a224627e8c13118513f3e2a284a49f4b10647d24fcd839a092a7e5c54d09493f264178e790ffd3e5e0c983351f2e132a413c8271cf21ff27e3c079054a3c8a7e2c90d120a3c6c4834fc3879a05127e0c1cf02293efe2ad88609f7b0f4445a4fbb849a38927dcc1c905093ec62d38fb09f6f044413c4fb58a9a092a763cec70add0fae1f58e0c9f0711bc7c14fb392423e544224fb1839239aa7d7c59f1f3d3eb61cc8fab81260f127d4c1ef03d6150429d83a308f2159a7d3c10b04f13e961bd84569f470b541e14fa186f214aa7cfc2270add3e760a58ea49cf3157c73c4f9b8b1a3e6627784ca9f2f13bc1ad81b10a5d3e560988d269f270e746284f91854a3c8419b818917993e3e09881ee9f1b13bc2524f8b808606427c4c043066d3e1e0948f858362065a65ec4b119793e0e0a584a8988701e463e4c35825207a25d7cc35188603745d74f8184d21642791cf2307453dfe1b184449efb13bc71b4f7b838a06627bcc4bb097e223a7bbc4bb097a27a27bac21f04293dce0e781ec9ee315742b34f6f821603c27b6c0931e0d3dae0e2819c9ed309a42ca4f678b3a16327b2c0790c31101620284d09ec707341234f6187a20f4c4e94f5f87a20f4c4ea4f5d8a960f0a7adc2b318a93d6625d851a9eaf0f447aac4bb0ad53d4e6fb85669ea314f42684f4f85663ce27a6c11101d13d2e23184af08f53cc60e18f309e9305340b34f4780f23a6a7a2c1110881326e16a8c9a9e87070c0ce4f4180f20e8279fc7e900f228ba79ec12903dd3cee03c81ee9e7304ec2464f378f8612ec3e04f35879e0f444ef4f33879e0f444f44f3182760672797c07907493cb616a84aa9e5712f46594f2982220dac2224f2786d6147a792c11113453c8e2a081ea9e4311942684f1f879e0f444484f1d8222111278dc4b11de132c66608cb0822f016c08b45cd8352173278cc54d048d3a560338e94809300640244eb5804e3ad265ac55719693a262588e889a730f9469c4e458b363912724c0691c913aa62d28ea89cd7139473541c180c2070276bc4171dad2c7e2088b1e9d2f005c74b4e7f884239fa609c41918253c5e2578e3a9d3f014c74f4f098b3a3c22629c4dd18a53c560408ca4998716646614f13857a0eaa202c53d08093c461ed825c9e1f119c2684f0d82620642785c1e3041d3c26133858e9e0f0fa41e44f058a9a12a2781c47109ba121a780c1e1048d326e1cc84330785257e25d84b512bd2f361528c508ccb2f343328c9a9dff105c1d64efd897a12dc2608a589df7222c4dc80790f753be61e082129def12bc25e84bb13c939664ef8e8513b106b60078e58828f048c0d681469deb0f442b24e5980a63962143c1190b3a0a1a779c06901fe390a778c55b0acd3bbe0e78542835f12640d74eed89d21554773c41900a118163028eac9dcb01b42eb4e8f8a8e0f2a67bc17b1d1e33da5e6c0e101b62f32771c5990b0503e607c8ee180ca023a768c107011d3b360dc82789d8f056c2434ec185ea2b8a315c0650c553af620983449d2f038474b4eb5824e16b274bc055008d3a5600b80df00fd)))) (q (q (q (ReplayFast.packedGroup 6 0x59405d814303ff022c0ff483384d2081c82287f119e23ba47c68269208a093413288331f8a37644538fe991b23f262a4824a9f8b23147ca89329dd33fcc458483390663ba47c6c8c31f2a24c2774c70f0372376413a88a7121310847b748a791363e5447f483386962622418cc290a3606144fc47f1840e00347c68cf10fe220c478d882f1c6220cc25d85670aba19743ff48318cba20c442c89091f8a3fa471884bb121520c62ae8e791f2a159c45184bb1c62229a3f8c24d04d21fc4484900d10611fc62328ee90fe21ffc0e7855d1f92378c2a183cd07aa0e24101881501163ac2774d00d10b23f147f481311bc212fc62883cd11c60a5401b8ee8a01b3e5435a500984ca3c027e6c42509de165267bc19f19ed3e36103874a91b316647c642978b320a5c7e884e51bc612c425f88d9119a3e6e2848fa0852f04c414b8bcd1bc6236a039c3d100e612ec77a8fd10aba236a7c8ca53146a21146ec89fc9f1b13946f64f51854a0a8c4d849a9854a0a8c4d448ab9f863a4244fc89f1ea22f346ec813111553d4644a8f9511ed227e7a8889e9ec7281c71b43f787ee387a7a8c82d1f2a240a724c24d1ec538ce1ee8e0c9bb30c7c7c84c35a03e092a5cac36708892946126834a941b04a40f84a079bb231442638295140e40122b8c29508fd08ce2cb82330ae1282603680f4940f0d6c1a049f988ca133247ac31f1c6d237609881e8914b12cc71d485b863e0cca427c43706651dd61e782a31d211d962cb83e68e2f08bc2ba46e1854a329a34cc3d10ad5003667882070019195632e891c8c5b04f424445d1852a0cfa12fc3cf073d089e113825e88db04a4693438d89e20abe0dc851a852f378c46740739bc62372006c00d082a092c2a7840a801b003435b800d0d8640a400682970d72386c03986b5055e0c7c1c683d107160ffc212865d07262fbc2e884039bc621821c9cde310c90e361e884e320360a5474842af87a2378c32e8856854f11bc2354299884a3e6a039ce1b114a0f446f1865d10c500368148297001a01ca03fc07f178901ce039875a80ff0e6c0f5407380fe0e2c03983cd0ef60a6432e873b063e37ac212843706660cd41ce84031d36202c153831f08da24b40ea8f0f031207b214cce1b00fe01cc3bd83cd071627f46f584250cba100c528412b9c660e8a068c2251c5501ce03f838b1d220e84036807300f60abc1c9865d1f9a0344414880b1bd62f1421285d1109d03461c582951f9a036411c846d178a0e346f282991bd610a406885ef0256049462a412b8eea04aa1c6c38d140d11b61c580d9047223fc3708de505320c7c6f583e9084a10a420180d1125a17bc78781730b5d0e4e1c58e1b01b208e44fe8765108a412c14c8deb0206092c06881cd03d223d42f742af80fe0e2c74882950cba24c40e78d272012118423785430abe298203fce1b05b211dc32e8a1f121a28b43a4883513ea073c18f807f202e0ccc19a83cd003611b429e83910726134415781730c5911b65168deb178a10942018a2a80ff0d6c1b38a2f09c6166429584ef0a12132c2338a2a801b0a5c006874d00fe0f4432e8b951bc60e7c14a85690ab6244c23783e905aa1224254815306250e362378c3480ff386c39e400da0520a5c03f800d07a23a4414a83d11f6a40246f0400d871a0e2c397831f1bd610947da865d08da15a434c800d079a100c420446d8a6e15742ad84cb0caa246a235c2d5094900361c58de51bd6109406c82390ad239241e6869908d6073c2a181e903d60814236812f004e003234cc4671f9a150a1c6c38b0cba24740e7855d071917461f4840288d7246c201c2d50496153c1e1438f89c636a21c6c54303d207ac230812900da121c092c58101e501fe70d80d9071a11ac32e8745063e01fc2ce8265071e14f476c84ca80ff0c7c11c84030d321ffc0e7855d1a4e07ac00e87170a7a0e441c984d100fe04942e847179a4e00740e78eef08da0032201c31f0e2e100c0e781e902523d4414a8fb50911100e18f87170d9e234442d853d0a8213440f581e902e604bc0c28403087209e242dc31f1bd6109421c843704e60ccc7da824d052a12142bc85908e2f15a429b8d75099611bc32ac2d51f191776271848c8807100c1ff806707221772235ce1b0e5500366f585431bca040c235806700190e3670d873e852f40a414b8e1b1e3e0e3444d889111521954458438d852e40a470d865d1e3e0e3438b87599bc6216a38bc64b0caa378c42a464b9bc6215a1c7d03507fd0e3614b8e1b0cba3c7c6f18858852f19748148296854310941ff42978472036470d829705421c5c50489cd122e290c3ac883f13f20f3c14e8363073e0e94222843f06660e341c7807b01fa0c6c215812b0c95282606c838b141228348208f33079e073c6f58823178a109421c89e52056330c4bd8ecd13d528361c5823907423a44039807b053a0a644788727104627a46f58de5085203442f7812b8b5e04ac6934a09871628244d988ff079e073c7488bc5052a281c23790091a4d1c5e1e88717141a378c1e888e5053a38a65ca839e941b1c5c1c583d104723a446f182a7053a0a6436488ed0ff60e846f28deb00e610a406885ef1bc223d609585ae8e2f0f4438b8de311e91c5e1e88de31d221ff447082951c5223ec72088fd06d613046ee843f206a233a150c2a113fa) (ReplayFast.packedGroup 6 0x123207bc21b01ed03be2bf80ee977703845e840db81c2036c5dd4d2b9b06125c6954c4180a600ba61ec21f1867052c0b14c2f883a0eca54dc4bb194d2a065408d33092634ea540c497092a370a53fca811536038453f4a8181be036c5404ba5985e2e925d5cbab186603746204c2f987a03746174bd197a2036c5e04c9381be324a75ac76f0d5204c43614b7587f62dd25c6cb8d07f62e2a671c291069e0b3a5c9cf09000129665238a2107a2296227ec49305a63f9427e460589c6338a082ceb50c0900961028105004a2e4a728ce511dc1416e04980c0a0b302140fc505780ba3434017456f8a9a15bc2bc8486a0ab00dc80f4bd3843a077c821859d04ce2f4c108487b86fa21ea829c08507e20eba082c201040a041404750518a9e0f12827c13d1f2541360978e74a097088408c8282a08708647114f93843203da733c4651f2611f2658c1c70b4e0a2264bc189196117662738c9680970a441a7802901fe176474686411cce1724192817b0192012a74ec0231d3905fe1a782910599045e179832f02fd041e21c80fd022d0236083808ca083141c296503f86ce110a81dc14102c940d602e802e8b6b11cc2da4ed3849e3b4a7f5c41f01063faa13bc05d00b609da813c1d7049e08027c9c129032d16d627084d2828f048c2da8146809f10940274f3989b63e4a3bac41d0ee934de2758f3898e713a4639404980ae01221a1c4111a6d0d061a185810681182630485c10c7a000c7564c85990a00327fecffd04f1300613881871801407e16a83e90629406e09d8da8a02f0fbc77f500d837209d22c9c4170b253b762378edc9fef00dc04983e9017d286e7b089bd07aa286a7dcc54f0421385e15d848c9a8f02c405781689a7f169c7dc46298c52385a688c0831a1f046c0764d0982ea191a683c1750319340e0c2827099632f8468781871a0d2fee2718486863b34fc18e8d0097e732c46a08bed0316340a5f1cbe31a8e2fec0c48d1097c72f8c0c2818b17e52f8e5f181871a113f161cc85509f271414269494f9f2624fc1e9894e9f270f447c94b6b865a1932027c351009d230e46187f68c5340ec1ea8fc48b9b019c5b586290b993fce23884e309ad3fa60ba81909f8b238c47383d111e13ee61c085349f6700440174f9b83a2373a7c9c3d51275230e439817511853e46243854d03e13e3e40c83d110293d8e4118845079e20d2780c08703f1321620d8c849dd3024c16b83c8842b024c10a4eb9810207e270bd041121925fe4bf897b130a0f3c4c9497f92fe0f4c1e8897086bb10841ae489991320d8c4474ced8276066a63bc47117cf138426b4a63826231ba503cdef001926462328c9e931f12c425d88c0926301b40f74925918a12f4448445d8966298a08ec11d08b908a61148be6921309a471848d984d20b2a431c2a510c522ee2188cc291730f8463b48b784ca0b2a453cf7d187d00c62cd8030913f214409888c490f70fd418b4863854626ca41bc2a5106d210e78b899e906f0a8c4d34831895e13c441847f3883e0e540e787f31bc520ce14a83328fe70f3470b83ac8fe307340f5400d9c3600323bac4e505623ae23acc03702cd1b5e2588e3a8cab169c7dc4571872a04c40f781e900da14fc2b883b08a03107c079429787b631d20d9c23117cd01ce1cc85ec801b01cc0d9800d0eb906ce817829700e600343a083d10366378c32e880483670a5c00680730e8233c43ac90450366185c32a41b38cba0f446f1885f0dae24442b48de11d2215ac29b855b052a248c0d9824d1c62249c2608eeb11d106ce1388273069606dc0d98185021e133428084d08eb30f446f1865d11ad195632e892488070804138814319d90a5e039800d040e1dba039d02f08060a5c822807319e2195442187f3106e11941c5865d10061574777465580e633c420182970eb21dd445b8f950ca91dd63f8865d10ba3c6c2ae88b50ace38c425d88b88eb333c403982690eb23fdc45b475984d24114039829719e21d6444f8269049a0d2c7f487748fe304c47c78f931bc11dd648f8f9511711d664c7887b1f2a3f4446a84b1097609a44c68e311321192e2ae8c58880701cc39f429780e60a5c1038f01117619747d9429780e6081c13482971f6622ea14bc073040e287c822820704ca264c2ac824d108a3e441a588d914a901ce82287f119e21dd403983d108060e4c32e829688070f446f1865d0fd50e4e1e88de11d2211e42b542979bc62002039c7f10eea0f4467880731fb60f4482282970cba0f4474882a5197a378c43184030c9638c41c984bb121220c47e68440852f32f44568e311eaa22ba039c7f10eea0f446789045049a09a43ac80731fb60f4465e8e9105460a946f1885710aa100c14b83930b3213947cd42978372242413a40738fe21dd41e8826504d220cc0398f95052e236a419ccf104ca1aba3accfdb0eb11dd610386a90eea081c3f88cf1106640bc77489311bb2229c5038f950cba1b8a503c8c5113623642a482469263230c7ca865d1261229e1c58dd91ec604c432e88a70842281a7b1cdd90372226c4848278940f3d8c50384ef07fe10942ca4ee9840e33c444081310cba349c46f4833840e4114678865d1dd11dd610390450fe233c4126826504d220cc40987f7107e202c0e7827103d606c403682731a4e042c0948f8d0eea208a7c6c3e9006e)) (q (ReplayFast.packedGroup 6 0xc462248386846f2b9411b85750ef62d645b98311098e2de2188c23716e62cac2ba876f0b1614243be84bd0e520c445ba875a846f08dc2e446398d4e1de40ba86f68b932b94546876f0ef6119458584ef0a121df425e84cb15ca1dec585858b0a121ca4188875b091e0d3c14882cf0c6618e42e48e39154638bc18f8b0f07f62c345a9815102aa2d0c0248b6c961f2c9457d815102aa2c8c0248b2886230c442044aa3964e2d9455183fb1d3d2c2e255815102aa06543548b0b161e131c588cb031676062c5ab4b0f961e2dbc0c58b4496172c2c64b8b6095cb11cc8324aa399861df42c086250ef60c443ad8aa3082e10743b383850e760d9c18f8b9095472a8c20c84210ece1a2406486fb2056092c387812103c2044457e808916212a8e3a5876f0e760b04152831f17010c46207809d08260e141608310951b2e2c5af8b31151a081c3b78aa30b02189474b877b098e2e3c2c58b8d0eb602742098ae50e952a8e5518b7f0b163a5a5bdc23b16f52a8e5518b309d3f10243ad4e9796622d7c5bd824904761bea5bfcb5f17162e3c25284c708e61dea572c73b1cca2b921bbc1810eb60c7c39d83771bf52a36546820716122e2c3b784b3095e1ca43be86030ef63a2c5bf8311065e0de439d4e8b852a3994158837909ca1d2c18a8ebd079a3a443ad4e658e760b04640c31f189f02743ad4ae5854a2dfa552c39908192a8e2048b8d0eb52a363bb823716e129fe09c8eb8856f107415b8e6518e5065e09c8196910b10cc2c6487b83aa01bc0f547b587d23202171ca7d05c62bca2fece8b1d3d168e75f800087af15dc2be853485c70b8c576411786ce096207ac1311e2d03be0e28e6a8147045c84580f5022e168c07783d7210a0584059815f01462bac5678aa9156a2a6417580f915e617841c185c90652012454743d781de2bac07a811701de15542a985570ab20e744e08885137231b48348129102a2b5c2be8161032d03d608b80ef0aa6155c6279085044a03d41eb85fd15d60e744e08f7111c517f617982f915c90f5e08b8c4f210a03d407783d70b830bcc57543d7822e313c84280f50b4621ec07780330b8217f4575839d07ae10d41c341238246068475640f58b4621ec1e68547212203d404f8df5078903d62ab855505720ca407a82e70f6a42345518a8b0b7a172474b47b580da15fc1e680bb0aee0f0422d838681eb155c2aa82b900da15fc07a83cd01760ca42bb85530ab200cc7d585bb0b7a18c42e48a8d0782116c78f908f14fe0f443da4a8d951a3a5c5524a8d951605fc54650918aae155415c857f0afa0d12847c9b700f21ee2846c0330c7a0b9c0298a8aa10b03bc56b487b81de21ea2f2cea70065045e01b85e505b203bc53e8011006616ec2de86310b922aa45478af100b63a5c070817f022e0cb4576908315e52a96551817f1549420e17f8aea8bcb0f3403685471fee179484083c690f7004453e45e590f600dc16c80ef0bc9313e0778a7c90f70f340778547078a027c56b45e594fa004401985bb1c9e0f0454c80650bca2a7a2d1c5a31bfa313c01b837d20fe21ea6fec11f0365313e0778c4f0aaa15242ab82bf15d62a7c5628ae1073a08ec6fe4fab8aa6155c2ac89c111223a5603c87c2989f168c1e685db0a8e10c47d545db8a92313a2d1c5db0b452f5e3ee8079143d168e2ab806d0afe15f42a38bd701e6102c2d18eb7211e29fc84683450cf619e47ee867e97af01b42bf85770afa03cc8478bd70241176e077806d0afe0b6401b8a7d002200cc2de85db01e6168c54f8a8f01be3a541e8867e9dc33b8454c4a4d944e3cd45264a9d87a62a7269dc2251a7510b64e78f35137103be842842d01de168c841908d211f15fc2aa85570afa0afc1a38380a11b01b42bf85770afa14d40e480f30cee048453f50838aaa155c1e984bf153b0f5450b442da10a03bc1e6842d05ca0bdc178908f211910b684280ef079a155c216839d0e2510b62bf85490aee420c847845708be10b408d824b0e2a19dc83f8a9d01921b9a847c5550aae151c1bd82b915c62b44847844b013e0f12847c50f00da15fc2bb857d08b62a841e080bb152e058407c852d1592179c2c585b703822b6a841c5470586420a846c5550aae0afc572508b8aaa155c15f40ef8b4615542ab80ef211612fc2608a2481df01b42aa85570ab20f4c1e8908d139e3bec08d80eea11b12ec392508b8aaa155c4dc84bb137d28ae5138a2f095e28aa7fbc2251fed4216036857f0aaa155c2ac85a3210a0b54079908b09621d0435d80790d01422e036857f01e6155c2ac87430d0601e435e5089896a12ec5105087944a12c45145085879a151c841c3c7012642022d1c06d0afe154c2ab855901e6168c3a550818a9241f283fc57f0aaa155c2be8345058141f61258044a0f70f2c1e283db05ad41e61278f8504e141de27789f89ddf11947775075876a12aa839c24f04e141c60d88e66806b155c01a506f80da1862836c59d04ce186a835c2650509198e2778662a0d304c46364f5983623d62833c47305aa419628584a4a0c712fc65350618276417e2758486a0bb107415b83aaa037138c2954fe5806e059279cc3951b07024c1e3462f8aae10442c142ad87de0eca147c28f064e18bc1564c47872a311a69dc093017d324e275901a97a311cc79c4bbb9776324c5e84d3389d2) (ReplayFast.packedGroup 6 0x81c0ac827d02d604a408f815f02c30994000415f8efa006c0158ed503321384276876f0ef61cec1c284bd179a1ca43a583f106290566172859d0515035e1188503023203c42bd85ef0515034e6678497195102361ee8226807f13a4046401b807e035c00d408d99ca0acc1a340598dda05d43aa404b811a12542498d208037006c02c8ed5009600fc06a877b0eee1aa406981590df605d4112815e82b3197401f40d38036016476a86a901aa1dec01f865d0df605d40ac80d302a22d620acc1590615055e2cc852c811b02346b44059809600fc00d80d500b22f6c13181c903861dec3bb86fb0a1a1df4354817509e22d9c6b48157011b125c6924059809600fc00d80d502ee19ac3bd87770e1e175428784e3038a1aa430d84870a9a092c37d8175064a01640ab816102bd01663298b2716062d7c249834f16ce11645b1808d05c20164196825304a20dc230dc01b007e05dc02585d5038a1aa43bb80d50ef6053c0ae86530beb05d432e86fa864b2d840ab83248bab02cc0e541779f3e3ebc2bc8ced0395057e68e84971a9d012e01f8f83003500fe00d803f009611bc830815f205e072c1c7814f0c7d057e237815f20c200020afc46f04d6418471881ca809700fc00d80d5029a012c0af85d50bea183c30d815b0c8205dc3298afb03121a343478aa30d212bee59f84971671194e5af8497168d190630786f30db61c243b886a302ea093c5ad45f58036057c01f85d50396138c02586410bea091c2cf854d1d8d1906103801b007e1754678861b02b6093402586e30eee1b0c387855f039e100a30dc01b007e012c0a685750eee2d2424b8b708bab00fc172c5ef0a05057e059801a8097012c059c4eb19d9012e0ae81610362012c0e584e3090e15340598e2104d60534371870f0df61ddc1278d2a8167091c126857504e21c3a025c5ef0c3500fe00d803f009617540af8ed519e2081c0a686e30d861aa42368fe502c61ca405b80ad01662f8c07682e50d122f1c5d245d5803600fc025815f19e205340b28129040e15be3718d270d8505de58484971601057e76a860e809700fc00d804b0c7e3b54307815f0c1e099438786910aea0544069415f82a60564125856f04ca1c3a025c01b08de00fc12684a50952142476a804b02b215d43be834b0d51012e00d803f04da11bc25285091daa09ac67882070095034e58880d315fe061458240d3830e062459e404b8dc61b0c3be86a903722d5c58281891a4d00fe00d80d50c82057c103866b0dc61dec3878249008a1bec329824f165a2d6c5838b7d16d22c740bb817502f2015c1a7829101fe01a402585d51c860c7c725803f01a517d638786e30eee05342fa8aa38ca6093c24b8b4a8fe31bbc67882470fe21ae2546c4e30a59194e5af8b7b1661057e103815e8c83092476a800082bf03543bd86e30a061c3c76a86a902be05340a9838f0efa09240dc86fb049e05d46a0415f8a061b8c0af863f0eed140e118861a811f34a424b8d7c8037006c047850282bf1c3c0af824f0beb092437d415f9a56057c2fa45ef84ca070c00045038bde1dbc2818777006e1ca425e877d1c62142425284ab0a9a055c0a981950c6f092c307c00104d517d60ca8bf30d5117be0a280b70ae9165e0a687530de61b6c3998771173a1a8a047c08f00350c265e6831f189e1d2a047c0d706121df40478e310eee1dbc281c4b3006e1ca2185c15306390c26047865d01ae1bec3b784af0eee2b942e4877b02c2057c10d821f032a3ad438786a902ea06e467f408f81ae1dbc0478777029612ac25485090b16152c3be840d097a1d6c39483c307b60f3418583090e963a441a082a50e75023e32e876f0df612bc3be85990c061dec047859702ff1dbc257877d09661ca40bf873b09ca0de483b852a82ff0c94640817e864b359424b8d2282ff0ca43b7874b05820a946af84971a3d023e0ac815702a6065435481750639006e047865d011e006c546817f092e124c06b876f0df612cc25787290efa1664301877b0a060c942cb808d168d165e0ba86a90857139c7bd408d83f62d845ad8b67069e08342c58b1b16ca01a407f83fb0856183c0464503964e2bec59981751d161aa459780ef09fb0cbc39d4325847627e20bfc77701af165c7cf408f80362a340a6808f01ae2d1c5a7863716aa0d3c14884930356140c3b487710ca6180c72d8773097a0b3a06bc4970eee165c0a284970ed20f9c1ee871f057e0b7425e8b5d17022e240d3834f0522131c27e408f811e125c1038776811f053404787770b2e05141f383dd0e3e0afc16e8b4c811f0534592808f1632035c0338b1301322d2206bc14d011e2c640228239164a2d3c0bf858b16a60fec08180d682ff053404786331631023e0a68b2501fe01a45a7832505b2023c0bf4325864a12cc17282dd0ede2d445a683dd057d0c96103872881af2d3c148834f164a035c2f785f51cb61904166832505b20b7419482bd169918de5a384c716a918ce1248044811f18dc6ff808e8b5b066c0e542378492168a00dc48f151a2b9411b8e31040e1dbc3bd877d097a16b42e4801b0c37167430d82490001006e3b7870f0492006a2e4c14b0952153410745ad95ca1dec3b7848f04621c3c124822500371bec01486e3008a093c5838b7d165a2c745ad834f052201a40bc82cf0c6616b400d801918a1))) (q (q (ReplayFast.packedGroup 6 0xfa184c77b0e76127c27783090eee339c2338c390eb50c2639d87670612168224fc73b0ece127c2c6857b08121d6c184cfdd0611127e39d87670eee339c2c6875b0b320c7c3be838509e20d9c6e6406b840e16cc3bd874b084a339c3ad838b09fa023c10387670e9601ac00d8ce70eb60e2c294877705ae17243be84af0ede0acc274803f091a3fe46f9849f0af6022409d854d0b1e3fdc31b45c98b3216f2294c2070036339c3ad85b30ef60eec16b84250a1a162c2c28deb0e760de41a084e5068a0c9483f842108ea092434485510df6073406480ef046a1aa2192c2b3068101ae10385b30ef61d2c047876700360c9429484a30a12162c3be82d50e520e1c1e7836b07820ed46478d7119b636ac0358d3c8a530cec16a877d0ece1ca41c383cf06d60ed46b88dd5098e371a19dc5550b323904271852b0a5a0bfc1c0833b0a510c9610385b30ef6023c3b3801b0ede0c943b7874b076a0b5439482bf079e0a8c6dc8d61098e36ba2dec4e51f410c96103801b0a120c943be45b3840e0354301876f0efa12bc70287768a67109455244fd9bd61cea261c17513f1127e2108345068e0bfc14a825f84be1ca222cc13903950dde0888b94811f39a404741f180f22e9a047c1f11176023a117c1c50a5907c60f8822f06e3099c1654325897a0c2616a8728845f023c0f88e050ef61c3c3be865d0df608bc184808f00360b540478371003508be0c0875b03e2197437d82cb049a006c0478e050ef61df418f873b08320c9411783718e5212f461f876f093e4182192c70f0efa1aa40e581b902ea32b406486891ede4032184c6a9039606e40ba8d44851713b46f6422f86ee0c7c276873a83e31df4047801b05aa1ca425e876f203a4184354815f0e1e05fe52882ca811f1ddc047801b05ae180c12d837d02fe0f842c982c1184905fe0c0875b04b61cec3bd831f0eee119c1be85a501a73e6480d408f8efa12bc3b780d50097143461f401b8096006c10d81df1b92023c67880d30df61ddc354822f0ede12bc259877d0e52180c2cc877b02ea05fc0f88129029e39ac39d83091e1d08be025801b02e3086c0ef865a82db086c0ef8c7082b3338411d8c98826b2edc11d8bce81a7086c2ba401b809633c400d87170df5006e0258149011e006c01580d3026a1c3a0a4ccf1177d034e047814d009633c400d802b04da09ac0ac81350dc6075c12780d3045a1b8c2af804b19e209b4135808f029a011400d802b02ce05a40a48129027a04e40d8876f0d52118c757875b0a860e240c9847f0bda13f209ac14d02690566025826d011e053400d802b0eee04d6117816702d204e471081ca811f012c38b848f009633c400d802b0df6023c371813509563f2c0ac80010d52183c387824f0a661dec0ba8bed001e014c6ad85bf1ab1056609c8dc902aa065209ac01b0056012c04786e319e21bec24781e709de05640c186350272193c387826b032a066c3b7824f038a1384276877d0ef612f40b6813502f227e20b6c76f181e2f7c7328479181904d6029800f188216f42d981351a2e16fc68c4159808a1b8c37d802300021aa4307870f049e14243be81cb037232e46a08d7717ee35e463f817102da0d3c1488053001e3bca047ccf10df6086c0ef814b1b9212a40b481670d5211cc0d881291a0e1dea025c20702b2012c387821f011e099c2e4408f840e0564025870f043e023c1338654811f081c3bb808f0d520564025870f04c61bec3be84af0ede03543bd825388ce13c45d0408f82b2006c103804b0e1e087c01581c31d7e3b540b4877d0ede052c25787768097056410386c3011e012c32e81c505161bea025c08f02b2012c0a585090955012e00d82070d52023c28781590eee116423b80d504a60dc43bd81b10cba1bec0ba804b031e149419282e905f6359a22cc207011e1dbc75a81410906081c35481590cba1bec0ba8d05092627e21b8c2070d52056423b80d50ef6094c0d881550bea023c287801b031e0c941748d4e864b003c2618c410c221712129c2070eee03543bd8467011e138c0ac865d0df605d40ab84ef0999023e13681590036081c011802b0efa094c35481cb03720c2c3bb84af0ede03543bd850d09e236046be8d4b197e2ffc047834f052205d40b7817300a6003c77986fb19060834726430b829618fc81d4253840e1df40ac826d06161dbc257877702963c14129824d1d49094e10381590cba094c37d430b8baa3b52129c6c304e239d40d881ad825206520acc1ad040e056438782530efa1b0c371830b1fce09c40dc86a908da0652185c70f0362400c12441ad840e056438782530efa1b8c37d826b049e06b4712824f0d860c941858cb8864b06e4354828b861e06520d6c01b040e056438786e30df6093c13582530efa1b0c344828b064a06e428b86a9035a30445f58def07090c966a08d2717ee33040d6428b8e1e093c7124253840e1b0c0ac870f0516094c37d86e3038a1aa46ed81750ef603547ca876e86171b0c064875b013a3d1c3a5425385160714129428b840e056438786e30d860ef435482530df609ac127846d17e5094e00d820702b20924301877b049a1c3c01586a904a637bc12d81810d121cec3ad8043063e3064174872906fa0fd418a42538ece0034113ce150d1105660ac81779d7e057e817800082b308c400d802b0a06) (ReplayFast.packedGroup 6 0x2ac04d8b2f1663006c2fa87571b5212d43a94b2f96221adc055810d0112026c03686430d3a04c43a8855501aa32145974b11821a01b400d809d0d6e2c443a884bf09621c543a9803703d6073c0f786d302522cb6112814b02cd2c4604e810d00da1adc5888f3d164b138c04e801b071e12343a982b516492c4604e801b0bea1d5c26084b50e2a1d4c1f882b508de38247ff854f0252092c0f681d10dd902ae086806d003602ac04a8b2d1622022404e86b70bea1d5c26084b50e2a1d4c15a846f1c123a6c6f386d2962304340368b1100352cb6086806d00362cb4588c11b01d6020c7618b10965b043403680891b0e02745938b2d1d7e139c09085a51b4d2cbe30c86ec965b19f4396810b19be1a72086cce702192bf600d84bf09821db2332c01b0e4a12ec38e45ed8ec612ec3ae410d821a006c35b85ed0cca096c5938eb7068a1d44192871509721d4c57e838e868b139412d801b097e1c541bc8fb1068a10840904b27803618dc3ba8751097e1c52332c665164e386c33e4b278cca043435b85ed01b22c9c75f8b298bae0482593c0d90cca1cb4086810b00361a7402185d70e9a0484593874d1bc611043698425188d2c9e34e86b700360f341ea871519b20ad43a88141026208c45ee46658d6e1cf4332867d00f23a6c30c86d30cba1bb2332c10d0d6e17b400d811b1d6e19943218afd82523782332c01b1d6e1a747ed8de10ea204a41c78fdf0ea517b6085801b0bea1d5c26084b50e2a1d4c01b8f5b08de1cb4830869d04ee1cf42de867d02361d3475b8b948b7b010c03c80e884ef0fc415a85ed070a0c5a086c01b01da339c35b867d173e190408685f50eae035426084b50eaa1c543a984c908de418434e805904ee197436942778aba3a6c0e78de300f2150c1e6873d07123112086cce70d6e03b433e8641173e006c3328751097e12c438a8753006e2f440d987550e06131c2cc85091c622ebc2de824d00ea2bf4396827104e609dc18d819f021a3a72332cce70cca1ada335c14b0429199600d866b0cca0f342eb8cdd0e9a0f5438a466581da19f41ef86648cd703b433e866b0e792c9625c87149647071476a4b1d813a2c7433d466b80f219aa58ec3d1030219fa58dc2310f692c6615a8ffe95f71a9c31c8afb0e6d18de27486369627006c3a384bb0e81120e00d84830eda12d43b444838906006a588c73d18fa1d32587c01b01aa2f4435d84b10d792c36584867516062e7a584d04302912c0e67886e516060354327870b02ea1a42581ccf10dca2c1c5818b0917a205d43854b0b8cea1c2c38186ff160a1b92584c2290d212c1e2738c2c960b05d457d4b0380361c1c25887089603006c25887530ee21ccc3798b350d452bfe37481750e692bee0218bf1177a0c7c06486f4954719f434e8059173d0c961bc83248ccb19945d54a5180361d8406a8bd10eba12c43af46419d42190464c80e117911b4609486428cd7138c0f5854103a2073c0f78129091a0a541d186538dd6197436846419d4230c231fc2b51b1e3b5a31bc41d2029186e20d80508c23006c36084bb098212d435d86b11eb61af22fac01b0eae12ec3a845ef80361cdc25d87308bdb105c1f68caa8bab13ac79845b385aa3e0a2d8c1eb03a207bc09886f08b43006c38384bb0e1914a600d86f109761bda27ec73d0eaa2f343964483896212ec3b9443ba09e0522184c01b097e12c438f43039c4e1a0212fc01b0d0612c434040dd80361a9c25d86a0811f10941db406b89da30b200dc01b0612081c2d9877b0876023c12f838500d602743ad873b063e037420f86890af616043b382d50eee119c18184830df6032461c84fd09de3afc5c944fd8d121d9c387812102223262241c249049a162c132852d0e1e06c47f74303840e0c2400d82d50b661dec21d82ff00d60e5482983f119b20c0c047825f070a03742c08557188e0534241824b0a9a4144242809902d2059c24fc1c50281120e0f280451bf2154221dc06b06120fc410380dd0af6160412f873b011e1d9c04e875b063e10ec66c8295056a1dbc23284cb09de14ac30f877c887701ac18483f101ba0ea46124309840e01ac06e841f0d12160412f873b013a1d6c047876700361ca416b838106c618941ef877b063e335c6e38c1b05e2037c2d883a918c50376103825f0e7601ac04e875b011e1d9c00d830908761ca41b1839507be386c63a83ab0d120af406a877b063e335c6e38c1b05fa03745c880a719e510ee00d808f040e01ac12f83090e7602743ad876707e2120c212839518ea16cc66480950ef60c7c21d8cf30872371a241c20700d6006c047825f06121cec04e875b0ece120c3be849f063e16cc3bd44838906166404e875b063e0fc46f583890a7a3fac1d584cb0d120a5427783370a56010c27386a8893f187c14a8f10867b0ad4788430987020bfc788425f811e01ac2ab801b083a097c18483bb076a18841d58387067a3b8a184c06b093e097e20e82070682382c1a282b10ede139439484bd0ef901ae103808f00361d2c2d9806b0612097c67a875a84bf081c04787670e960e2c24f8341052a097c103808f0ece006c19282d50ede1ddc257877d1f621664272870f1cd616441a281b1049a10847f78688893f023c00d849f05ae330c1c3449f8b66081c047801b05aa0de43bb877d0a1a12bc2c6876f0af6)) (q (ReplayFast.packedGroup 6 0x324825867684fb0b4400d84c101660d1425a87110e6608c401b827d025240bc00086e9029639dc683427d803613043888037046212d439980ab02d6059c0a5814901ae140c044827d16350b4600d84c101660d1425a81cb0a6606e416885e302ea341c6ed81290bea05c436645f589d234cc6d482b30e3d0d1600d84b509820d1435145338dfe1c247ad86fc85a3006c25a84c104e2093416887110e6600dc80f82cb07090b4600d805909fa09e408584b5098202ac2f880d50112126c28687430d0601e4168449b88de126c7ad8ff90e260a541c58079074513f630886b2893719dc7ad8678868b1a5c7ad869484ef1a8c34186bd0de605660648d08815f006c3bc84b50ee102ae13b8159015618dc06a8059015e1bfc348870b0dfa0c7c1f882b5204a309433a835b200d02be0ac863704620d1424d80d50e42016431b8711063e1a540578676868b0fc415a8c25070a105c7884159815618dc06a8059003613040ac870d04620d1424d8686868b1de439b831f0d4e02be0218c04815702ac31b80d500b2006c057806d010609dc1a282d909820e0c36087370ef21a9c343831f008637dc17b8c1a84ef18dc27582770c7e0fc415a838518490d16057808300da09b4055863701aa01640e583450d821cdc3bc86a70d0e0c7c0218bf917e206140f743458036016425a83450d161a5435181ef056a40021a2c63701aa06e418d81eb03de18641a581cd0252093412386e716321bca18dc6bf0d6619bc18f804317f102be70d819104ee006c0578687098219da13bc01b02b21c9425a8c930e3d056600d84b90982324c3b940af80b2064400d826d0c6e0354057815909821cdc3bc831f165219020acc725037205620c8c3f119b90566388872104f20c7c0858640815f18dc00d86a709821a5401b8276815718dc06a805907f233c43278085161205c40e5826b008a02ac057850101fe01a434b868d0cda0c7c12780c919a103fe5858690815f33c400d86f70982178a055c0d500361de4260831a80d305d403487370dbe0c7c1278d5a80b302ac67880af013a02143768b090e06016455185f50eae035432781710eaa1a740e5826b008a01a202cc0ab19e202bc04e808500362c9c39680ff0d3a08b40ac8751097e12c438a875307e200dc5e88bc300b2011478a814b0cfa31ec0b44159815e02ac09e8b2481ff2c1c05540af815603fc58380ae826b020407940af815633c41a2801b0a66064405781b109fa1a6c34b86910d1e19b439e81210d3e0f440888f1d04ea04d4196815889fb14cc00d80ab068a03fc0c880af0362294433886ff0cea13f402181211606063a338c01b0c061fc433880430d8919c66788b1d0ce61a146f18d070ce22a9609480f68fe333c439a86e915fe341c6ed812901ee1b32362c603045a06040c98129031e33c409080f704d61b1413882791776093c08887f08d8b1b740ba86c494a3006c055834519e203fc0c880af03621cb433e80430c0601640c7419181023c546f78e6f0da63adc6f140af8a6602bc27e873d0322060433e473d83021a7227ec1810e0506460578181068a1cb40218190863b04a40fac21d03e906460558cf10dda03fc30180591bb606443698129063902be07f85990156006c27e81290e7a19f458e866d1bc62f8c338821d015e07d239ec4fd025203fc1a280ab19e214cc39e8aa50e0a294437781751bb61b5418ec21d06392a96055834501fe14cc678801b09fa04a439e81210c062a940888701161a0f445f180b1015f02bc0b54aa5954a0d6c69685350a5e16042778ec30eaa01644fc87508e7b006c34d86970d221a7c1e88111045a05ac7bf8c9089fb0d1407f85330c06006c27e86a50d361a5c348866d0d3e0f445e68111088a1a841ad8d2c89fb02ac1a280ff0a6604843018cf100362c44598873d154a0d6c69685350b023b0c27e4aa5888611142128aa51d6d2cc60558cf1068a03fc00d8b110cfa2c7433d8de30ce2006c63e806d19492c463978a510dde19fc0218fe88e7b044437f8b031f1514ce20480aa89fb13f43a840ff868a02ac00d80ff0bea1d5c32784c10e2a08b409e80370cb605ac0ef810d8292072a07fccf10036043406a864f0a66072c0b8826b008a17bc260831b0bc61cf403480ff0d291cf607f86fc80d305d40dc80691d9235022f1ccf101fe1b9a18dc0d50e4203fe01b822d197501a60ba8d45195a31e45f48d41063603fc034803b04a2093c2f145ef8e1a1bdc36f87791c7e1a9a2f6c1cb0e8e1cac33d87010dd61a6c3a28043037205d45f445338876043658985ef021a10265e98148821b006c2d08181021a0f4420484150a663d1421f83670d0d1026204840b084a0e2421f839f06ce0a943b643458e7a2ccc03683450bd92a8e05585f509d204f45984345815633c400d807316221d4425883450ea603b42158bd115451cf60398b3900361cf42fa875707a612d438a8f5b0ea52ce600d807304b63ada599c01b0bda01cc39e8b110ea212fc38a8379165f0d0414a83a49623139403980ab00360c9438a84b91dba1d4a2f6c0ab0bda16042098b31027a17d22f6c01b1d8617d43ab84e909820d1c1598714821b17b400d40ab821a2c44044904501550c2600d83090e3a12e43b440ab821a01b435b8f3d01550ef60a0849f077902ae35b810d00da07bc0868b110112) (ReplayFast.packedGroup 6 0x386c09786a30d1619b434b8bd110f61a9418f8f211c6e06ac0bd814701923b4c66382250d1905ee0f78be101be328a0a3c0590106010400d806909621a8c5e886a5063e119432f8479025a04cc199817b06b6184c18a85af05860e44149412f80b20104034808301ba386c3ba8141025e2c3c35986bf0cde010c18f833708f22f82097c3f1026207a40f7853f00da11fc14a8cd881bb04bc01b822d19e2006c02080690962020c06e86f30d1e2f440a38f15029619cc0b38169025206c4284818d032617240218afe828f09b4076c26b1c610376097822d19e2006c136808300d2010402c860301da09ac06e8465028e1a342ae81d7049e3b7c7578d84828f2cd40ba89f91bb613bc2e486cc81bb1a9406e86dc81db010400d8603045a01a425881df028e03b43b841478036020c03484b10082051c27789f902ea1424351414783be33c402080590c0604bc01b822d010601a41fc81470b922c020a3c14b041e3eec0b4412f845a33c400d808300d212fc02083090d2a1b9c5e8872102ea376c05586ca81db052c7154087810e1402041c42b008101a6020842b0082180c350806902821aec0418707003603b401b812f0db215740e78403049a093c12486f0825f08940b3816b029606c43b4827904e23f7c085824d079a3934061806d0b6103b6350876b00d2050435d80830e0e006c334805906121c7407681fb044a052c0b181b1025e4044378412f82ea35446578d011a3a0c8c067812f028e09c2076c6d9039e15740fe8de303d61d741e9806d0bae1d02041c0690082006c75f8231039205040b5803706121c740d98c3d023e1b64805875c80d333c4378804100b201a4584822900da0204085830280d333c43788041160e1a8411680590e0e01a404186d904d603761278c011a99020e67886f1160e1a8411681df1e2a1a0406486030ed6083c0ba824d048501a60208b070d4208b467886f100b201a40a58f1504be03245e08caf0312061c650814f196d01a638386f10db209ac0a6824f1a9a2f440ba876a8083006c034848315fa199402084bb006e020c678822d0a5203742d080ed0286052c36c855d204d03b60b3845902d103760348083045a120c0a480ab8296077c715408380d22bf4332801b008212ec01b84830d76020c2d082310156050c0a586d90a06093481e408380d2006c02084bb0d762bf43328037090609b404180dd0282072c0dc81650286052c36c80af839e15746f1827903d60f34085806d1c320812041c06915fa199400d8041097600dc2418083025206540d88271049a0924294824f165a1b62041c0691cea30d4294404181061b0467886f7015e1a1c0408f15008203b436f870d0216309a057c0830d8233c437b8069045a2bf433280370906123c02c80c9198e2f04595800f00a616fc16a8cc4810701a457e86650eda00dc24180830d0e07c43a380af00da3a6c36f822502963cf40b341f1803602ee03c8fa8815f01a457e866507e200dc24180af0b4208c4061811f0c420e1480f40af80d22bf433283f1010600dc2eb826d0d0e04843b180c301763854112824d0c65020e034876d00b2006c04180ed02361d8c1c98e1b0e8d020e034801b00da020c7d48b12815705a40b381c3028101a602c801b01aa02ac059827d065201a43a387790d4e0e2c18f80af15f618e43438bf103fe1b040f8818b1a8a072c0208c9d00da308c3b141ff81023c5402085ee83e302cc03480d5015609f402c8779063e02bc73a86f6815f1a9c3a38cf1140e1b040448687008607c2034c27d016602ac0578069205e072c32e805901aa0ca46788a070542006c1a2831f096a0c2c23781ff05a10c2e3a186db1e8e1a0a168c31f0652129c27784cb0a7e07a409484891fca0aea150c68b0d5e06e418d41ff99e207fc34586af03722fe46b98151192d07fe0a1801b0492093481e86c706961a32034c059003602cc13e80af063e12d426080ab05a201a40008221061606c40ff81751a0e37a426881290a221184419848883ff1a6c1c582a103fd0c2e00d84b509820d140ba86950d4600dc0a5816880d3006c02c80ab016609f426084b5015e0c7c03482d103960d140ba869b0d2a0e2c1f483ff084a1a8c01b82d507920c2c022434580b20c7c6f485131a890b4634786e70de61bac1c583ff084a07fc0e586e5037235cc11282d5008a3c1a0ffc3b7000101a600d84c1016601a42f1813d03963e4c0a4406988760164059827d0652006c25a80af03fe035418f80ab07f2072c07f85ed02e217cc3078045019201a433641ff81aa0fe40408f1501e6183c02285811dba165a057c01b0982035439080d5015e11bc02c80ab0e8a0e2c00d82d1052a3a441d183cd07a201b43b082d51fee12a436e82cb0862050c12681ff07910b4606a846f0c5a3ffc35f81291a4e39d436e865d0de909f606a801b04fa1de439a80af09823d6c390427d84fa1cdc1a2872505660b447fc8fb50ded0d16055874700b2006c25c83d30ee63a4423782951ff10b4613e801b0e6e13a402c80ab0e8e0e2c7ad82b30ee637cc2ad84671d6613f213ec0b30156016400d84c1096a0d14168827d0a6617d46788263049613f406b854d1ff20acc24d871e8beb1b9c7ad86f28a67006c26084b50bea04a402c823902ea000468381b10a261334230853f1ff2373c12282b3049a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115a23cc1311c7511c620e83aa88bf07440f6445d84ce086222cc4df1bd911461b3851e889310cc7d641dd89ba077221dc59d20d50966277851504b21652201d01308f90dce7a889bf053e27ca1a2c5230a42160a117c59f045d0cfe1598d3286770884751431b8a0e3c22083c26b0b2100ce17981070bf600ca185c3e91d610c2628383038b32163a0ffc1ff1dfa0c0c25f84b914ad0c0e77e8a5f08ee3bf422e42e1845a3ae2168c4e103350b261b38518838f169c27381c70a690b0e3a6827784ee30fa158c1df043a38aa141cd891aae08ec666427d827203da13bc27d0a1209dc00d82830e9908660ef8f93043239ec14242838aba1b4c141843105961c5416a83e107920f0c1068c488543105c22f42838506106420b84ef0a320d944f6829387a615aa141c4ef185610c42cd8457079a15aa13ec55b0ea509de3e48a32841f083c5fe8be5030a2fd2136c1d1026234240ba8f0d01be07b212fc39520b9090e1ef8c74846f0ac4617422b89be13b400642298af615e41a3420f841e35240c48d12841f062c0c38d0a840b14940e541ff9cb23a2477b89ea83fb07840fb41f18046173a0e9c19f03a5036e17c843701b50776238848a83ab12842a8403380b600ba002c60d1c8e18ec2dd82cf000a00ca0e9c185037d06ce00d8bac83570e5483d417b93160f444c04177930a1ec403c888082df108419f41619746317a0acc15918c60cbc5d4415986620cac5d3412f95f22bb424c8aba8207127c0cd40ff80be0be406dc3730c8a00ba069c0d3092a125c57740d3957a124c55c4083835613fa004c009059901a6228838080b3167c719404180f23c8a01dc8bb025d006e02080d300360df403484310592042c165824d0b32406c27784e31d5206c419280590106035401d82750e161bfc057c467187100ee02080d300360df445d84310592042c165824d010609cc384401b808201a459180d300b200dc041801b025e00ec351875f0e1205643a1838b07a2378c1d083e90db601b469d403b808201a400d8b2301a600ec34f80af02c21a6a057cb2309c60ad41f8848d1be604a4345893119b100ee020806901a60c94591808301aa01641fc803b015e1c0415a8d55204a153412580fe815f020c01d870500360f4402c838b00d2010406983250dfe0354385831f08ce04bc591859909961344277849502ea406c372835b140e197422283a10cea053406d403b8036010403480d3064a016401b859909c603540ac803b0ec21cfc3978467063e0e2c26884cb1bd605d42778495084a1bbc2968f6919e206c436a80af0d7100ee192859909c6035401d8cf1027a08b475c8df3052a040c74887450e561bac582867a80770c942cc803b052a3f7c081c0d51d760f443a28467063e132c19984ef06b6406a01dc32509c603546aa848d08c204a401d8fdf1cea349c1e886528077156c35f86610d661ad418f8f0f07160f4482484cb1f2e05d40b9816f1bd60e842a18de300ce040c27d803b03ba3a320acc04100d2034c192805909c60ad41f88d55091a37cc812854d02523364036824b03de2c4433786ad028f044471340d3808216640348b2301aa016400d81470d2a1c840ac812f0e321c7c23381610e2618dc3888381063e034a0b0c3d11fbd056602c804100d20354390825b0e220c7c45d82d70e3e119c78784cb02ea13bc3738a810cba05320a3c04102b222ec0ac8147003612e403480d500b20b5c3b88733063e05dc19982f705c23a440b0417780b2006c25c806901aa1dc418f82f105ba0a740b0cdbf07de1d0a0acc147003612e4020806901aa01641c0812f05ae1dc43af8733063e0d8c19982dd1b79051e00d84b9008201a459184e301aa016431b825b025e1dc43af874307aa3a446f182950db637cc1a3865d084209da097c46f0a120cec252410587aa1cfa06ec38f014f05340b2408380823afc04180a700d201040e485a71a5a0d6c118860509c6035402c904f076e099c28484250506042c0498c710a9e15342428df1078e110c13183b704ce112482586b90dde1d840ac867e814f01040e48177046201a402085a71a5a0d6c75f83b704ce1094141810b023e110c34f408382c208da034c041003601a425f84b10106037405386910d2a1a8c11881c9006e05a40b5814b02920502053c083014e079c0a080690262037400d84bf0962041438486fd006e04bc1128f950d8d04be0b3814b1a4e1b1a082c083014e079c0a080690262006c25f8041046207240b58037061230f469386ca814f037400d8069097e010408283090dfa1ac45848149045608a40e4814b014e05a2082c0dd0106010401b810502821abc11881c902d5041606e8041003601a42588cf1045a041438480ab01d904161168037003601a425880411612052411481c91f6201b4040810b02d2052c12f8cdf0e65037600d804100d2020c02c80dd020a04bc0a3869b0d1607c41c9866d0d3e046e20d811b1171051e082812f006e037400d8059008201a42588147161e1af435f86b51bb21acc1bc901e828f3f6c09883cd03d207bc29f847f052a0e7418982d50e85041604180dd0282006c02c804100d212fc25883090d2a1ac45e88f9502621c8436581e903de3144112814b03a6075400f8cfb1a0234540d38323020904be04180dd0282006c02c804100d212c401b83f10eea) (ReplayFast.packedGroup 6 0x3d5439084c7047e14ec2b34721987e3d82364c2af0fde207c154caa51851087633482a9043a3d5461f8f1e843b077c7aa83d1187e274c614821d14190aa633484ef055e146c0d882a90d7e399c3f746698e42148e5a08566855313bc28d81b10ab23d541548c2902523aac77386cc855309f440f42759ee20ca447686c9194e0aa429184ef09e613d439088550cd215e4276858f0b1a1fec1268425037205d40c782750c9a3872390cf53073a3d52388c42519d119a62ac8ee70b3f18a47aa4523855e146c2cf87fa847b04541178941128e252449a8945097608f4276880d0a460aba11ec4bb126a08f4291c4ef0a4508f66148129055e146c7c2880c822b08bc11e81151396273433489c70a1612ec3888f5705851c4677a88b88cd3156c62c4115845e137c08a862503fd0f2647784bb11e10d764bc84bb12f50456117823d0dce137c08a835d07921c422c4c97f1ea90f2660983c91ebe15aa1e4c3c91eaa3c7c7a98567073a2d021e4cf5507a2274478a872101921ee21aec6e7022a0e2c2478d531c760a540948f1b13d625ec3348c3f13ae07d433c83a10f860f3478a809305ae22441e383c9044a04c42a38fb91046162414541f5825201b40fa889102621d4c1ae88229067074407b8890902b1634677842519d21f0a334c4ef055e146c41181b11d55045626f81150cd23dc4388c62513c919a631288ea822b0e2c231866903ae0452334c8f10ab63bd447385638b3619a2291c8331ea908f611e89d909b3137c312423d93ba277c742855b047a24942b2423d93be156c277823b9dea159428c89cf079a0d6c20c8030845f08f40388711047a08ec26c89b51372180c4de85230a820c7c2cc8f9f127625b4471824f1b9e38dc40a84ef09ce08ba291c68b063e3df47fd44d9847a08ec29184d90e29148e4e2838b0a46330c70284251bd6276a291c9c50716276430189db08ce148c3458ffa8a470c7c7cc423d847a1c42248c1d70aba150a11ec23b047a27144da89cd106e12444e48ca70962271c45d89c307a238a2248c507187e270c1e88cbd1c0a271a11ec8ab04761c744db8713047a12442b187288923330c21289e90a6622ec4e9423d871626ec29189e913ca119418f84d11c6e379411e84910a85148e2b1852293770a943708d5313c126de301823a8d23071434849259e6a24924c5cef5124b30fc4e748ab847625044a4893d12760a944558945063e3a444928e36915724f449d850710663a4211dc2070e2208ec45589b5137a26e418f8e3709de26fc4dc89c1097626d44de831f187e0dfc4db83671b95033e06680cf1c8522ae11d898b0e3a22ac4e589e713d6158e232831f07160a941cf8ca71bca3c842b18e98915708ec38e82a51156273454d89c8915708ec38e82a511561b4c18f8333866638da455c2a5194e22ac4f443338a220cca4c5c9451282251c4a484bb0dc124962778832917330fc4e147218a1611cc70e84250e4122ae62d8cca90c7093c475484f8192010c5dc4833987e253a11dc2070475136615288aa847738140ff88631c0a0ae442781ff0e3a20cc1528d6307f6335445c823b1b42162c26c846108f522e64a489430ab63bd4218893e90c726cc77889ac909f27144da89cb138e20dc7a5483393823bc44dd47f1854a3d2a1fdcdbb1b620fec66a478f854a354a073c38b03a2156c07347799382218c4ef47758f1204c43dd476384d23c2a3b0cfdb10311d4e74a89c08b6b142c2da4741854a25b2348c4db0d211cf6285858c8e6b330c4a1428784ce0a1a399c4e10b051cb62c8858d049a13bc11f853f09991c8626985790b1904fe09f84eb1f21169e2d38d2c8e3f1394003470d9a6a0032385c41700a11c1e2a78efe8dff04f478146f7849e340c6ed46f189ce3b2a376c41708ad1bae15a85be8dd3275c25e8a548dcb021458446db883e0eca36ac0c90c8d1b4e52d8a5d1eee2992366c6951ec51b1652a8f5f14391ad62738ea88d5b24cc4d1824f12d11a9e21280e28d4b25e43e0811113a91a6e02e8d0d0b55001e2ab80068d2b0f4c1e8881880b7160426b40118022016c31e46918b324102345c4251bd51a1e82e854b18e51a166f5831f109d19ee06486388cf30e2c0648e1d074210e4713467585ae1732339c03707d2416a108c093044a0842024c0491caa397a2cbcf55079a165a159c2b30b7d19c664988608a4b12fc292466f8216089405e466d849a0c22334c431020d19960498de68cc314e46f5465f8586159a329c2d71b3d19161ca8da28c8313042b5463f80da3fda31cc24f1dbd18ce7bc89248c2322cc3c7811110f9183652a8f250fd118167998a528bf70c146f88d9e8beb0f5442a450188b21402019c0150065020e1a980828be713b47a74277886a09da2f7c4a30a1917b61168a7e8bc7087c83645cf801e31022e6c3df1e7116fe26e8c60820304042e645b180ba16fa2d0c5a51f49167e27690708b2f159c29b853b08f607ac14a806d075d14ce1e885208a53021412145258aca14dc64f452389622782290c38b1d2238f41ff42418a82090227cc4bf0ad505be21f835b02dd06d60da84f90a35140e0d8835b0a3d00d627380348a030a2c00644ff9f46143227ec555166d13ee2848f0887d7167c1f544a782961432250c14b1ee9126e16a83950785125e2768582892b15546a144838706)) (q (ReplayFast.packedGroup 6 0x2ee05d812b07c6387a05dc72902561c746f7816f045e02ec45d8f1b111908be78d823a825704ac38941fd8ad60f341bb412b840e04aa0cbce91138505be678801e8257065c0b7812b12f216244bd412b83fa04ac0cb801f045e1f0c4eb823d06663c7c3a98e9b08090cce4f581111d9a0784411423d99e222443a98bd900e62732117c197003e08bc7af8de30cba23ba117c16f032e08f400f416f92e6277c09587bb032e273c621888b022217444ee8de31d9a05bc47441fd832e04ac0fe822f0256065c0fe801f066627ac4d987790f86275c1b38f1d186e208c0f080411e3d07860f0822d1b910cce11e83731ebe38a211ec4bb1eaa19a47b88f1f0c5209a40b641fd8ba20d020cbc6fd032e10c461f872909de166c00f8f810e3a1c9420c84bb055e19a47b888550ff6156424b41978dfa0f940c0812b187e065c4f589df0ef20ccc2858f4b13c9065e1bb85810b36060461f84ef0596093400f84311f02065c0fe89b113963c6c4f1873d11ea279a0fec59b08623e0425d8f710d95065e4ee87bb11d209c41a581b110363d1c0cb888a8257411409585810842106c19d81fd13d626cc3bc89d7139a3d2c30f89e5063e18944f441fd8256108420d833b003e07f4095842108360cec8228f5506dd04ae11e801f025608ac67244058cba23c2200cd271d3604a403683ff9d563e9c2b6412b847a411419d83ff0ef227341c5812a87ff007c1ff81fd87a23d7c4d484bb03fa19a478f41fd810207f40948dac87ff41147aa837313aa3a4c4e5433b803e277c2e88de30cba23a211ec01f0596166c2188f81047a176c19d423d8b36007c2188f81208a1c741bb83cd047a1de474889cc86ef10c42cd8482847b08f41b7c3731d22272a1a0c9dd12e6273c3dd837713550cce4e689eb13661de44f4831f0666329a19dc49708b2281a120c5591a6908fe0dc8fb6847b12ec2b285370aba332c470401f99ce007a117c96b12f60d7408a8970843b14dc2b2416f84fa206a08ac2a516823bd2047c433076d007e04783eb003d023e389822f003e023c08a83d10e51045612d8718811f045400f808f138a273465e89c70a123c246f188e4811f05bc00f811507fe1b9c11f823d003e04541ff86e702de08fc1c5821d011e1e0468d8788847f166422e8000811f023c6748507084a1bc211ec9df104622443a9813108bd08ee45d87bc843b3bec5ec416f803e04542cc816f139a378c10e88e482df08bc00f81150b3213941ff86e719de05bc2cf89de82df08ec12d84e51d220a5465e8de3047a05bc2128cc3076e23aa11ec9d109f6239a11dc5991bc623a410ec2670675023e10e808f19d108766748425197a330c47589e108ca12420fac0c9198638c4212824d0482100208ac713003e08bc08a81f507fe110410e897f0ba208ec7ec89cc847716641c5823b13ae1f0c33c8ce90ea61094448858d0a0e0d0211dc38b0b320f4411e87b90a0e08fa10ec21d138a27344b789c306de1eda10ec38b0d9a08744bd87ad047633a210ec40513ae1f0c33c8753043a2242202c38b197a10143888735084a3d141c9821d0f111cd666186f1103a278427784c28e23141c37884251e8a2f443de46f18b321632202c7b913a2101467446cd8b32206c3dd80c91c3a109466189d90b1a13bc2838c0913b511061ff81f5045e007c272859919de11044e289cd110e205c4e1813107a23782220c22f003e13942cc8cef022a0ffc0fa84411e3e1b3468d85d19e6a273a220c71d09ca166467784410b3f224468d882288833a4414a8cbd08820e4c3b0444189ca16646778889111a10140b743ff803e08bc0e28bea86df04442208425197a330c4e34341879a0e2c272859919de08f43e180c90802205421285090c723ba4478423d879a0e2c1e88f610f7211946748491084a18a46618ee8843b16642728cef043a25ec3e189d71e3a3a441ad8295068108762cc84e519de08743d680c91c3a08ee2128cc3197a25d210ec38b09ca16646778e91052a32f41a0835b043a33a478e84251986274210ec7b90f7a101421f41f7884203ca0fac01f04b608ba08ac22f003e13942cc8941129224d40fa880d022a253c49f8fdb03ee21aa08ac22f003e0dec20c8115127a0e2c27285d1073d07d649e81f5129e24fc10e839310d50876272859903ef33bc3d481110882109465e873483eb16641bd84190de221ac6f787a900f22ed408ac3cd0061007e103801e819f04c4201401f8e26006c394822f022a007c392859d019e099c78484ef0a3606c473e40cf9ee2167c20c8d38803f045411789c51282277c4ee838b0e3607d44ed81f70a6e157447483b71e1210c421284ef139e38741ff85190a3613341e88c2106de0c8c190819f02f23a4400f80ce83ef08ec277898a83eb3dc44748f0909de142c11d855b13b10456389822f022a07d44e289cb139a25bc4e484bb1ee223943348ca71852221c14a812903ee205c6ee835b068107de0ef855909da3b9c0fb8edb138507d600d822f022a08f438e821d13d230a4094897b0e2223c46538295106603dc44881f50e430e740f541f5871607d41d0471183ae093c6e788230d9313b40cd421d843a1bf213ad0710a35087610e85670ad61f247af423f8e22163210ec23d045e045438e838b04ea19a410e857909da1b24277858f0b1a093421283ff09de) (ReplayFast.packedGroup 6 0x12aa0b7c3d9057a19120b6c1c50d6904ae110828681d30b542e640cb82960da2063c14b08e60da2062c63f03d502ee2c083aa80d308c4034407587b21912034c5a9018900960888cde803f009400f80590e5200d403a8263006a01d401282651c6201a438e80cb1e3602ec06340cb806a402403a4069806a01a403a40c79e3623aa034c02504ca32c400f85570bb23fb403481c680eb1c7401a80250b32032c03a831b04ce0edc2f18219018e19dc37380e90866221c13689c881d30edc219881681971c7401a80250b321b9c03a831b04ce0edc7848e31084a13bc2f180cb08ba03246748541048a03a411a86bf13c204c436b40e98a7a1a4c40f881d02f230e42588d530556008423e40cb804a00d42f18f0909de0c6c063878109861efa063c0251e12099c2cc801f0aae107c1a28e7c817722347ca881c80eb00942d18035806a01d44ef8025003e02ec44880c710463e5420240c792f6164c4eb8599018e1f0c273862f000e27344d986031c2a27a4126831f1efa0c0a05dc441006b01d44ef8025006a22444a480bb112225243688e74806b04ac03a8025003e166401a8085194a0cea01ac949083e00d478a8241104623c41988cd313d101d603a86fc818f00d40b74075819604ac03a80c7004a007c0b681731e3603a40db8e15049a38c440e81311f2a07a447581cd042106de40c8f95047505ce00f80250b3205b40b787890f023c6c3de87631f2a1e520b6c59909ce00d431780071e3619dc38c8e15049a38c44e389ad06060c2427788f513c103a6444831d1119031e22080ca80eb04ac06580250b32007c38d89cf0882222c0b6881b02de1eec0888e1504f209340d181b71c620c24181887b13b2276c277859108ce133426584250866061c0b98443138a181c07483490646031c03a8e4282df155c20f870c82db00942cc801f09ce00d431780070f7627144d58e15049a38c4184830313b2276c27780ae81971bf438e80cb003e00940b781f504663c6c1a0816d1cea04c440c831d103905b61a0809d02d908ce119823d1cea04c470d8780847b386c3c442338f52107c1c841f582de1c74065801f004a105c688823d04663c6c1c8816d1cea04c440b81f510390e464358571101908ce3c487810f521dd473a416f8e3a032c00f802502de08ca1b9c3cd052a0d760368cd88467139c2cc862f04663c6c1a084e702da39d40948f6a868324fc4a1831d97623852119c599046505be00f8557004a139c385416d910e07d444640cb819605b449a801f02de104420e896f019225ac4b7893512e6007c04280250b32329430188cd12ee3b7c18f824d1db238da0b7c529003d05b6065812b02da007c0428ca5004a3c6c38c8e15049a38c4431894282db032c0958941139e3854126824f02da23a2065c0cb063a007c04280250b323c6c0b787a90f021ef4284888507be2f543db87b31c0a2cd43df431d804a166400f8233806a19da065c01f1c361eea012c01f004a08cc3928729003e009437280cb0e390a1614a806d2041032e25d85670aba0a1411080ca850b12ec2178854819716741338f09050a13bc7ac406f8a1a163a012c341028a0d741a0814507c60c74447816f0f8227ac4ee872306e60d0400f842703fe3a143b183c91f2a15740e788210b6a279c0f58eef00da01bc03a85931a4e33f4352812d139609cc1c8825501960092213c5671ee2156c477876313c50c761f18459063a0dcc11c8341003e11a40ff84bb0c661d8c39388f11f2a349c74d8823025a01b42da8cfd0da627342c986e90222385413c82570376145c289844313f2109c67b44698aae11a40f18269072a3a942e681d505ad11a6234842f0e5111a64488f7110a911661f1888b13be0c741b98341003e11640ff876311d23a6c2c9806d139e044470a8279049a145c63a84430af610942c84459803e155c7b8856711d2156c0f1826913b20e5475281d50b990c760b7801f0f860c743dd44419c22007a1f1ccf106e70d040a2837306bb25e44b98341003e25ec1ae812b12e20f8c43a842f872a165a1f1c08519fa25bc2948bd519b216044b582950592187c18f8d5309de25dc234897486e70d040a28372874b021471143738e521c741a0816f0256007c1b98725072a12ec2cb85670a6e11ec14a8cd9068601b4042888910d6051c44343738f820c7679b83950ace3dc42cb85370f2a1e2423e808506390dbe0648de486830f7c00f433b92f6275c3e18e15066325244bd824f11e10cae19d8331065a0cac60143319b160cc4602433b980e364c1978d8c8667099c307423d885e2c7a117c2950db5065e2818e7e817702ec73a416f9c36007a05dc0bb112104ae2c9801e817704c4411401f803e40bc38986fd01760fac09540bb817604ac00f816f032e3c7c11e89d7066608bc3e18bcb1c923852199c23d0ef20ccc02087c28667275c4d99045139a0e2c342860313d108f61e88718832f05bc05d812b003e065c4eb8891047a08bc3e187531e3a0d6c597423d8ef20e947488753208a27320cbc16f003e04ac05d81970e3a08f4117c5991f9214020cbc01f066608f482281971bc61974470822f11c9065e4d481968667273c4d5888b18861eec82289c5045f378c7ef8533084a08ba11ecde3197a08bc212823b1e8a1e5448487bc8477239c48489d0845f16646618f8111d5))) (q (q (ReplayFast.packedGroup 6 0xa9451742ed853e0a8c4f7423385760586176823305fa0bc417b8b8282b305640b08c5c85db08cc17682f305d62e62176cb8705f236d2119c23305f60bb41778b9a85f72e5c17a8dd284b327ac4d9836713ad08ce6db8db305f62e1210cc363141507d6151839f0a7a11ea0ddcf5f03ea26fa0a4c7e3019228ea01dc3d10809007600e842f0db90076217803b0292007400d81bb043209642b58567187e0b2c0c0853709de093413b84cb04660c7c1e988f284b30f942b38259187e1f2416a84ef1856384a0ddc42f0376007400d8219192609662b38c3f0a6e156c0c084ef099623ec18f8912807706ec00d803a80bf0d3402f403b807608ee6758566837706ec00e859b092106ee00d842f003a05240dd8219803a0f9420c842f0956391412d810b0d8e1a3476686de837706ec2b38537187e0604277827709960c7c47c88571fa21ff20ddc56b0ace0f3429b8c3f0206060427787c904ee06ec265831f11f106ee165824d187e13bc0dd827504e616040858e448377233c37088d08293164c00e4025825231b200ec025003a10bc00d8149080900760dd8025003a10bc00d85610ad6159c314855b1eb608f20ddc025085e006c2b0840500ce18a41a08ca71ea6159c14a84691dd635d2012c01d0c6e0074217801b080a009448c8ca7052a125a012c3d50c42007a00ec01d085e006c012840503760864217801b0293159c2ad81488433158431483410ace14dc29d855b03d208f4649803b054e0d24277851b099a0b240c28802804b0074217801b1c360094042864f0ace15ac29c83cd04b1009600d842f003a386c11d85670ad614e41e68219004a01b412cccfd0322336414a825911c20f5447b4259863a1e74401890f063e3e22012cf5310ba215c3c380250fd508ee00d842f003a386c2028259047623dc1ea819111c108ee1e68cfd0ace08ec29c819119b20a5418e879d121e0c7c7ea8de4863b0f5434288e484b301b411dc5671ea6156c338421991aa214c1ea8f53119a01b40c841bb91e60f4447b401d803a10bc00d85670ad6156c0a4801b085e15ac1e6801d010a336414a8ca70db10526055823c80cf3f4c482401d885e006c2b0801d00ce159c2b583230ab618a4653833b0479019e0a4842f0476007400d85610ad60f340338035013a08640dd829519b201b47a9878710ba1fac11f88648433159c2ad82190f0e217418e88608433159c2ad83330a120b547e5824b04310526217823b003a006c2b583cd020602740dd829519b201b47a9878710ba215c43281111c2a0b240a482788377329c48c88f9124e40cc4884149849a0962033c3d50906264447b401d847610bc00d85611c36159c2b585390a76156c1e683410c5207ac11e81e9003a326c0a4834908d21b3c4798903120a24041b382c9194e04b46f58de50a3e13d4279829b0852019c0dd8e4288d30f441ce8ca70905052616a85091f96052211dc42f0036235446788d710a604547e888d10ff2329c14a829f119a08ec469831f1dd611a481844c386ce3772255c4ed1dce176c16544a587a2260a24dc41d0a51125e1ef8e2c8207139c0814491886233c4083410382060662244c29f0e8104fe09e822d006e05ac09f81ca867b105c19e4197832e3aaa234c1c509ce399a22ec1290d910cce4039069124508762378652836f099419940db8b5206da02fc05f01b507867b181739f1e1a541ea882c821b13a424340ab815618d40558b07192608b46e4854f00ee01b40f0813920b217b413e85630882006c00f84690036117410e40ab815611bc09e862d1b5213a41169059057608b409e8171071e04340ec40ab891205cc05540c3810a405c061417383be086c0a58172891333c410c80aa88d31584213cf710c5108663078e308293092c07640ab845a02ac0a441f58ac207d20a4c14919e2086430782ca84330864213801b0ad63dc41a44219884e08b400d83df1c36021466c83c903f20a5406181290902007c10c83d5149508762b285390aba0e8448542198036087400d847d0431109e22c8cf10292158c2138489003e124400d856508ba14dc2ae82e1025211f424188d7100a06e4793445d803615942ae845d08d232cc48188d11e521e62248c01b0ac225fc50d83d307aa20b450b8ca705d63772244c3df0a520e54042841d057a0eba241cf71123111a648e87a31e52236a22ec9190f3e3ca446b4427884e11660a582b088830114185442799e2109a217c01b1ee1109e00d83e905aa41541ad851909de12940228d9e861b0b541c2830c880b006c2b543f18036159a1f1c965096225821ecc41f06790f2604285d687772664258899c872310941b4c3db09350d2648f83d112150d161f88c24868321741e8885886770a547754069838601a2198c57b00dd0c8e48c890510be310c3cf431b8342415a18bc8b307a22282181c55d0ab6248a155c2c1062d09b62b485390aba156c6ba826d11f50a865118a4918861f82143c55d1f7d09b67f18922818708b406142419f7a228a11ec91b07a2241a061c037010a0fc409080c284770fc41a14235852a3e22119c7fb11de0d2c466400789da001a10ccde3124d084609e82e0841305ac104816481771224246854b017507d61ea86c48203138c70b40df81be04020e3c1c51c0d06de1f7811f054105e62a583bb094905ce2848cc31df2) (ReplayFast.packedGroup 6 0x4e40768f03015608c401b813d054e3d2209ec1670bde124209cc135015503b6061801b0ac210140768426826b22dc00040ed880a3c0c1e68377187e16046d4850c818702ac061838f039205341188162818710141e680bb01da030c217891f07aa23ba061c0ed080a0f3405d8f030156006c04e80c31ee223f2061cf71125e1e9440488ef122a030c021831f05d60cd2076c405079a02ec781801b0b260274076813507aa3dc447041359ee223da07bc89507aa220a076c01b01da006c07b831f17de04d47ff82950c3e195c19b881900861ee209acf7112360f5447540f79ee2243c1ea88e481db3dc448e83d511d9030e61b835b01b503062fe8374817f02941e540b98a1211aa043c3df19b102060ba80779b9e198c266406b8ad608f42b3405b99e2016a033ca1f054a27f202dc20700d61164673822d00d6019c204805b1ba2386c2f682110a9e07342b1808101da0bb42998087088202fa02dc27d00b60214036806701ed016e2048067045a01ac03b8c8904fa03b402d813901020bb429980bf006e02e205fc01f1e5612f40fa405b80ce08b403b8c89081201ac076805b072a0f7c06182ed075e07e414a83ee81033814035c71719e2020409a806a810f25a442886ad1b9e2992035c06b160e020403584e50b32019c2ac808700da383c05f825b01ed021e1168e23010201ac2728599045a019c20485590ac604fc7078603027a021c1bc803707d20c5409081070782030209ec067081204f400d860f0dc61aa437d81730e1d021e1768533003e0a8c04384b30955021e043899e827f01ac05fc21b0101021e28083a480d70204035822d0102019c24d808700e6388c03680bf01ef1a243a586fb0eb619e43b340bf9826012a043c08100e602fc0408067081208b409f8139010e1534300817105da0e947a58295045203da043c40900ce020411680bf027e2834043413f80ce01b424d84090ac604f409f84e90cb61534245829503e6183c37186a90e1e072c1278bf283e7254c4ae8d31129102fe0408067081208b464481f9025201cc043c139010e210c4cd4087874a021c05f41398fd225a435689331d9e2912043cf17010e09aa05fc3a5017e38ec3f240bf874a38ec043c963125219ec51e408199e21c5c154822d010204e47808b0705550206116857505523c54204806703e60aa411682e1025204f40438349003e020401b83e9008a02fa1a4c34905d90b8617082a883e70aa4040822d055207cc079858107e9021e04382a999e20aa205dc2b501750eee19d877885530aa45838717045a0aa41dd82ab8c9e019c15543bb82724162154cce70776180c38b806705510eee116857519ce019c1548067077e1c5c1dd43bf845a016a1ddc6ff05550e964b387e7148219ec49642f785ee282a064c0c9208d0bb64cd8a5d12c624a471f884a85571d2c3bb873b0ede1fc43be42a98ef61a2437d86a90e762c143ad427d8812158a135c7e7095e1f92109c24f102105ce12784fa82e3268c4cd853d133d03de135806e80cf1024033827d08d20072033c06702e2019c09e840901573c0c00e406780ce03dc5e880aa81ef33c410980f703be05cc23a8cb48437166438f417381ee3c5410d806701ee006c10982ab04b605cc2b082ed085a0aa450d42ed84b6102418e417381ee3c540b942c1857e0d1a0b9c55901ee077c10981730812006c10d8e2300da0b02155c0f704360e9407b8f15042603dc10d82ab05da0bee21882fa85db007c00d84091c4601b467382ec855703dc033840904360aac18ec1210ce50bee1f28ee885db15841608a1b085a0f5417690628583159429c855b0775084e301806681ef019c204859680cf019c10d83a500ce077c10d855901ee052c10980ab08e615441df850b095905ce23a8fc481ef086c0338405079a3c5407b801b0812072c158804b0242416c01b8153041e05ca07bc405079a019c00d821b08123c5407b81290562024c0a980c102420c7461f8431058213bc7748c2506b614643b682fb0e8d0a3e1b5828e87770e843e78a11130625440a38a1880cf33c4204856300cd09b67b885670a6e156c6ba847b054a23ea033c409003a38142cf85a30b3e019c09a826c80cf019c204801d19e20526239850b09a609ac8164067881233c42cf85a900e6163411e85610ace0f8c1dd85d114b2019c25a81490c71174625d84b1210e293c51f8e93073a31f22d4c59f04da168e1f8823d8ab6157411e43bb877612ec25a89948b3f102400e821b00b7021402d43e392be0f8a10dc21b08120074702801b0475165e301801c8b1b15a42ad855d1246156c2ae8f55125516262838c3e8a2f142c61f45058a0a145a29ec9a11062204a299ca2d106a254c4868e3f130914a6021818e8a2f11cc2354503883a398a280c4b31aa502e602280b889f730546ae41f58c0a07d2255cd53194e298213ac4af04e9125e7b88066826b108409a4491870a0c52216c42d153a29321a0c4eb03350cee19d8341144d11a62708c2c87eb153426b42ab806e0fd41be82aa863b0c746094429a10e28ba1f7c12909023144369431d87de021418e4349867622946288a608173048405c4341853a0a8c501433b853e0a8c4fa43338d5205d437d432389823dc212ccdd704b1016e1ef81f30a9a153c02d83ac863b1c1c0f942fb890238ec1528a0485ef)) (q (ReplayFast.packedGroup 6 0x1eec07487de83e70b4407b8035006e07cc0fa86a083e707cc01a803702221d720fac01b04e63b3412683091ee2249a0f9c037006a1a020e3cfe71c2905ce01a80370d7503b62c980dd81ba03b400d8069003a00d401b856102e60a840fa856b0ace030c1e6842d0a72156c510844905aa283c3458f6c82e7006c0b940dd81da006c01a80370d76159c29b81c70186037451141c78a6e00d401b80dd0fc103b601b8069006a03dc2b081f3038e006c0fa81f91ea601b403c8a1702223854126830901da2e547fb842c83f318440fc866d04e507d601a803700361f6434c87cc838f006c0fa81f3006e00d40e341f99166184418b8b95117d07d60f98037006a1f643cf86170f9907ce01b80350036145c2b3855b0ed1071e0b981c7188601e474d8918838f3dc44824173862e15aa07bc05b01ee01a401b803502e6007400d8997188e10941ef8449130e19842b34173806e00d403480f7003621f47a9806d048616043128ef11329021e2eb806d010d03de02d803700d200d43d7898110fa01e4043c01b1ea500d602d803503e605cc043801b038e006c44a85670ad6156c07b889683e7164c0b941d98ad6148c1428f5282e7016c0ec8035010e006c291817303e63d4c036807913de15ac1ea8ff7134907ce44986991129076601a81d90d66006c0f98f5300f21caa0f9c7c702e6329a0ecc0350036148c0b981d91ea601e478d851713e1076678d8517112d05ce3c587c51ea60e742b54147848e046e7dd8e06806b016c043865d0069037629c84350b360604161831f053237aa01ac08702e6046c043801b00d200dc35f81d901ba006c2b08ca70ace15ac14a829f0a72156c1e68035068607cc2c980e9028d07ce4378871072237aa06ecca70ace15ac152809b0a72156c1e6886d0f1a037464d836f1139076608d86bf003601a401b81d910ee158465385670ad60a5414f85390ab60f3401a887f06860da4345887883b31afc00d86e08237046c043817380363d4c036801b0a463fdc04d411b806e01a4043811b003605cc0ec85230ace15ac14a83cd0b2638140a3c3430ab61e4445a88ad19b201b40a341d980361584291829f006a159c2ad80c710e1071e291856b06e63d4a0b9c5230ace15ac14a809b0ab60f3406e85170a0a0c3208dc11b00d2006c291856b052a0f34357835d1ea5046e03480870236006c29182a5091221dc0b3c63f0c31046e434801b0a463d4c14f806d1fee24d2043c069003a00dc2b08173010e046c25f8e0320ce007a08dc0870236016c0b38f7111ee1e5c62185231ea623cc14a81d8810f006c7b88173006e01a408d8523053e007c152829500b600740e381f31ea601b478d9067010e241a0f9c05b10ca21743c38111172a0f341868162838f214c46881d91ea505ce00d81731ee201a402d816720d200740e387fc82e7006c0b980690a463d4c14a81d90a460a94834801d1ee21a443ff41739ee2016c35541679ee2215a08dc11b00d2145c00e411b8036164c13640f781ee0f44074889281b70f54292406981b601a204ec3d5090501a60348037013a059c00d821f04ce3c2427786551de2046a0b3c037013a0c0c1f8414380860c7c60f409d813a036e06d821f0296099c10a40db8cce057a04ec6670036101401b809d02ce0f441ea801f02e6057c0fd81430d2e04c406d41439e1213bc118902f04ce07cc09882c9028621320f9c2c903e6074423e848108c60a540f681d9145107ce71d896483b301b4043417382ce08c404e805b02be099c78484ef0d660b2446081438ab6118c24e81430429059e034816720d205c678d884082cf01a402d8ef1116902762028069006e072411881d90876007c1ea83d30d3e19fc39786ef0a621d3404e873e826b0e1482a40db88fa14fc23181ed0c7e23ea055c14b0eb101a60348dfd023e087c7c9813f0156036c044406980d204d20b1c2870acd026e23b809a827f0894339413d8aae140a09cc4970ad5046e5238a57059227fa076c0ed149504662b3855b117904061e6822e81db1f8c6218a2481bb225c15288a281370a7c00f4037817a324c04d80bd006e08941c781cb186502f605e80dd017a040404d805b003610142b3855b048218fc7a940bd817a026c20283cd0126087482f40bd81da386c05e41019e06012c080811b01d904062c980ed0836006c08081fc81db03b404d8405079a02ec33a40ed868202f4781803700b6026c00d80ed009615ac08c85670ab6090409c8a2913e22864261882e82730f4406187da8233159c2ad84a5131903b604983e909c62fec2ee85990a9a37e42fd84311a5a14ac18e8155042d02f6781803700b6026c00d80bd00961584049856b079a3c7c0dd897f03c23d4c766806d0cdd02f600d809b012615ac1e6821d17f500de01b80bd0136088408c8672806f02f401b80dd880a0f3405d4037880a0f3405e809b00b600dc0448d3a817b026c78182671e12037404d8f0904ce3c0c07680bd06e2026a076c1c901bb14340a5821f0429036e1c180da817b138c69f40ab823e0f9404980bc813710bc055809b083e016c00d80dd0ad60f340768ff51ea503b642e83d90be9026e06e80ab1e06007400d806b1b52046404d40dd81563c0c64e801c818701e47a940ab8156030c2758f42818702ac06180ed0bba07242d380dd060e0aea076c405079a) (ReplayFast.packedGroup 6 0x153402d80d50531053e74384e10336056c0a78e2a81bf0f742bd8e0c81072c8c06f83290cba035400d85990a1e00fc0fd8f9f04b20b5c0498225190e33346ab8d971b2217ac0fa85df05220d3c2f085e70bd2174c2ff863b064e020c16984c9053d069e00d828300721a3a06fc03f0702138c2cc852b0a123e7c13a403f80b61d9432e80df049a099c01f84e3064a0cb40b6c46f017100fe06a803f02da1c3c36186fb034e13ac176403f9eb600fc21082270036159c2ad875f0e12385434142278e1e089c3b340df81aa0ccc06f8f5b066200fa06fc7650666339c32e805b03f60e1419b816d0d861d9c3ad86fb0efa1cec0e8831f06ce07ac6b58cd70c2a037c6d2416d8b6605b219bc0d50d7e1bd4122877a866738c42718325065b1d9413ac0d50cba0cb402d816d0d860c3c13a416d803600dc094816c865b197400d86f31de21bea18ec05b0d810c5e214908914550c5625d8776861739d4377430986ce03fc138430789c615547f98c8485f304a400d822285db09c4175cf871ce90b86343803685bf106c24a40ab844a02aa05ec21901790b3e27f8f66859306c422842bb80360aba156c30f1e05049e094806d0432049a155c12905a10aa609881b9032607bc0708ecc854f114c1c34197832e0ffc14a806d182d084e405821310250a8e53e82a195da0b7c575427d9d362482117c22f06a20d646e1422f9b820d4c6e2416d9de20a8a09bc1b70595003e1f284e302da121409b85a50862003c22d8417002e0aea0b6c431002e11bc0b6401788620df41f08016826f0dec2718dfa801f1694007844f09f9003e734800f01aa138c2aa85a50542112c22385350036096c09b815b029e057413e801d0e7608bc6cc427d83f636645bb8d9b1816355c13682f904f90a86150801685471af473a86f28287006c35486890ef61cec0a1875a8543138c2aa8454801f0a8402d800e85430e3c27184530896121c2ee854b1be20f0a007c4e30b4a19642278447001d0a7e2ad849c85332f9c0a0428780ba395c0098e34850b04a478b4245861e00da0c7c1b902ea006c28d818d0ace147c27984f50a6e14ec76684d1031e091400c8b6a84ff106420d803484fb31942e7427580361dec39d8ce70eb619740cd831f03ea35ba060c18b018109b600d8d2e84d72a542c142598a12408a127c01b20d1091e049814684673cfc46241f781aa14320d9c5f1205213ac2aa845509d631320d7c417055905661398271021606c42b690191d55017e02f827281ff09342c8858f084a13bc221826f0a39030e83781f680bf042c061401780b6003e11981af0b4a115c20d86ed001e006c0448c6a801f006c2d284570b0214d4127841b0b42017c01a800f0b7e127a007c5a10b4a1bb422b841b081e005c02f8581006a091c11981af049e143c21a8089036605646338c69162e003c4d389af064203fa127c5a10b4a005c37682ba8467169422b8581002e106c2d0805f006a091c3768232835f005c2d2845708361bb4358871300f219da02fc05f035e169422b85810a6a056c2b9424782ba14d20d7c6c30b4a1bb402f845708363cf4293874a80bf005c2d284570b02017c2438da902db0b5c7ae405f9cd2169422b841b0b42005c37682b900bd005e2d085a508ae09fc20d8017006a1bb4085816d1c3e1a2439d86c30e9616f4354405f8d121cec361874b011201e40ac4017835e169422b841b0dda143c0ae815b003602245bb8d9b1b3a366462b805e801f003c00b8b16835f169422b85811d51002e2ad83f0800b016c361400386ae126400281af0016000c2f282ce847b04ac06b422f9b2e0cb4605422d82e61fda048c5550b3a0242114c1290447377c2b341db8446076a10cc46f021b043401b41018a4604042b5421781ba007210ac01b18d9084622e8c2883fb092c2a68be683f313c413a40099c9e18c41aa80091da102f619f80bc824f0adc05e4027804e049a0fac3330ef5069e361877b1f361aa2093c127034e39ca0f9c2b51dad076631b8036812310840484173906a01e43c2416384b2295410c89ea828f158478f830b048104f61f280931bce0ff2078c147027a03dc2ab80dd003a137c034842108aa03c209ec0dd01ee04f400e414781ee0374609801c827b137c6fd40f7803601a42b58e1b01ba00742b385610aba08f4833862881bb035c03440c394121862034c05b003601a2043c0611ca501a67b880dd01ee41a400e8069027a31b409482d1018641a404387fe827b037400e877f0b6a3bc43d040f781ee037400e885310ca04f43f585b502c504f63c38ecd055e04442778c3f10b904660e68129028d03de23b810301ed045e2318fc081ef01a406e801d0b3204f406e8069003a141c2e480f70ac2045c0f0856a822f15848348f1f0ad503de06e8589003903b628385c881bb40bc000806909da30ea043c41d03b101a600d8025006b00dc01a873100b6037407680f7010e00dc00d803500d2007408b85670ad6156c1ea801f01d21da208bc01b14920f7c62384490ace10943308a3081ef03b4034801d01ba00d401b85931166006c08c856b07aa03a444540ed81ba03dc01a803701da05cc0f9801b1ea601b40fa81f90222385413c824d03620c240fe8e071092045c62341fd9d9a1db20fcc01b0486159c2c0855b0c4a291a0fac01b0fb215ac2b383d50ab6)))) (q (q (q (ReplayFast.packedGroup 6 0x922003c7150eae001c01280371d7e0c1c0058000806f1d5c00380250036016c19280350252088c35b4025a05e002c06e87508017087c0b04007800e00943ab805b0016221c00f82451279002e02d86b7015600dc4aa816d0016255a01bc0ab1cea04a401b87508157006c0e1906918da04a432181a6804b016c055801f0eae1adc310801b0b3202f4063906901de20ac0128782818f283c01287d2817b13941bc8c4c804b310c32f400780b6009405e80c703663bb40658599064a001c44389c30f6e310c4da40cb817a009406385f30e49031e012801f018e28ec32e80f0817b009402d80bd003e0244063c0ed0cba0072048c01b012102f601280ab81561c947ad800b147d02ae1928714804b016c01280ab110e007c17c8036815719740c780ab0b2e1d5a055c05b003609a40488e3103b609a4718801b00b606f400d9069018d0246457883d20d228ea012c091004a197407b801d0c0628ea012c09111b200742da8603147e28ec25880248123197401b812900b6007430188af1a4e245201dc0910166024405e803b04ee0fc201dc0ab027628c401d8a0e8157007c05580cb02023d541e8813b1299040632e8114819712ec32f40ab8976197c0e1801f097631b409480cb1eaa04541e683d10c3201b478d823701562842065c4bb18da04a428780351eaa0f341e886190a4601b478d829502020c3450840bd840e1d6a048c207012202f406581ab131203540ea817f107d075641f8a35001a08fc3eb41ab840e20fc05e81c3147a19747f840cb812202f40e1869d14c61c5406584ef03560aec4c341ab8cba063e06a801c81971974531801d019624447b884b520ce28da065cc530039031e2b3855d0ab6200441d82691e32032a05ec2070386075405e80c7031e04a40d58c6f107106ae5318e7512a9031e05e883f147a256c4c481310372349c6838f17122e290c0638776831f081c0e181d5017a076453189870e9e255400d81ab1de228dc26c818f147106ae0dc8a63031206aa0ecc839101e12ec0d381d10a4607ac2b5839d0c4220aa0d3c825006a069c29140bd83b202f40ec883f12b626240dc8f03148605d48399037122e02ac3bb41d98252077c41f895b131206e468380d5148507560e1893d061e081c4e6801f00363bc410c89c68123070c10381d5139a007c0f2893d03a202443db8bcb136a39d409481d88123007c048824483cb081c4e68263085e23920ead02f03a9077e17c80bc83ab1d6c0ea80bd0252006c2878d2703be099c784821f01aa36246ab84a7199a189c13641df9cea349c46341d583aa1d420edcef1146d075600d869d20d21d6a0e1c05b0d6d06f677888ac835728c422889f6831309dc2b3407d80fa06240c58abe80fb2aac0c38aac809f0d441aa804f03aa01f40d581bd030608c410241ab86a20d540d583b91af635940c38c1883570d440d5407d83aa0d441aa8425038601f20eac351003632320e1c3b9045d06f60de8d94835735fc6b681871839013e1a8834d1916013c1dc8dc6823b01b408e41199796046479d419b887a37720b8c00f0105036e06d873f022a11dc00f84bf0525036e08a8477003e036c1e884f881b7036c08a80f1134a0f540788de311e5036e06d811508ee007a012c217004a0b4208ac0f1042e419c0cd8171009a17e408a873f03560a9447b8e7913f506ae78d8a4f0976148a08ac217033605c402690670356016c10b85f9038601a40ea8115072612c425d9045147d075610b85f908ee1584035c31700d5070e4c781151e36228a0d5c56108ee085c83380f1033605c42fc8a01009a01aa0b8c21720ce05c407480f1104d05c610b906702e203a402d80691e361fd40d5882f022a12ec301884c83571fcc403417181d205c20cdc0e90335069e14a82a5204a20aa0cdc21720ce138426d8f1b109a192c40340e9849e006c07441478a323f3421f40e98ad6016c0d3847707aa007c1e8819b1e36159c2ae80e91c36090442c805b0126386c6f3814681d301a43c880e90f19069e02d824f0d71066e06c801b20d2085409480350a460a540cd805b003615842b3856b0ab63c7c7758240833715ac1e68e2c82c33afc0e48267034d057613e86b8829f1f2c4be811113f904ee1ef814f033604ec0cc414f89da06aa09dc3df0b26016c026815d029e04ec00f81c506fe0af40b041ab809a0e542c084eb1e2501360268f110b0206640268345009a01d431081c5070901360d583a9082e070c02684e11d0e066c113815b0f6906ae2ab804d0e66138404a862503fa135402285850355070e64a804d09c2155c700404d8386025415a83db072a09240228eb1072a155c026805b03c9070e15a839507b6188404a855700b6164c0e18129028a040c1c29055009a0794132801d0add070e70d862107b6164c02d82b5006a051400d819502061cec3be82c90ecd025604a81c30cea17341ca855703aa034204ac1db012a0e541ef822520b60eac2c0819b02ba06620edc09503b604fc09e867483b702cc0ef814f057a070e04a813e829f188420e84ed0c6e066c672849f033102562c982270baa09640038593044e3afc1c281db029e325404a82bd1d7e070c10f8195065604a439b873b18de1cc204ac29707b60e54784850d012a3ac212cc259089a311a12cc57903320a04113ce1b0241053e270819b029e) (ReplayFast.packedGroup 6 0x29f457a82d5014b036c093811e80a7034402e8053150d01960688164804315142bb857d09ae01ba004c10d14e6008453540038aaa15142ac82990006049c09281510aa6151425480090eee1434069812e8013155c0354003803603e416c812501a215fc2bb857d0006420c53e8acf002a002413590350b76393c04c8a991d062a7a004c0f900060c040518af4800703e416c81250afe15dc2be8a7d062602c41358003014a2a62001caed0006054455d400381a22b3c02e8fb30b76002457b8e4f00ca000c13d8af90b162b8207cc0db020a049406d80f9027229f408f811502a200541dc8a9901a22b3c02e857f0aee15f46a380b50c7a09ac3158aa8827303e406d82f505e229e41f2838681f3049453980db0aaa154c575811f03fe2b9c0a8848f07722a5c0688ac9156e068406d811f15ce01746a380b50c122a445508dff01f104960928a6f15a22b5c0938ad30272123c2498ad90a1a15142be84d682732b440938ad301a22b1c02e8a891d8a2b52093c5550aae0bfc15f4125824a03445638a6f15b2069400a8ad70a260bd482b8a89030e2b02092c0d102d20494093814d091e2b5c0688ac714de2b4c56a80150b61049e14a857f0afa0d1c2aa855302962b5c5448ad5065e2802092c0d10aaa15640b485ef1d0e0502015c02b01d20a8208fc2fd0b81045657382f515e9043600a8013155d041615180e981d23b0453a40e985ba0ba453940d181a20b94068810501ce056c07440e780362b5a068c0e70a92052c06840ed87d2360a073c0ed0afe15542a285490aa6155c2be855900363b0c12584d7158a2bc42868af9098e1dc43bd87450d7e1bd43aa80e70ed503b62ab806b01d9040608080da820b1514162801d01d9040616b82e281db07142aa85530ab2006c24f8eb5156903a62be85ac81b7081c06d40dd9a4e049c74d40db8e52007c394842f0d95032e0e881eb1cea01b409482530eee04946d4406b8ac20374074801f0196036c07780ed1c0a0c0c2b4806b14b212d452540ed81ba007c07640ef803e035406540ed81b604e2035c56107a201aa074c01f0c06032a063c43f018e0b1a06ec01b003e032c28b823a819702f400e40c786c20a3a062c963026221ca05ec0bd0166007c0af40bd803e023a04ec5e305ca3a1a047c0dd00363dc436c4089813a15aa041cfb520c1016618586b880970f541e78a14800b3fcc0b8801d0eee001400e86e2800b3fcc0b8801d00b2012c00284e3052a11b42464059804a3fcc0b8801d0e95012e02c8f2f1fe605c400e8083208a012c748883e80973fcc0b8801d001e01647978083001a1664822804b1d22290a041cff302e200747488ce70fad016602d8ff302e200747488ce71161012e0e78467178a02ac1c5895a804b1664271862f1fe600940078083003a086c02c804b00361ca43ad877b0ece1cec1c0831f06c6372a025cff3043600940078083003a16641f383d90285007e025859307e214e42ad804b003e023c05e8089058502f600f808f0096006c2b583f10ab614e41ea800701130edc212826704c6024c70d84a10d0633a4379401f80b6012c04a80ed003615ac1e6801f04be00fc04486c10d720f5405e80c71bba1fba044c01b0ad60f34025801f04520b8200fc04b012a006c2b58089003e0f5406540898096025402d814101dd012e02580891926024c025801b0ad603141e683f10a7614dc08a805b0ac23c7c080842c818b04f4025c08901da006c2b583cd018a10c40498df917ce012a062c0e900b60fc42ad853b0a6e006c2b58561048229640628101803e047c08240e98166022604480ed003615ac1e683f100b6043407487c9059610c461f8517049a13bc08081530a321fb41ad8fe104e50406165824d07e2236407687c90112006c2b583cd0202054e61f84ef0a32088c1ad812904fe00c2080c05b07e214ec35f834b1b9e21a2074c10d00b6006c2b5856102aa054c07486650201054e1e6815303c1055608680ed003615ac1e681bb02a7024c08acde71d6103a600d856b011203a40a983f10a7607ac08a819b1d99054e2b0897f007e05ea08ac06d0112024c382801b0ad60f343378ecc821b016c00d856b079a0fc42ad811502a6090401f8093043a088c094810c82a702241f8855b01da006c3e482cb187e236412684ef02aa1a8c28d834b044606142e58936822b016c04483f10ab603b400d856b0a7614dc08a87c9059609340aa8153132a0d2c423415580b60fc42ad87f5069621fa0a9ca630d4504562b08a590482045408fc72108f50226076801b0ad60fc42ad85610112088404985e300b6099c7848fb9094204040fb8a590d46298c3b94089803615ac1e6811f0442024c64e8bb320b605540a98f9301110556158808881db03b445d801705f503b600d856b079a0fc42ad808301da058439f83d3003e05543af41618106006c2b583cd07e2156c1e883d5003e1d0c0aac5091c62330c16a8f2d02f208341e341158ac22964074882e82030fc42ad801b048e15aa076c08300b6006c2b58095028203b41ea801f01df188470d803481db025404180cb8d3e03a43ae40c780b61aba05ed039113100ee2bc8da8806f38840aa8e1f0a1241d466140078076001c01b8a450eca1c9201bc03b000e00dc1f589cc81570744040403787ee1d6a012c00f0016020c000400b836e)) (q (ReplayFast.packedGroup 6 0x46009804d0c4200d400881e702810046034842f002101c60eb807680cb0a7406d405d8b0215ec07f82ec80af3ff47a6405387be0972028c1b90611013e33c8073000d012e0c080068007000c39940498006186a01cc0031dcd00ce0018050805f000c145402b8006154200ec413000d004e035801301ee03c40b74013811e004c21788d6802701ac2c9842f011e01ac06d8919027620148078927003a004c464401d81b6023c21782390056007425c8149124500ae04480da804703940034021896e036a003c2070eb6001c00cce1b00d500561b280da800f001c00a875a800f006c0c48006802b39a4003c00707d61d6c00a8019003e007200cc007003e3fcc21780691221001e02d80210046001c45787d512b2081c5228c43142639d409480350032024451d809500d1006683782b6800f008c0158015000e006410389888057008c0158007040e00643eb402b8222001c1b5803300563f0c222402b86d6044411f8445107e04ec0254023840e28d400d865e8043081c017801500b600ac011801d122e22c45228021039e20fc5e5813b142900be0158023005e24542178a44805f00540178989085e234a017c007005e243c48b811100670dac1ea8444805f001c019802f085e28f451a84bd06d6147c0d881b9107e16d470382850eed00ce02d8323116100be01780dd00d500be51a811118ee3b3441f402b80461e6c103842f0fad008e33e80150e061d340f18c4b1c2900864c4823f146900661ea8640802b02f4038875a802719742cb401180b6217a004c4b709821dda001c01b0012028c0738003016e2bd2004c01b01ce00242bf85770afa09aa004c0ad0007000c06880090aaa15641de81648013002400180130a8a02e40a64009802600242a380ec801301f400980090092015c00a80110006004c068857d0aee14b42c582d900ba00bc2e185b700ba006401180030a1e00840df40238346067c561402181a2006c01081510071006600c801b1575006600a801300060b6428780d10aaa156418d81832075004e00180d107ae004c1e685470022036c00c82e7004602941e3402381460f04549809915a5006606d8013079a422c539801914f9004e0118a790066036c8458012804715542ab8023005600cc15f8ae680670ed4008402b8046036c17a8011076a2bd2011c02301b615542ab82b90055008e2aa85570afa15fc160401180fa008c06d80110066047c08a40338046422a008c0230aae155415f802301b601f4073804f05ea02d455480e7004602c406d807d009e0bd42bf85770afa09ac01980fd0046039c2a380bf0772036c03e804f05ea00442dd8e4f1dc1013e00d8aea8067008c03e8af701b615542ab82f5057e2ba2011c0e700fa0024001850f01a200cc180830500462b345748af70b56170c2db8e8f01a22b340328adf03820284553402381a20c1418083cd05b2143c747808b00ca008c5648acb002a0a341aa82cd0c761714029802e8047008c02e804f06aa027c5758ae10c1604240d185b8813f0d5404f8adb0c163a9c2d5409f86aa017408481a303e1013e02e802315c62bb456e85ab0212068c736869b009e3972019c5470786151c1e2800301a2002417f80e700fa143c0328033159a2ba457b8adf0b56170c2db81c1013e2a9a032c20b210100ce001800900fa039c1be803301ce006c04f8aa8806700cc024c01b210500ce019801b15e900ce2bf85770aae15f42ac843900661cfc35c80790132006c135401381d229f2004c00301a20f5a001c0d10afa000c0cc80a680070194001800900362bca004c0490012004a010c0d1159e2ad40c28ac48027000c010801b00260b64080401381a20084024801b159e2b140cf807d156a004c14384c520ae14542868af8814f15542ac814080930544073402181a2008400d857d15ae05440ce402180ae006c001807d0042128c5798af900922ad40a88ad6809314540d285550aae029c16c82ef15d60ae41948049151d029e00985530ab2145436081a50aaa155c82b813100d6297a010c00300fa015c00d848f0aaa156457682e30282008455a407d803629f202bc01b01a22b3a016c4af062900a61ce861880330bc417a8a788007006c001400981a201f45438a83030a2a12001ca7d0052000c00c800905b203445678ab500422bb2004c01914fa00a416c800301a20bfc5678ab50012017401785bb1c8e048c55d8ac5050e13142f78af9098e2bc200cc003091e0064068802c8053000c0148a7d156a2bd405281048053006400180d1005200b610480a6805300b40148a7d054e000c0688acf156a2aa47e78af9077206941ac8649153100b600c8a7d0006034410480db01a215542ab8acf156a0594740802b05720ca40608a8e80530c4457b4019803229f2010c05d005202a200cc0210032000c068816b016a03445678ae100260f342bf85770aa6155c2be855905122aa407d826f016200b413580d90ad605da010c003156900660018ab514fa034c57680130042006416c848f01a22b3c02e802f005316ec3188ce315e10066069800301b603e457a80db01a215542ab810514da29c453a81a300520b6c53982b9065229dc533834f0032015c0c58e6101f604245348df514f5041606d80d10aaa155c17982e715c62b2c15c832901822a2a07cca6b15620b9c55940d38042) (ReplayFast.packedGroup 6 0x3ac02d80c7000a39c400f86250312009c02c80bf02521fc40e140278b02053c02d80eb058e031c738801f0c4a062418c813f1c3a03341c58421000a14840ae80510052009c07b405182ce056a013c01f000a15ec01486c1010203bc0288309207e03fc0eb8ddb0abe01840138200805339d401481291e06066c08b8f4b014504fe2c080490151041e39f836700f9031e20d805b0b02012421081230172047c08686191cea01b40948005022a031c83c805d024e3fdc0b140c78842053c20d841f00b6048c2c080490172047c0028115025e186403d81d1021a03ac2bd8125038e0d2c766819b01fe032c21e80c71d2103ae2128581009210842bd805b000a164412680eb024602e408f811506960bb409240eb8af610942c8824d01d6016c0028107083e04fc0a741a380ca072209fc17703460532083c41b0b02012409e86ef0d7202fc1a582ed01a503ae2bd858100920754075813f020d07567fb81068347019474840d780ce354a038cbc5038100360118def001a38140028e1b00b6008c0cd818908c6074c038817f02f211fa038c0d7031237bc0e9819b034600b423c80f7024606e403841d39bde074a040c0810d81035e32e80d683a708ac02441c7824605bc0f441c39e06066a0d1c023018106861a580e48093008c02481a3001905de0ae814c8167034409c80f501ed008e32e8023038602cc0cd801b0421008e70d824904ca008c12680b30386016c0ad80050216053c0cc4023886237bc1248265049a070c02d815b000a02cc70d80230217066c0e38127023e043409781a11a4e09cc0d881291d36042c0368f8d02ee07260ae8e90838f0c7c0e38139027a1c04152861e838f0c7c71b81c5017e019c1388513194d071618f8e37038a06fc0bc807d04e610e474841c589e2187c0c482951dd6026a0e1c1fd003d07066d48188837f39c403e41bd863e007a0ddce9b01cd047674d80a2807b00f402d811d02b506ae02d815a823b06ac08e81b780f2054a0d5cee5029905161f98144834f016c572801f08ca11fc42d816e834b01cc08983ac819f048c067812483473ed426b41998206001a06dc35f01b506061b680da82e30dac06d415d879e036a0abc3f90845001e205800682ab1034003414f882a001a089c411000d043e207800682070e64003406f800a01ba055c005059d020e088903e81030d9c091403b820203e480284f10312197407c81b901163e54693819b04e204a401d80fe80ff057400886b880e300b422886b88073079c0e38164806f3a6c09340259c9a09340a7400f824611e40924005801e00147d7800f006e10ac0124037801e05c4002402580b6066c06080a91a36056a007c00f00b6020c081400f8cba180c007805b001a0094103819b0182056c7ca8154804b016c1f5802502b605540a68f4702a5005e0ad8d2702a900161f580050c06007a002c42b000210ac03f8005033600dc0e8801711ba029200bc07f006e016c21580170312003c2cc850f00e2066406880d30abe074401c8e7520e6309c089810f0406376c0e98e510c3901c60e88467010100de02d842b006d001603f842b002e062423384c500b6166400280ef012206140384005804a005c0c484670b32016c0e881810abe02ac0ab80048157005c0c484670b3202aa0c0c0ab0149055e07280390736150a03fc42b00b6005c0c480f1016202dc0e7815703360094002807f0159055e7ca80b0806f03bc07880911c7e03da00bc5990a1200dc5468cf9006e1424297805b0282006c01b8017001e0e0410783f7018100e60488e9b0149005e00b8037839206c4718824d006e09c40a4401789ca14240ab400f8b1239a400f800f0336005c45d80db007206242598c288073007c02d8181187e001c277803904b623d40b7c1230262049201cc0db117606242598181000e164c218847709ce00e40b782b907f50686138811e833f1cfc3808e150111053e0a78273023d06766498188802300445eb419b80221dba062c0110189032e00880ca829f00440a7415d802205720ccc0110425063e008822c83170044119418980221dda0c3c01103e9061600888c282ff004444f4173802205ca0bdc0111e7d019e008806682c700440b1417980220bda0bbc011077505be008833a82db00443564169802218320b2c01102ed05860088eb482bf004439d415b80221b0a0aac0110dc5054e008868882a300443b3414d80221d2a0a5c0110ef90526008870e8287004449c413d8022264a09cc011134504be00889f4824f004447f4125802220a2091c0111135047e008897c822b0044505410d802227f2084c0110e71041600887ca820300443ee40fd80221fa207cc0110f0903de008888081e3004443940ef8022219a076c011115103a600888de81cf004448640e5802220d206ec01110a1034e008884481a3004440940c180221aa205fc01114a902f60088920817300444a540b78022204205ac01112d102c600888ca815b00444a940a980221bea053c0110df10296008880a8147004449940a180221ec204fc0110f55024600887f6811f00443c9408b80221e9a044c0110fa101f60088a2e80d700443a4401f80221dea004c00901b5006610f82630022006c14186fa8023006403580ef003e004203bc433000d01ce1cb800680d3078c0154035880e001a009cb1f000d))) (q (q (ReplayFast.packedGroup 6 0x10941c48154801f0014007801300ba0662009c00f000610d402d80050d82005c0e881eb00da06941e68013084a0f6c0b1843e8027003c0094015800a052a007c00300b60014360801703a207ac0368239027207a408a800b00fa068c0078015033604b47fb80a302da376c8398c27038a021a00ac005001e037400b805b0d820744001843503d204a4275803f20f2028a007c01700b6001436081d1000610d40f488dd0dee066c01f80a2800700140a5800f0006007c0a8804b002a066c01b815e802b166c00b805b05be00540918619001600aa00ac01f033a012c18f8bee801f000c00f801700b6005400c86b9021a04f4069800f037205d40cd85290196040200cc017003200d430c800b00da343c0b940358032012c2cd801f002e05d43238f9b049a3b646f484cf0212047c1908251162a3b34826864c8033016c07b804b003e048c18f801704720614048859b099e198c1a540158006054400b805b003e012c00a81750032048c64e80c9011d006600b803d0c31005601e801700b61864048400f8d72346c0694003801e000c2da818918ee066c016800b01ad000e02d815b0b36003c00a8183000a002c0288002802b02740074011992a000a007c00f026e0542007c1ab001e034c00a819b01ea38140c4400f8022009c0078015855a005a007c01700b6066c28b8189005a03d40078f4b0c321fc414a809b00da03941f683b28023005c02d8005002203540cd85170312186473a806d02de04c40338f4b052a06ba008c10d01a604f4080861903720aa4021801104f2066c37580150031005e00b8009015100ce0e68f9c802b005461b833501360c7c0cd80d5003d005e01d80a9205e005a012c0050239005e0058016803301b40398113034a0ec41e683db052a058c19c80e102021a9c01a4017802e040c03b8154802f016c0ad8023003e006400b831f004a00ca00bc02300b6056c0ab80490336125432e8033002e161c12440178046016402b84250b2a09340cf801709961184830405980b601fa00bc017052a216c21b8e90802f13ac011805b02b6001462a801709e2062202bc00500b606fc163807f0e02020c0444049800a11dc32e8fe702150066011805b02b6007c32e801909d6066c0198037863e229a019c02b006d006632e801f0066012418f8c3f09de38dc05780188093001408a8049024d014e3f88058807731dc01d404d804e066201dc01b00b6056c0cd82ab080500660ce819a802f028c0c58e9a801b3ffc0c44009801200345034009800a002400b80a3001606ac0bd8e9a802f00240d581e70016005c002818a802f00240d5800504c6236406e80fd027202fc0b4805680131974817804d0012029404580bd047e03a2004c1ab0016005c0d581cf205e013400580530142040400c81b9039e09c469388dd049a04a40cd833f09d205dc0b88da90012051a00cc1ab205e01340e780530202028408283671a4e237401d81290032066a029c00b17960532026c2cb049a05241a580c08093106403040459e0604a40f6402b825e01e4082401782e63a6a005c01b028a005c0cd800b072a016c1ef813b00560a5404d8471019d00ae02d813b0056051400b8481033500ae0a28161002f051400b8b210016175c002837f02c6090c089801b01aa057c0de8dca80333c0c00f4017828a021401581290032005a015ce1b01aa051400f802b0c6e014c0a2839502be054c003831f046a0d04060402b80560ea42c08019090a153483e402b874e0ea42c0800b043a1212005c005009a05140348075067a0a540cd800b0312016c024400b872a0f6c00c802b00d20f24758809701320cf4026814102d6011400581ca80d301a4310813480d30f6c0a2805b00d202ec094815b126200aa034c05b028a01340cd8189005601b400c806902c23c5a034c19b02fe1b047b980a28057051402683db032233640cd829500b600ac0c4804988c611fc7a5817e80570f6c63a811319b20a540a281910336013431082d520aa0d6c0d34019811a00ac1338018805700ac1ca83df00d60124049821d00d2386c04a85d70486160426b8153030e04845cf402b87be01ac0248093043a0e5401581cd00da016c0f5815a80d701241ca81f3007d012602d8049083a044c20f80950cba050403580c10152057c0b0884f02a501ae06f8049811a056c04a80c10ae2066a006c00d09ba0122030c05b02b6043c0358061033501ae0e7802700d601bc5e5810480df01ac152810f086a349c0988051003e0c7c370885b0a2238da035c1cf00b6009c2c080890e020aa469381eb1fae063a030c05d1a4e04a42c080d5003e0184097831f17de0702030c1cf071601c202ec05b004e01f40c5805b0d82009c07e81150af616040208619052a0a9405a819b01aa315474d80a304d201ba028c05101aa066c013805d02f601f40bc8f2280bb009c02e8105025e04947b2811901710176013806700ba018478b818880cf03e47e380e480c304b40998129004e131402e8189005a3d2c3c781b50536019c044806b021e21ec2d7861302fa1b54056811b049101762c0862480a3016c06a819b0b02014405980598c4a0622028c11f004e028406a819b02763f1c3804029813e01e40564027818e106c20f805b0af6001409f802701da1c0439f807d020e03fc02e81a0804f053c20d85810092) (ReplayFast.packedGroup 5 0x3403c80410c320a540f7812903ba066c1548009023202a2004c009016d0036003800d002204a41688008802300340d58d270cba039a007c5b518ee04a40c48f170335003600881aa800f06ac00a8019000e0224006800f0e7e044411f827901ca06c401c81ad002d001e00983890716000c00e8006802700540db8012802300540084013802a0e8c14a83a1001e004c008801f000600242768d371dd6066c0fc81888033016c00a80f701421c0400c853f1795006600c805b002a03dc0508701003615045e5401b80b6005407b800f02ca02843808f410746004c14a8eeb031219747e080e88033016c00a80f702ca18640a140158006074c00a801903f6036402d801b01e2050c011802102b20934112866b0366066c0c4802d1e2e04a40cb402180b602b405b81b9014e03c4194834b1d9a03ec0138129018a36a419f8189004206d46ee806302e2036c2fb402781f607bc0c6819300f606a402a804704c2188c2e34023828603c426f84ed09d2007c05b819b018a0d2c418824d031200cc0f4401b83561864036802701e5006600c8023001100660018019018606aa00cc1ab000a050c05a80b10032000c0f380d9003602dc014801f1a4e04a4062833f09d236a40c48021071900a600184d9000602dc05880a7031203d40cd82b3004209c4157851f04aa095c27b8171030217dc13c401b8802000a00cc003036206e405b846d1d55005e73a802903dd004e02d8f1f00261974008401380b605dc03f4011801e000c0a98151029a02a403c804e801f000c002841907ca30fc01884ef003630ac0a5400d8c3202b432e81ba800700140a5800f001a1674008800b002e066c0af814d003e000c1b3800d054a004c42d8034802f057c006800b0356005c2778f67084a01dc629801f1ce2053200bc00306ce13ac00b82eb0a39003e0d58017001a1674007802b003e00640ba86d500ee1cb200cc02b0006006400780d9002e002c006812501ca05cc0098679006b040c03b83e9015500ae00b800b001e07440158bcb01c900ae00b800b03a2053403c845f026201140cd4019800a003c00580d902f6186400b400f82a608f4006c00b02be05340158017000606ac73a812903a207ac00c800f06ce003400f82ad0336237402985790b02138407f805f02e500ae00b8003035639d40948019001e0d9c380802b003e003642d831f052a0a945f7800d033500ae3808017035639d400782ad0336014c09884e101a1006600c804d0356005c02d81650c310066026801703560744007801903d639d4138834b025206c40ca81728033000c007836701fe15ec0cc40138346057403280e3073e)) (q (ReplayFast.packedGroup 2 0x47b2815280030014001859d03a600bc0958000800b0014003831d002a0014003817b0c3202d432e8024800f06ac0f38015000e059430c81430cba3a6c0744007802a00240d580070006137c194800d001e03e40dc834b1d9a004409481310ca2066a008ce751a4e009a007c007001e0b42004c0070356) (ReplayFast.packedGroup 0 0x103800b0356000c00080a8800740bc0024001829a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29527 : (runProg 6 (evenMask 217) (s29527,get4 s29527 0) p29527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h76 h84 h94 h107 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29527 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5214,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5740,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6992 u28 28) u70 70),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3491⟩,⟨⟨(R u76 Z478 76),Z5350,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1652,(R Z6042 u70 70),Z1652,Z1652⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7242 u101 101),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R u69 Z4100 69)⟩,⟨⟨(R u7 Z719 7),Z5465,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1849,(R Z6718 u70 70),Z1849,Z1849⟩,⟨(R Z2850 u63 63),(R (R Z7502 u28 28) u85 85),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R u69 Z4432 69)⟩,⟨⟨(R Z1049 u5 5),Z5611,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6857 u101 101),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u126 Z3207 126),(R Z7722 u101 101),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4925⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5255,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u76 Z1426 76),Z5774,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2394 126),(R Z7027 u70 70),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3555⟩,⟨⟨(R u76 Z579 76),Z5376,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1725,Z6318,Z1725,Z1725⟩,⟨Z2655,(R (R Z7310 u28 28) u77 77),Z2655,Z2655⟩,(R u69 Z4232 69)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5492,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1885,(R Z6764 u77 77),Z1885,Z1885⟩,⟨Z2908,(R Z7571 u85 85),Z2908,Z2908⟩,(R u69 Z4500 69)⟩,⟨⟨(R u7 Z1135 7),Z5648,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6892 u70 70),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3302 126),(R Z7774 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4961⟩⟩,⟨⟨⟨Z266,Z5293,Z266,Z266⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5830,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7078,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3670⟩,⟨⟨(R u76 Z597 76),Z5409,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6454 u28 28) u85 85),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2683,(R (R Z7353 u28 28) u77 77),Z2683,Z2683⟩,(R u69 Z4304 69)⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5526,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R (R Z1972 u70 70) u101 101),(R Z6800 u101 101),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u57 Z2947 57),(R Z7634 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R u69 Z4568 69)⟩,⟨⟨(R Z1207 u20 20),Z5670,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2233 107),(R (R (R Z6922 u28 28) u70 70) u77 77),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3355,(R Z7820 u101 101),Z3355,Z3355⟩,Z4999⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5322,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1579 u63 63),Z5864,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2507,(R Z7152 u101 101),Z2507,Z2507⟩,(R u69 Z3910 69)⟩,⟨⟨Z663,Z5443,Z663,Z663⟩,⟨Z1824,(R Z6594 u116 116),Z1824,Z1824⟩,⟨(R u126 Z2807 126),(R (R Z7428 u85 85) u101 101),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4361⟩,⟨⟨(R u84 Z1013 84),Z5574,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2038,(R (R Z6823 u85 85) u101 101),Z2038,Z2038⟩,⟨Z3071,(R Z7663 u85 85),Z3071,Z3071⟩,(R u69 Z4660 69)⟩,⟨⟨(R u121 Z1268 121),Z5698,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u107 Z2273 107),(R (R Z6953 u70 70) u101 101),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3424,Z5043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5219,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1372,Z5748,Z1372,Z1372⟩,⟨(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R Z6997 u28 28) u70 70),(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R (R Z2345 u77 77) u101 101) u125 125)⟩,Z3503⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z5356,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R Z1656 u94 94),(R (R Z6062 u28 28) u70 70),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2610 u116 116),(R Z7259 u101 101),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R u69 Z4116 69)⟩,⟨⟨(R u7 Z725 7),Z5469,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1859,(R Z6724 u70 70),Z1859,Z1859⟩,⟨(R u127 Z2856 127),(R Z7508 u85 85),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R u69 Z4452 69)⟩,⟨⟨Z1082,Z5630,Z1082,Z1082⟩,⟨Z2083,Z6862,Z2083,Z2083⟩,⟨(R u127 Z3247 127),(R (R Z7739 u28 28) u116 116),(R u127 Z3247 127),(R u127 Z3247 127)⟩,Z4940⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5266,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1431 84),Z5780,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2405,(R (R Z7056 u77 77) u85 85),Z2405,Z2405⟩,Z3611⟩,⟨⟨(R u76 Z584 76),Z5380,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1732,(R Z6342 u116 116),Z1732,Z1732⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7323 u77 77),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,(R u69 Z4248 69)⟩,⟨⟨Z864,Z5497,Z864,Z864⟩,⟨Z1924,(R Z6768 u77 77),Z1924,Z1924⟩,⟨Z2924,Z7587,Z2924,Z2924⟩,(R u69 Z4508 69)⟩,⟨⟨(R u7 Z1143 7),Z5656,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,(R Z6896 u70 70),Z2180,Z2180⟩,⟨(R u126 Z3306 126),(R Z7786 u101 101),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4967⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5300,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),Z5839,(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1497 u77 77) u85 85) u94 94) u125 125)⟩,⟨Z2485,(R Z7107 u85 85),Z2485,Z2485⟩,Z3729⟩,⟨⟨Z609,Z5425,Z609,Z609⟩,⟨Z1771,Z6502,Z1771,Z1771⟩,⟨Z2738,(R (R Z7357 u28 28) u77 77),Z2738,Z2738⟩,Z4321⟩,⟨⟨(R Z940 u20 20),Z5530,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6808 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),(R (R Z7641 u85 85) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4581⟩,⟨⟨(R u84 Z1226 84),Z5683,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R u107 Z2240 107) u123 123),(R (R (R Z6926 u70 70) u77 77) u101 101),(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3373,(R Z7834 u101 101),Z3373,Z3373⟩,Z5009⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5327,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 Z1592 127),Z5970,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2521 57),(R Z7165 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R u69 Z3950 69)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5448,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1828,Z6618,Z1828,Z1828⟩,⟨(R u126 Z2815 126),(R (R Z7447 u28 28) u101 101),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R u69 Z4380 69)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5584,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2046,Z6830,Z2046,Z2046⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7672 u85 85),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R u69 Z4676 69)⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5703,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z6971 u70 70) u85 85),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3430,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5233,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1390 u123 123),Z5763,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u126 Z2380 126),(R Z7004 u70 70),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3519⟩,⟨⟨(R Z519 u43 43),Z5361,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u1 Z1672 1),Z6138,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2618,(R (R Z7295 u77 77) u85 85),Z2618,Z2618⟩,(R u69 Z4204 69)⟩,⟨⟨Z774,Z5482,Z774,Z774⟩,⟨(R Z1867 u116 116),Z6733,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2884,Z7518,Z2884,Z2884⟩,(R u69 Z4472 69)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5635,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2100 57),(R Z6869 u101 101),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R (R Z7752 u28 28) u116 116),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,Z4947⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5273,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5817,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R (R Z7062 u77 77) u101 101),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3642⟩,⟨⟨(R u76 Z588 76),Z5395,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1749,Z6374,Z1749,Z1749⟩,⟨Z2668,(R (R Z7336 u77 77) u85 85),Z2668,Z2668⟩,(R u69 Z4268 69)⟩,⟨⟨Z882,Z5504,Z882,Z882⟩,⟨Z1937,(R Z6772 u77 77),Z1937,Z1937⟩,⟨Z2928,(R Z7599 u101 101),Z2928,Z2928⟩,(R u69 Z4532 69)⟩,⟨⟨Z1182,Z5660,Z1182,Z1182⟩,⟨Z2187,(R (R Z6901 u70 70) u77 77),Z2187,Z2187⟩,⟨Z3322,(R (R Z7806 u101 101) u116 116),Z3322,Z3322⟩,Z4989⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z5310,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1555,Z5845,Z1555,Z1555⟩,⟨Z2495,Z7127,Z2495,Z2495⟩,Z3800⟩,⟨⟨(R Z620 u5 5),Z5433,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1790 u43 43),(R Z6538 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7364 u77 77) u101 101),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R u69 Z4332 69)⟩,⟨⟨(R u84 Z998 84),Z5546,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1992 7),Z6814,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R Z7646 u28 28) u85 85) u101 101),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,(R u69 Z4628 69)⟩,⟨⟨(R u57 Z1242 57),Z5688,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,(R (R Z6936 u28 28) u70 70),Z2254,Z2254⟩,⟨Z3384,(R Z7839 u101 101),Z3384,Z3384⟩,Z5019⟩⟩,⟨⟨⟨Z447,Z5335,Z447,Z447⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5994,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2538 121),(R (R Z7182 u77 77) u101 101),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R u69 Z4064 69)⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),Z5452,(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨Z1832,(R (R Z6666 u101 101) u116 116),Z1832,Z1832⟩,⟨Z2826,(R Z7468 u101 101),Z2826,Z2826⟩,(R u69 Z4400 69)⟩,⟨⟨Z1028,Z5591,Z1028,Z1028⟩,⟨Z2053,(R Z6841 u28 28),Z2053,Z2053⟩,⟨(R Z3120 u123 123),(R Z7678 u85 85),(R Z3120 u123 123),(R Z3120 u123 123)⟩,(R u69 Z4696 69)⟩,⟨⟨(R Z1336 u94 94),Z5712,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u76 Z2283 76),(R (R (R Z6976 u70 70) u85 85) u101 101),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3446,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5251,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1421,Z5769,Z1421,Z1421⟩,⟨(R u126 Z2388 126),(R (R Z7016 u70 70) u101 101),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3545⟩,⟨⟨(R u76 Z575 76),Z5370,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1717,(R Z6226 u116 116),Z1717,Z1717⟩,⟨Z2632,(R (R Z7301 u77 77) u101 101),Z2632,Z2632⟩,Z4213⟩,⟨⟨(R u76 Z796 76),Z5488,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1873,Z6751,Z1873,Z1873⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7533 u101 101),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R u69 Z4488 69)⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),Z5640,(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6876 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7761 u28 28) u116 116),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩,Z4956⟩⟩,⟨⟨⟨Z261,Z5286,Z261,Z261⟩,⟨Z1447,Z5824,Z1447,Z1447⟩,⟨Z2461,(R Z7072 u28 28),Z2461,Z2461⟩,Z3649⟩,⟨⟨(R u76 Z593 76),Z5400,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1759 u97 97),Z6422,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2674,(R Z7344 u77 77),Z2674,Z2674⟩,(R u69 Z4288 69)⟩,⟨⟨(R u84 Z901 84),Z5519,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6793,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2940 57),(R (R Z7621 u101 101) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4545⟩,⟨⟨Z1197,Z5666,Z1197,Z1197⟩,⟨(R u107 Z2224 107),(R (R Z6918 u70 70) u77 77),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3328,Z7814,Z3328,Z3328⟩,Z4995⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5317,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1564,Z5855,Z1564,Z1564⟩,⟨Z2502,(R Z7139 u101 101),Z2502,Z2502⟩,Z3854⟩,⟨⟨Z652,Z5438,Z652,Z652⟩,⟨Z1818,(R Z6566 u28 28),Z1818,Z1818⟩,⟨(R (R (R Z2771 u85 85) u101 101) u125 125),(R (R (R Z7386 u77 77) u101 101) u116 116),(R (R (R Z2771 u85 85) u101 101) u125 125),(R (R (R Z2771 u85 85) u101 101) u125 125)⟩,(R u69 Z4348 69)⟩,⟨⟨(R u84 Z1004 84),Z5563,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1997 7),(R (R Z6819 u28 28) u85 85),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7653 u85 85),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4641⟩,⟨⟨(R u57 Z1253 57),Z5693,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2269 107),(R Z6941 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3390,Z5036⟩⟩,⟨⟨⟨Z459,Z5344,Z459,Z459⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6014,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2576,(R Z7227 u85 85),Z2576,Z2576⟩,(R u69 Z4080 69)⟩,⟨⟨(R u7 Z710 7),Z5458,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1836,(R Z6710 u116 116),Z1836,Z1836⟩,⟨Z2832,(R Z7478 u101 101),Z2832,Z2832⟩,Z4413⟩,⟨⟨Z1041,Z5595,Z1041,Z1041⟩,⟨Z2068,(R Z6847 u28 28),Z2068,Z2068⟩,⟨(R u126 Z3201 126),(R Z7699 u101 101),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R u69 Z4712 69)⟩,⟨⟨(R Z1340 u94 94),Z5730,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2295,(R (R Z6986 u70 70) u101 101),Z2295,Z2295⟩,Z3470,Z5209⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5215,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5741,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z6993 u28 28) u70 70),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3498⟩,⟨⟨(R u76 Z479 76),Z5352,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1653 u94 94),(R Z6046 u70 70),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2605,Z7247,Z2605,Z2605⟩,(R u69 Z4104 69)⟩,⟨⟨(R u7 Z720 7),Z5466,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1851,(R (R Z6719 u70 70) u85 85),Z1851,Z1851⟩,⟨(R Z2851 u63 63),(R Z7503 u85 85),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R u69 Z4440 69)⟩,⟨⟨Z1076,Z5612,Z1076,Z1076⟩,⟨(R (R Z2079 u72 72) u103 103),Z6858,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7734 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,Z4929⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5256,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1427,Z5775,Z1427,Z1427⟩,⟨Z2396,(R Z7028 u70 70),Z2396,Z2396⟩,Z3606⟩,⟨⟨(R u76 Z580 76),Z5377,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1726,Z6322,Z1726,Z1726⟩,⟨Z2658,(R (R Z7314 u77 77) u101 101),Z2658,Z2658⟩,(R u69 Z4236 69)⟩,⟨⟨(R u1 Z814 1),Z5494,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R Z6765 u77 77),Z1888,Z1888⟩,⟨Z2913,(R (R Z7572 u85 85) u101 101),Z2913,Z2913⟩,Z4501⟩,⟨⟨(R u7 Z1137 7),Z5650,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6893 u70 70),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3303 126),(R Z7776 u101 101),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4962⟩⟩,⟨⟨⟨Z267,Z5294,Z267,Z267⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5833,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7081,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3689⟩,⟨⟨(R u76 Z598 76),Z5413,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1765,(R Z6458 u85 85),Z1765,Z1765⟩,⟨(R Z2692 u20 20),(R (R Z7354 u28 28) u77 77),(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R u69 Z4308 69)⟩,⟨⟨Z917,Z5527,Z917,Z917⟩,⟨(R (R Z1973 u70 70) u101 101),Z6803,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7635 u85 85),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R u69 Z4572 69)⟩,⟨⟨(R u84 Z1219 84),Z5680,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R u107 Z2236 107) u123 123),(R (R Z6923 u70 70) u77 77),(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3357,(R Z7822 u101 101),Z3357,Z3357⟩,Z5000⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5323,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1580,Z5866,Z1580,Z1580⟩,⟨(R u57 Z2509 57),(R Z7158 u101 101),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R u69 Z3914 69)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5444,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1825,Z6602,Z1825,Z1825⟩,⟨(R u126 Z2809 126),(R Z7438 u101 101),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R u69 Z4364 69)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5575,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2041,(R Z6824 u85 85),Z2041,Z2041⟩,⟨Z3079,(R (R Z7665 u85 85) u116 116),Z3079,Z3079⟩,(R u69 Z4664 69)⟩,⟨⟨(R u121 Z1274 121),Z5699,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2274 107),(R Z6955 u70 70),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3425,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5220,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1373,Z5750,Z1373,Z1373⟩,⟨(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R (R Z6999 u28 28) u70 70) u116 116),(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R (R Z2346 u77 77) u101 101) u125 125)⟩,Z3505⟩,⟨⟨Z493,Z5357,Z493,Z493⟩,⟨(R Z1658 u94 94),(R Z6074 u70 70),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2611,(R Z7278 u101 101),Z2611,Z2611⟩,(R u69 Z4192 69)⟩,⟨⟨Z758,Z5470,Z758,Z758⟩,⟨Z1862,(R (R Z6725 u70 70) u101 101),Z1862,Z1862⟩,⟨(R u127 Z2862 127),(R (R Z7510 u85 85) u116 116),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R u69 Z4456 69)⟩,⟨⟨Z1088,Z5632,Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z6863 u101 101),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3257 127),(R (R Z7742 u28 28) u101 101),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4941⟩⟩,⟨⟨⟨Z141,Z5269,Z141,Z141⟩,⟨(R u76 Z1432 76),Z5781,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z7058 u28 28) u77 77),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3613⟩,⟨⟨(R u76 Z585 76),Z5390,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1734,(R Z6354 u85 85),Z1734,Z1734⟩,⟨(R (R Z2664 u116 116) u123 123),(R (R Z7326 u77 77) u101 101),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,(R u69 Z4256 69)⟩,⟨⟨Z869,Z5500,Z869,Z869⟩,⟨Z1925,(R (R Z6769 u28 28) u77 77),Z1925,Z1925⟩,⟨(R Z2925 u116 116),(R Z7588 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R u69 Z4516 69)⟩,⟨⟨(R u7 Z1145 7),Z5657,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,(R Z6897 u70 70),Z2183,Z2183⟩,⟨Z3317,Z7787,Z3317,Z3317⟩,Z4977⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5301,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),Z5840,(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125),(R (R (R (R Z1498 u77 77) u85 85) u94 94) u125 125)⟩,⟨Z2489,(R (R Z7112 u85 85) u101 101),Z2489,Z2489⟩,Z3753⟩,⟨⟨Z611,Z5429,Z611,Z611⟩,⟨Z1777,Z6506,Z1777,Z1777⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7358 u28 28) u77 77),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R u69 Z4324 69)⟩,⟨⟨(R u84 Z952 84),Z5540,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1984 7),Z6809,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R Z7642 u85 85),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R u69 Z4584 69)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),Z5684,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R Z6927 u70 70) u77 77),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3375,(R (R Z7835 u101 101) u116 116),Z3375,Z3375⟩,Z5010⟩⟩,⟨⟨⟨(R u1 Z405 1),Z5328,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5974,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u57 Z2524 57),(R Z7168 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R u69 Z3966 69)⟩,⟨⟨Z691,Z5449,Z691,Z691⟩,⟨Z1829,(R Z6622 u116 116),Z1829,Z1829⟩,⟨(R u126 Z2816 126),(R Z7449 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R u69 Z4384 69)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5587,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2047,(R Z6833 u101 101),Z2047,Z2047⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7673 u85 85) u101 101),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,(R u69 Z4680 69)⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5705,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R (R Z6972 u28 28) u70 70) u85 85),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3441,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5245,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1391 u123 123),Z5765,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u126 Z2382 126),(R Z7005 u70 70),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3521⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5363,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R Z1680 u161 161),Z6142,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2619,(R (R Z7297 u28 28) u77 77),Z2619,Z2619⟩,Z4205⟩,⟨⟨Z778,Z5483,Z778,Z778⟩,⟨(R Z1868 u116 116),Z6735,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2885,(R Z7520 u116 116),Z2885,Z2885⟩,(R u69 Z4476 69)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5636,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2102 57),(R Z6871 u101 101),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7754 u28 28) u101 101),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩,Z4950⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5274,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1438 84),Z5820,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7064 u77 77),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3644⟩,⟨⟨(R u76 Z589 76),Z5397,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1750,Z6386,Z1750,Z1750⟩,⟨Z2669,(R (R (R Z7337 u77 77) u85 85) u101 101),Z2669,Z2669⟩,(R u69 Z4272 69)⟩,⟨⟨Z884,Z5506,Z884,Z884⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z6773 u77 77) u101 101),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R Z2929 u116 116),(R Z7612 u101 101),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R u69 Z4536 69)⟩,⟨⟨Z1184,Z5661,Z1184,Z1184⟩,⟨Z2188,(R Z6909 u70 70),Z2188,Z2188⟩,⟨Z3323,Z7808,Z3323,Z3323⟩,Z4991⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5314,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1556,Z5848,Z1556,Z1556⟩,⟨Z2498,(R (R Z7131 u28 28) u101 101),Z2498,Z2498⟩,Z3821⟩,⟨⟨(R Z621 u5 5),Z5435,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1791 u43 43),(R Z6542 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2766 u101 101) u125 125),(R Z7366 u77 77),(R (R Z2766 u101 101) u125 125),(R (R Z2766 u101 101) u125 125)⟩,(R u69 Z4340 69)⟩,⟨⟨(R u84 Z999 84),Z5549,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),Z6815,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7647 u28 28) u85 85),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R u69 Z4632 69)⟩,⟨⟨(R u57 Z1244 57),Z5689,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2256,(R Z6937 u70 70),Z2256,Z2256⟩,⟨Z3385,(R Z7844 u116 116),Z3385,Z3385⟩,Z5030⟩⟩,⟨⟨⟨Z450,Z5338,Z450,Z450⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5998,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2544 121),(R Z7196 u101 101),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R u69 Z4068 69)⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z5454,(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨Z1833,(R Z6682 u116 116),Z1833,Z1833⟩,⟨Z2828,(R Z7474 u101 101),Z2828,Z2828⟩,(R u69 Z4404 69)⟩,⟨⟨Z1030,Z5592,Z1030,Z1030⟩,⟨Z2055,(R (R Z6842 u28 28) u101 101),Z2055,Z2055⟩,⟨(R (R Z3121 u116 116) u123 123),(R (R Z7691 u28 28) u101 101),(R (R Z3121 u116 116) u123 123),(R (R Z3121 u116 116) u123 123)⟩,(R u69 Z4700 69)⟩,⟨⟨(R Z1337 u94 94),Z5714,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u76 Z2284 76),(R (R Z6978 u70 70) u85 85),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3447,Z5201⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5252,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1422 84),Z5770,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2390 126),(R (R Z7022 u70 70) u101 101),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3546⟩,⟨⟨(R u76 Z576 76),Z5371,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1718,(R Z6234 u77 77),Z1718,Z1718⟩,⟨(R Z2634 u179 179),(R Z7303 u77 77),(R Z2634 u179 179),(R Z2634 u179 179)⟩,(R u69 Z4216 69)⟩,⟨⟨(R u76 Z797 76),Z5489,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1874,(R Z6752 u85 85),Z1874,Z1874⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7537 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4489⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),Z5641,(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨Z2140,(R Z6879 u116 116),Z2140,Z2140⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7764 u28 28) u116 116),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩,Z4958⟩⟩,⟨⟨⟨Z263,Z5287,Z263,Z263⟩,⟨Z1461,Z5825,Z1461,Z1461⟩,⟨Z2463,Z7073,Z2463,Z2463⟩,Z3651⟩,⟨⟨(R u76 Z594 76),Z5401,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6442 u116 116),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2677,(R (R Z7347 u77 77) u101 101),Z2677,Z2677⟩,(R u69 Z4292 69)⟩,⟨⟨(R u84 Z903 84),Z5522,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1961,(R Z6794 u85 85),Z1961,Z1961⟩,⟨(R u57 Z2941 57),(R Z7622 u101 101),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R u69 Z4548 69)⟩,⟨⟨Z1202,Z5667,Z1202,Z1202⟩,⟨(R u107 Z2226 107),(R (R Z6919 u70 70) u77 77),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3351,(R Z7815 u116 116),Z3351,Z3351⟩,Z4996⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5319,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1565,Z5857,Z1565,Z1565⟩,⟨Z2503,Z7141,Z2503,Z2503⟩,Z3866⟩,⟨⟨Z653,Z5439,Z653,Z653⟩,⟨Z1820,Z6570,Z1820,Z1820⟩,⟨(R u126 Z2800 126),(R Z7388 u77 77),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R u69 Z4352 69)⟩,⟨⟨(R u84 Z1007 84),Z5564,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2030,(R Z6820 u85 85),Z2030,Z2030⟩,⟨(R u57 Z3020 57),(R (R Z7654 u85 85) u101 101),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R u69 Z4644 69)⟩,⟨⟨(R u57 Z1254 57),Z5694,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2270 107),(R Z6942 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3413,Z5037⟩⟩,⟨⟨⟨Z460,Z5345,Z460,Z460⟩,⟨Z1637,Z6018,Z1637,Z1637⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7228 u28 28) u85 85),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R u69 Z4084 69)⟩,⟨⟨(R u7 Z713 7),Z5459,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1837,(R (R Z6715 u70 70) u77 77),Z1837,Z1837⟩,⟨Z2837,(R Z7491 u28 28),Z2837,Z2837⟩,(R u69 Z4416 69)⟩,⟨⟨(R Z1044 u5 5),Z5596,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2070,Z6849,Z2070,Z2070⟩,⟨(R u126 Z3202 126),(R Z7712 u101 101),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R u69 Z4716 69)⟩,⟨⟨Z1341,Z5733,Z1341,Z1341⟩,⟨Z2310,(R Z6988 u70 70),Z2310,Z2310⟩,Z3471,Z5210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5216,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5744,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z6995 u28 28) u70 70) u101 101),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3500⟩,⟨⟨(R u76 Z482 76),Z5353,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1654 u94 94),(R (R Z6054 u70 70) u85 85),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2607 u116 116),(R (R Z7251 u28 28) u101 101),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R u69 Z4108 69)⟩,⟨⟨(R u7 Z722 7),Z5467,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1855,(R Z6720 u70 70),Z1855,Z1855⟩,⟨Z2852,(R Z7505 u85 85),Z2852,Z2852⟩,(R u69 Z4444 69)⟩,⟨⟨Z1077,Z5615,Z1077,Z1077⟩,⟨(R (R Z2080 u72 72) u103 103),Z6859,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u127 Z3245 127),(R (R Z7735 u28 28) u101 101),(R u127 Z3245 127),(R u127 Z3245 127)⟩,Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5260,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5776,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2401,(R Z7047 u101 101),Z2401,Z2401⟩,Z3608⟩,⟨⟨(R u76 Z582 76),Z5378,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1729,(R Z6326 u101 101),Z1729,Z1729⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7316 u77 77),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,(R u69 Z4240 69)⟩,⟨⟨(R u1 Z817 1),Z5495,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1893 u5 5),(R Z6766 u77 77),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2914,(R Z7577 u85 85),Z2914,Z2914⟩,(R u69 Z4504 69)⟩,⟨⟨(R u7 Z1139 7),Z5653,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6894 u70 70),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3304 126),(R Z7782 u101 101),(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4963⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5296,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5835,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7089 u101 101),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3691⟩,⟨⟨Z602,Z5415,Z602,Z602⟩,⟨Z1766,(R (R Z6486 u85 85) u116 116),Z1766,Z1766⟩,⟨Z2719,(R (R Z7355 u28 28) u77 77),Z2719,Z2719⟩,(R u69 Z4316 69)⟩,⟨⟨Z932,Z5528,Z932,Z932⟩,⟨(R (R Z1974 u70 70) u101 101),Z6805,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u121 Z2951 121),(R (R Z7637 u85 85) u101 101),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R u69 Z4576 69)⟩,⟨⟨(R u84 Z1221 84),Z5681,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R u107 Z2238 107) u123 123),(R (R Z6924 u70 70) u77 77),(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3359,Z7831,Z3359,Z3359⟩,Z5002⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5324,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u127 Z1583 127),Z5869,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u57 Z2512 57),(R Z7159 u101 101),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R u69 Z3918 69)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5446,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1826,Z6610,Z1826,Z1826⟩,⟨(R u126 Z2812 126),(R Z7444 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R u69 Z4372 69)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5578,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2042,(R Z6826 u85 85),Z2042,Z2042⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7667 u85 85) u101 101),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,Z4665⟩,⟨⟨(R (R Z1282 u73 73) u81 81),Z5700,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z6957 u70 70) u116 116),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3427,Z5045⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5223,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1384,Z5761,Z1384,Z1384⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),(R Z7001 u70 70),(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩,Z3506⟩,⟨⟨(R Z514 u12 12),Z5358,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1663 1),(R (R Z6078 u70 70) u101 101),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u116 116),(R (R Z7281 u101 101) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R u69 Z4196 69)⟩,⟨⟨Z761,Z5471,Z761,Z761⟩,⟨(R Z1865 u116 116),(R Z6728 u70 70),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2874 u87 87) u103 103),Z7513,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R u69 Z4460 69)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5633,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2091 57),Z6866,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7743 u28 28),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,Z4942⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5270,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5784,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u107 Z2428 107),(R Z7059 u77 77),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3632⟩,⟨⟨(R u76 Z586 76),Z5392,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1735,Z6358,Z1735,Z1735⟩,⟨(R Z2665 u123 123),(R (R Z7332 u77 77) u85 85),(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R u69 Z4260 69)⟩,⟨⟨Z873,Z5501,Z873,Z873⟩,⟨Z1928,(R Z6770 u77 77),Z1928,Z1928⟩,⟨(R Z2926 u116 116),(R (R Z7591 u28 28) u101 101),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R u69 Z4524 69)⟩,⟨⟨(R u7 Z1146 7),Z5658,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,(R (R Z6899 u70 70) u116 116),Z2185,Z2185⟩,⟨Z3319,(R Z7803 u101 101),Z3319,Z3319⟩,Z4979⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5304,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1553,Z5841,Z1553,Z1553⟩,⟨Z2490,(R Z7114 u85 85),Z2490,Z2490⟩,Z3756⟩,⟨⟨Z615,Z5431,Z615,Z615⟩,⟨(R Z1787 u43 43),Z6522,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z7360 u28 28) u77 77) u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R u69 Z4328 69)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5543,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R u7 Z1986 7),Z6810,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),(R (R Z7643 u28 28) u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R u69 Z4624 69)⟩,⟨⟨Z1235,Z5685,Z1235,Z1235⟩,⟨Z2242,(R (R Z6928 u70 70) u77 77),Z2242,Z2242⟩,⟨Z3378,(R Z7836 u101 101),Z3378,Z3378⟩,Z5015⟩⟩,⟨⟨⟨Z440,Z5330,Z440,Z440⟩,⟨Z1606,Z5986,Z1606,Z1606⟩,⟨(R u57 Z2525 57),(R (R Z7176 u77 77) u85 85),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R u69 Z4056 69)⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z5450,(R (R (R Z699 u70 70) u77 77) u94 94),(R (R (R Z699 u70 70) u77 77) u94 94)⟩,⟨Z1830,(R Z6646 u116 116),Z1830,Z1830⟩,⟨(R u126 Z2818 126),(R Z7450 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R u69 Z4392 69)⟩,⟨⟨Z1025,Z5588,Z1025,Z1025⟩,⟨Z2049,Z6836,Z2049,Z2049⟩,⟨(R (R Z3118 u116 116) u123 123),(R (R Z7674 u85 85) u101 101),(R (R Z3118 u116 116) u123 123),(R (R Z3118 u116 116) u123 123)⟩,(R u69 Z4684 69)⟩,⟨⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5709,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2279,(R (R Z6973 u70 70) u85 85),Z2279,Z2279⟩,Z3443,Z5195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5248,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1392 u123 123),Z5766,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u126 Z2384 126),(R (R Z7007 u70 70) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3522⟩,⟨⟨(R u76 Z573 76),Z5366,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1712,(R Z6162 u116 116),Z1712,Z1712⟩,⟨Z2620,(R Z7298 u77 77),Z2620,Z2620⟩,(R u69 Z4208 69)⟩,⟨⟨(R Z779 u12 12),Z5485,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1869 u116 116),(R Z6742 u101 101),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2888,(R (R Z7525 u28 28) u101 101),Z2888,Z2888⟩,(R u69 Z4484 69)⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),Z5638,(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6873 u101 101),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z7755 u28 28) u101 101),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,Z4954⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5275,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u76 Z1439 76),Z5821,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2454,(R Z7067 u77 77),Z2454,Z2454⟩,Z3645⟩,⟨⟨(R u76 Z591 76),Z5398,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1752,(R Z6394 u116 116),Z1752,Z1752⟩,⟨Z2671,(R (R Z7339 u77 77) u85 85),Z2671,Z2671⟩,(R u69 Z4276 69)⟩,⟨⟨(R Z885 u20 20),Z5509,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6783 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R Z2930 u116 116),(R Z7618 u101 101),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R u69 Z4540 69)⟩,⟨⟨Z1191,Z5664,Z1191,Z1191⟩,⟨(R u107 Z2220 107),(R (R Z6911 u70 70) u101 101),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3325,(R Z7810 u116 116),Z3325,Z3325⟩,Z4992⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5315,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1558,Z5850,Z1558,Z1558⟩,⟨Z2500,(R Z7133 u28 28),Z2500,Z2500⟩,Z3823⟩,⟨⟨(R Z623 u5 5),Z5436,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u107 Z1799 107),(R (R Z6546 u28 28) u101 101),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R Z2769 u85 85) u101 101) u125 125),(R (R Z7375 u77 77) u116 116),(R (R (R Z2769 u85 85) u101 101) u125 125),(R (R (R Z2769 u85 85) u101 101) u125 125)⟩,(R u69 Z4344 69)⟩,⟨⟨(R u84 Z1001 84),Z5560,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1995 7),Z6817,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7648 u28 28) u85 85),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R u69 Z4636 69)⟩,⟨⟨(R u57 Z1245 57),Z5690,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,(R Z6939 u70 70),Z2259,Z2259⟩,⟨Z3386,Z7845,Z3386,Z3386⟩,Z5033⟩⟩,⟨⟨⟨Z457,Z5340,Z457,Z457⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6002,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R Z2556 u81 81) u97 97),(R Z7209 u101 101),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,(R u69 Z4072 69)⟩,⟨⟨(R (R Z704 u70 70) u94 94),Z5456,(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,⟨Z1834,(R Z6694 u116 116),Z1834,Z1834⟩,⟨Z2829,(R Z7475 u101 101),Z2829,Z2829⟩,(R u69 Z4408 69)⟩,⟨⟨Z1032,Z5593,Z1032,Z1032⟩,⟨Z2056,(R Z6845 u28 28),Z2056,Z2056⟩,⟨(R Z3123 u116 116),(R (R Z7695 u28 28) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩,Z4701⟩,⟨⟨Z1338,Z5715,Z1338,Z1338⟩,⟨(R u76 Z2286 76),(R (R (R Z6980 u70 70) u85 85) u116 116),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3449,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5253,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u76 Z1423 76),Z5771,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u126 Z2391 126),(R (R Z7023 u70 70) u101 101),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3547⟩,⟨⟨(R u76 Z577 76),Z5374,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1723,(R Z6262 u77 77),Z1723,Z1723⟩,⟨(R Z2635 u179 179),(R (R Z7308 u77 77) u85 85),(R Z2635 u179 179),(R Z2635 u179 179)⟩,(R u69 Z4224 69)⟩,⟨⟨Z800,Z5490,Z800,Z800⟩,⟨Z1876,Z6755,Z1876,Z1876⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7568 u28 28) u85 85),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R u69 Z4492 69)⟩,⟨⟨(R (R Z1128 u70 70) u94 94),Z5644,(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,⟨Z2151,(R Z6886 u70 70),Z2151,Z2151⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7766 u28 28) u116 116),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩,Z4959⟩⟩,⟨⟨⟨Z264,Z5289,Z264,Z264⟩,⟨Z1464,Z5826,Z1464,Z1464⟩,⟨Z2472,Z7075,Z2472,Z2472⟩,Z3663⟩,⟨⟨(R u76 Z595 76),Z5403,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6446,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2678,(R Z7349 u77 77),Z2678,Z2678⟩,(R u69 Z4296 69)⟩,⟨⟨(R u84 Z905 84),Z5524,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1962,Z6795,Z1962,Z1962⟩,⟨(R u57 Z2945 57),Z7623,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R u69 Z4560 69)⟩,⟨⟨(R Z1203 u20 20),Z5668,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2228 107),(R (R (R Z6920 u70 70) u77 77) u85 85),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3352,(R Z7818 u101 101),Z3352,Z3352⟩,Z4997⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5320,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1574,Z5858,Z1574,Z1574⟩,⟨Z2505,(R Z7146 u101 101),Z2505,Z2505⟩,Z3868⟩,⟨⟨Z654,Z5440,Z654,Z654⟩,⟨Z1821,Z6574,Z1821,Z1821⟩,⟨(R u126 Z2803 126),(R Z7417 u101 101),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R u69 Z4356 69)⟩,⟨⟨(R u84 Z1008 84),Z5570,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2032,(R Z6821 u85 85),Z2032,Z2032⟩,⟨(R u57 Z3022 57),(R (R Z7658 u85 85) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R u69 Z4652 69)⟩,⟨⟨Z1256,Z5695,Z1256,Z1256⟩,⟨(R u107 Z2271 107),(R (R Z6949 u28 28) u70 70),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3417,Z5040⟩⟩,⟨⟨⟨(R Z461 u12 12),Z5346,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1640,(R Z6022 u116 116),Z1640,Z1640⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7232 u85 85) u101 101),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R u69 Z4092 69)⟩,⟨⟨(R u7 Z714 7),Z5461,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1838,(R Z6716 u70 70),Z1838,Z1838⟩,⟨Z2848,(R Z7495 u101 101),Z2848,Z2848⟩,(R u69 Z4424 69)⟩,⟨⟨(R Z1046 u5 5),Z5606,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2073,(R Z6850 u101 101),Z2073,Z2073⟩,⟨(R u126 Z3204 126),Z7717,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R u69 Z4724 69)⟩,⟨⟨Z1358,Z5736,Z1358,Z1358⟩,⟨Z2313,(R (R Z6990 u70 70) u116 116),Z2313,Z2313⟩,Z3472,Z5211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5217,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1366 u28 28) u155 155),Z5745,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R Z2342 u101 101) u125 125),(R (R Z6996 u28 28) u70 70),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z3501⟩,⟨⟨Z485,Z5355,Z485,Z485⟩,⟨(R Z1655 u94 94),(R Z6058 u70 70),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2608 u116 116),(R (R Z7255 u28 28) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R u69 Z4112 69)⟩,⟨⟨(R u7 Z723 7),Z5468,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1857,(R Z6722 u70 70),Z1857,Z1857⟩,⟨(R u127 Z2853 127),(R (R Z7506 u85 85) u101 101),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R u69 Z4448 69)⟩,⟨⟨Z1079,Z5626,Z1079,Z1079⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6861 u116 116),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u127 Z3246 127),(R Z7737 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩,Z4937⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5263,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1429 84),Z5777,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2403,(R Z7053 u77 77),Z2403,Z2403⟩,Z3609⟩,⟨⟨(R u76 Z583 76),Z5379,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1730,Z6338,Z1730,Z1730⟩,⟨(R (R Z2661 u116 116) u123 123),(R (R Z7322 u28 28) u77 77),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,(R u69 Z4244 69)⟩,⟨⟨(R u1 Z823 1),Z5496,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1894 u5 5),(R (R Z6767 u77 77) u85 85),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2920,(R Z7582 u101 101),Z2920,Z2920⟩,Z4505⟩,⟨⟨(R u7 Z1141 7),Z5655,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2175,(R (R Z6895 u70 70) u101 101),Z2175,Z2175⟩,⟨(R u126 Z3305 126),(R (R Z7785 u101 101) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z4964⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5298,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u125 125),Z5838,(R (R (R Z1495 u85 85) u94 94) u125 125),(R (R (R Z1495 u85 85) u94 94) u125 125)⟩,⟨Z2484,(R Z7101 u101 101),Z2484,Z2484⟩,Z3696⟩,⟨⟨Z603,Z5423,Z603,Z603⟩,⟨Z1768,(R Z6494 u28 28),Z1768,Z1768⟩,⟨Z2735,(R (R (R Z7356 u28 28) u77 77) u101 101),Z2735,Z2735⟩,(R u69 Z4320 69)⟩,⟨⟨(R Z938 u20 20),Z5529,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1975 u70 70) u101 101),(R Z6806 u85 85),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R u121 Z2952 121),(R Z7639 u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R u69 Z4580 69)⟩,⟨⟨Z1223,Z5682,Z1223,Z1223⟩,⟨(R (R u107 Z2239 107) u123 123),(R (R Z6925 u70 70) u77 77),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3372,(R Z7833 u101 101),Z3372,Z3372⟩,Z5008⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5325,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u127 Z1586 127),(R Z5954 u70 70),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u57 Z2518 57),(R (R Z7161 u101 101) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R u69 Z3934 69)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5447,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1827,Z6614,Z1827,Z1827⟩,⟨(R u126 Z2813 126),(R Z7446 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R u69 Z4376 69)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5579,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2044,(R Z6828 u85 85),Z2044,Z2044⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7668 u85 85),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R u69 Z4668 69)⟩,⟨⟨Z1288,Z5702,Z1288,Z1288⟩,⟨(R u107 Z2276 107),(R (R Z6965 u70 70) u101 101),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3428,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5227,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1389 u123 123),Z5762,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u126 Z2377 126),(R (R Z7003 u70 70) u101 101),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3517⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5360,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u1 Z1666 1),(R (R Z6094 u70 70) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z7283,Z2613,Z2613⟩,(R u69 Z4200 69)⟩,⟨⟨Z768,Z5481,Z768,Z768⟩,⟨Z1866,(R Z6730 u70 70),Z1866,Z1866⟩,⟨Z2878,(R Z7516 u101 101),Z2878,Z2878⟩,(R u69 Z4464 69)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5634,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2093 57),Z6868,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R Z7748 u28 28) u101 101),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,Z4946⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5272,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1435 84),Z5786,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u127 Z2430 127),(R Z7061 u77 77),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3635⟩,⟨⟨(R u76 Z587 76),Z5394,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1736,Z6370,Z1736,Z1736⟩,⟨Z2667,(R (R (R Z7333 u28 28) u77 77) u85 85),Z2667,Z2667⟩,(R u69 Z4264 69)⟩,⟨⟨Z881,Z5503,Z881,Z881⟩,⟨Z1931,(R Z6771 u77 77),Z1931,Z1931⟩,⟨(R Z2927 u116 116),(R (R Z7595 u28 28) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R u69 Z4528 69)⟩,⟨⟨(R u7 Z1148 7),Z5659,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2186,(R Z6900 u70 70),Z2186,Z2186⟩,⟨Z3321,(R Z7804 u101 101),Z3321,Z3321⟩,Z4985⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5305,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1554,Z5844,Z1554,Z1554⟩,⟨Z2493,(R Z7122 u101 101),Z2493,Z2493⟩,Z3757⟩,⟨⟨Z618,Z5432,Z618,Z618⟩,⟨Z1788,(R Z6526 u116 116),Z1788,Z1788⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7363 u77 77),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4329⟩,⟨⟨(R u84 Z997 84),Z5544,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1990 7),(R Z6812 u101 101),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R (R Z7645 u28 28) u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4625⟩,⟨⟨(R u57 Z1239 57),Z5687,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,(R (R Z6934 u70 70) u85 85),Z2253,Z2253⟩,⟨Z3382,(R Z7837 u101 101),Z3382,Z3382⟩,Z5016⟩⟩,⟨⟨⟨Z446,Z5332,Z446,Z446⟩,⟨Z1614,(R Z5990 u28 28),Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R (R Z7178 u28 28) u77 77),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R u69 Z4060 69)⟩,⟨⟨(R (R Z701 u77 77) u94 94),Z5451,(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨Z1831,Z6650,Z1831,Z1831⟩,⟨Z2825,(R Z7455 u101 101),Z2825,Z2825⟩,(R u69 Z4396 69)⟩,⟨⟨Z1027,Z5590,Z1027,Z1027⟩,⟨Z2050,Z6838,Z2050,Z2050⟩,⟨(R (R Z3119 u116 116) u123 123),(R (R (R Z7676 u85 85) u101 101) u116 116),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩,(R u69 Z4688 69)⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5710,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u76 Z2281 76),(R (R Z6974 u70 70) u85 85),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3445,Z5196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5250,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1393 u123 123),Z5768,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u126 Z2386 126),(R (R Z7010 u70 70) u101 101),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3524⟩,⟨⟨(R u76 Z574 76),Z5368,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1713,Z6202,Z1713,Z1713⟩,⟨Z2623,(R Z7300 u77 77),Z2623,Z2623⟩,(R u69 Z4212 69)⟩,⟨⟨(R Z780 u12 12),Z5486,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1870 u116 116),(R Z6746 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2897,Z7532,Z2897,Z2897⟩,Z4485⟩,⟨⟨(R (R Z1124 u85 85) u94 94),Z5639,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u121 Z2115 121),Z6874,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R (R Z7757 u28 28) u101 101) u116 116),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩,Z4955⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z5285,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5823,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2459,(R Z7070 u85 85),Z2459,Z2459⟩,Z3647⟩,⟨⟨(R u76 Z592 76),Z5399,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1755,Z6418,Z1755,Z1755⟩,⟨Z2672,(R (R Z7343 u28 28) u77 77),Z2672,Z2672⟩,(R u69 Z4284 69)⟩,⟨⟨(R Z887 u20 20),Z5516,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6787 u101 101),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2939 57),(R Z7620 u101 101),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R u69 Z4544 69)⟩,⟨⟨Z1196,Z5665,Z1196,Z1196⟩,⟨(R u107 Z2222 107),(R (R Z6917 u70 70) u77 77),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3326,(R Z7813 u116 116),Z3326,Z3326⟩,Z4994⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5316,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1559,Z5854,Z1559,Z1559⟩,⟨Z2501,(R (R Z7135 u28 28) u116 116),Z2501,Z2501⟩,Z3824⟩,⟨⟨(R Z625 u5 5),Z5437,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z6562 u28 28) u116 116),(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R (R (R Z2770 u85 85) u101 101) u125 125),(R (R Z7383 u77 77) u101 101),(R (R (R Z2770 u85 85) u101 101) u125 125),(R (R (R Z2770 u85 85) u101 101) u125 125)⟩,Z4345⟩,⟨⟨(R u84 Z1002 84),Z5561,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1996 7),(R Z6818 u85 85),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7650 u28 28) u85 85) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R u69 Z4640 69)⟩,⟨⟨(R u57 Z1248 57),Z5691,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2264 u12 12) u43 43),(R (R Z6940 u70 70) u101 101),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3388,Z5034⟩⟩,⟨⟨⟨Z458,Z5342,Z458,Z458⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z6006 u101 101),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨Z2560,(R Z7221 u101 101),Z2560,Z2560⟩,(R u69 Z4076 69)⟩,⟨⟨(R u7 Z707 7),Z5457,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1835,(R Z6702 u116 116),Z1835,Z1835⟩,⟨Z2831,(R Z7476 u101 101),Z2831,Z2831⟩,(R u69 Z4412 69)⟩,⟨⟨Z1038,Z5594,Z1038,Z1038⟩,⟨Z2067,(R (R Z6846 u28 28) u116 116),Z2067,Z2067⟩,⟨(R u126 Z3200 126),Z7698,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R u69 Z4704 69)⟩,⟨⟨(R Z1339 u94 94),Z5726,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2288 76),(R Z6983 u70 70),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3469,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5254,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1425 84),Z5772,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2393 126),(R (R (R Z7025 u70 70) u101 101) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3550⟩,⟨⟨(R u76 Z578 76),Z5375,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1724,(R (R Z6286 u77 77) u116 116),Z1724,Z1724⟩,⟨Z2651,(R Z7309 u77 77),Z2651,Z2651⟩,(R u69 Z4228 69)⟩,⟨⟨(R u76 Z803 76),Z5491,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1879,(R Z6758 u101 101),Z1879,Z1879⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7570 u85 85),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,(R u69 Z4496 69)⟩,⟨⟨(R u7 Z1132 7),Z5645,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6889 u70 70) u85 85),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3301 126),(R Z7770 u101 101),(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4960⟩⟩,⟨⟨⟨Z265,Z5290,Z265,Z265⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5829,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7076 u101 101),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3665⟩,⟨⟨(R u76 Z596 76),Z5405,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6450 u85 85),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2680,(R Z7352 u77 77),Z2680,Z2680⟩,(R u69 Z4300 69)⟩,⟨⟨Z908,Z5525,Z908,Z908⟩,⟨(R Z1971 u101 101),Z6799,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u57 Z2946 57),(R (R Z7633 u28 28) u85 85),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R u69 Z4564 69)⟩,⟨⟨(R Z1205 u20 20),Z5669,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2230 107),(R (R Z6921 u70 70) u77 77),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3353,(R Z7819 u101 101),Z3353,Z3353⟩,Z4998⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5321,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1577 u63 63),Z5860,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2506,Z7147,Z2506,Z2506⟩,(R u69 Z3906 69)⟩,⟨⟨Z657,Z5441,Z657,Z657⟩,⟨Z1822,Z6590,Z1822,Z1822⟩,⟨(R u126 Z2806 126),(R (R Z7424 u28 28) u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R u69 Z4360 69)⟩,⟨⟨(R u84 Z1010 84),Z5572,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2036,(R Z6822 u85 85),Z2036,Z2036⟩,⟨(R u57 Z3033 57),(R Z7660 u85 85),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R u69 Z4656 69)⟩,⟨⟨(R u121 Z1265 121),Z5696,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6950 u70 70),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3422,Z5042⟩⟩,⟨⟨⟨(R Z462 u12 12),Z5347,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1649,(R (R Z6038 u70 70) u77 77),Z1649,Z1649⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7239,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R u69 Z4096 69)⟩,⟨⟨(R u7 Z716 7),Z5462,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1845,(R Z6717 u70 70),Z1845,Z1845⟩,⟨(R Z2849 u63 63),(R Z7501 u85 85),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R u69 Z4428 69)⟩,⟨⟨(R Z1047 u5 5),Z5610,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R Z2077 u103 103),Z6856,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u126 Z3205 126),(R Z7719 u101 101),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4922⟩,⟨⟨(R (R Z1362 u28 28) u155 155),Z5738,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6991 u70 70),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3489,Z5212⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29527 ok29527)
