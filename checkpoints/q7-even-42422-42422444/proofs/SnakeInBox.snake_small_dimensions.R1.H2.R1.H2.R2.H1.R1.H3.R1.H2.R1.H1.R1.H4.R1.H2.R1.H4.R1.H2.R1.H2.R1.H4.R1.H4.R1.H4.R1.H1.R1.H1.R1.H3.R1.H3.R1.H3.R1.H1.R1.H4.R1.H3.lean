import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s32688 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83567984181259) (lf 936849889374634032) (lf 57349)) (node (lf 11611185315) (lf 963864884029259820) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 9371981922920320254016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856716849) (lf 1103503968053215306) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 80999653353768227677749252) (lf 7379472332187444281368) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 98961684267060) (lf 130304007577741) (lf 130304007577741)) (node (lf 16107962577) (lf 1117015860944044108) (lf 16107962577) (lf 16107962577)) (node (lf 2007229) (lf 7453340364479616499720) (lf 2007229) (lf 2007229))) (node (node (lf 30238247673875) (lf 8412679151501408124952) (lf 30238247673875) (lf 30238247673875)) (node (lf 30239992635415) (lf 100061195894838) (lf 30239992635415) (lf 30239992635415)) (node (lf 745501) (lf 9150612004428334268512) (lf 745501) (lf 745501)) (node (lf 3277079) (lf 7010483405318030360596) (lf 3277079) (lf 3277079))) (node (node (lf 103914654638221) (lf 1008892084881031196) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575607) (lf 131948912214074) (lf 12953575607) (lf 12953575607)) (node (lf 7449927779) (lf 1103489670912180246) (lf 7449927779) (lf 7449927779)) (node (lf 3195205) (lf 8191093047033168429088) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 1008906378532012039) (lf 999903583229689918) (lf 1335443)) (node (lf 56628540137507) (lf 8412697176895033917484) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120453641) (lf 1035937872303784008) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 6051207670890045292552) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 8855247886883911794712) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 8412679166894570913844) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 1144031961552699476) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249067249) (lf 6493920523659648335884) (lf 17249067249) (lf 17249067249))) (node (node (lf 13745439023113) (lf 774704902915325980) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 8043744286519220420662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913288357932669026382) (lf 1103458883646619656) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3277089) (lf 999900282278887444) (lf 3277089) (lf 3277089))) (node (node (lf 1827007) (lf 8265123215508996046876) (lf 1827007) (lf 1827007)) (node (lf 106115557171377) (lf 1144039658134208570) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365720617126) (lf 1103490771094913056) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260753) (lf 7231979448788838760480) (lf 3260753) (lf 3260753)))) (node (node (node (lf 10000343173) (lf 117653516222471) (lf 7674755369545411149892) (lf 10000343173)) (node (lf 12416508041) (lf 819754093328646196) (lf 12416508041) (lf 12416508041)) (node (lf 99739700883462732043010058) (lf 8486529204579442917448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 6493974564656153624584) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 1008889885857628184) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 9371981916323250487348) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1080990361923141716) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 6051252709085342334988) (lf 3260675) (lf 3260675))) (node (node (lf 12416393365) (lf 7084369465202851627036) (lf 12416393365) (lf 12416393365)) (node (lf 136902151184565) (lf 9371981917422762115126) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101321425) (lf 1103512759717183496) (lf 15101321425) (lf 15101321425)) (node (lf 3309867) (lf 6494019608349008805910) (lf 3309867) (lf 3309867))) (node (node (lf 15101075617) (lf 810742494819418156) (lf 15101075617) (lf 15101075617)) (node (lf 13624713411) (lf 1008911876090331200) (lf 13624713411) (lf 13624713411)) (node (lf 16040960203) (lf 1103490771497566246) (lf 16040960203) (lf 16040960203)) (node (lf 3457381) (lf 7453340379872779288612) (lf 3457381) (lf 3457381)))) (node (node (node (lf 40133852274697) (lf 1117024657037197319) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994520702000933650442) (lf 7379562419573154644020) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 136347495596108) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 7231889363602151653384) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801122309) (lf 8855337958876459368472) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 864791189114060854) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136354475868312) (lf 9150611998930776129622) (lf 136354475868312) (lf 136354475868312)) (node (lf 3195149) (lf 882806691430170636) (lf 3195149) (lf 3195149))) (node (node (lf 119857237680274) (lf 8265006121918684200988) (lf 119857237680274) (lf 119857237680274)) (node (lf 12685058221) (lf 1008916274136809530) (lf 12685058221) (lf 12685058221)) (node (lf 1892579) (lf 1103473178103300116) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 7010483408616565243930) (lf 3424567) (lf 3424567))) (node (node (lf 15235063971) (lf 9371765739143089799212) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 9371909865326282195008) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1957999) (lf 134703329247300) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 1071957877524906022) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548869) (lf 85767544340491) (lf 7305766433879904206896) (lf 548869)) (node (lf 125906229436579) (lf 1035922479140929580) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 963880277192048712) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507191877809) (lf 5903588682303826657288) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 94568470126724) (lf 8412490000317058220056) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707655931444491223180) (lf 1035926877187440692) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 1117018059967332428) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 7674728314962298044424) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256777027746147745798) (lf 8486511163792654336024) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11437260579116744491030) (lf 1035927976699068470) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 696397) (lf 9150666047623862812768) (lf 696397) (lf 696397)) (node (lf 3424537) (lf 6272631656766815633428) (lf 3424537) (lf 3424537))) (node (node (lf 846764701413228684) (lf 1116978477548535836) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139650863194294) (lf 1080981565829988410) (lf 139650863194294) (lf 139650863194294)) (node (lf 61029808365607) (lf 1103503964563554326) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211591) (lf 828755800662294560) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 123151745236999) (lf 936856486981271620) (lf 1089541)) (node (lf 10847144912192639614982) (lf 8412724198492798189612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4899512329) (lf 8043744296414825070664) (lf 4899512329) (lf 4899512329)) (node (lf 2023669) (lf 7010438362724686807048) (lf 2023669) (lf 2023669))) (node (node (lf 3288473609) (lf 7084369463003828371480) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446959) (lf 8486484157588052852788) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248672326) (lf 1080983764853276756) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249018081) (lf 7305577262904345001996) (lf 17249018081) (lf 17249018081))) (node (node (lf 1261021641035644936) (lf 6715425576528734748700) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651826838) (lf 8486484158687564480566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862871) (lf 1103469878763061256) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195173) (lf 6051252714582900473878) (lf 3195173) (lf 3195173))) (node (node (lf 53328528777241) (lf 8486511165991677591580) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197630113) (lf 1144046255204073530) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913040457) (lf 1103475378200330276) (lf 6913040457) (lf 6913040457)) (node (lf 3473749) (lf 7305658340891777351716) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074117765) (lf 126450682986503) (lf 8191291226307494019142) (lf 11074117765)) (node (lf 12416589961) (lf 8486322028001467220020) (lf 12416589961) (lf 12416589961)) (node (lf 14631395522) (lf 8855473093253559795784) (lf 14631395522) (lf 14631395522)) (node (lf 8121147495) (lf 6125057697579801018376) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 864774696439644184) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 900819985864540214) (lf 3959873587) (lf 3959873587)) (node (lf 16711868617) (lf 1144046255204073556) (lf 16711868617) (lf 16711868617)) (node (lf 3350935) (lf 7010483400919983849484) (lf 3350935) (lf 3350935))) (node (node (lf 12416393353) (lf 8264961085922410414108) (lf 12416393353) (lf 12416393353)) (node (lf 12953526425) (lf 900825483422728250) (lf 12953526425) (lf 12953526425)) (node (lf 17248821457) (lf 1103472078054785036) (lf 17248821457) (lf 17248821457)) (node (lf 3244337) (lf 7674638250666331865110) (lf 3244337) (lf 3244337))) (node (node (lf 123708011454617) (lf 7896017206044386557996) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161600707) (lf 1116998268757835840) (lf 14161600707) (lf 14161600707)) (node (lf 15235375275) (lf 1103478677137915946) (lf 15235375275) (lf 15235375275)) (node (lf 3228009) (lf 8781532974780047196196) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9740205143286557491204) (lf 7084252369413516525592) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 8412580087702768582708) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1080981565829988428) (lf 7449731143) (lf 7449731143)) (node (lf 16577781975) (lf 7231916385199915925512) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 1026904284635693080) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996995749) (lf 8412580088802280210486) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232909905947) (lf 9150666042126304673878) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 7231979437793722482700) (lf 3326221) (lf 3326221))) (node (node (lf 2214830107) (lf 9371810766343270563868) (lf 2214830107) (lf 2214830107)) (node (lf 35738356244535) (lf 1144024264971190330) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859747) (lf 1103486372243030036) (lf 1859747) (lf 1859747)) (node (lf 3440955) (lf 828753601236353050) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 1080958476085575724) (lf 12013887651) (lf 12013887651)) (node (lf 125907571876035) (lf 8855419045659984740416) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438291535) (lf 134706147819630) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506553) (lf 8781650069469870669862) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 94563637493771) (lf 7674728336952530599984) (lf 548875)) (node (lf 12148056197) (lf 981879282807242796) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575462789314) (lf 1035937872303718472) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1153054011731837104) (lf 5682263782215928414216) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 139271) (lf 6715425574329711493144) (lf 139271) (lf 139271)) (node (lf 3288719403) (lf 963869282075836468) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 1144040757645852748) (lf 6107586627) (lf 6107586627)) (node (lf 140204310388927) (lf 7674755336560062316552) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12282175639) (lf 8855464059666025971736) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503480342) (lf 963870381587464246) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690034775) (lf 9371981942711529554020) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 7305676346494193844244) (lf 3195163) (lf 3195163))) (node (node (lf 1319063) (lf 1026906483659014172) (lf 1319063) (lf 1319063)) (node (lf 175926223028256) (lf 1117012562409111610) (lf 175926223028256) (lf 175926223028256)) (node (lf 127008828350631) (lf 1103489671180615706) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342663) (lf 7010555469509138186272) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 1026926274868150279) (lf 1071965575314260038) (lf 4630585349)) (node (lf 15503515811) (lf 9371972904725949218860) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 9371909869724328706120) (lf 14027399367) (lf 14027399367)) (node (lf 2023651) (lf 5903651732698609958920) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 8412535036313332006936) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 8855446060660679245876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134423) (lf 1035951066443415636) (lf 14430134423) (lf 14430134423)) (node (lf 17248821441) (lf 8781316788803793485836) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715094462613) (lf 810733700471226396) (lf 101715094462613) (lf 101715094462613)) (node (lf 136901614297269) (lf 8412724203990356328502) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967070935) (lf 1103478674856214536) (lf 14967070935) (lf 14967070935)) (node (lf 3227943) (lf 7231844335302459260950) (lf 3227943) (lf 3227943))) (node (node (lf 10625612834976674545680) (lf 8486529180390187106332) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 9445602264933595480224) (lf 7896107289032050409536) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121098341) (lf 1103489671851704356) (lf 8121098341) (lf 8121098341)) (node (lf 3408215) (lf 7453250307880231714852) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221798021) (lf 136347495596043) (lf 13221798021) (lf 13221798021)) (node (lf 101166211170440) (lf 864790088797077556) (lf 101166211170440) (lf 101166211170440)) (node (lf 5167996941) (lf 9372026963314640552008) (lf 5167996941) (lf 5167996941)) (node (lf 8523800663) (lf 7453223270889304653832) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 8486367048604578218008) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 981884780365168694) (lf 12148170915) (lf 12148170915)) (node (lf 15101141145) (lf 8486484176279750525014) (lf 15101141145) (lf 15101141145)) (node (lf 3383707) (lf 828753600296828940) (lf 3383707) (lf 3383707))) (node (node (lf 10404224881745549475850) (lf 900805692213379100) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 34638576050203) (lf 1008911876090232890) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 134702523580428) (lf 1859683) (lf 1859683)) (node (lf 3375413) (lf 936849887629803542) (lf 3375413) (lf 3375413))) (node (node (lf 2885984291) (lf 7084369473998944649260) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 1008911876090396736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129757540335786) (lf 1103486374122078256) (lf 129757540335786) (lf 129757540335786)) (node (lf 3309935) (lf 828755801064947750) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13490135177) (lf 7895909108658213191704) (lf 13490135177) (lf 13490135177)) (node (lf 1351106279510458404) (lf 900818886621462580) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53331750395977) (lf 1026940568519524428) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 855785093397463048) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 1143997876692156440) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 9371810780636921724982) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489244874) (lf 8855446081551400173658) (lf 122060489244874) (lf 122060489244874)) (node (lf 3260687) (lf 7674521155976508391444) (lf 3260687) (lf 3260687))) (node (node (lf 18143888187405) (lf 8265042150715703230492) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956087) (lf 125351037075514) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778560549) (lf 1103503964429336596) (lf 6778560549) (lf 6778560549)) (node (lf 3309887) (lf 855785094605422618) (lf 3309887) (lf 3309887))) (node (node (lf 29140078338083) (lf 8412580083304722071596) (lf 29140078338083) (lf 29140078338083)) (node (lf 1026930679425286276) (lf 8855446067257749012544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194343) (lf 1103492972534120516) (lf 16175194343) (lf 16175194343)) (node (lf 3416479) (lf 855785095679164458) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98961684070411) (lf 882809992917844030) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 1080958476085788716) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 963880277192114248) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153054011597390000) (lf 6493920521460625080328) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 385031) (lf 810731501447970840) (lf 385031) (lf 385031)) (node (lf 3154468903) (lf 1035926877187506228) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1026938369496236116) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708849987774) (lf 5903624713299868942348) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14429905047) (lf 9371981900930087698456) (lf 14429905047) (lf 14429905047)) (node (lf 105015777091735) (lf 1035927976699134006) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451415) (lf 9150666050922397696102) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326235) (lf 855785094202769428) (lf 3326235) (lf 3326235))) (node (node (lf 1564827) (lf 1144000075715477532) (lf 1564827) (lf 1564827)) (node (lf 106115691389105) (lf 1144037459110920250) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846534) (lf 1103478676466827296) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342667) (lf 882806692772347936) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483200005) (lf 5637767179) (lf 7305793463174249873470) (lf 2483200005)) (node (lf 12416508069) (lf 9372062976718496792620) (lf 12416508069) (lf 12416508069)) (node (lf 114912455598217) (lf 8855419050058031251528) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859763) (lf 7453178234893030866952) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 900803493190123544) (lf 5570207763) (lf 5570207763)) (node (lf 16174686381) (lf 9150611980239078457396) (lf 16174686381) (lf 16174686381)) (node (lf 14430036119) (lf 1035953265466703956) (lf 14430036119) (lf 14430036119)) (node (lf 3195139) (lf 7674521151578461880332) (lf 3195139) (lf 3195139))) (node (node (lf 88520954912905) (lf 8855247889082935050268) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639129) (lf 8486529194683838267446) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 1103490769484300296) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7453223278585886048278) (lf 3162411) (lf 3162411))) (node (node (lf 10805813401) (lf 8855473069064303984668) (lf 10805813401) (lf 10805813401)) (node (lf 4765294659) (lf 9371846814931498893376) (lf 4765294659) (lf 4765294659)) (node (lf 1621357445350457416) (lf 1103478676869480486) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3277151) (lf 855785095276511268) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 1026943867054456843) (lf 319495) (lf 319495)) (node (lf 32438747504683) (lf 1026919677798334516) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 123151745450060) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 7305658325498614562824) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 900803493995544600) (lf 46731190542357) (lf 46731190542357)) (node (lf 819754100241744018) (lf 1080963973643714614) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123159665246360) (lf 8486511197877514797142) (lf 123159665246360) (lf 123159665246360)) (node (lf 3260681) (lf 828759097855049740) (lf 3260681) (lf 3260681))) (node (node (lf 10537361555) (lf 1035913683047759900) (lf 10537361555) (lf 10537361555)) (node (lf 1414162721943142426) (lf 1116998268757737530) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504023779) (lf 1103496267310956556) (lf 15504023779) (lf 15504023779)) (node (lf 3506485) (lf 8781541974282720559126) (lf 3506485) (lf 3506485))) (node (node (lf 87650737709102135901454371) (lf 8043600165833586163756) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55530505183301) (lf 1116998268757901376) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941677) (lf 1103496269726875696) (lf 1941677) (lf 1941677)) (node (lf 3391859) (lf 891813892429758502) (lf 3391859) (lf 3391859)))) (node (node (node (lf 352267) (lf 9150287705672744402968) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 8486403092794760036404) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353737) (lf 1144034160575987788) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105589) (lf 936849886690279432) (lf 2105589) (lf 2105589))) (node (node (lf 810731505810817156) (lf 1035911484024717336) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 8412616117599299239990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999919527894007962) (lf 9371972930014716657754) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227925) (lf 6051252713483388846100) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 9150485866255372320796) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216672815) (lf 119852807913530) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099004218327990436) (lf 1103473178237517846) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440961) (lf 6272631663363885400096) (lf 3440961) (lf 3440961))) (node (node (lf 55528894275589) (lf 900814489111822380) (lf 55528894275589) (lf 55528894275589)) (node (lf 1630279) (lf 8855464081656258527296) (lf 1630279) (lf 1630279)) (node (lf 139654084813030) (lf 1103496271203270726) (lf 139654084813030) (lf 139654084813030)) (node (lf 3441023) (lf 7453367404769078444074) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 90117) (lf 83568521052171) (lf 999900284157935664) (lf 90117)) (node (lf 12148056227) (lf 981879282807177260) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768226848774) (lf 9150666030031676768320) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7583965233) (lf 1103512764549021776) (lf 7583965233) (lf 7583965233))) (node (node (lf 81000833945388945089052676) (lf 774702703892070424) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 981883680853688372) (lf 130303739076749) (lf 130303739076749)) (node (lf 131956429430984) (lf 1144037459110920268) (lf 131956429430984) (lf 131956429430984)) (node (lf 1941693) (lf 7674701293364533772296) (lf 1941693) (lf 1941693))) (node (node (lf 47830433718291) (lf 8855401009271242670104) (lf 47830433718291) (lf 47830433718291)) (node (lf 34638307581975) (lf 981884780365316150) (lf 34638307581975) (lf 34638307581975)) (node (lf 794709) (lf 9371972933313251541088) (lf 794709) (lf 794709)) (node (lf 3293463) (lf 7231844334202947633172) (lf 3293463) (lf 3293463))) (node (node (lf 103914386137229) (lf 1026906483658948636) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200686117047) (lf 136347495596090) (lf 140200686117047) (lf 140200686117047)) (node (lf 7449927751) (lf 1103490770423824406) (lf 7449927751) (lf 7449927751)) (node (lf 3227973) (lf 828753601639006240) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 109955995090951) (lf 1071961177267748926) (lf 1597587)) (node (lf 56628540203047) (lf 8486484153190006341676) (lf 56628540203047) (lf 56628540203047)) (node (lf 4899528713) (lf 1080973869248577608) (lf 4899528713) (lf 4899528713)) (node (lf 811059) (lf 6272568599774962565128) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 9150395792063801491480) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 8855401024664405458996) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 1008926169741606996) (lf 1761367) (lf 1761367)) (node (lf 17249067233) (lf 828743704692031500) (lf 17249067233) (lf 17249067233))) (node (node (lf 18143619768329) (lf 774704903452196892) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 9371909859828724056118) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195735) (lf 1103463281693196296) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326241) (lf 7231979442191768993812) (lf 3326241) (lf 3326241))) (node (node (lf 999903581619568790) (lf 8412697168098940895260) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 106115288670369) (lf 1080990361923141690) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 1103492970118201376) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293521) (lf 828753601907441700) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074084997) (lf 117653516222475) (lf 8191291225207982391364) (lf 11074084997)) (node (lf 12416589989) (lf 819754093865517108) (lf 12416589989) (lf 12416589989)) (node (lf 12175202411205714526218) (lf 8855464086054305038408) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007221) (lf 828750301493461000) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 1026904284635545624) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 9150666023434607001652) (lf 3691421747) (lf 3691421747)) (node (lf 15101255881) (lf 1117019159478976596) (lf 15101255881) (lf 15101255881)) (node (lf 3293443) (lf 6272613637970259607564) (lf 3293443) (lf 3293443))) (node (node (lf 101715631349897) (lf 819740899189112860) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 9150666024534118629430) (lf 12416622745) (lf 12416622745)) (node (lf 17248821471) (lf 1103463281961631756) (lf 17248821471) (lf 17248821471)) (node (lf 3391789) (lf 7453250300183650320406) (lf 3391789) (lf 3391789))) (node (node (lf 106113677893785) (lf 7379508371979579588652) (lf 106113677893785) (lf 106113677893785)) (node (lf 14161584323) (lf 1026926274868248640) (lf 14161584323) (lf 14161584323)) (node (lf 16040878283) (lf 1103496269055787046) (lf 16040878283) (lf 16040878283)) (node (lf 3506533) (lf 7674701308757696561188) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9739988966106397196292) (lf 6346382606463792283672) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611234467) (lf 864790089602433076) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 139646433132620) (lf 6375989323) (lf 6375989323)) (node (lf 17114783975) (lf 7453250292487068925960) (lf 17114783975) (lf 17114783975))) (node (node (lf 83418980732527781374738436) (lf 9371846792941266337816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 169328347742228) (lf 864791189650931766) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794139) (lf 9371972927815693402198) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 891813890684928012) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 8412580074508629049372) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 1026930672914726970) (lf 12685058205) (lf 12685058205)) (node (lf 15504007363) (lf 1103475377126588436) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 7231844337501482516506) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 864785690750566444) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 8265123235300205346880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826572574823) (lf 134703463465030) (lf 69826572574823) (lf 69826572574823)) (node (lf 3408249) (lf 7231979452087373643814) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286727) (lf 900814488306286599) (lf 7453340386469849055280) (lf 286727)) (node (lf 12148121765) (lf 1080958476085723180) (lf 12148121765) (lf 12148121765)) (node (lf 127008023044291) (lf 981894675969966152) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507057660081) (lf 6051162634893771505672) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10470137988) (lf 8486276976612030644248) (lf 10470137988) (lf 10470137988)) (node (lf 8707709976289488486540) (lf 1080962874132234292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107619411) (lf 1144039658134208588) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563640414) (lf 8191237149027105013768) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10256777044238889312262) (lf 8855446045267516456984) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11437512784544503578662) (lf 1080963973643862070) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 696349) (lf 9372063005305799114848) (lf 696349) (lf 696349)) (node (lf 3490073) (lf 6493992585651732906004) (lf 3490073) (lf 3490073))) (node (node (lf 846763051944411276) (lf 1144000075715411996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 1144031961552699450) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 1103512760656707606) (lf 56631493189671) (lf 56631493189671)) (node (lf 3227975) (lf 7010528447911373914144) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 123151745237003) (lf 999906881764573252) (lf 872488965)) (node (lf 10847144912193109417990) (lf 8855446056262632734764) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436416009) (lf 8412679177889687191624) (lf 5436416009) (lf 5436416009)) (node (lf 2007267) (lf 7231799291609604079624) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 7379517368183718068248) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605713) (lf 8855419039062914973748) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856248672278) (lf 1117012562409111636) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018049) (lf 7453151215494289850380) (lf 17249018049) (lf 17249018049))) (node (node (lf 1261025489527685128) (lf 810733698726395932) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653868811560468630) (lf 8855419040162426601526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321431) (lf 1103472077786349576) (lf 15101321431) (lf 15101321431)) (node (lf 3227941) (lf 6493974572352735019030) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293661) (lf 8855446047466539712540) (lf 53330676293661) (lf 53330676293661)) (node (lf 7121298999747529801888) (lf 1144050653250650170) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121098343) (lf 1103478676735262756) (lf 8121098343) (lf 8121098343)) (node (lf 3490133) (lf 6494019616045590200356) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221601413) (lf 126450682986507) (lf 8781587036667273412678) (lf 13221601413)) (node (lf 828759099600830600) (lf 8855256909476329340980) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921925) (lf 9150620998433449492552) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 6272631650169745866760) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 864774696976515096) (lf 14161207443) (lf 14161207443)) (node (lf 3691405347) (lf 100060658876470) (lf 3691405347) (lf 3691405347)) (node (lf 14430052505) (lf 1144050653250650196) (lf 14430052505) (lf 14430052505)) (node (lf 3449251) (lf 7231844329804901122060) (lf 3449251) (lf 3449251))) (node (node (lf 6789122479188201341064) (lf 8412535038512355262492) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711688377) (lf 105558217064506) (lf 16711688377) (lf 16711688377)) (node (lf 15101206689) (lf 1103473177566429196) (lf 15101206689) (lf 15101206689)) (node (lf 3260721) (lf 855785094336987158) (lf 3260721) (lf 3260721))) (node (node (lf 1008911880453062808) (lf 8043591158634331406380) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15235342531) (lf 1144019866924712000) (lf 15235342531) (lf 15235342531)) (node (lf 130857723248842) (lf 134702523826218) (lf 130857723248842) (lf 130857723248842)) (node (lf 3309929) (lf 7674755351953225105444) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740205143287027277830) (lf 7379400274593406222360) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131661) (lf 8486367063997741006900) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1117010363385823308) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 7305703361494888349704) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657349) (lf 1035911484024651800) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915996995733) (lf 8486367065097252634678) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232909840411) (lf 9372026971011221946454) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 7305766414088694906892) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 900805692481929244) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 5637767226) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 1103489670777962516) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7453250302382673575962) (lf 3522875) (lf 3522875))) (node (node (lf 15235113123) (lf 1116987273641410604) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 9150566950839874437184) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438291503) (lf 1103489673596534846) (lf 69826438291503) (lf 69826438291503)) (node (lf 3539321) (lf 828759099868315690) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 286739) (lf 981879282806915079) (lf 7674755358550294872112) (lf 286739)) (node (lf 15369412773) (lf 1008900880974118956) (lf 15369412773) (lf 15369412773)) (node (lf 126458200129735) (lf 1080973869248512072) (lf 126458200129735) (lf 126458200129735)) (node (lf 1085498367919390896) (lf 5903624711100845686792) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 385041) (lf 810731499703140376) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 981883680853753908) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 1117024657037197388) (lf 14698602707) (lf 14698602707)) (node (lf 140203773386943) (lf 8191291192222633558024) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14429659287) (lf 9150611964845915668504) (lf 14429659287) (lf 14429659287)) (node (lf 101717107957927) (lf 981884780365381686) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701915) (lf 9150666049822886068324) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 7674611227969055965204) (lf 3244315) (lf 3244315))) (node (node (lf 1564833) (lf 1035913683047972892) (lf 1564833) (lf 1564833)) (node (lf 1441187619047604256) (lf 1026943867054456890) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726941383) (lf 1103472079396962336) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 7453277327278972731424) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 1080969471201902599) (lf 936859785516154954) (lf 1409392645)) (node (lf 15503646887) (lf 9150620983040286703660) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614601) (lf 8265123239698251857992) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023635) (lf 6493947543058389352456) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 8486322012608304431128) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 9150593965840568942644) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967038151) (lf 1080987063388209236) (lf 14967038151) (lf 14967038151)) (node (lf 9482770504547611443392) (lf 6051207673089068548108) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 10268893333) (lf 7896017197248293535772) (lf 10268893333) (lf 10268893333)) (node (lf 12953526455) (lf 8855446061760190873654) (lf 12953526455) (lf 12953526455)) (node (lf 17114587355) (lf 134702523547656) (lf 17114587355) (lf 17114587355)) (node (lf 3260711) (lf 6272631657866327261206) (lf 3260711) (lf 3260711))) (node (node (lf 10625756950164750401552) (lf 8855464061865049227292) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 9445602264933327044768) (lf 8043681241621995257920) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7584129097) (lf 1103490771363348516) (lf 7584129097) (lf 7584129097)) (node (lf 3424599) (lf 828759099465662500) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7231862348606289805445) (lf 1035945568885194759) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166882275464) (lf 900818886352912436) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436448837) (lf 9372062992111659581512) (lf 5436448837) (lf 5436448837)) (node (lf 8523800631) (lf 7674584199774221926408) (lf 8523800631) (lf 8523800631))) (node (node (lf 29138736029715) (lf 8855301930079440338968) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170899) (lf 1008906378532044854) (lf 12148170899) (lf 12148170899)) (node (lf 16711950489) (lf 8855419057754612645974) (lf 16711950489) (lf 16711950489)) (node (lf 3178761) (lf 6494019602851450667020) (lf 3178761) (lf 3178761))) (node (node (lf 10404368996933625331722) (lf 85767544586268) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1414164371814629418) (lf 1026926274868150330) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913040483) (lf 1103486371706159116) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 7231979443291280621590) (lf 3391797) (lf 3391797))) (node (node (lf 2886000675) (lf 7379517379178834346028) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1026926274868314176) (lf 1613893) (lf 1613893)) (node (lf 130857051963562) (lf 1103489672657010736) (lf 130857051963562) (lf 130857051963562)) (node (lf 3342703) (lf 828759099599880230) (lf 3342703) (lf 3342703)))) (node (node (node (lf 109961364447364) (lf 8412417942723020161048) (lf 109961364447364) (lf 109961364447364)) (node (lf 97318390292645) (lf 900818887158333492) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 1035947767908483148) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924214) (lf 882806691161735176) (lf 25233924214) (lf 25233924214))) (node (node (lf 6641530511650192507012) (lf 963853888913047576) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 900819986133090358) (lf 103915996881045) (lf 103915996881045)) (node (lf 122060489244826) (lf 8486529214475047567450) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293455) (lf 7010456383720266088468) (lf 3293455) (lf 3293455))) (node (node (lf 2214830101) (lf 8412616103305648078876) (lf 2214830101) (lf 2214830101)) (node (lf 69823350956079) (lf 131948912148538) (lf 69823350956079) (lf 69823350956079)) (node (lf 1603336999258325028) (lf 1103512760522489876) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 882806692369694746) (lf 3350935) (lf 3350935))) (node (node (lf 55528894275619) (lf 8855301941074556616748) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026930679425286276) (lf 9150593972437638709312) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114734831) (lf 1103496271069052996) (lf 17114734831) (lf 17114734831)) (node (lf 3359103) (lf 936849888971980842) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 1026919677798285319) (lf 891817192172601406) (lf 1204357)) (node (lf 125906229436549) (lf 1116987273641623596) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528773) (lf 981894675970031688) (lf 4899528773) (lf 4899528773)) (node (lf 974947) (lf 828743704423596040) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 7896017195049270280216) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 1080962874132299828) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1035945568885194836) (lf 14698569875) (lf 14698569875)) (node (lf 1153061708313116862) (lf 6051198665889813790732) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 963870386017198226) (lf 9150666008041444212760) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107859607) (lf 1080963973643927606) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451407) (lf 9372026979807314968678) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178785) (lf 882806691967041556) (lf 3178785) (lf 3178785))) (node (node (lf 1826971) (lf 8412679153700431380508) (lf 1826971) (lf 1826971)) (node (lf 106115691389089) (lf 1035953265466703930) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720846502) (lf 134702523744288) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178833) (lf 891813892027105312) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 126450682920971) (lf 7674728344649111994430) (lf 4630683653)) (node (lf 11208532105) (lf 819754092120686644) (lf 11208532105) (lf 11208532105)) (node (lf 13490495625) (lf 9371927884122838220872) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 7674539163777948139528) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 83567984459800) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 9371972909123995729972) (lf 132504104607917) (lf 132504104607917)) (node (lf 16577650839) (lf 1080989262411497556) (lf 16577650839) (lf 16577650839)) (node (lf 3219847) (lf 7010456379322219577356) (lf 3219847) (lf 3219847))) (node (node (lf 10805780629) (lf 9150395794262824747036) (lf 10805780629) (lf 10805780629)) (node (lf 16711622839) (lf 8855464076158700388406) (lf 16711622839) (lf 16711622839)) (node (lf 6510338081) (lf 1103492968507588616) (lf 6510338081) (lf 6510338081)) (node (lf 3195179) (lf 8191093041535610290198) (lf 3195179) (lf 3195179))) (node (node (lf 12953329821) (lf 9150620974244193681436) (lf 12953329821) (lf 12953329821)) (node (lf 5033730115) (lf 105558754033728) (lf 5033730115) (lf 5033730115)) (node (lf 1621361843396968520) (lf 134702523793446) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3318163) (lf 936849888569327652) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 1117015860944044039) (lf 581639) (lf 581639)) (node (lf 32438613270563) (lf 1080962874132086836) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436465223) (lf 125351037141068) (lf 5436465223) (lf 5436465223)) (node (lf 17114800375) (lf 7674593206973476683784) (lf 17114800375) (lf 17114800375))) (node (node (lf 29138736029701) (lf 8043681219631762702360) (lf 29138736029701) (lf 29138736029701)) (node (lf 1482805) (lf 1116992771199549494) (lf 1482805) (lf 1482805)) (node (lf 136354475983000) (lf 8855446079352376918102) (lf 136354475983000) (lf 136354475983000)) (node (lf 3293449) (lf 7010555458514021908492) (lf 3293449) (lf 3293449))) (node (node (lf 14698127515) (lf 1144000075715264540) (lf 14698127515) (lf 14698127515)) (node (lf 12953559221) (lf 1144019866924613690) (lf 12953559221) (lf 12953559221)) (node (lf 1876195) (lf 1103464382010146836) (lf 1876195) (lf 1876195)) (node (lf 3522869) (lf 6051252716781923729434) (lf 3522869) (lf 3522869))) (node (node (lf 11208532131) (lf 8412535047308448284716) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 1144019866924777536) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177957) (lf 1103503966308384816) (lf 16175177957) (lf 16175177957)) (node (lf 3424627) (lf 909828290939273254) (lf 3424627) (lf 3424627)))) (node (node (node (lf 614411) (lf 9371648634557661675544) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 8855337974269622157364) (lf 130303739125901) (lf 130303739125901)) (node (lf 131956429430984) (lf 1026943867054456908) (lf 131956429430984) (lf 131956429430984)) (node (lf 2105581) (lf 999900281473581064) (lf 2105581) (lf 2105581))) (node (node (lf 810733704834072708) (lf 1080947480969510936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857884217955877012) (lf 8855337975369133785142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794715) (lf 9371981937213971415130) (lf 794715) (lf 794715)) (node (lf 3162391) (lf 6272613642368306118676) (lf 3162391) (lf 3162391))) (node (node (lf 103914386186389) (lf 9371846795140289593372) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732417495893935570990) (lf 123151745450042) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 9003074083391570215076) (lf 1103475377260806166) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522881) (lf 6493992592248802672672) (lf 3522881) (lf 3522881))) (node (node (lf 10773132750418740527108) (lf 8043681230626878980140) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687899719) (lf 9150611986836148224064) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974385) (lf 1103503967784779846) (lf 1974385) (lf 1974385)) (node (lf 3506559) (lf 8191264189316566958122) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 1026904284635267079) (lf 1071957878195994672) (lf 155653)) (node (lf 15369281699) (lf 1008900880974053420) (lf 15369281699) (lf 15369281699)) (node (lf 118210990497987) (lf 9372062987713613070400) (lf 118210990497987) (lf 118210990497987)) (node (lf 141303419363537) (lf 5460866824533992112136) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 81000834017446539126980612) (lf 774702704428941336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 1008905279020564532) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 1035953265466703948) (lf 1728595) (lf 1728595)) (node (lf 140753864851644) (lf 7305793433487435923464) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 47832447000599) (lf 8412697165899917639704) (lf 47832447000599) (lf 47832447000599)) (node (lf 65425170161687) (lf 1008906378532192310) (lf 65425170161687) (lf 65425170161687)) (node (lf 794701) (lf 8855473106447699329120) (lf 794701) (lf 794701)) (node (lf 3326231) (lf 7305631310497920057364) (lf 3326231) (lf 3326231))) (node (node (lf 720662262378037388) (lf 1035913683047907356) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17114341567) (lf 139646433132602) (lf 17114341567) (lf 17114341567)) (node (lf 7449927719) (lf 1103492969447112726) (lf 7449927719) (lf 7449927719)) (node (lf 3342661) (lf 7305658338692754096160) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 5100748811) (lf 891820490707484740) (lf 1597603)) (node (lf 10846928735012479320070) (lf 8855419034664868462636) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436416069) (lf 1117002666804412488) (lf 5436416069) (lf 5436416069)) (node (lf 679987) (lf 6493929528659879837704) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 9371756720948718764056) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 9150548929844295155764) (lf 1450033) (lf 1450033)) (node (lf 52232641470487) (lf 1026940568519524436) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249067201) (lf 7010429357724455305228) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143619751945) (lf 8486276978811053899804) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 8265123229802647207990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862875) (lf 1103464381204840456) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522851) (lf 7674728321559367811092) (lf 3522851) (lf 3522851))) (node (node (lf 1318945) (lf 9150566931048665137180) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 1144040757645852730) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584145509) (lf 1103496268653133856) (lf 7584145509) (lf 7584145509)) (node (lf 3342673) (lf 7010510435711887654948) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 125351037140999) (lf 7674755370644922777670) (lf 13221568645)) (node (lf 11879620745) (lf 8043600170231632674868) (lf 11879620745) (lf 11879620745)) (node (lf 12175256455500754599946) (lf 9150611991234194735176) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023543) (lf 7231844327605877866504) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 1080947480969297944) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 9372026952319524274228) (lf 3959857203) (lf 3959857203)) (node (lf 16711950551) (lf 1144040757645852756) (lf 16711950551) (lf 16711950551)) (node (lf 3318163) (lf 6493974566855176880140) (lf 3318163) (lf 3318163))) (node (node (lf 10805780617) (lf 819740899725983772) (lf 10805780617) (lf 10805780617)) (node (lf 16711622837) (lf 9372026953419035902006) (lf 16711622837) (lf 16711622837)) (node (lf 15101321377) (lf 1103464381473275916) (lf 15101321377) (lf 15101321377)) (node (lf 3178801) (lf 7674611229068567592982) (lf 3178801) (lf 3178801))) (node (node (lf 123705863938201) (lf 810742496027377708) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235326147) (lf 1035933474257207360) (lf 15235326147) (lf 15235326147)) (node (lf 16040878251) (lf 1103503965637296166) (lf 16040878251) (lf 16040878251)) (node (lf 3178857) (lf 7453367401470543560740) (lf 3178857) (lf 3178857)))) (node (node (node (lf 79791760533807327459983364) (lf 6715317487938654404632) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11544125602) (lf 864790090139303988) (lf 11544125602) (lf 11544125602)) (node (lf 7449731147) (lf 1026938369496236108) (lf 7449731147) (lf 7449731147)) (node (lf 17114783959) (lf 7674611221371986198536) (lf 17114783959) (lf 17114783959))) (node (node (lf 86321931657363) (lf 83568521478168) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973740197) (lf 7896071254737473241142) (lf 101716973740197) (lf 101716973740197)) (node (lf 6376087635) (lf 8855473100950141190230) (lf 6376087635) (lf 6376087635)) (node (lf 3260685) (lf 909828289194442764) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236565) (lf 8486367050803601473564) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 1080973869248479290) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 1103478675661520916) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 7305631313796454940698) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 94563100737580) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115941660810297348) (lf 8412697187890150195264) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129856897071) (lf 134704134553680) (lf 62129856897071) (lf 62129856897071)) (node (lf 3424633) (lf 7305766428382346068006) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155659) (lf 94563100622855) (lf 7674701315354766327856) (lf 155659)) (node (lf 11611185285) (lf 1116987273641558060) (lf 11611185285) (lf 11611185285)) (node (lf 117661167575234) (lf 1008916274136842312) (lf 117661167575234) (lf 117661167575234)) (node (lf 141303419117745) (lf 6272523563778688778248) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11543879812) (lf 8855211858086892765208) (lf 11543879812) (lf 11543879812)) (node (lf 8707709974640019669132) (lf 1116991671688069172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 1080990361923141708) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563640382) (lf 7674737322161552801800) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10256777044238822162438) (lf 9371954879332323426328) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11437512784544503578646) (lf 1116992771199696950) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 630813) (lf 8855473108646722584676) (lf 630813) (lf 630813)) (node (lf 3522841) (lf 828753600833699860) (lf 3522841) (lf 3522841))) (node (node (lf 846764701413179532) (lf 981870486714220572) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738356162593) (lf 1026940568519524410) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 1103478676064174106) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260743) (lf 7453250305681208459296) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 125351036928011) (lf 936857586492899398) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 8486529189186280128556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 8486466154184659615816) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007251) (lf 7453160220494521352200) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 819738700165857304) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 9150566944242804670516) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104419007622332438) (lf 1144034160575987796) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248952545) (lf 7674512144379207122956) (lf 17248952545) (lf 17248952545))) (node (node (lf 1261025489527668744) (lf 7379508363183486566428) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115288719541) (lf 9150566945342316298294) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114603743) (lf 1103473177297993736) (lf 17114603743) (lf 17114603743)) (node (lf 3162407) (lf 828750302432985110) (lf 3162407) (lf 3162407))) (node (node (lf 35736342700049) (lf 9150593952646429409308) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933595545776) (lf 900825483691229248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7584145481) (lf 134702523777060) (lf 7584145481) (lf 7584145481)) (node (lf 3539285) (lf 828755800930730020) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074183301) (lf 131948912214023) (lf 8781650087062056714310) (lf 11074183301)) (node (lf 101166882275492) (lf 9150404814656219037748) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921869) (lf 9371981927318366765128) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 6493992579054663139336) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 8265006119719660945432) (lf 12013756563) (lf 12013756563)) (node (lf 3959840803) (lf 100061195747382) (lf 3959840803) (lf 3959840803)) (node (lf 16711868569) (lf 8265123247394833252438) (lf 16711868569) (lf 16711868569)) (node (lf 3514795) (lf 7305631306099873546252) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 9371765730346996776988) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 105558753935418) (lf 16711622809) (lf 16711622809)) (node (lf 17248821409) (lf 1103475376589717516) (lf 17248821409) (lf 17248821409)) (node (lf 3309873) (lf 882806692101259286) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 9150395803058917769260) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 963875879145603136) (lf 14161633475) (lf 14161633475)) (node (lf 130857723248810) (lf 1103496269324222506) (lf 130857723248810) (lf 130857723248810)) (node (lf 3342697) (lf 8191264186018032074788) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10268778629) (lf 702645109854011416) (lf 10268778629) (lf 10268778629)) (node (lf 24741897609229) (lf 8855301945472603127860) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1144031961552699468) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 7453277314084833198088) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339658901) (lf 1080947480969445400) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 8855301946572114755638) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066955) (lf 8412724223781565628506) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 6493929535256949604372) (lf 3211535) (lf 3211535))) (node (node (lf 1946378261) (lf 900805693018800156) (lf 1946378261) (lf 1946378261)) (node (lf 69823350956091) (lf 119852807847994) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806341) (lf 1103490770289606676) (lf 6778806341) (lf 6778806341)) (node (lf 3211583) (lf 7453277323980437848090) (lf 3211583) (lf 3211583))) (node (node (lf 8338730055520019054755) (lf 1144008871808286764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125357748953282) (lf 8412724209487914467392) (lf 125357748953282) (lf 125357748953282)) (node (lf 13503521126143398363182) (lf 1103496270666399806) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3187075) (lf 7231916403891613597738) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 1080958476085460999) (lf 8191264192615101841456) (lf 548883)) (node (lf 15369281669) (lf 1026915279752036396) (lf 15369281669) (lf 15369281669)) (node (lf 126458200121538) (lf 1117002666804346952) (lf 126458200121538) (lf 126458200121538)) (node (lf 9445818464107209818288) (lf 6051198663690790535176) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 647185) (lf 7379508360984463310872) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 1008905279020630068) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 1144046255204073548) (lf 14430134467) (lf 14430134467)) (node (lf 1153061708850118878) (lf 5534689831825006821388) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 118209782161559) (lf 9371972893730832941080) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 1008906378532257846) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701911) (lf 9372026978707803340900) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 7305703368091958116372) (lf 3277083) (lf 3277083))) (node (node (lf 1826977) (lf 1080949679992766492) (lf 1826977) (lf 1826977)) (node (lf 175926222913568) (lf 1080987063388209210) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941351) (lf 1103473178908606496) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195211) (lf 7674638256163890004000) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 1144019866924613639) (lf 999913478834339920) (lf 2483134469)) (node (lf 126456052375714) (lf 9150666019036560490540) (lf 126456052375714) (lf 126456052375714)) (node (lf 13490512009) (lf 8412697192288196706376) (lf 13490512009) (lf 13490512009)) (node (lf 2023603) (lf 828747002958528520) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 9371765728147973521432) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 8486529193584326639668) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967038103) (lf 1117015860944044116) (lf 14967038103) (lf 14967038103)) (node (lf 3162371) (lf 6272568601973985820684) (lf 3162371) (lf 3162371))) (node (node (lf 10268893321) (lf 8412526031313100505116) (lf 10268893321) (lf 10268893321)) (node (lf 106115288719513) (lf 9150593966940080570422) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114587351) (lf 1103486371437723656) (lf 17114587351) (lf 17114587351)) (node (lf 3309863) (lf 6493992586751244533782) (lf 3309863) (lf 3309863))) (node (node (lf 10625756967207516209168) (lf 9150611967044938924060) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9445602263833815416992) (lf 8265042170506912530496) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8121000009) (lf 1103496268921569316) (lf 8121000009) (lf 8121000009)) (node (lf 3490135) (lf 7010555471708161441828) (lf 3490135) (lf 3490135)))) (node (node (node (lf 73735) (lf 1026940568519524359) (lf 73735) (lf 73735)) (node (lf 101166882259080) (lf 98961684119604) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535388872717) (lf 117653516222540) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798679) (lf 8191093033839028895752) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122323) (lf 9371810764144247308312) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388643) (lf 1026920777309962294) (lf 12282388643) (lf 12282388643)) (node (lf 16711753881) (lf 9371927891819419615318) (lf 16711753881) (lf 16711753881)) (node (lf 3211529) (lf 828755799320117260) (lf 3211529) (lf 3211529))) (node (node (lf 10404369013426366930954) (lf 981870486714007580) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1414164371814629402) (lf 1035933474257109050) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6778806307) (lf 1103489670241091596) (lf 6778806307) (lf 6778806307)) (node (lf 3424565) (lf 7305766419586253045782) (lf 3424565) (lf 3424565))) (node (node (lf 3422871587) (lf 819749695282135084) (lf 3422871587) (lf 3422871587)) (node (lf 46734143692867) (lf 1035933474257272896) (lf 46734143692867) (lf 46734143692867)) (node (lf 1974509) (lf 1103490772168654896) (lf 1974509) (lf 1974509)) (node (lf 3482023) (lf 855785095410728998) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106507) (lf 8486204919017992585240) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 8265042163909842763828) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 1080983764853276748) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130745) (lf 891813890416492552) (lf 16712130745) (lf 16712130745))) (node (node (lf 702645114753925252) (lf 981868287690965016) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9002857885867424759972) (lf 900819986669961270) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122060489179290) (lf 8855464095949909688410) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326223) (lf 7231817312605183361044) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397525) (lf 8486403079600620503068) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638576148527) (lf 136347495530554) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099008066820260036) (lf 1103469879702585366) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3375425) (lf 936849887898239002) (lf 3375425) (lf 3375425))) (node (node (lf 29140078338053) (lf 9371810775139363586092) (lf 29140078338053) (lf 29140078338053)) (node (lf 125357547602052) (lf 9371954901322555981888) (lf 125357547602052) (lf 125357547602052)) (node (lf 140203907735783) (lf 1103503967650562116) (lf 140203907735783) (lf 140203907735783)) (node (lf 3383707) (lf 7231979454286396899370) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 100060658843659) (lf 909831590682116158) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1144008871808499756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 1008916274136907848) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 7231790284410349322248) (lf 974931) (lf 974931))) (node (node (lf 9961593105863934033926) (lf 8412526029114077249560) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 7449468971) (lf 1116991671688134708) (lf 7449468971) (lf 7449468971)) (node (lf 5704933445) (lf 1080981565829988436) (lf 5704933445) (lf 5704933445)) (node (lf 1148553160883421374) (lf 6124985642184786214924) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1253401) (lf 9372026936926361485336) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 1116992771199762486) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364418639) (lf 9372063008604333998182) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211553) (lf 891813891221798932) (lf 3211553) (lf 3211553))) (node (node (lf 1564823) (lf 8855401011470265925660) (lf 1564823) (lf 1564823)) (node (lf 106115691323553) (lf 1080989262411497530) (lf 106115691323553) (lf 106115691323553)) (node (lf 1071983720075411622) (lf 1103486373048336416) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3211601) (lf 936849888300892192) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630814725) (lf 136347495530503) (lf 7674737351848366751806) (lf 4630814725)) (node (lf 12416589991) (lf 7084369478396991160372) (lf 12416589991) (lf 12416589991)) (node (lf 14027399305) (lf 8855446071655795523656) (lf 14027399305) (lf 14027399305)) (node (lf 1108019663920054450) (lf 6051252706886319079432) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3422740499) (lf 83568521330712) (lf 3422740499) (lf 3422740499)) (node (lf 16174817457) (lf 8855473082258443518004) (lf 16174817457) (lf 16174817457)) (node (lf 118211661586583) (lf 1117018059967332436) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227907) (lf 7231817308207136849932) (lf 3227907) (lf 3227907))) (node (node (lf 101715094446217) (lf 9371756723147742019612) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526453) (lf 9371972910223507357750) (lf 12953526453) (lf 12953526453)) (node (lf 53332689952801) (lf 1103496267042521096) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 828753600967917590) (lf 3244331) (lf 3244331))) (node (node (lf 15100813469) (lf 9371981903129110954012) (lf 15100813469) (lf 15100813469)) (node (lf 5033746499) (lf 963875879145537600) (lf 5033746499) (lf 5033746499)) (node (lf 1621361844068073544) (lf 1103486373450989606) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 3342687) (lf 7231979450987862016036) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122313) (lf 1117015860944044043) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 1116991671687921716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 126450682986572) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 8781397851398063046664) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801155093) (lf 8412616101106624823320) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347856932) (lf 1144014369366425654) (lf 169328347856932) (lf 169328347856932)) (node (lf 136353804779672) (lf 8486529212276024311894) (lf 136353804779672) (lf 136353804779672)) (node (lf 3326217) (lf 7674638245168773726220) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603027) (lf 864776895462899740) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 109956263641146) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 1103469879568367636) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 6272613645666841002010) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 8855256905078282829868) (lf 11476967587) (lf 11476967587)) (node (lf 55531042086981) (lf 8412679173491640680512) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177901) (lf 1103512762401538096) (lf 16175177901) (lf 16175177901)) (node (lf 3539315) (lf 936849888703545382) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1155085) (lf 6641602569237720039448) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 9150485879449511854132) (lf 97318390243469) (lf 97318390243469)) (node (lf 15034097864) (lf 1035951066443415628) (lf 15034097864) (lf 15034097864)) (node (lf 2105533) (lf 7231979435594699227144) (lf 2105533) (lf 2105533))) (node (node (lf 810733705035423876) (lf 1116976278525345816) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9002857885867424645268) (lf 9150485880549023481910) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 745557) (lf 9150666044325327929434) (lf 745557) (lf 745557)) (node (lf 3211543) (lf 6493974571253223391252) (lf 3211543) (lf 3211543))) (node (node (lf 103914386186381) (lf 85767544733724) (lf 103914386186381) (lf 103914386186381)) (node (lf 11732696719620923899950) (lf 125351037141050) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1099008066820014244) (lf 1103478675795738646) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3547567) (lf 7010501426313609642016) (lf 3547567) (lf 3547567))) (node (node (lf 10773348923200854310916) (lf 9371846803936382615596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687948871) (lf 9371972915721065496640) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211025) (lf 1103512763877933126) (lf 7584211025) (lf 7584211025)) (node (lf 3539327) (lf 8191291210914331230250) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286725) (lf 85767007469579) (lf 7231979457584931782704) (lf 286725)) (node (lf 125905692565667) (lf 1026915279751970860) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007083520195) (lf 109956800544840) (lf 127007083520195) (lf 127007083520195)) (node (lf 141303419363505) (lf 5682227753418909384712) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 95118293049477) (lf 7895981166252251250712) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 1026919677798481972) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 1080989262411497548) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 7453367386077380771848) (lf 2089087) (lf 2089087))) (node (node (lf 10256632912558071889926) (lf 8412724187497681911832) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 65424633159703) (lf 1026920777310109750) (lf 65424633159703) (lf 65424633159703)) (node (lf 794653) (lf 9371981940512506298464) (lf 794653) (lf 794653)) (node (lf 3408153) (lf 7674566191972782178324) (lf 3408153) (lf 3408153))) (node (node (lf 846764701413228692) (lf 1080949679992700956) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 17114325175) (lf 1026938369496236090) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 1103496267982045206) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 6494019613846566944800) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106663500726404) (lf 5637619723) (lf 909834889216999492) (lf 106663500726404)) (node (lf 10847144907794593103878) (lf 9150566939844758159404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120437257) (lf 1144024264971288648) (lf 44535120437257) (lf 44535120437257)) (node (lf 1666396739890462770) (lf 828744803935240200) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731785) (lf 819738698957897752) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622125) (lf 8412697181293080428596) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641372183) (lf 1035947767908483156) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018097) (lf 7231790286609372577804) (lf 17249018097) (lf 17249018097))) (node (node (lf 1261025489527685140) (lf 9150359765465805717532) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076626847213796245654) (lf 8412697182392592056374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321435) (lf 1103466580228128776) (lf 15101321435) (lf 15101321435)) (node (lf 3178789) (lf 7674755343157132083220) (lf 3178789) (lf 3178789))) (node (node (lf 35736342732825) (lf 8412724189696705167388) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197695649) (lf 1117024657037197370) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121016421) (lf 1103512761327796256) (lf 8121016421) (lf 8121016421)) (node (lf 3391829) (lf 7231871364596804927524) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000375941) (lf 125351037141003) (lf 8191264204709729747014) (lf 10000375941)) (node (lf 12416491657) (lf 8412535051706494795828) (lf 12416491657) (lf 12416491657)) (node (lf 14698504387) (lf 9371972920119112007752) (lf 14698504387) (lf 14698504387)) (node (lf 8523817079) (lf 7674566185375712411656) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 1143997876692008984) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 9372062981116543303732) (lf 3557187619) (lf 3557187619)) (node (lf 15101255833) (lf 1117024657037197396) (lf 15101255833) (lf 15101255833)) (node (lf 3326211) (lf 828750301761896460) (lf 3326211) (lf 3326211))) (node (node (lf 12416458905) (lf 8043600157037493141532) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280857) (lf 9372062982216054931510) (lf 136901614280857) (lf 136901614280857)) (node (lf 141302345490641) (lf 1103469879031496716) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211569) (lf 7453277321781414592534) (lf 3211569) (lf 3211569))) (node (node (lf 123708011454621) (lf 810742496564248620) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624729795) (lf 1080969471202000960) (lf 13624729795) (lf 13624729795)) (node (lf 16040681643) (lf 1103512761730449446) (lf 16040681643) (lf 16040681643)) (node (lf 3211625) (lf 7674728330355460833316) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9740205138888510980100) (lf 702645108646051864) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 8265006135112823734324) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1035945568885194828) (lf 6375989319) (lf 6375989319)) (node (lf 17114783927) (lf 7010555456314998652936) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516071190675) (lf 981868287690899480) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740181) (lf 8265006136212335362102) (lf 101716973740181) (lf 101716973740181)) (node (lf 6376087579) (lf 9371981935014948159574) (lf 6376087579) (lf 6376087579)) (node (lf 3293453) (lf 936849886958714892) (lf 3293453) (lf 3293453))) (node (node (lf 18143888236557) (lf 9150449837458353291292) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 1117002666804314170) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 134702523645972) (lf 1859779) (lf 1859779)) (node (lf 3391803) (lf 7453223280784909303834) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 1026915279751823404) (lf 15235080355) (lf 15235080355)) (node (lf 97926681115943860034904068) (lf 8486484164185122619456) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69826572574799) (lf 134705074077790) (lf 69826572574799) (lf 69826572574799)) (node (lf 3449251) (lf 8191246172719034187814) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 94563100622859) (lf 7453367408067613327408) (lf 286731)) (node (lf 15369347237) (lf 1144008871808434220) (lf 15369347237) (lf 15369347237)) (node (lf 126457260597442) (lf 1026930672914759752) (lf 126457260597442) (lf 126457260597442)) (node (lf 1153054011731837136) (lf 6493884492663606050824) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11544002701) (lf 9371720692151699734552) (lf 11544002701) (lf 11544002701)) (node (lf 8707709976289488437388) (lf 1144013269854945332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 1117019159478976588) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563509310) (lf 8781541966586139164680) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 100615582834835) (lf 8486529178191163850776) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512780695877238806) (lf 1144014369366573110) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 9150621013826612281444) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 6494019607249497178132) (lf 3162395) (lf 3162395))) (node (node (lf 1319067) (lf 1008892084881096732) (lf 1319067) (lf 1319067)) (node (lf 175926223028272) (lf 1080983764853276730) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526567) (lf 134702523695130) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 828759099197227040) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 105558753935371) (lf 999907981276201030) (lf 2483101701)) (node (lf 12282290339) (lf 9150611975841031946284) (lf 12282290339) (lf 12282290339)) (node (lf 13490512069) (lf 8855401035659521736776) (lf 13490512069) (lf 13490512069)) (node (lf 2007219) (lf 7674521149379438624776) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 819738700702728216) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446929) (lf 8486511179185817124916) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134471) (lf 1026943867054456916) (lf 14430134471) (lf 14430134471)) (node (lf 17248952513) (lf 8191020978444014092300) (lf 17248952513) (lf 17248952513))) (node (node (lf 84122774184073) (lf 810733699934355484) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 9371927874227233570870) (lf 12416639157) (lf 12416639157)) (node (lf 140202699612375) (lf 1103475376321282056) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211559) (lf 7010483406417541988374) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293657) (lf 9371954881531346681884) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545760) (lf 900825484228100160) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121016393) (lf 1103486373316771876) (lf 8121016393) (lf 8121016393)) (node (lf 3359063) (lf 7010528450110397169700) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221666949) (lf 131948912214027) (lf 8191291228506517274698) (lf 13221666949)) (node (lf 96768164659336) (lf 9371765743541136310324) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 9150666034429723279432) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800679) (lf 7231862342004387381256) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 8412580072309605793816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 963870381587251254) (lf 12282405043) (lf 12282405043)) (node (lf 16711950537) (lf 8412697199984778100822) (lf 16711950537) (lf 16711950537)) (node (lf 3547567) (lf 828752500785184780) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 864776894657544220) (lf 50031738724379) (lf 50031738724379)) (node (lf 9150449853405433594008) (lf 963875879145439290) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1153045214564843680) (lf 1103478675124649996) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326257) (lf 891813891356016662) (lf 3326257) (lf 3326257))) (node (node (lf 2617548835) (lf 819749694074175532) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 981890277923520576) (lf 15235375299) (lf 15235375299)) (node (lf 130857723052202) (lf 134702523875376) (lf 130857723052202) (lf 130857723052202)) (node (lf 3285391) (lf 8191291207615796346916) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490004101) (lf 702645110390882328) (lf 13490004101) (lf 13490004101)) (node (lf 26941055082509) (lf 9371810779537410097204) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 1008926169741606988) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372063017957162926262) (lf 7674638242969750470664) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99516071190661) (lf 1116976278525280280) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447573) (lf 9150449851752004452406) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610245001371) (lf 8486511200076538052698) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 828744804740546580) (lf 3244303) (lf 3244303))) (node (node (lf 1946378253) (lf 8043681221830785957916) (lf 1946378253) (lf 1946378253)) (node (lf 35738356211759) (lf 123151745384506) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806309) (lf 1103496267847827476) (lf 6778806309) (lf 6778806309)) (node (lf 3277119) (lf 7674638252865355120666) (lf 3277119) (lf 3277119))) (node (node (lf 1351717) (lf 864785691555921964) (lf 1351717) (lf 1351717)) (node (lf 109964384813188) (lf 8486511185782886891584) (lf 109964384813188) (lf 109964384813188)) (node (lf 110621361578709332299202606) (lf 1103490773510832196) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3219847) (lf 7674638261661448142890) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548899) (lf 98961147199499) (lf 8191291214212866113584) (lf 548899)) (node (lf 125906229502117) (lf 1035922479140995116) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1144024264971223112) (lf 1646665) (lf 1646665)) (node (lf 1153054011731607728) (lf 6272559592575707807752) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 385035) (lf 810731500911099928) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 1026919677798547508) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 1144050653250650188) (lf 14430134419) (lf 14430134419)) (node (lf 1153061708850118846) (lf 5682263784414951669772) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12282159251) (lf 8855473066865280729112) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091751) (lf 1026920777310175286) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909938767) (lf 9372063007504822370404) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293467) (lf 7674638249566820237332) (lf 3293467) (lf 3293467))) (node (node (lf 1269911) (lf 1116978477548601372) (lf 1269911) (lf 1269911)) (node (lf 106115691421873) (lf 1117015860944044090) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143297191) (lf 1103475377931894816) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244363) (lf 855785095008075808) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 1026930672914726923) (lf 1071971072872398928) (lf 4630618117)) (node (lf 11879637157) (lf 9372026947921477763116) (lf 11879637157) (lf 11879637157)) (node (lf 14027399365) (lf 8486484168583169130568) (lf 14027399365) (lf 14027399365)) (node (lf 1859795) (lf 7231817306008113594376) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 864774695634288664) (lf 1812111379) (lf 1812111379)) (node (lf 12953460909) (lf 8855464075059188760628) (lf 12953460909) (lf 12953460909)) (node (lf 16577650887) (lf 1144037459110920276) (lf 16577650887) (lf 16577650887)) (node (lf 3187075) (lf 6493929530858903093260) (lf 3187075) (lf 3187075))) (node (node (lf 12416393367) (lf 8486313007608072929308) (lf 12416393367) (lf 12416393367)) (node (lf 136902151184567) (lf 9371954895824997842998) (lf 136902151184567) (lf 136902151184567)) (node (lf 1144037465621479638) (lf 1103489669972656136) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326247) (lf 7010501420816051503126) (lf 3326247) (lf 3326247))) (node (node (lf 10625756967207516176400) (lf 9371972895929856196636) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1597507) (lf 8412616123096857378880) (lf 1597507) (lf 1597507)) (node (lf 8121098313) (lf 1103512761596231716) (lf 8121098313) (lf 8121098313)) (node (lf 3211615) (lf 7674638258362913259556) (lf 3211615) (lf 3211615)))) (node (node (node (lf 188423) (lf 1026943867054456839) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 981883680853540916) (lf 1400875) (lf 1400875)) (node (lf 5436448781) (lf 119852807913548) (lf 5436448781) (lf 5436448781)) (node (lf 7986798647) (lf 828753600028393480) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004497941) (lf 900803493458673688) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 1035927976698921014) (lf 12282388627) (lf 12282388627)) (node (lf 136354475983048) (lf 8412724221582542372950) (lf 136354475983048) (lf 136354475983048)) (node (lf 3227913) (lf 7010528436916257636364) (lf 3227913) (lf 3227913))) (node (node (lf 10404369013426299748362) (lf 1026906483658801180) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1414164371814563866) (lf 1080969471201902650) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6913024067) (lf 1103490769752735756) (lf 6913024067) (lf 6913024067)) (node (lf 3473717) (lf 7674701301061115166742) (lf 3473717) (lf 3473717))) (node (node (lf 6644097059) (lf 819749695819005996) (lf 6644097059) (lf 6644097059)) (node (lf 46734412161093) (lf 1080969471202066496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941733) (lf 1103492971191943216) (lf 1941733) (lf 1941733)) (node (lf 3359091) (lf 882806693175001126) (lf 3359091) (lf 3359091)))) (node (node (node (lf 221195) (lf 8855139800492854706200) (lf 221195) (lf 221195)) (node (lf 103915460059301) (lf 8412616116499787612212) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553901350691461298454544) (lf 1117012562409111628) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1153058410315284664) (lf 909828288926007304) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 810733705035423890) (lf 1026904284635758616) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9002857885867424759956) (lf 8043681236124437119030) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 120410617757850) (lf 9150612001129799385178) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195157) (lf 7305604288900155785236) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397517) (lf 8855337961075482624028) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216705591) (lf 139646433067066) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099008066820260004) (lf 1103472078725873686) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408193) (lf 7674728324857902694426) (lf 3408193) (lf 3408193))) (node (node (lf 55528894341157) (lf 900814488574951468) (lf 55528894341157) (lf 55528894341157)) (node (lf 125357748953220) (lf 8486529200181396406336) (lf 125357748953220) (lf 125357748953220)) (node (lf 17114718439) (lf 1103512763743715396) (lf 17114718439) (lf 17114718439)) (node (lf 3408255) (lf 7674701312056231444522) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 100061195714571) (lf 936853188446388286) (lf 1597573)) (node (lf 1368103) (lf 8043744281021662281772) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1026930672914825288) (lf 5436416071) (lf 5436416071)) (node (lf 974899) (lf 7674512142180183867400) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 8486313005409049673752) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 1144013269855010868) (lf 4228243495) (lf 4228243495)) (node (lf 5704818709) (lf 1117010363385823316) (lf 5704818709) (lf 5704818709)) (node (lf 17249067257) (lf 6272559594774731063308) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143619768341) (lf 6641602571436743295004) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 1144014369366638646) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913153249393756520526) (lf 9372063014101892137072) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3244321) (lf 936849887495585812) (lf 3244321) (lf 3244321))) (node (node (lf 1826967) (lf 9150548916650155622428) (lf 1826967) (lf 1826967)) (node (lf 141300197744817) (lf 1117018059967332410) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108012517094375590) (lf 1103489671583268896) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244369) (lf 999900283084193824) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9463472261) (lf 136347495530507) (lf 7674737355146901635140) (lf 9463472261)) (node (lf 11879637129) (lf 7379517383576880857140) (lf 11879637129) (lf 11879637129)) (node (lf 936859236700815496) (lf 9371954905720602493000) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2040053) (lf 6272613635771236352008) (lf 2040053) (lf 2040053))) (node (node (lf 5570224147) (lf 981868287690752024) (lf 5570224147) (lf 5570224147)) (node (lf 131954281685164) (lf 9150620987438333214772) (lf 131954281685164) (lf 131954281685164)) (node (lf 135804116066455) (lf 1144039658134208596) (lf 135804116066455) (lf 135804116066455)) (node (lf 3252619) (lf 7305604284502109274124) (lf 3252619) (lf 3252619))) (node (node (lf 10268876937) (lf 819740897981153308) (lf 10268876937) (lf 10268876937)) (node (lf 106115288703129) (lf 8855473083357955145782) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510223393) (lf 1103503963624030216) (lf 6510223393) (lf 6510223393)) (node (lf 3260715) (lf 7305658333195195957270) (lf 3260715) (lf 3260715))) (node (node (lf 12953329817) (lf 9372062967922403770396) (lf 12953329817) (lf 12953329817)) (node (lf 13356277955) (lf 981890277923455040) (lf 13356277955) (lf 13356277955)) (node (lf 16040960227) (lf 1103489671985922086) (lf 16040960227) (lf 16040960227)) (node (lf 3514795) (lf 7305766427282834440228) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852209157) (lf 1035953265466703879) (lf 40133852209157) (lf 40133852209157)) (node (lf 10994466657705893576714) (lf 1144013269854797876) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 131948912214092) (lf 7449747535) (lf 7449747535)) (node (lf 16712130775) (lf 6494019600652427411464) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 8486403077401597247512) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347856916) (lf 7379562420672666271798) (lf 169328347856916) (lf 169328347856916)) (node (lf 1117015867253129368) (lf 8855464093750886432854) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3178765) (lf 855785093665898508) (lf 3178765) (lf 3178765))) (node (node (lf 14698111123) (lf 864776895999770652) (lf 14698111123) (lf 14698111123)) (node (lf 12953559197) (lf 109956800512058) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 1103472078591655956) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 6493974574551758274586) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 9150404810258172526636) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128261) (lf 9150548936441364922432) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676909) (lf 134702926594110) (lf 15906676909) (lf 15906676909)) (node (lf 3252619) (lf 999900283486847014) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42334217805837) (lf 6715389545532692463640) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 9371846808334429126708) (lf 103915728511117) (lf 103915728511117)) (node (lf 16107839688) (lf 1080987063388209228) (lf 16107839688) (lf 16107839688)) (node (lf 2007277) (lf 7305766411889671651336) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 1143997876692221976) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 9371846809433940754486) (lf 1499191) (lf 1499191)) (node (lf 745549) (lf 9372026973210245202010) (lf 745549) (lf 745549)) (node (lf 3227927) (lf 828750302298767380) (lf 3227927) (lf 3227927))) (node (node (lf 88521223348365) (lf 981870486714155036) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732696719070832541742) (lf 126450682986554) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1892455) (lf 134702523662358) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 7453223284083444187168) (lf 3178821) (lf 3178821))) (node (node (lf 10773348927598900822020) (lf 94563637755948) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98530627489893313900199942) (lf 8855473088855513284672) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584210993) (lf 1103496271471706186) (lf 7584210993) (lf 7584210993)) (node (lf 900803493189845003) (lf 855785096081817648) (lf 900803493189845003) (lf 900803493189845003)))))))
set_option maxRecDepth 524288 in
private def p32688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46b40a8514b80b20c0c8a551b5807e022a3b7c5190a2e1dbc1bf51b382fe458a8d8c54b039546be2188482a35b1c54130473f8be61a8434d47158e7e1c523b8d10907671eec3b843ab876619f41d547998ee61e62387c7ed0e1d1cd603a80a304de00d404046c380321b0c39a51ab816a047c08351a980460fd28d3c02507e94696308847e8e771cec1304439808a10e2378c5711a19089e02c8226813b1bc404e51a3898e130c03951a184ce43728cfc4b3082546761df84b90819466e02c830321f924fe49f8371129d46663008474a32f0e340d8519588f218628c9c4310c3146463c386d2a28345040db50fda1fa027286ac29921a943fe3c487958fde1e52375c055013a1bac3f686d300ce001c86b478b813a43fc08446ef813a1bac37787ed0fbe1b4c3c5806500120ffa8c7c42708e5462e03b918aa31b128c89150e38606438a8c5c0bb0606448a39ec6d70e79462602a84210801461e3cd8474a30b10c48c1c54b08f91bd637a809ca303027437587ed0da6019a8bfc055024604228bec08d031145ee29e9070a2f31b5c3cf46bf80aa1afa8bbc2bd0761435e86b82268edf1dbc04e47d98fe21f643135175877e0fba8b0c05522c145ce36b8748a2e310bc206516f836645b629c847ca2d70efc20651698246459e053806b80aa01aa8b2c141030d458e023808aa2c300bc031515f8246029c14990e2a2bb0154868515b80aa00c42148064a2b30e3415a51578a7a11da871c05522121eec39a82250026001c871510980aa1b6c3819108a1fb43f4115515582c606ca3b7c6f10f9e1dba873c019013a439c35c47418f761d023c1c7df0f051e463b98790a227444c04e46ed8dda0272874c351013a43a40a85071813a11dc83886eaa2a744ec1ca5151a24e06c28a7c055013e0204032914d8dae1b8a8a5c0bb020d09761a8825ca29301e412e5147831e06328a2c36d071d450e3fb87678fe21d9a8a0c6ff0e3d1cfe3e7873ea27f1e943b986e88dcf1d043dd86e6a27b09f488d513b8fca1de2361c7bb0d851fee20484c08d9b1b343d547e58fce1f92379c6f301391ed63da87bf0ff51e9e3f887a6a273047c16f5085858a0b7a39cc739210a0ac2857c38f0ecb42bc3b250bba1760b7289bc6510a2a1a3a89ac2c505b944ce3f59056a2630b74897c75b0efa1fac339512d85920ddc1aa47f38fea1fcc860512b833a0c9a890c2c522411cee04e90e70e7544a63f687388e631f7c39851278e3e1b5e3ef86d6a24b048c0d8512380ae027487f810ca2430b748528354a23f1fd43b251038e76440c1594139808204e2370c7ef0dc1434e86982b2a23b1bac04e511b80920222885c07900b2074c885825f0e5e44663f7873aa1fb43f43985117838e0ed288ac0592215444e37587ed0dbd43e6051826f0565249601f80888e5b249449b81f713611b2601f804103151b163c8809d0d921bd235bc72d0e6a1adc36286d30f1e43e2888c6ef01391afe04e86eb0dde1adc35f86d30f1643e687c8066a21f1f7c3c5510d8e6a1eec3c7510b83a6089a884c063000a041a883c0810562441637091038fde1d1a880d0ff013943ee87d809c8dff1f7c37f50ff8dfe43f63ef86eea1f71bc40f081068e9b1b143a650f98012100287bc049011943d60bf90ca8df71fb437d46bb80ae1aea868c063013a434436950f38bfe0ad2878c7cf0e2943be21683f0a1bf437c39650ed8fda1cb2388c7ef0e211e1e3f68786a1d7054c04e90e98e22439e3f786eca1cb1c6c0d946bb8176027437586ed0dde1adc35d86bf0e361c4437f81b302a6144408447018e021f3c39950e3820e018c870c6fb21bf1fb436946f78e3a1fbc37b507b807e41ea86ec03f0119436e3628734a1b3071c2a750d78e6a027436286f2a1ab074c11250d3813a1d14868c7ed0dd5433e0c490cd830e011c04650cb808e0222864c4fd13f11d8e35085f50d2d1b3e3678762a14b42943b250c783ca079c31e46cd8d9a1fa2862d0ad0da31b443f950c3822a0c9a860c6470d1d427684e8764a17f0b1485ec67305be42ee3f187538fe21d4a85bc643216d1b2e3f286cb21731de41c746d18da21f8433950b7859e0bda85ac63f0d4e19da859c6470ce542c60ef8026a15f1b443ba50ad8ca61a3a855c1af072142a63ba875d8fea1d723aac75507221b2c3bc50a78fe642963fa8750a1470b0c16f50a1820a0c323edc7db0c4d427e32d86968e171b34385509d8fea1f8284dc6cb0ec20c323d7c7f50f5d42663f38754a12f04142555095855e06b41ca509380321dfc3f686b4a1231a7c33b508f8ca60dc4185508d8036008c1f7427783ba09dc132508b878e1122844c643067a0d6c17a5087a10e323664685a50b62323a646cc930b4e3232843cc89190e16ac64250858fda1d12841c35d0d0942062078669081904e609c8072a0ff1e340f0c7cf0e01077e0ef81e10c7941f60a384e0a0f7051483cc43d00e541de0a29075887601ca839c0c101e941c63f6879a8a8f151c342506f8c86084c2be506d87821122835c42d20d30efc20750678866103a21cc43900e5086e21984828413125424b863b0c5a0bd410d8209004d41961af8684a0c7078c13250618b2e414282fc68d20bb1f8482dc7f50fe541663258672a0af193433950558ce6187c16e505385920da41a9505183c608d2138c2ad04e1) (ReplayFast.packedGroup 6 0x9ce139905583ba09923f2c3910eee1de43a987e520a94ace0218072a56316d42d88c48a55f331427e8cfa988716ac2d785a718854ab63f987e0a557142464b5245889a112c7534c778a1231da425c84b20ad48f691e83fe9eb311242e9461f9eb2161479f431188b61084922840286130c2430f8310a55300ac2268082a54f13ac220514984d64522952c04d01f1452604086e722914a8e2cb8234a54343c43728082a53f02ec0a85157a2ae1b8a8a6d14d01014a7605a80bb1d2d1e2e02b878aa5371a8c34a5299828a01ca94bc5630cd618f294ac29103a209a412f529388d2160c2005291a20a0aca880d10102154a3e167836305ed4a3626183eea51742643bc50c586ee4312944c54f09a211fa1a3c34705ed4a1e15b83b4a50b0d1c941c0ed05ed4a0610582f481fb124c27940f781fa006c07b527f8baa1a1293ec3c7081d49ee3538684a4f30b84311857287ef176c30c43ed87da007c1fb5277809649d61e083eea4e718e42bd5271867e0bf2937c66d098149b63368324a4d71abc15e8610a4d31ab4342526785860dc4186526586b60bda931c76921324212930c50f09e5497e2ad85caa4bb071c1d7525b8d5e0af41da52598fc619ca92bc55f0aba009a92ac1bd0a9d212e89d8390907720ec284884aa4a7084c17a52518ab615da1acc2c506b1493e15b83aca49b1f94339524b80b21e3c88790db2222003c1135171877e45c21bfc35106fd3b76055809f01523b72924c3bd0846491e2009245a322019a1bdc295071a0dea921c031015210a403352418ac2172a91fc031083a100491ed19100c947e604091f9036545461c69150a4770c0c08352398926148c27851f18bae47c2881c26903a2440a91bc04b011948269048250a46b00bc03351bba3da17e2823c56923754116823845d08ce4112823d04f08b6411a2c6c58d0b2618f218ec4b90862046c2068315063a48ce1e583c90c791cee03c829b0e761bd400b879107fd48c622e873aa1d301e414d90e8a45f0d8c17a473b80f20a6c1a8873aa45b437c113514b8606452c3808224a457012c88583eea45310f424152278862104a140c2810119489628881b2a44712e408d52218c6219da886d10d0451487e16782f4a43b10d4039521b88ba1e4a90cc3a10d09485e33286a30a521a6290ac02b084e11540329213a29a020a098c13101e54846854838ea1cb1bec872520f8ab615d22e7c5d50be6173a306c60908fd182e306860b0d0948362a98572a417027c0158062a4130124903c27d011948161a88150a40703d407e80c505e948062fc85610ba147fe1dc83fea3fb01441f751fb8366020c8fcc6e10e3947de015816722a147d61138017080147ce14985850bfe17b28f8c55b0ba144368868402a3df1be437151ed8ac2167a8f5c5d50ba147a689381b28d271a4c2fc51e7858a0d4a8f2d135214a0d4a8f1c455010547860279174a3bf0b743a98777071d477608481e10d81476e259840ca3b300941f851d7894e04328eac79321c9461e3c99186a3a7008410e51d18ba2156c2b4821ca0f300fc83c51cf8d260e228e6c3bf0829435603390df21a9472e36b8066a393190c31f834ea38f1b1c3a851ad8b0e463e1dc8400a317199434a42898bb20a1a142c2890d060a12881c2912206097a8c4c02101920bdc10e51598dae01aa8abc6d700c5453e1df83f28e7301e413481d10e711cf639e8066a23b1dec1c8510b878a0f0c31e510780c643848e250fd8d4619942948694a1af1d743a84329809a0ca23f6c0a3006a09bc3f647f5824647123f8c4b908250ca617880f886430c8431a83288fdf08ac88684008e730a4439c47ed80ea441a3f3c05921ad1f7e02c90fc8d6f016c35b47dd853646b212ec07904b91f6e055918e8faf11748ab47d5852a45623e9c29f23151f4603a914e8f9f116c8c447cd8532442a033c05500cd018e02a806280d30154034406580aa01920a8c07702a1089602c8224810b01d4042425f80f2097a0a9c07702a5055e03b81568803016c200408180ea0202221c07b08850ffe02d83fe8807016c201415580ee0552114c059045108b602c822c84570164115410d80ae0432084c0570211042e02b810a888301ec220408380ea020a130c07904c1111603d84448f931f9c3ed47b38fce1eca3b0c7e70ec11c263f387088e871fc43a146bd8fbe1af23dfc7df0f911cae3ef872a8df31f7c37c47938fda447235ac7ed0d691df63f6879283b31df40ec477b8efa1dea3b5c77d0ed51d6e3be875a8e1b1df438647ab8f7e1eaa3e0c7d50f811b1e3fa86c68ee71dcc3e947cb8ee61f323dec7730f791e963b987a48f0b1dcc3c247bb8f761f423dcc7bb0f951e063e787b88e431f3c39046b98fde1ae2394c7ef0f011c963f787288c4f1f7431346c78fae189a0ecc72503b1006636380188d831b0400c46bd8d7a006235cc6b900311ad635a8018a2a3029c02a9150a1ab016486a51c58176041e02b8106a387012c04550918c7e42422bbc6410aed0be632182f885f7190c17d45758c8215d22bec6410af915e632085788af719042bd42f78c860bda17ec64305f90bd632182f48cef18fc33b51c1878e103283bc04520ed46fe35186848e731ce412f5151a2a2018a8dec077016e05940a851bb8ace009a8dcc35d050d46de14a80ad071a0ac28d6c07906a2)) (q (ReplayFast.packedGroup 6 0x7c07c42e185860b829dbc63f0d521a128a9d1530ce54ed615c828ea767194c1b8868ca76308cc2ce50a5a14a479a3e1c7ab0f85471e8e390a2a75f429c34653ad8eaa428a801ca6106e228fa7c7d0011f1e14f480153ab81be037443d45a18b421f8a9d4c4970c794e9e0589186a4f718fc93d53a58d5a153a9d1c6290d090d661ac90a522694ab69568672a7430adc147532fa65e415a82ed05d20ad35c66b88d690d1235ca9cfc1c909b94e762f192b4a203015c880539b92f216c44bb5399841e15da9cbc43b02954e56218859ca727196c34c514386ee44b48a1868ca61702ac98546e5852a1b92862c653218947e605091f8863b04dc18e5189818246229a3c0a1268d4c4e0559312a57f016495f431181560c421bfc29b06fd452e14f914aa68300d49a04e8988463a22958c5a72561478e05291e2a32b1ab48ca5215814a485212ec29b04b91f5e05787d68fab02b43ea47d180561f429b4c45926d14a0e1b19282a69700cc9a5528586c64a129c8c371215946ae02b91aa8e2f1a9438b525f8bae497a93cc6a124f1427e34f909ea71f012410e538d80ee01e41ac538b896645c29c4c6770b3616642599171047215e29c3c8170a1220629c2c34b21211c5e1c187168ddf1bbc001801124794e0e31c859ea703156c2eb8576a6ff048c871537d8c760c9a9bdd0e100c94546092802d22a14de613491b68d6f491c35b53778a5e03f29bac6a30d3125fe27e897e973716c42d58b9a92ff142c284897ea6e7195432586511a394dc69b884fd0a12239a9b8c8f50a0221ba9b7c5b30b5a16dc6874c4b99860f746474c438b4a16cc2d88c4a988331146218c40a6cf00ac9b3536d826a41e29b5c1cf053e08922b2c565004d4da61dd844b08814d9e04f914d00c54d9601e84250ae20f8a939c36124e54cce1b286ad26654d8e0ed8234a0e30a54058860320e14d86316862909811b46368868aa68f00cc9a3535f82e606ca9aec0ad0f154d6e3508694a68b029c0169344a6b311fc9629268a6af129c08452bd89ce054a3f6c26f039e0a4c3f6935707161b8c3958731257a089416d82ff069d4d5e1378080a6ab0ab41ca503f885240fa9a9c2430aed4d462148deea69f029c9a2534d8a921a129a5c1710142020a9a4c6f90e254d1e0b891fa9d9b00cc0508ecca6634cc473a4e89883e3a229a2c12323d2018a9a1c6d300c54d061378084a07f10ac81f533f8bb64bc299ec51f0f7a1c1290cc7a709410e961d29218a677073c112533982ee022a99bc5e306e24ad299ac1d30fcd445614c91148e8f1c943a353338bba1a12998c41b1ce54cbe3f187532145075e277906c83ab075c0ea86c69d13106c744532d8ab215da871c29f21c516863a982e28b3b1684318859ca3df3d340918f989ecb10748144ecd82e247ba75fcebf1eca05ac7664ebf82e2059475f4e3186060a7c8804e13839e4c42708c36d218138261de84409c0f381c7098e0502ce3842703ce071c1205ac7184e0782e2059470351ef810647bc071532ba64639d2923c017000e491a994c5db0ae94c9e0188065264b0f8c39486d4a64710842139024866f198419b92dea643177c34251df8586477a91fc3b9247d3fa68b982b29c4f047c7134f2d9e5a048c0928eee9e5b3bfc0908f2c8e0308b4380810c9c3f38bc08f8e1e9fcf4c847f385831fd14c862c3858520994c7e1b890ad263b0e3c98dc77b0ff94c663a982de9de3048c0928ef0a4e7177c10b927305e94c5e1a69090a62b15642cf50918cb64242989c6d90f1a10841ff800900c917262e385c90b314c4614987e68d6f1adc113530fa1520e42986c6370c7607b2985c4732397472c3cf5309807e01ca983c7830f2d452605b816b02a51c5e33386968dcb0d4413586e502a2001400991488dcb1c5c87887410dca09740038080a2930a448a4530581760432981c0570de54bf624a83cf879e18f287ec4ef2115185e02783f48c27184c33d861696e72e042848b728a534c0497e86450a5203f487e84c3032e17dc97a5301a5fe13fc27e8c5ea5ff32a463ac50918e94bf63258c9d0a1231a297dc14d06a9227644e92f910e603744c852f981ae037c47b489d913a24d406c8a96a5ef22cc2d388b0a4f317d4841c6630d291eb6336863c8f531ac4841462187b61ea425086210c4a15cc96882de8f531ea43d687c10eb649e284dc6670706426a97ac49309e249f426052f386964b7a867c683219d09de13b91f0a5e315642ba52ef8aee15d40289274a5db0fa41f58026a353006c8d452eb86e20e42974ce571fae10747ec52e78cba4b7a972c20b05f948b691680668ec7198c3b152e386b60bd276ac26f1da94b8632e8676a5bf1aac33b52dd83920ed296dc5db0d094b662f0868ca5af17c430852d58ea64212969c0dd21794b463e08756a59f0b0c06b82dea59b17bc3dd86f2a5931f8c3a99134a4931964850509b8d4a1a62764c46124913aee7648eba9e0319349664ec9a5923c040b58ec89ec3426c3fc4ebb9d763d82965d2cb06194b36186867325971b3c3f55287892613da779c35d250d3aee77981711d754b260b281671d494b1e0f481eb0c794b16046836501154b0e05d878aa58301ec2318792a57f0a7c88852bd839e07ea95dc0ef05f912f625e83c908293ede05480ab1f6d4ae602392b784ea023295ac64f0d19) (ReplayFast.packedGroup 6 0x4b2c85954fb8cd6417c31e4aefa9f62bbaa90c36d1591547e0168064aa3b176ca8a551b864e032c31e5519883e10ac73a55178cda4ea2a8ac2650ba1544e0748026aa230b441698026a0bf0b5416b802696b3191c82f46d18c8e1b42577cb5906ee2bba895d12b0645543e0c98199030d543681b8689203d125e336849705ae18f2a85c1b90319430e33690c2aa130454190550781da0bf2a82c63b06452b3e1b68371159d540e1b68352aa030da446354ff9ce23c640928f968ddf016c37754fd969a0ddc57154fb86e20db456d526f823249baa7cc7610ff153de06280c70c7953d616b8322a9e706540c354f1a26a0db48524a4186e22902a77c55b273317649cc54eda01a0d447b754eb86da4e72a74c49b09e5539e3248ce694a328f41bb8a508f5317643d454e58cd2166a4fdc9f709fe27ea675c6470c9633aaa71c6470c9a2d12a70c197030d537e2d385b11579537627f8a8ea9b70efc20854d9958616cc53e54d784a64acc1264d198b52346284bc519212d535619e925aa82307dca084b0389fa142458154d3a9920bd2a67c371071d4bf624a92fd07a11b2e1b886caa12f122c84b46cb8d96415a549c3dd299d2a0e5418a92a9a328d40fb8ac2a83f1424649540da81a507a656d40d1959506632887b50d154c6e98d868ca23b0dc488e93b299571e543ce4c7798ee13f4a0c4c7798ee32aaa67c3db18292c1658a850916095336281850516011596334863d0ac61592a65c651020a4e443dac7b509554ab632392aca5a31abc9685137a26e4f043fc4b218c96193459054c98406084401354c78cd608cc2b184070b3d5316281850518c5530e16186530f9153061a4925aa8e719b4a3954b5a96a32baa5fc503293d52f689f8472a977068493c54b98efa1b7aa05c64d281552de86b82dea96b142463d543d85be50f425554b3813a1e0428f462181ba1882a58c2c301ba0b7aa57c14d030d474e02691d2a5cf0d2c97353558eee4d52a56c1af122952ae9c890a727c152a667a84fd1975516e281945aa94f42aca52d28b05bd528e15f824ea943007401080f8a93f141462d549d868a4242a4dcb1711ee041464c54998c32091421f5497a4661052a4ac1870312524e02380f8a0bf417c33953898ab24e22a48c0cb0235523e24a93c8a4a70d14929548d842615e2a45c4950c79522633b865f09b1521e21d8250a90b0d2c92d54838096062aa40c34d0ced51fe9768574a2cb08e42cf4c2d8c9e30b265bc14722c9320e6418cb6a8fb0aac153809ca8f7142463f54798a122a7254ac5030a0a2a02542ca950a122a12a3bccb50a0614146304cb5996a1424640547589265102a32c66928c951ce19c90c2a8e315642bc53cf88124f3aa37c50f0d3151b6161830ca8d719aca3254698bb64cb2a33c5db0af95196204859ea8c702340c54c6f803a00941f74c5998de3162a30cc070a0a3072a2fc2150af95176329868ca8b713ec60d5459843e515e161864d0615515660e84fd1865514e323864d0c922d022bdc55f040a15eaa28c5b70b5a2afaa27c505151551361b38698a8970ab41c75449842a15e2a23c67b0d2d1bde07186f70365511632390bca88719ac11985590b354c7698e868ca88310342cf543fa7660dc498e543d8ea61ec29f5c69f27d550ee15681f723bd50e62f08610a78b144c9e254378a0a13ec638543586e244da9d6c0d7034e4eb2680ccf709f63402a19c505161d2f8ea198bc109fe2f8aa19c4fb0a0a2efa66bc51919ad50c649d850d15190fc602783f0a85f157c1028576a85b19a431e4e13815a384aa15c37120ae4eec3f0853b20b642b2a13d4270a0a141c4c14961a8522f042868960a8531414283895ca84f31ec28689a6a84b2a1c286893492fb13fc4be4ca3960213fc589498f994613ec280898e9947328c283898ca84713fc5dd5421994e13fc62e541f995a13fc631541d994a13fc62d541b86e2477aa0cc4ff18c13166a0c84ff09f63162a0ccc570a0a328a549ca9309fe2a02a0bc50b12c5268628589a0a82b13f42848c70a8231424a08541381ba16824d0c4fd0a062682a08c4fd14052a0e27e8a82a81f01441f9540d89fa142463c47e5834a1f92a05c2c30fb24962541c509150531be27e85090a0631ba641c5091905229606c88a4a81318a43158598a80f129c75754058a1a27fa498ca810a1a24c24c4c5091311500e2818a04a8031ee43c749218a162482497c5090a1624ba9ffc50914814ff62848a86a7f7142454453f98a122a3a4a4c50312914fde55c85a9157d4b4615e83ac85c74b4417153f58cd60c9a435c0dd10d54fce0fb90bba176415a9f8c2c322614fbe35393ed8cc20cec33b53eb8cb61a529f4c50d18b54f9e2848982a7cb0af48ca53e383ee4f8616182dc879f0f341e753df8cee08f430853dd88f2183a4c0c98127b625f4282898ea7b7141c2868c5893031424281850b13014f664cb850d18c1257e5dd850d12bd4f5e1528286a7ab08cc2cf53d3803e022a9d6c37127594f4612a91b5051d4f3e3348598a23b44743fe53cd841e0a1a9e5c489090e333a85dc2c321754f26332863ca78f421416f82c315a94e861ae93a08b4316843394a7b8b6216d453d49778b6216d44bb53c58a2a333a9e1c7692783191c92653bf86660c829dec36910954e4e34f9392a7770dc442553b98046))) (q (q (ReplayFast.packedGroup 6 0x4f6ca17857d0c7218c42ae802703de043c2d0832501a20d9c3f2814aab670ce415e95b2ab970e4c50686cd93fe0f4ca378a010662271436688830a06134450246cd890e037425086cd20b1570e243940b0ade42eaae0c051234e0872a60c1c306be5302adfc7e30ea6551e89a89e4a187570482f90c2a8df51bc19889c5072628344fb85b7141616d450385af14121d8c507864727e351a40f7933f27e2551c4ea54b788b211d2a37c4c32b7d499e028821c940708cc85d89d48727499c50084c5140a0e4c19889c5069a0cec1a5888313aa27bc1618a03141e0dc4a53944d81ba27fa501c331138a0e4c1a589ef06762754161834d1106499c500865f0d3e131450289ff09fa037450194a70a5e5132933c393066227144ff8487069a0cec44189d501ba0414161865924ce0b7c50787510cb61a7c3ae87af061a51bc255526785860d341a5888313de0414a5b9266872727fcae186770cbe280432e8a090cc227543228631066227142438503140a134c267888313ee041406e85ad0b520fec5058a07095a176c2ba87b107a64862198c393141a0cc4ae1c6a92b7f2814a65c50313fd0cc61c98a0d2b76281c1a29091141e0cc44ea86770cba197c5048a010b4a16a450589f7099e1354502888313fe145408284872832532c2f089ef0baa49aaaddc345042656ec17a86830cfa48842bb55bb8c6a18e433b867b0aed0e4e1c995bea16f0d0cadd4393866242dc50385b10b6a282c1c989f6a807544401380e705ed494e1b88b5887270e4c4f7905d86b6535419e819325a10e4e4ea925320ba198c50783710cd22804a019391286a143c50284790d5a415c309854f0fd60a940d2877b0725494e4ea864d24a6415c3f0905b0eba500c2cd821f2af62792a01c5e10bea4ecc507525393aa27fc2a890570fc6494c50084c32805494e32684870fb20b244f250b78662275432182130ab215e4a34857707a6282c34185b713ee0fac1f4951113fe0bec06890570fc61e9c2508485090e18f43348a008663572c50683310cc219dc33e921f216e0134ae18a0b059e494c50385b30b4a27dc50494c7046653248c48326ab975724adfd5bf1411572619782cf0cd6571e119912aab8b084c2ac82f50d0615daae1c331216957062b1840b0b3d56fe2d38a072b7b084c9c055bb8bb6084ca17906f0aee0be41e2804f01ce009a94bc643252d1ede28f81530e221edaadcc2330cd656de2b0859aab6b147404e55b3837e56c61c083aaab5b0d6cad655af888e13c2196c32d216d56b6196921eab570d7415d86af076156a60289534ab4f02a40588e3aa1af194c86b55a589d63da2ad1c50317a53d863298f61215946660589198ab430eec01e86c0a30301548c0559f81620acc23a87a50e9d567601680b702ca029c0a9955500c9566e23083bd07fd566605b815283d709940f585caab2f10f4acac54108f9564e045801f08913bb609281231dd956462ad85ccab1f17cc3085585ab0a1ddaac6c5f30b9951be1b3946eab1702a40335589813e3b22ac3c36b071d4bee16492faab0b1d9cac1c2c506a9449e05381b1224e0192ac0c11f072155fe2538fdeaafb0b14363557b85920da418555798bba1abc15d86108d87073c361936aa627116c9895577823e54ca822c50f208955062ea9540aa0f0d8ca8354d586b653529edc5db28bd436635890d89343142c9ed498f9342263a9a0c0a32681081e2ef82068fdb027c3f64e3180b238c287dc05721f51aee03b86baa71319749c45575884e00c4032523d82464c4c21081e122fe0054002923ca58701dc9615285aa224a12ab9c2b904160952ab1c6a32ac555c6027908d01e952ee0208072a5030d849404763a9761d8aab7c575285e4bb2ab6c07108fd55ae1b08684aad3013c1f755678a5a153aab2c2c501ae42f2ab1c5250a9d5296a52952aa8930b5c16a8559298e4bb4a24905ea8b70db498e5455a8b65152ab0c67d0c31557e19282390655545e82f9516aabb043c193522b8bb619049288365041e0ae42be8577051e18e4318922aa4b70d7c0e3925a9e5b3cb45e7cbbf0a122f3a372c0a30dc9556e092811f1c49556619082370aee555e31c86310649555638886d4aaa7165431e555186be071c0c648a786da229aaa3c5db265a15641199547042a45d28a3d1470315553e11a824eaa9b3164aa5c4f12a93066c27b5461a8c2140c2848c0caa8f19ac2cf455f984e13f461d42078abe081c2bb5545831a062406192a4a9cf013c07c4b47968e3012a45c66d29154dce9b994e6a52f0b3c94b53af86da4ebc89a54238a4603f2796c4fd2845389e7968e431c4e386aaa1c269071d55062f885cca98b09a48f353a98cd24ea27f5d0632a513eb62ed85769dab3fac76a8fac99075314641553f890e30a2a9ec37106da273aa9dc36d06a92eee28185051775293e1b48a4ea8eb18cca3a55298b3a53948e054e982ba53a292fd2ef24bd4946a949250aa733ffc76f826f1f71478e01b91e2aa53176c2ad92ef2a5154de0cc83aeaa6b0f0401352518bb64942a99c0b5021141162319044879b0f3422447558eaa0b72a98c7670fb213a41aa552f82320c9aa96c65324cd2eae25392c2968f2eac1b48b46aa570db41c855298ab6176ca93c5d103ba54523d6c2cf0f595496223925ea1af4f8486b9266aa47056c27952cb8c8e) (ReplayFast.packedGroup 6 0x594e1b68ad6ac9f067c35385d50c1e17c48cf903f0846107c717564d8d4e175430785f1233e40fc74486a70baa186430785f1233e40fc124841b083e40a281fc5d50d4e186481f964f2c9a5946122964aac9b0524b26564f80e60924022964da04a109481644cd89a6133429b503f8baa1a9c30c903f1d1a10947428e750486592e9c083ecac934a1cb23c5c32c8b4bbc1f6528789ee4a1c319948109b140fe215903f07da1a9c2ea86192702090c81651d9846e4e049f691d90469590e285850d18b9553ea34954eac8308cc129563f855a42bab1ed057213a414ab1dc0bb21d13c2e136826b1e1558e615c8610a32300ac8c8946eac6f18d431c8598ac6b3e5c0918f4aac67048478c54a5858a529277bc423207d3a3e2c38e8e9d7f05240394e0f9d7e3bda706ce0d1c1758cc70582691c1d58ce135826d1c9958c61238576ac5f09042cf53838c6a4e0ab16c7cb0e6d58ae74d85711d4d58a60b381b2a49f0d749274e5fa23e560a706ce0d1c9609bc72f55e58cc61584af25627804a008c16c527b8416541a5bcc5dd24f525564aa850109fa254a4aac9550a162de2b12c08b0519462e1b0820b050d14be297918aa6370db498d952aac4709d4492489b8c7e190c561889b198d224644888af01be2192b10c4dd0392135a499ca9101b224ca9eac62b0c5210249ea561f8cf219fc30c561d8b4e245ab0dd4df156a16ac55b5619815602a46ec5617a322566ab0ac50d11c9584e1e083f4ac23073cb07c293044d58361f68deeac170fb46f056098f0e1dfa125c235049555d60559574ac0f19041f656058ece44b2b01c045229d58061f68d36abff307c2d88c22abfb190431f95f8a2ef1a0433c9176abf716ac4884997932e037449d55f9997a331c2d28cc2a93f141462e4cafa93e32baafac6412bea57de2d585b1197157d632088f39976169c660489b81ba246a438c89b10e2037c47955f38cd60caaaf8c5d92bdf15842e655d18be657429ebc36920a60e3c12b93d6abdb10d420651e5858a4792af5c4b3238157a6a7b8026abcf066c27855e58bee16628ecc01d23b1578e05491608e2f17dc38b53eb8ce213829c4c69f27124faaa8bd517004d578633285350d31577e126824f00e20d3aaeec6630bee166aaedc4930799576676e802b2301575e05480ad0162391a0fdc0a905220744017826905621d1c0fd4f958156029c7ca55d580aa02a4148809caba71a0c0c45173a2e64582ae8d3eb0342427a3dac6510f6a1a3a37bc0b50ded4c1e1dd8443260e0f8aae7c37705920d4aaa0c5612a81573606180c709e5487e197921eab9717c492055bfa58a061aac8c681030d556e80d85871fa9551e14f822aaa0b18cca824c018526161c00847ef8b0e0a7c3f74b5598022d541bb8aeaa64b00c41dd844f264a51be04f8066a15f414c1b490ae9ec71a941c286989d971d843d9830d0c4a12b275ecebd02d605947654ebd9d7a05c47b14ef79d523c140b38ef68e9706d4390874aa893008407953f18176042298cc0bb02a54b1e1af8188a24f048c893524b80564d3a8dcd2c704c945ce8b982b0a28310b48b54131818204c2849c3bd08c2100283ac02b00c90d5616483549ddb3bb4aad8e188e733a8474d87391d3d3efe8a081069f4b011483a46e98f0a1ba2503ca070b0e3efc2b89038941b0d942ec93b6941726a443a81af12c9281e7d285711fc5280e0c881869403010407c49af8236006c039490d878e1052008d24b0802004400b87e690f721ec5fa88d5035225a243dc87b135e069c486487b835e06ac43d49ff8bb649aa4f2c5d72b21203602b8059061d1f962ee91b88d9b1bfc35e848d2a650e4e29284f28663030408d42c781ba4c620fcc393020728340818a0b0b6216dc2d58a0713ee2824320855903f215e40f78205042a0b1c4ea82330cd6531ca2480272a360ce450142c7872628340818a0b0b62281c2d58a0903f215642bc81ef066242ec4e241f9872628340818a0b0b6e1b344fb410387262834a378a010c960cc44e2810313ee16d42d78a0727e22822081c393141a51bc500864b06622714407880d082e1f9444181f913de41643f187e10fd61e9c3d7877b1406532c50286ad08f227941528395034a153c28789ff090e037425584a9094242f408183b9007a15c41f182c721252796a658a0508f207e41c98a0d13de465430985db0bc2281c2d38a090bea283c5ac836d13c94f6e0548fe900cd280e1c98a0d28de28044418331138a192ca2685a083f30cc44e28393141a572ca378a0103f2281c2ed857d03de56fc82c41f9857a0cc44e28393141a1f94441946f1402169c50490590fc61d4c0fc89d5066608cc9ed824c83f30e4c50685a70662271450181f903e615bca378a01020a0cc44e282c307262834325880f101a416478087e10eba0c3c14f82270e5e502c246848f0d71280e19889c5072642ec50647e5ab960e4c5068331138a01c43f289ef057a0d24129825503de551c50385a714062822aa3c2bd00e20d2412a8253267e56cc9b147e587262834ae58331138a1f944ea90bb03de551ca338a06aa8f51bc5008393141a134450290590fca27543f0905b286a283c2d3876314111f9619889c528de28041c98a0d2b9601c482c87e30ea6192c19c87e5140e169c504823304a24f6e0f795468fcb0ce403885db2652)) (q (ReplayFast.packedGroup 6 0x18f2466c8cd13a2278c1bb89f4919b54f44f0836913d921f62cb890d10fa06540c788c181fa422a45ac8cd0f5921f62cb927d082e24341e388b5134221f446084b304aa01247218f891f2e3e747cf8ec700f20a6c22e95d89343165c21a88a6916b165c93e843511692336a8088d4918301bc43e48b58b2e243493e83c70bc2229c936887d059e095425984cb00920134aa28e2710f622d446089a116b221e2460c36d071a3e3c46048b5a8522332453d36304a91eb645388b481f7165c130890d01f61eb400e8235065e0464167926c8f5b165c13083c724fa24342e180fb2a221eb49519363004238bc91782f9099603d2577caef168d393682b8b3c9c972b9c719c37716a138be2cb82610baa3dfc93e47ad8c86576c3d64e2d9aee09b46a24e25814e4492711ce2304da09a475b4e239d6609ac79a40fb8b2e098448680fb0a62422a48fc8a511fd03ee13080fb211521f682f926c81f709842cb85d524fa03ec15c919281f7165c130890d0926548c2ea927d011e03ec8c9486390c621f449180dd123d21f606b80d9138d218e442886301be21f207dc59704c224342499523078e49f420b8609046e08f415e823f1c464a8c00e8021244a03ec84b84b7098612e486381cb1b9635446d68d9b1ace34cc713826d02e21f42711c4932a46046493684cb20be10bc07b80529c171a84af042618b2e098420a87dd879647aa1d2c3a51e4e113c75643a588aa112c75542618baa165c2fd92870cfa1abc35686070c0a174431c86310796079c207823505fe0464936955f0672090414387dd074a09847a38e0b085e3f12705c417005e019c36991291c164a542178ff89c1710bc80742619cc638b41308e50874b105c1e586390c6e128c70583a51c4609842178e6084c3128c0e88e251c5e4c1437e9119252a399c14d835104c138960c7842f1cd1388e7128e22874b01ec01783a50156116403391810dba1e9423a844d1c660a4414a8ed7246e3fd2719ce33246e3fb414d90069c673b4c14d8eda874b38cc0548edd20223e5487a804b031e0e92719c02f00ce392c8818e3305364032725c6db0e9a1b4c37d8e651fde3fdc7a2819503361f549828f5c9c6700bc03386d322520744736910304c2066ca764e0b882e128c7058fb71c9638cc2178fc69c6701ec22c8e329c97392c7d582951f5d392e148829b1f6938ce02a809d230207840148005005602340868eb29c1701ec7268e4b1c42394c727829100ae116405890d3246e382a3eec417094612cc3ee807b1c6639bc7268e551c963884729829108c6015c22593a69cdf01ec0188e391f6e3f3c7328fc308c60a6c8c04e33807a38cc71c8e6503a239b40548f951e92063c9498f6e9cdb015403391030da6405c806829b2581399603d8fef1ffa3fdc0548463052a460271cc0ab2396396a719c03d1c6639942b8845908964c1a719c07b03a2389402b92931c5e063c7fd8e671c8239bc14d80af089611648c34e2f9c66569c8814e259c4a4eac71747dd9f9a39b40c781cb02c63cdc01e8f391cc638b47408e3903a202ec3ee4f3980aa3d1c0338f390da63d0c7b586fb26093d1e05480ab20253ce60e8910320263db4918900a9e6f39447b38fcb1f623ce47e08fb700aa1174b1d4e6d9e6e00f47c68ffb1f263d1c7364ffbabae440a7c6cf8d1e8e398a7e6d0151ff63f3482793ab8162440a943c5970ba218e41e581e7081e08d408c926d1eff08f48c94f379efe39440188f369e8f029c03386d322521bec0858f47252a3d0a79bc0a700ce1b4c36d86fb0e9a042c79a87d51e6d042e091810a9cd339a49438e44a52701ec02b80bb260a0784ad05287815a440a912c02503ce3eb41fa4d0f87724a4a625cc4b1a1d469e25c81211afd44fe02883f4a12f10fc2659541082940fe02586412c25396e22594b69b83190400e91a6987f0a843754c2983c243c43908109244a054a60ccc190b0a161c6fe4c199b8e160c6e04b8b828234ca575d13f08e924f620f842b1a7124de32e88df8be256da454c01507fd21d643a899301ba24da453c8a7115122969d588a5127922e61b6837115a50e56aca83948d170dc4a90455f963e2e141b48bda899b2e2c591836917c10e5657585d50d4e183c2f885e1072a483c26684c509a630a42af8c0927da143c34587f7187e237c46c88dd1156121c2a987d9059222e2604cc190a12302261fc50f0d161fe43d98c3f15ea425c2938c1a987f121ca0c8105185b14245794c29aba2305e6138509182d236e61f8505182d157e3288c2c899b2baca3043a5819e009a1cac19b1cb61754353860f0c3206541e98aeb0be2178428784cd207e1314293819f11b61754ae886a70abe0a94a2a83950cee389c32280d10d161fdc3d384fd2a7e12821cac2a528aa18fc1d292870d161fdc3fe87a70ef613f46148bb3090e0e54a0c811f094151566108c1918361954245868b28321ff4082877b15ea0cdc5d7914516bd40fe575903f28a94a1e32791d9984213f461b48db91b213f446d503f8baa1a9cb24860e899b1754353860f2ba21334b2384d3250d396e2ea86a72ca21862575c6a70baa1864b2696510d4e175430785f1233e40fc20f842315d619d473c4aeb8d4e175430785f1233e40fcae881a12c9e108c20f8e830c3259348ec8e5b0b0e0c0c31f867727de2d04b2983a515d5) (q (ReplayFast.packedGroup 6 0x89c1158e9f0026181474a83031d4a064c0d08e991d5e45fc23184a31d561afe21891c08c0b067c75784630767171c755437b8df602540848e9d07663a941bd8eaf033e065474a8517a6fe3a621d9c193033a06640d08e991d2a4a74757917f08c6128c4868eaa86f7118c3028eaa821304241bd8e990f1e063c0ca81931c0a3a5c7578ea50bde01dc7588ea3047a08e47508e9b01520a5401783b31d5a145c8c0846708c63aa475585970c0b10c493e45178852108c7538ea90b2e41aa1d9c42b0fe90dee3b88109024617bc0538e951d623a8c0ce8197033e08e411e8ea51d2e3abc74d8ea1052a01dc017837b07663ab428b8ea90846119c8c045178b2e10c43f843b380aa10ac22e907086f704240918e951d460c6c11c8e9b005e065c74b8077047a3a840ce8ea5052a067c75785ef1d62029c29c853d1d5a0dec9bc87d51d3e17ec8289061090615fc754841708ce1afa1bdc7490dae019c1b7c41708f904263778109015a02a4158ce990f1e3812084ceb71d46090411c8e051d36015438087390db63abc3a681091d4a0a549608eab05623a540c88e99071a4de47368e9f0b8e3ac2158cea30482042475282951c0a1c0436d874d0e723abc36b80550c0a08e474d8eb70e1e1bec1d9837b1d623a640c7836f253a0ac49ab82691d52418474f41099d6e1bec302819d03323b1c74a929d1d520ecc0848eb11ca64a8a1b7c191031e064c5a38e951d2e4a74752836f06d2042403b81570a2e4442763c19d0332068474a929d26ae3aba75bc6d30e021dc2736c29721e51c0637786050152490c03591611d4e108c74d8ea926c6165c8b88eb109720ecc74a46058c0a1c025d5c06300d202ac21484231d5a3a9c8358ea88e033a6c38086ee968f06440c78e95238a3a5a380c7011c0a00bc17f80a900c61b4c37d837d1d460c6c74a910706f62d1c74b437d832606740cc8e9906fa3a523fac45d23011ce60cf81a1032a3a541bd8e988bdf11942f74737897213722f7c7f51d3a0a842c287391d2a048c74c818f032a064c74b929d1d5e3a9403b8689060608ac3ef87330e6e02ac0f087731d5a475c2f7854b1d5217ec8d747398542064474c80a70e72181a3fac05500ba0ecc7638eb71d2a3a940cb81911d2e3a6403b80a70f263a8c3a28ed288cb11a4235845f08ca3aa47578ead1d5610c4af54739882e108c2148ea9233a3a9a1d9c73903263a641d981230ee31c0470247398e02381439c80771d2e063c74c812306f51ce67028ea505461ce40918ea31d3208f411c81951d423a6c75780a90bfe00bc2358689260646043dd8423085210ac2f78ea91d4e3ab42bf906a8e73381475282a306f63a640c781951d2e3abc2358739005e3a6c11b8e6d01523a8239cc1951d5e11ac151805721a202a4377c7711d410ece38081a11d5e11ac0cc8e9700ee38140538ec717550dee3b8837a86fb1fd474b437b9dae3ac470280a71d4a3a8414a838d1dba0bfc1be91090d0e0ecc3a6837b236e0ad413385fb20c617e474f859706a23aa439c8e970dde066c7574edd9c0a3a941c68295014e181474d802f22e609a474f906120a23aa42bf85c71d923aaa76bce05014e3a943b88ea10bfe1f543a486050dae458474d4771847a3a8a1bec0a7071a1dc41be46ef814e108c25384670dde0a5411b8ea09da708f4750838d21e539b603b8e6d22b93ade0c9819d0332068474c8e951d2e3abc053812300ee2eae5d58eb71d513b1e7028093053a0a8c14b8e9f1d4a3a840f18193033a06640d08e991d2a3a5c94e8eaf024608dc74d802f00c6441c36986db05fe1bec3dc823522fe4d5c11e857f09463aa40a5859122e23a9c2bc962b085223742dc84310bfa3ab275bc07725864574251803122e23a9a759c055054216143f38793000e4d0a729ceb30b2e394a759c4a3004a1054729ce531d5139b60178e6c9cd31e943824c3f88b20eec221478f84521c061208ea284533a7411487011d5108a611481911d291d1e3018e5a84533a742c390771d4e106c1dc81951d5e119c200878f21b61e340f082290606064c75242298452004c8eb41d383a60a647538e9b2c5600f41348c3f0e8e07f2380c1931d4a064414f818f1d2a3a5c18187010e06436c99d8e688e034c142518435253208b600f840c801f015c181800f2222448c39880130459003e006800f0e013a0686f80669cdf11748bd4e6d9d4608e474d4e698e963a6a733c2950f25399603c829b2221398e86f822a9cc300bc7284e538342501a728c0ab00cd2d565aa84009c9f3a84721c2491d4538be058860308ed382e2c38226987f09a41594b55a80216e25a9c13508712d1e0c78e9893eb0444192487d80f24cd23eec1491d45181e2c28607187d1d2e1238ea28c0f000c007922c8c0b08e475144bfa36e12f61c6874a84fb09f491b43138a8a130207dc59701f6105448687dc81f70c4c26180fa8627165c93e87dd081d09862808c7081f703ec0d0819901fa31620f2c5dd0572462a07dc59704c249f448684c91c1603ec33c867d0d5e1ab4303860503ca046425e84bf218e4a8a0f2c5970b86243443e81e50cda0c4caed863c93db2f4c1b68b7c83cb165c2e1890d2546079425b49e396aa2e941b48b4093c32cf45fe8369174127464e88ae906ee2d4a4e8c37106da2b524d0cb5506e2594a25bc4b7095e) (ReplayFast.packedGroup 6 0x116c20f85871c5e1e7c887873123e90c7622d8419231d0ac619c83aa84531764147422589de11220e9c1e10db201a2084d58b000e089204bc303044900462c79552801f1a5431885ca801b138c845400382123a740088ead0562000c1148e050f1e3a640078eaf033e06840cd8e951d4a3a5c94e829f060601dc04b90fb08de003204bc00f1d5e08a47028003082e074c754811d00e6007c8ed400f84523814001841700223ab4007811d00e601142128ea6801f004475682291c0a1e3c74c853d08ba0ac40848e9d00b2003c74a819d032e3a9474b829f00ee02743908097036d003e0088ead08ba08a47028003082e0ac40e98ea902123a7418e81991d4a0a7c181800f0afe104c93e84a31d5601ec880431d845238140848e9d063a0a4c727431d9d2e0044756845d0452381400184170562074c75492c309461034751801f1d7d08a6001801108563ab2001c0111d5a0ac4001845d1d5e08a428b8e0484530044756800308b23aac22e8eaf03a63aa421a95ea801b025c7df4003800638143ee80031c0a074c754843500223ab41148e9908063a940d08eaf0a7a0ac418e800d02123a7495980731d3601140e78ea70fce0a8475883a506f9100e0088ead05620c740018e05001a08a474c81d31d52042474e8059053e0274390800f1d2a067c757853d012e06dc08e8435097210341d9c01f00e5025e1c68e4e801f042474e80111d5a0ac4006829f233500360088ead0562074c75481091d3a01ec03b80971d563a5c1e3819703323a54752800f094657b2001c2291d32004475682b102123a741d980770006003474b819703323a54752812326f648ea1d9c2291d32004475682b1063a042474e85170dd63abc14f8ea5033a06643808e951d2e4a7403586d902d230a21bdc7a508e508a60088ead05620c740848e9d0452063c0c98e051d2e3a9403b829f0dd50ac605580af05610c762bf81d31d520c74702843506f50e960848e9d0532171c74f437d80223ab475583a5077611cc3ce879508850dee0e98ea900223ab40848e9d081e104c93e801f077e0f242518eab00e601ec922811d02263a547188ea50332068474b84f91d5e13ac605431d8afe074c754831d0766103c93e83bf1d563a9c03d837a863b042474e829f04463a94380831d06f90ece0e98ea902123a742178ea70c0e00c4758918100f201ec1d98e9e86f700c48c041d382123a740e98e95033a3a9414f80111d5a064474c80af06f63814210845b0b0e1ada1bdc1091d3a01640088ead03a63a540c88e99015e116c0cb8e9700ee0674752829f22221cc48878403026a0dec03982ff008a26bc75384a30bdf10648ff440380223ab422d81d31d2a065c74b807702123a7402c81911d3202bc0ce8ea5053e444488785ee83a70044756845b02123a7402c81d31d3202bc20184a71d5e06840cd8ea51d2e4a7414f830300ee444487d910f0e6204740918e0506f617be20b843b235a3a9a1bdc1091d3a4acc1bd440380223ab40e98e99015e116c0848e9d00b2181475281991d2e01dc38185ef2222443c20f84028bdf042474e82931d42004475681d31d32116c057923d0bdd1c0e08485871d3918160088ead03a63a6422d80af02123a7414f8587001d074e0088ead08b6042474e8229031e06540c98e051d2e3abc75280ab094e1f4a008c1d31d4200442f7ce431c09074e0088e05087a074a113c30326d5074e23f80111c0a1e3c74c80ad02123a7414980590bf61d2c74d81d3039e17bc21c80732c56519c00f883711ba1c0c3a487450e621e4c11386050afe419c75447039d3202b40848e9d05261f5415a8ea5034e06640c289728bdf04240088e050e960a940a4824c83a717ec15280111c0a042412685ef2c56074a2f7c1490871074e0848e9d1d36073c152824d002238143c78e99015a0a4c75381d3007a106c74f8ea9029201cc00e801f20ce15fc113872f0e4a07f4133826486f74dac74d401182123a7400880a71d3206440c781931d2a3a5c752830306f62d1c8a5870303c2001c86d86d9175615fcaa3437b82123a741bd8011014e3a640c88e95032a3abc0c98ea502ae3aa40548ea10bde3ac4218854b08cb182424141578606161c21184a70fde005c886401186f6042474e81571d52161c2118011053e3a943808ec7063b4384035415782123a741bd8d4308ca3aac03d843102ae1c0475292bf0e621ce474a84b9081a008c18e8ea28e730a7c18187df044a15fc009918d08251c060c9819d1d32048c74a415788621194755807b02123a7428b8eaf06f63acc758815722b645840318ea71d36001c835857f0fce4c4414c8ea104e63a7a0abc07b02123a7402c86d30db21b5c37d870f25821c8495f829905263a947508193033a06641be86091d323a5474b8483253a13ac29c8157215e06da232c43108c9181e150860688cb0f1c0848e9d24fa42042bf84651d4e00c421480670da643b488a8e9f0ddf15842e3859a88cb49f423f85d50ac259121bdc09508ca3ac428b8eaf08ce118c7548eab06f6105c93e85f108fd0dee2328eb1012a145c75784671d520dec36984631d560f1c0338029006210c475391c1251a11f228bc1091d3a067c0d081951d2a145c75246058136042474e858708ce08ac757819f03423a541818ea486f743b437d809b02123a741bd857f222a))))) (q (q (q (ReplayFast.packedGroup 6 0x347c2d28d16946b28cc51a85a5145d018e01680a7024a018a87fce0921fe566a8c4c6a12b1d08662ef8219040e4bb28bfc32f251d45ee19e925a83db098c0f64eb79d6e0e428b9c501154d44169a0910521f145863458b68a29717dc920513b83265782393c6b50e4e07f24ccd585072125ee2828984923f309c285897a843308642ba48a5914a247c4cc80d7153d21e647e850b10f144a612b95f0a2074b543bb4219a4ae08642be493f929a24fa52ac201041a009a4a6c94d12d20ddc4a0489394aa440c4494a5581ae036452a5125882e019a4bec97d1319259e5ec850b12cd262e4cc85091315265e892899701b2035c54e512591fa21e406f88a294770dc41b68a3a949f293c52f47f38fe61d4288ccb810b562dfa4d5c5050a1a26aa886c36906a929ee53d94d8929b0db41b4894ca213142c47c51078c720b5ca3f5103a206254c06e8866a207037c06b88bca203090419550fb9e323e5c08f8f4a85370a7c14d8fd0a1bf437c97a50f3a846148c0c7854ea1df156c341857725de09da86fc4b5032e03f24f0ccbf0a1626da4e8c9d113c114be2f9852ea1b70db4ac150d192ee26ca863c37721592c8e326864716453ce62b08f38a16306bc7d74097853e025a854c0792ba9429e054806aa13f117c8cc4ffb8c6e3fea704c4611c1130fe2258c3e9cc310ac73045ef88b617ba2fac5390be933be3508cee988719a462146b7827e1ada84bc34324f542362b095dca0eb57d4afe5067813e41d23f2c2bb0fc9413e015946ea02f0594acc50158baa56327f7c6711fdd404e21e8d42a023175c907500f8baa572a39dc05b0e754036249954aa0170b5ca8d4ffd8baa54527fdc49928e93fe60548ec89fef006c8c44fef8c8e4dca7f6d33d2a653f3e45382529f9b01348584fcb814258a2655c463089614f49b48cab0fb50e7e1b28264872f0e5c1cf86849f8b10c484583c7081a508c23e4fc381464a440404d0f8836343a7e0c63326f93efe34492cc9f6f4cac8164fb1877e43ba7d7d52b227642ca7d5c3691f113e7e3b0830a9f2b0d9c9244f9386663a863528ea09f1f190496d4f8d8cba4cb411c931496f30d945bc4f89859249227bfc0d1295d3dbe11993be9edb55141474f6b8c824c827b3d57b0f9a414a7aec20519f512f605684bc9e8f177c1ae82b727993d0eb1a8e709e8314c4a914f398bee49042e98f378bb2418a79ac667070e0c8a75ac4db08f2137274dc5f90b95388e74d8e231d693cce19c832f01ed3c9e2ac942c861f04141874edd8bee427a76bc04f211a03e2769c9f90a1227da763cf831e7a048c72b4ebfa1ba052a750cea10d313ade854830a9d67175c2be49eb86ee27aa758c2c90fb11ba622d847487c300dc1f086e90105186e2a8861b25b21732757d2c921651b1602d86c48ee31dc42cd44bd897a1f52756c43b07d93aae2d985b118a53aa6643850919753a9e092959c9d4b18e416b82d525da4ca2751c6a72c713a863528195075d3a7eaf381609d3b0d8c9db43f3809e4ee41f94e9b80fa388c799826f1e813a6603e826b1da93a5e919840c9d2b007401080f49d0329dc44fca7107ba29ca43ac8751d02036406f889e9d0323e406b8a989c330cfc9714e178cc61a6270ace171c3209a470a4e6d86d20ddc5dc4e5388c64a9a727c189008e061a721c6ad24fd38e632195110c792b965678ae49a3341b42e84d0d8baa176415f46058c0a4dbc68c85b50b5e343268cd36f1a32344a718c5272a4534662b5936f1a311b1668784690d89381601b80a102ce4a840a94d43827e52ea67fc3432a0d33ee92b857899e3177410693b499df17cc34b4cd5aade50bc92b92ed28bd33369f090a72765313e1b0951105f519261ad92708beb19242fa86450d4630de2968694965f0d940c346498bea191c3248cfb0c9a2cbc3258cd5186e10249d84c378c8e30dc67c85b51875310e2b1840b0b3130de323864d165e1924a218cfa8beb192432385f519f617c43238cff0c9233ec3268b2f0466191c3248cfb0c96335432285b10b6e33e461d840926292eae16795c6964b0d84105921e964314246054af78706485a2fac64b0c92193457b8bab0bea2ca46778cd1070e485a57bc64b0c92193432285b10b6e30dc57b8c33199a2c94676840904664c5257bc6450b6e19342969375070e2c842618af69883302c60dc509183530de6778cd1098630da614c50918e52eae2948cf0968f008c00f80f2916f22dc06c80dd127122de4ca80d7153522d633d8683075921f67a88f1f024239e241bc33709b51fd6319863b06491fc6358835f24b91f7e2ee847e85330a6443e47dd8c8655aa3c7c7dd0f1e18cc62c87f116f642cc3f187670fbd1fc63c787dd21661f8482d87f1215a0ddc3fa47f18a1e316431984f3029a1e3c3ee87f10feb14245b747f1a16658143f14715815a434a12fd5cf225a097c38a81528fdf0ddc164810525951f7e8968377029a498495647dd8cd62c123e9d4e102951eb616182c70fc641623c7c66319051dc631c863106451d2e2ef820f26591ce608e80f71c4d0e9605683a48e071eb445a837106ee22da380c0b506061b0a375c35f07611ade020921c8c0f182415f432d86b60cb2302cc412562310c627458f887e138228bc04b2a6913e601884271ca111be01884271c71100e0178e80874b0a5c888437d8526) (ReplayFast.packedGroup 6 0x1bc52ad64104a2295415f4bb3a1661fac3bd8b590bfe0e3a196c2cf065a2ecc0608326982f08cca354c138466301e1c0811106412ecea6495ac9763140c61145658b62304c28495fe892b12542b24b2186923092455c50b2bfd1bde08f86f6910307bc666472f82022bea35dc5f124d5040657c94610d761cbc4558bb1262253045d98377059214e40b190c521662d64965850f0fc611ac86c87671d6a128c8bd888111b2301c53981011642560a440d0b30fc61d9c1bb864d176a4a4c75793f323ce07bc44082570fc92ed62848a709767307ca60864d11ba4a4c8bd8a769763306c5b48c272982238c5d882c922f629fc3d684fd01ba30c461d82df28461d440a68e5e91571aec3978c1b11562b225d8c367057a30e2455caff2982191c455917b147d2c8627f87b68d7730b43268c1b0d16305c9888b210d762ed48628673226e143c28987e317622ecc3b392fb01f91aee0b186bb222a307235dc1630592415c86292531e021aec3f1846b21621fbc080876709fa1edca9d5115a1621aea590d3110e5e306c1c4868b185a305c9a08b21274e2eba590ceab02c62c8488a8a73069e377c99993f313f12c860b18b21222b047435dc2c920ae43149298faf1e021f8c3f5846b0ece1decae7953b228a0a4435d4eab8d5a4dea46bc50911ad2c861649057218a3ebc3f1850f034a1d9c9d2953b1d6a0534a118b20982f306c60b48ab95ea4a4c4554c2d985a2bd2736c1050a323d82628d12923cd1aee05686ba98731ac40e386ea984b1ac496e472f8e5e2bee9b58c248e5f1cbc57cd2ef27991cbe9888a7515f21cbc302429986ee0b24323925320ae4ef43f187e10fd643143b3875d0ef611acae7830b228a02b414c472f82c6194c1bb82c90afe19cc78090c50fc61f843b3875d06aa0d4c18580bb222a1cbc38892bc95f32bec57c4a759836311c7558c508d171a2c56f868b1cda2d22345d16106d21a2c57f41eb8be617540f5496b8a0e29d22e7d2f512d507ae0f585ce981b14345794b5da4223eaa4b7c501187125ae4b784ff12d525c64b8850d0a0e30324d5c5b1135525c64b8850512d525464a8850d16b9305623f854e92f3305428689788d3b198c2fb869ca1ff13ac87f5027a85a3b96772844d08963b82772d02708aa3b92a16cee72066113c814542985223f42918c1990a5a4dd2751c35f1d452d869188b60a51b1964946530f86d206bc9878f88a83329d42828a70a80f01cc1284b67808a01ca501c19714052bf657e8b66a803589c74b486b912a21aa9eece9505f54f663188694a79b25b42868c06912b037c06c8894a76b159ca4753b187ba235a590c4fd16414eae1ee896aa74f14245d653898be61a8439f86950c664dfe0cc84f2a5df142c977537d870e4dd28ccc4931c61306e60d919926f251829bdc64306c649fa9bcc5f30a4a4a6c39f936f8c6606641c94c45988a308a8ccd36f0d3e306ca30852526f2301c9b99198a6f31a7c292850b0a1225ac9b9c47f24a93a8e3338ea2a6df4d049b78c230b6230929b7cc45268216c49b5c50918294d0e3318f62a683307c607c509181d4cf63af9248a65718e4168932184ca4052966c6a124793e4e1b491de9d470e0c7c94afd96c616c45b24afb95f616c457e43cd846642320f5c1eb079a46e2677c5dd1d45173e2e792cd2029003e2ea85f30d42003c2e581a10c6233ba988cb5d0a122d7a79cd5e5211a422c79c4c338a0a30ca97ac50d0a02302a60dcc1b181613f46034c1b89fe306a977c50912d531162848c12952730945498c44a5cb1264ad78026a5b7411c31e529b8a4a4a6a96ac2032992159c24d52cd8ace11228c4c5d52311437e26e866521bd420e2fb9082a593176434252c38ac217dc2e6867b21051b9e01a826d03a20204373825ca58303c4a8952b18d5a4f72953c6350ced4a8619f835b253b1ac40e483aea22f1ac41af9116a527037485f52918bb21732947c123023e348a946c105058650f2886c14d22194a1e87686d32b1549ee22d83fea4e30d1426d52618586194c1b893b30fee1fe488e87530ec244e41864f07834e212a723cf070242391a0abc46702ad49761b4954320a5177e1b285df276d4916356923d8bba1f7291dc04f29053a861c28ea0a46746e42e852318a0a2d7275fc1971d7d48b62fb9388a44b067c0ce93929e6f2cbc86e4531846201b420680271e6e14c48454f378b2e489479b9240a44b16442cb85d29d033a0454b83d7150d028e0518ee701623b62051c0a3014a4002767d5db2381301609a89ae937f09a476749a588aa00dc20c83b9063a58241f144ed89da0f324cfc9bf134a14644cf4bdf97be301428c8bea9647192c591521d8bba4652907d48b2a2d47d620396368edb1e2439483e486ff0dfc1a8876d0e22055224dc63d0933126c24c51eb838a2cba24cc499004d476e2868c5ea397405caaa80628ad317642b482630b994716b198e7098ff0d8497249ab9356261c2838c7ea35f126c0674747816210943a350eb80ee1e4a7f4c07721d5382e0e78e0a92b7304462e83db190925360548fe9248524fe49f894d12b5335e66b8d02a35b144c2888c30a3370104af4453182be14c407e51998a1a14244b65193808a0fd24c4c98927b1463e2b384470ba5463645b887701be2282631c50d18c5262628589889e173c2c0014d1d9a3a)) (q (ReplayFast.packedGroup 6 0x6ec1af815b14f7393c04692c694ef124c7a04a75804a09924d5c6392372173245ac0eb057a22d24c1c1bb075d22d635788b50c210eb63578983075926762ea85f10c1d260e341956092df029c91f49698c2e10fa49ccf51024639e2498c2a50c2124be5d785b517a5242e85987eb0ef60e4429d92ac822b4fac119866b022a0ce4861950900da09440c9804d0295240e497893091c34fe454f48d397b6142c4b448ab991632fa43bc2b92439213eb0a886e8ee303ac335823311bd1af6650850918d917d62828bca874b568c5f642c18e920aca075c67105820e9430284c301d60e942d385b11a0a19c42828c8c874b19c416080eb0b6a0e9426385b1098629d44708c230c8e19c42b295c914f5122e2858876874b03ac2d885b5074a30f407585b50b622ec21d2c2c10ac2305a196ccb30a0a317a160c671058203ac2d885a719820c8e284908685830b0419682330cd603ac2d88323059e0cbc89542c181d616c416087710b6a0b6c1d28c2f09a226aa1d2c32d01d616c41608771074a035c2d8848b217e2e021d2c3a501d616c4196850b11f50e96160832d046619ac07585b10b6a134460d85f5115625ba196c2330cd60b0407585b1074a0ccc42786bd22f6434449c94c70659213e8bd899c8d7b213c1d280eb0b620b048bd86bc909f0e9416080eb0b6a19c4268939b22f60b021d2c2c101d616c42da83a5185e13442d889032b922a8c3b88c9d0acb03742b247718a5233aa2b2c6730b4242f43f185710c4a48621d2c56507491af643b848b13290e961d280eb2b9216c426fca9b0a122a2a1d2c2c1074a03aa069c0d31f5d0e962d883a511a62f5c245c48701ba192c82c87e30f4e1dc21d2c64b0b6241643f187e10ea6242c1d28b811f5e122c66443a58b62242c427884d11f641643f187530fc2192c2458cc901a62e0206dd4e92929034e82c87eb0ef61f8482d87e30ea6192c85f91351c220db48a284df01b6034c0f9851d0d1a0e9424686bc891719ac96e8b811952122c26f490ba0b21f8c3d387530fc2192c2d8848709be1dc406e88c48ee329dc2d045658582134407585b50ac9137e89a856f2af90b0607585a70b620b0461d8d04858319c416084df01d616c42da82c1187a19c41198c2f14ea0ce43b843238a162a6a160c0eb0646260c16085b1066619ac11994c7065a191c4d58771156232cc4859293172926ae64e8aa312064a4c5c442c1930608cc07585b1058203ac2d8866b13561784adb4a778ae212824d5cb590da20db45ca85151711260e19180eb135603ac2d895c913063a8c6758ac5123a2ea49498cc894ab513c558498381d616c4ae4898311f632cc64e8a9b17ae41643f187eb17021d4c3bd9135215607bc1b38c309307260c2818ab09307140c66d8b951216192c9494323982619ac11983391736531c0388a5485832f5c2818bf081d70b0488a86711362260c191898305824454ae48ab7197603ac48880dd14ee34543239293173929de29490bf173903ae19c81c501d5260e16091150ce2260c4d8c4c30c09260e3389115058216dc263898314ea237432395c914ee57fc9498b6293070b04261911491573fecaa545f5a38246ec2ce42c1858217d4191c9b30a1632ea160c5ab058217d44d886710a1a421a160c2c1222a17d44558323235e266a191c323058244542fa88ab046624d44c19173059e0cbc79a49838c963074ab28501171924d64d184ff130522ae33592dc864716dc1608c1b09a24452160c66b0b6e445416083231856338c1198333298e13443238b87065a240472f8aa08647192c160866b0b6e17d43388233066622ac49a8a7512e62bf446e956514ee0b3c1969129064630d2894cffb252d24d6199866b0466531c196864b126a44a42858a96a253192c28588f72aca2df249ac991126a21cc9498956915716dc2fa911509a222ac4b942c1858244a28d7c501199d44a62fa899b0a163262160c5b70ce20b0453a85b7176e16dc89443238a32122c191832706ce03fc3da4c1d8a022412160c2330cd617d488a84d1183a3aa454b8bd311ee22744c88cbf034e4164a228bb30fd20b041b3870b065603fc0934c1d846619ac167832f064e067460e4ea98a164f9a5cdc2d72ab920b689a928b228917d641685f5222a2e6ca5445f58bea16ac88a882d173633cc33884ff210d2e6e33392dc905b17d488a8ea90b5634448bd85ab17ee46bc5cd45f59d5216dc33591152b9220b460d84d125ba507446192ef09fa17d2977d2ef09fa2a9a977d29309fa2e3296ec52526f9230e28488e8905b44548bd882d17a620b446191af16f9230e65f882da22a230c8bd882d257b14245e1482dab9208cc3358c8b235e42cc3f5877b0fd21c2c3f087af0fc61e9c32385b7105a29645c380dd058e121c5d990950b421284160836706e600f419580ff095604a428e9180a35f0db45d94c8b8a12322a461d115118645ee199916187021fc2461c5b7222a230c5db84d1119d230e8b0891517660db446151618b6e445433884d114ea44a65d9836d16c54456a5f94b4a18b05748d74e5fa52632623b8c66b0a2a1b4495685e106ce1dc2609c335182503ae119866b022a430c075806d029530ee3388505210d30c682c87e90e16192ca638233035e454c152824f00ba01bc095905f01fe57ca60ec2330cd60c8ca7a94c720be) (q (ReplayFast.packedGroup 6 0x143413047858b56264a1f2c97f12fa14342808c56803300643c283e4932b034c59d85a7167d25f64bf897c930f261c4ca4b218a5a4d0a1aec35d056e2c82754c2c315b1296e48a88b106e2233a450cac511422a8c52d87ef14952dfe7548b7f0b622652754c9870b623aa282cc0d3163616c458b4afda78a2bf27fdc5a7157529a653485a714d53efe89a93e115a93dc67b8901d1ce240847cb8f1909d6472a678c365010e33c24f1c7b90b7126864d089e29f5f0d3c7e74f41a82a507260fcc1f162d2dc65be850916e1303e2d38993981e264a79ac5a7135131b60e094d496832cf42d38b40952b0af47e74a85952a2a125f0c8f118da3eac5bb4b5b961e142458f4af195e22f845ad8f8911a93bde2af8509161e3afe5e5836916ed2c16a668b0498c73a34108820318c53a965588c589d1b0d8c91782fd01e25442631c3632582544417b4b15880e4b024c5c98b0a16318a4afc95f0a1614244ae4865915e142c43248cb8a16232a4a4c94916293a262358fbe9d0b0b449ee4e5f9cbe2c06580850d1289397e28585091285256e1eb895a976b2ed45394b098a122c22682c5251a09341e29494e29a0b06649ba4cff842633fa675c673213a573a66dc5051615335e0c68ebf030d32ce77b8e891d0a10947464cb1aa3239e4211902c96632ba45988b3d116242c456a4c958c8e1a324cad1db1329323614081992ba5322e2848b0a930f142c2848986990f1d443ae908e962b2c542838944990b1264aa549498a16252261dcc3b162d31ce82b87eb0ef6494c23593bb0e2a533a5cac64d1729319e1eb8c8698bb428ca96811f2775312695e8bd29877142458341bf871206fca6a4c35962e252e285894a820319c40804c3183761baa610c0dd278d307e27e8b26972b0b0c9694b65950e299e046818c81cb299c2828a6281a7039408b80d293eb0d947b548b5a1ba0632069cc350ce2034c26d4387811a574a069c0e5022e034c0728c9506722d944fa8215040a261433385db1d4a22d40878387064927d664a80e501a627d44c24b658ce230d426b49f58672199c7d68639070e27d254fc44923e12a66a7b80f4950f0124026818c9373156498a83bf288126165ca832c91d7095418b824e822f1a8c54340eb857e0952072c0eb01a603949c0821311d62a6c54f85ab1532034c9c082152022175c335823328864c542f083bf16b2307c82f8367022e57ca475cc9511d616ac0699381042603949fd48eb81a64e0410980eb09be039661a80eb01a626e42d580e5270207bc64a8fef28263314757911881cb03944dc85b70b5630d4069898511f223ac6104985991a4042475cc5d0a0a134465840e59372325406985d7285e16ac5b28cd5220e13f4284850b11d631cc072898498472d64a064ba98a12319a5b2c5ab0b6e2ea2072c10f01ca43124dccc3501d6034c675938103de26e4a098cc91d5e2e024dcc0eb192a26e466088fb0b5e308c268832c937330ec07589b90b5e322c0758c8501a64e040f780eb1d5e2d924dccc3b192a034c808938103de175c61a80eb19d60b6c48b83390a1616844dc80d1038a30c49cb810f19a930c60758c31189132560699011186a3236335823322e24c52645c509192932162848c7d89a223b263ac6b120c9316e15b9116978b2f1447c4c35986a034a61ec8fb0a1223b25cac5ab13532e544d44c3b81d60cb6196850328f530d633686410ab6175c9c09011092e4e64a178c2b2b520f0c9194c318b5e2af468d8eaf174530be27e8c20985708541028026983f4cb4a178215004d301e27e8c7481d7034c2ed80eb180e465423c8cd50d5a4e041218237022e0c840c98c1d8342153a60bc36324d13046286892c980f034ca77925101a52fc60c9873892f701c419c825481d719c44bd84db01a603ac2ed8cd5092f19042ad849692f7260406980eb0bb6335475280710672043c072814b03261fd4067815d18b122d697692570ae90cd619a8c068357282c0d381ab121103ae069922b12e203ac069922b0b5e22d44bd4bdb97e233125cdc6af06ce0e64a1c8b58822b144468340eb8ce2045426b40d381d62e6c35680d3150f199c1c3852d0d3125d685987eb0ef61f8c3b3836d1d5e53148a2477192ea143460840d397361dc45ed80d3182e130c7f780eb1736134423c86ad150e316c27f8ca50a4e4952543cb9b01d61ab49bd88c30a122a1c9498b70982f034c609cea916ff4fa44c8484990e6142c47b483ba82e2f4a2b2c87311d201fc44440d381d62e6c3568c1326f6034a07dc5091921034e3b885a717b62e6c26884c301f63fbc0698cc51232159456040d38b4e2a242d3883b182e212464d88f901a62dfa60bc5a70aca2f1628488ea81f71dc42d380fb17aa14245e24c138b4e1dc44c987710b4e303e28585091309264eb21899297e3142c4de4bdb97b62fc42d78c1f0b5e303a5f8c77117b632e42848c84976f2fdc2d78bb697b716d43b885a7176330845d4c50918212e6e5cd94b517361dc42d389a8973752fc3b885a717292a26544850915312e56281949e8f871f0c2b949a998fa1424658497b9352142c65848b58a0e25ea1d6c50f0da103ee1c08b95116a03ac3578333057a493c1d583ad032a06449df87f520c603ec93786711d692e56ad980ea916b0e0445a4b638b5e344257eccd719d922d619988b49563) (ReplayFast.packedGroup 6 0x159c2e94e0fa556332a68bc3dd198d23f60cc90ce87530ea496347fba83e331a324c5611eb1182ea298672873b4174324833d06b60bf497186352b5a04ec96f860b049a23f42ec93a1050e05fc82883ab033a06841ce460b867a4b8c31a92df09b604ec19e92e30c6a23f4321835b05fa18e416887fb233601bc20286350c76182a324c33d06b64b8c31a8ea1027623f419e92e30ff6190c1ad82fd0c6a18e4168919b0c920adc03782d104ca18e41ad8e0e91fb0cf41ad82fd0ff604ec03792028c93101c32447fb867a1fec12a48ef91de142447e47fb867a56b41ad813b05fa4b8c4c08e8d01e21fec68b4e0fa5f619ec04681bb2a6e4b1a3fdc2b70c6a4b7c31d840709b6182e0dd860b0982066c8be460b832e45f21cec4db0c6a18ec3fd413b8c160e7409d835b067a131c45ad2b300e6010417e460b867a26041ce835b0c16070c07690971169182e631801f00e60e7227bc17509ee31621cec39d0276383c19e87f1222e1ac41ad86430c160d02707c39d067a04ec70781c301da044c0a54e0f867a04ec270865f25bd31b68e28f4a98cf319c65d4591a01a3162189c19106250e764c08c6d13021ac419e835b073a07041da439d9302164409d839d0d62381e23f852b0a9d164619e835b13021ac40e083ae892b190c12a804d05da080c24a859104a5345e9718cb184a20b4411a4c8d87da4bd2305c60b0a5643621a3ce0d1c460d1c7cc831102423c2c7884979a69a11ea280c9b50a0233da210c42112f21074213903c984b4384a994421a07639f42109038983b158424a4a878cd2158425b859e867f383c703841d1d7a000c19f81671de912569d48495004d0d1e1a3812100063c5c1358f12868f3ae47a2826b1e910cfe781841d1e0904ee1ad833f067a04ec1a392dc82770cf419f813b09ae445c122950709b90d060d09372867f04ec60e8341067e309488b81c706b60bf45439550984b04ec0788c1d067e0d043f89117038e323474e433f82763074355833f09b1307609d84d70d62137419fc1c301da0cfa4bcce7f08323a0a46bd3231cad163648d85b3122504ee1ad8643067a04ec2c692e305fa18d431c8041027e2a62324c23f2705163609d858d25de13722c6c13b06b6091419e8c25068e135a0dfc8d711b104ee0df833d04aa080c0df813b067a163426e41bf867a04ec1ad81bf2b5a3a148f792e709b906fe09d84dd067a04ec3559489038206fa19ac3350b0a161c81843359fb2160c7f0424b9d1e39642c18e5c837f04ec19e835b25be18d417b821101ea030c97380230822084c1f6913d22f60e2c57c933108523b8209dc33d066a56b470c82d102760af40df824a82770cd43248fb70276135c35892a108fe307219ac35b0c860cd449ac6af24fd0cd6101833d06b60cd461284d70b1b0cdc9738f72866b084c6588237126a190c26b96210d620cfc1f680e705da0cd44bc858d08fe104c659458da08e3a5c319847f196647042c682730ba50cd611b83349963134c4b884d308f60cf49738d1729b632c2991cfd908423f72988c5d90b8e58924bcc10112f14bee2fc85cca5ef411c2e652f599661cba7dbc34125be18d4971433f867e0d6c7db83ae9d1f161474752ef867a0d6c96ed2df0c6a4acc17a4347867e0d6c96f813f0c6a0d1a939c023003e03d28fbd20305f947be11a8250a2f70d6c8bd82cf20e53a5e74b859e9f6f06740a54f99805a00ac0014f73846a094a0dbc0a7036d345e939842b084a39ca670cce119ee146468b4ee19dc247bc7cc91f71ee53d967db92dd1eca39e2976c63907a14b7699184191ce541ce17a82f7009a41ca969c04f07e2008c07a52739cf210a48144217a4e6085c8d7d1af05f94af632e83450ced248ea02892292c72e3427e8b7c829f258c0a78be49947199c95e4b039606328a968c37727394af63508698a16f0d8c4c04a058a1228125b5c50516d52f469fe8a96938f14244e3496b92d624b25e0d0b7042618e47d64bbb97762f442848bc0909f499442752978a162212245c48b11f54a2e08d8e26a43318cc9ba4941a43225028c6d18d116e23ea93cc50916ed2256261898090d72254435892c984f306c613526f846a521a932c5090a1621b292bc509112d48fe2ed906e978f2f5c2848bc6982f190c60b4bcd979a14245de521d833e06449d252198a1a2b82903c0d325ed341631a8d048a5f1a842974c479836311a366c0bf0d991c0602c87008d87016436147ed80561fb2765c6591d953a661528e9882130a4c0844e67815a399a25fc0ad097d476e1988a02a35f013c901517b8662046c169926497c32f845e54d058c7634141c95173837a061a894c3db07b223920dfd4d506860d6c9689129037d06e6a3181970372052a894c19524f13196a4d8509160e319408288e8a2330f6c1ec8b6aa1a3084402782fc928f434428584fd128d434658985011289431607687d2a1870ab48a250b1ac5e10fa5d1c3432a2242c25c9cba30b4e2e72483c90717da3eac5c947d386be0d240e187d2995f16c465785b10a12140c63d50b1a8060084a694d1b99162c6a66dcd150b4e346a599ccdb166542ae23594b2a13b18e416882d325da5232843c1052a59339606180f8950f2a1c9034cdf894214242438c6897ff2fe42d38bfe967f337c2d38ce492fb58744884935842203bc3244261926a)))) (q (q (ReplayFast.packedGroup 6 0x314e1c48f43180f2bbc2af89d10b62301a621c7031a392efe35492bc96db08243218b6d245e080c1088c1c96db082463181b92b7a007c261840b1886131432183ed09ee17049a691a3191906e610481b918c52d3e13292f68f870cb42c9c5a51351159e2c285831fc913de31d92ec878b22d48f741b98372159c5a785cb0bb229d470c433f867e40e4212903c85fb157c28484fd177e2db41b68c7883730824631820903720bf401283cb25460f147fe820b057209321e2c1b9041213dc1e285f907920f2c17e86430816164c95e867b09b2425c919459184263aca27bc1b9078a06e42fc840b09ad0f1620385f885fb0f1c63141b998a606e417e90b50c6655321e1c9d10abe268426684870aa61f0c25042fd837256ec629820905fa3214941863b0c7213541f683d125090bf60dc95bb18a6082467f90d107ea0f1417e85f904164af432e859f0cf6418c90042fd83721644add820918a60cf467f90d107ea0f141e182fd05ea18d433b843b0cf6095415f85d104ea13dc0c4815b18b13a165cc8bf506d22cda67fce8f245e0bdc10880e9208e3a1431986770cf64a043c2c7850b3e3a6a3c2d0630ba116460dc95bb18a608241f6864309b23a3c91782f7042203a4823878518c506e62c88cff00e208240769097190a06e267fc2090b2233fc9418c5307da3a3e31c863b1d0b0f446314e338ace3ff22c8cc530b22136a688c17903452b3e2af8c83160a140c1b88e32899b2b3c2664c538412318c5a7c44718b12b96329868d1f3e1fe2567cae506ee2b3c5a74c47989a314c2d38c46976f16bc2da8cb8974716bc2da8bb71a22494c59c496f88ce25ba3c2c65f25f9177622383d084131e149408639273208242ee84d3130117763c2820b17460ae42ee93d09747260410484d11745347676f8e711f72406c80e80352b112e8e1048785041631fc9408c85174618142ec86390c76347492083c72c6d34762ec962507da4c441e8906112ab04fc1284947928e255465e4bfd8d661f725d0c9d116461a3459e8bfd215e2e823c2c785112a26024ddc5b50b52251c4dd4a3380fe3ba24ddcee9191e28cc03f89ba99f3175446888798be24ac23c2c209190a190c3c2821305fa0bd4073863b0c6a18e416888788f0b1e14609495f91e6331a3c2c2091302134c4af89890f0a261a2afc55f29fa0db41b88acc92bf15fc4c0833d0712082426884d30e5e0fb44c4895f0842262c72f829922324062642c21125752f162238c8492ab0f5c1ed8c88928f0f641ed8c6090f33acc2eb9535246508261048981099e0cf443c8877128e2624432c865130e262c932895f0b560a6445e494784122604267887918fe082c8fb806f067a176426183310712251c2a6c54d0fb921e64c08879112b190c721487992aa084c44a848b90f221242d8848a923716ac14c489592aa0cf41c48895084226244c0853904120cf459186730fd61dec48d8245047610f421a8afd9ffe3f5480f837d2035246e48d81a50722257a4d2cff7023523f647e8d1c912b22541044955867a08248fb806f01d5251e2108f4292373d0c83982ed29fd16362d2891a8acb2bf467c84fb1a0512562b889a4841322d4104433f883e106c81d421792aa1632104c33d1302190c104820b18fe480c02382170a9a08a46868684842f31fc1059203003e46bcab98981042e131435492bd08222be423f8f64842f31fc10591af042e0cf44c086432592480c02383890cf615241468257067e10847a1898912be2194932963d117910864af8ef706e2397a19fc72f09ba12e47b24209867a260419f854504120bdc31d818f09e606441c4894718da4dc2104c33f041226042a692bd0c8649fc19e8313857e3f3a104c33f13021374210821304120bd490191af0c6a007ca38840f062510864c0833f031e1374a1186430a9a152c93f83ed067a1cbc26e8389057e251c21084951f9d0cfe4c0856505fa0bdc1098635067e1aa485a92bd1d2d0cfe2b282f705a60bf41018211004e084c4c0833d0c8613743978bc507da0cfa5e2c2f70c6a18ec71393710a4648e41e384c0867f065c25c8089067e152493f847e8acb3a3cadd92d31d1e260435492bd098a0cc4add833d1d0a42d431a82f50422446c07a802308222be41c48cdb1e862f14487856512020fec7754bc58b522f12742caf91d1e260435492bd130211fc7424e8f9d1e13744c086431c860cf474a8ea12846148c06192e5057e084412a4ea18712251c7a1937092ab16dc2da8910928f251c77b837712a93a3e26e8e95067a26040cb90730182508c31c82ed01ea007c2248ffd01d53a167b2919f0a9d3a0e26c84e10cbe42d266dc9a10b522742468d5410ac2403c2f88fea867f0e2419f893f08410e760d588d0867b0cf41ce84d1027523f666d85ab0b6234421cec33d027601c4862898086b7099497d433d867a23f41ad839d05fa084432182f71d06544431d83e5088e552a47ece8f04160cf41ce864311fa3a1274bcc13130e16944c94e859d1e08441ce80f5018e030c1ad833d1d0a1ac42a281a1075d3a3e747819903420cf4321839d21123a0c74b4e9d8862153a74bc63b1d093a3e19e835b073a190c844863b1d061ac41d7818f0a8a3a1627983e49d07445c15b88fd8fe2071c47e8c749cbb06740d084c09cb3120421f439d873a082c75289809c33) (ReplayFast.packedGroup 6 0x484706405380220d144c483ed04260cf400883450e5e01bc1a1864308421374175863b05a20b9423f833d071200441a1842100a60afc686854d018e2192029c48b081619a42b08343068a093c9518e3900a60cfc831827b0a9a085c063c5b70b6a319c063433f8b9a3d6433d90f285d70e242458561096d0ba62b0823120c61654a9a85d28427190c008834506861cbc2b082e725a611fc104ccb3096e1372076c643150e1372063cf231cfa04947d0406f80220d141a184e080230044063806e802301bc0088bc1067a03b4008806f0412134c397868306c60d8410983ed08420e2433e889505d2104c19f866f05d6091430885e107da24945d189bb05e632244da8a33145d0bae175824d046a0b4409f82f885d70d8434186430c1204fc17c863b1355084e037820909a62254174833d01da0d8c210872f0712104c10942e980de131c104421387da122a065d27d081e0094719406f8022032c03782131f5a18e417c406f80de46a400880ed06c20ba48c98025078238ca174c0ed00de032c174801106c20bac10194c92b5238ca175ccb105f101be06582e9002203b41b082eb00de132485a863505f2140421e82eb002203b41b1836105d201bc26480cb216a18d417c850108620cf491f84cf071207bc1e184f71f9e08dc0e5955b073a3e5a280c67d0d061644a4c44f7867a03b41b183890196004417582e900de133c26490b5247e18d417c81ef078618cc0e590fb032e067c08d84f3004611247b843c3927e157c38189d1099a03641e183dd05da3a145bb8b0f261e2f2a037c0ed06c60cf41c4836105d2032c008923f05d61084341867d130246549588479098617842c8843f293201bc11f82f92a2213dc2239019071222d46258a070a0122d65ac955b17b516464868415004a0f2c7fe42eb802248fc06582e901da0d841b1867d067a0bac85a865f0c6a0be4a44841308424acc1c4911b091640642c882f718da065c90e854b1d7516464b693ab12e5122e2458e7d084640e2245c429083639fa17bc8d927622372179c947176e16bc4ad42eb867a03b417483630e5e336c1c4901906261cba065c2e901da1a0c17982f705d6032ca17926e819703b41b180cb05ef03b417982e900220cf41b083630d06190c74a820905d6133c8ca92b108f247bc865823f0bc201bc26184350cde2a642e184210712262480f8b592ab63b9464842eb81da0d8c74a82f305d252ec8f742e981da19f41b08011112a17c4aa0899d20c64e5207ad32d07d900462c88011018f13441044011818e03b400886832b7a03d41018211235256a48238e9a81eb56f406380ed06c6004406588b4818f082419e80ed06c61644008843b099e0d8434186432b7a03d4179820304220ba417b8c1d018d03d6ade856101da1a0c008833d06c2190c07a82f90c7618d491983c1232603aa07ad5bd06c6032e027927307e90046076859100220d8c2678980802303b41b1868320de3a5c10480ed0d0641bc065801101da0d8c2c8806f0476158421a859f0c6603d41018bc50a4e53240af84f2802303b42c8868320de0d8c065806f00220be41689511178a03d66428988819703b4341859104120044837836106c60cf426180eb05ee1344063c421018e0e24636848a818f065c08d819f0046032c279844880231584341836106c60cf432182eb05e603ac037807101ea0afc53380c70022093245ac8b505f1299e15f85cd20c609322c8c0ed0b2222541b182131d2d16462c880ed0cfa299c95382f894cf08242c88a6701da2254104859106c6134c74a91ee94cf010426980728b23592c2c849a5809e49d22c8c8950b22181245ac0ed06c21a0c31c82d106b5225607695bd067a08245df836307da1cbc1c483130842406224acb6d0f9a3fd2189c9470b6a304a17bc5612a4d0bb6176837706e22d2a176cacb06da2b82104d0b701d906e624c84f281db06e444a833d041203b40dc82ed099e12549409283116a0c4a176c20901da0bdc24a82ed01d219bc91782130422190c96a8afc85fb0bf463b42ed8372130c10480ed245e084c24a860481db06e41048c63003e0bb484b80ed038a299a176c20918c6007c176863503722694603c6a90ced2db67fa8fbd04da3ba21c3c54b070d26964d28b6d213a13725b6c209092a318c16883c523de2bf42238fa5086a3a3a57ecc8518ed0bf617e8c22934b0824631801f05da541c0dc849505a2130c1e242ed85da082c2b1c08d228d12561048c63041212545b6928303722efc60385630412125417b922f067a06e429c89a5047609142cf86331c62404c17e838915f932169808c538b623d024d2c209037206f40dc8bbf16da082424a92832b8a4a0491789a50422080c19e83890a72058c3218c8520c632348c78c530e0643dc7388f971e96492c76f4c8d8bc2004424c8c5318ee1c0c6114c85857e094a24ac1b90412125484b8c7981da071466b44958412318c24a8c7f0372082400f8c43837a299a24acb6d03722efc24a8c07880e137224ac209037218ecb1b9383067a2db41768bbf09ba310c718823f270215fc21d843d09ee171c2e0918b21ba0e24603901f092a180c9804495a00e3b6c7da84952011310e1768255067a2db431d82d3041206e45df81bd09ba4e0408d83890afe190c15f85d90fba4d342a18e31087e068c1e081791886)) (q (ReplayFast.packedGroup 6 0x318c012801f25c912de1b18c78873b198c2fb8561073a166a210c16f1302261402986630bee15841ce8c630b4600941e382651c310e762b085f70cc6418c96185cd0342511a189cb3b0b562ce2175c265004a11220b7c32f00a605bc175831286af199429781ea86271a849bd898085d70cbc029816f0baa4de460b83e482df0cbc19e8053068605bc0f2c1e516e2304c7a0919918ca30ec62482c906d23c020f2cb7f03ca16c45b941e583ca16c45e341e58b6214a4980867323321f843ae81e50a122c6c64e8fab11f5079658588ed1f5631a20b7ccaf0659053e2848b7a80a756f419e814f00a607942ea8c170841053e02981e51d560044175805303ca1ab491e805303ca175460b814f00220d0c67c816f16820c4c1ab8f070b4e26f21abcf07136d0c4e1ce891482df014c0f285d5182e397c008834300a607940a785d5182e33e40b7831327861fbc1aa8f0706ae122e2d3829886af05344cd942304c10c4e424831310da142443743138b4e4422177c2a5287105be0b78ad50b4e2b5a0b7c16f05de212c0d385a712b10bbe783895682df219c28688ba829f079402985d5182e053c19e8011068a259a0a7c1e500a60cf42ea8c1711a6014c0f2924500a6079419e85d5182e250419e801100a607941a185d5182e33e4189835727861fbc1aa814f02de169c4b2416f867a004402981e50baa0c4c60b93c306aa190c0b6816f1c860bbc0478002829f05345ee9423029d0d5e46588688627305c4a7850b1699079619e8acf00a60c4c0f2825704ce00441a2833d0bf6122c1ab8d0b172e2cd442d8bf310ba194c82990af0ed21dac3b387610ffa1ddcabd90ad27660e44150846b0e290d5e24580530626079412b833d096e0d5c5cc963d166d0d5e19e80530626079412b848b096e099c2fd92ad16b242cc23587e30fd61d9c3bd8391071e02b414b82b30e8a13dcb1e8357104243aa27bcad3105220ac63944b797ea2d44573864719d512569268768891700441a294770626014c0f2826304ae004419e83430916242ca19884b2c7a06bc463448b8bea4ab4287896117c633c41e1d4e925c90c4e19e8acf06250e9674288b91c950c4e0088345062651da19fc5f10ac24f3a189c011067a0d0c1898f35067d0e762d38918868f02ec3db433fa8a619cc3f5877b0fc21d7459883a507220e3c056833f120e28a442b88591a0631ec15392ad16b213fc855433fa85652b2189c98106c6004419e80530686550480785f10ac2234483186ef279e1674322878f0ce61f843f5875d0ef60c4c1c8838f034a0a943098433049e0bc45b2431395e244dc2828bbc85d70d144c44053ab7a014a172d42318ed014e029833d00220d14175820b05ca0ba47078aef0bb20d843fd939d0fee1ff43b3877b067e0c4c9eb8b1d0a122c3219fc5a517f50c4e2d28b9e85fb49e45c242eb80220d14029833d05ca383c57782e90ff64e743fe877b0b4a2e7c51790c317f50ba66618509191d0b96008834500a60cf447e82e505d2169c2d5832319750ba6174899517fe0a645c942e98b622ecc5fb42e58abe142417642d391e2142447f4213893238c2076ccbd0a123222029c33d00220d141a1805315de157c17e82ea80a7004402980ed04260d8c172820b05f60b4c2f0863b0bb20d141a182fd09b61f742a1952305d10bf6008805305ca0cf42ec834509862ff2175cb230ce61f843ae850905da2f8458742d385a60b4431a820b0ac2166c8fa823d004e021c10442e58c860bac101801105ca084c0768363042230741a283431886136a175c0ed06c6084c17d805300220bac120843527050bae10980ed06c6158c10980ed06c60bec31d8011068a0d0c17584db1c622bf2175c0ed06c6084c17d82d100220d141a1805305d609942f086350ac20cf42bf84a30812130c2cf823d1cb210dc0258a0305fa23341a3870285fb51dc5ac8c8285d7007c31a8561279e166c26d906322e6056c324421380220d0c1a2833d0c860bc417380ed01e2084c2ec81ed183a0e2419884db0a9a1f742a182eb047a344410442eb81da00441a283430c860b9c07882f1042607b42ec8c1d09b603a43ee854325ca1534177934d00a64b042038331067a0e2406885610b3a167c2f08645034605e4104828d054a092412b843f07a631dc33987e30fc21e9c82d8ba10b62337c5eb8b1b2c7a2e02109c011068a03b4173856100a60cf41a186430426090421d843d086a2a1c858859d09b618cc2f08e3105f9084e07680e901e20044173805306860d1432182eb04622c5410980e901e210fc18984db0a824b9457e43138c863072175c01105e20cf4a5142e9984631da13dcbd90a122f22114cc6b0a12327a109c3f505d2442a076c011068a2dfc4c4405380220d14029860480df17648c5405380de00441a18053261203b41b194bb037a0632076c01100a6091c19e834506860924120930901da08261b0822881db190c076863b0c6a4e0c8dc9603261215fc397838908420c4c24a8fe280a70fb4029806f00220d0c1a282130416082439785d908fe0d8c65984dd0a9a102c0c68087189d0826109805300de0044173836306860d1432185610bb21cbc9a6820883db158411881ec8427014c00883450e5e11fc2b08343068a0cf4321820919660b4417284dd2946102c2b09063254629dc7ac40c79c46) (q (ReplayFast.packedGroup 6 0x1b363d584a08d77325c1ee8cca8d432a140fb81ea8d3b08cc9fa404d809a0872337c1c12b61168e01593da86bb1d4c3b386ba857702848fd41f9843a07748e841018022003e1a2867103f2003c15d834503f2003c2b585b5020216c41ae82b718720d9c34e8d0706be071c26188a10ce61f8c3a987670d762e044628ad90f5a2e22007c34503f2071c2da835f0ce215ac2d1800f24b6164472185d50cde2e6c8bb45a38ad607e42da85a30b62137c2d886ef1a351a762da856b020207e42d185b109862c8459f94df132a23cc3d6897c8b47134408041f98b4e16c41a281f90d3a003c35795790bc217c4a2981bb2b560d9c3668b590b462464662929317491a762d8832c83f3169c1a281f9001e175493585e10b3a1a74558836716b24aba0fcc5b114aa16c40fc93f3166507e635081f88ddf16c49f9932f1432037444646cd856e0cf206dc1a10332036a362c0c129290cf61af834906791aee8428f7f2b051a862828a2a83d707ac5028a128983066c9b942bb8b3a530415d835f0b2230e4999862d0c520674a8781a12772103c26084dc8d3b0af43578c308d2f0664197466f8b3a311a1a2c0110b1e07bc4818345217625221a2c5b10b4e261c2c78345132517d62ea85f4868b1ab42e98345201e17c42b082372a5119b61628ea88b2317549f2458f8b1e1642332cc1b177119262f095f08bbb095ca81458f930217742c746138a16201a2fac5f3256117762da8c0f04062be22e9c5d525ad0c4e06983128b4700445628ac10b3b175435d459591d223dc1eb88dc85ef44a417b4591a702304a2c7d38116fd15ee4918509124115a654b90a3162d158e3388c470b6a2d8a2a6c6a32acd150e00e8f5c8a670044aef452f80ae1b3227bc2a31d11108620d86c4880f00e43804405815e39ba0d5c38b03550d0633d8340879f058c44943c585aa441a1dac5d50c21003e35291890be60aec1c286970e7e18a4299800e870f271c4e2434788d60d1a1b0ca0f0a1228721a2c47913390d0e243957c867b070c1da432f838e0d7c53d42b183920ac217dcc6f0af50bae2fb866322964a6c83642138022240a105c4cd0d160fec4d042098d621a1203fc07f1435080e2ea887883d71414a65416f880e1922029c2ad06ad0046008816f068a4af432e869f1756014a0b7c213041503c6351852d210503a65b3824e81cf1ec4256406f8c6638c2008c0e706c607ac32182eb00de0044167917f243e03c4074820302dd01be0f5909100de51dc17580e706c607ac03784c5041200448bf921f0cda03c4074842118ed0bae07381eb00de190c10982eb00222c94167917f01e203a48238c6305f64fbca3b42fba8ee19849f683cf292e19ec3c242eb842601bca4e94768427039c1b181eb00de0824008917f243e03c410182e5042631da172c661180d082607381eb09ee0b92073c2fb041207ac07380111302134c26782ea841307ac10442fb81ce13144c042f5928e2a4a175c6610cee1aa426c422f845e0d6a173cd1719250b96a4e82e684f72a7c1e091f08413424407341eb868a01bca3b832f03d6014c90b806f068a066417241eb865e0d0c1a2806f067a09ec10481eb06c60cbc02986430bb246fa0f5c34500de07aca3b427b91de09ec65a85050a5d082e037947683d708240f580f106c60cbc0298643237e0bd4105956302b60e1a105c5250d4605d4202836083d701bc1a2947704120d8c0f5820b05f60cbc029834500de341463b41eb868607ac93842119de2387a0f5c20906c607ac108856283d708241b1832f00a61a8c17d863524620f140c3400f801e07ac1758631202914be6408b75161a4c3c6354501803a08d2202c63307250f162a2836183261a6217ac34505cf01bc63b42d188921742139c19f0d3108261a280e7931201be07383610416082417a863b164a014c03782731e7108260738b2500a601bc105908d1e720b4411e820885a317dc2b485610cc6190c16882e7008e126a168c36105f618ec139c53326fe1a72037c0e7164a014c2ec8361041601bc17a86390a023a3463f80f10c8646fca8382d10a5e0f14202926f04e514be0738b2500a6190c2ec83610a0246fc338820b00de541c26d406f81ce2c9402992cd0a02039c59280530416190c297854305ce03c407493b5208e4b049e48263261a08f403745438a5e0d0c28080e7164a014c32185d906c246fc105867105f618e42a1824914ee17648a382751a32174484584810b1d150e073820b06c20bec31d8b2500a619942ec828f00de021c8288c4f0a6a093c039840514061302297c0e7164a014c32185d906c246fc338834309b514a629995228a0326040738b250bb2014c1b08643237d0d5e7768efd1c82048479540e7ab7a039a17ccf0b1e1109ce62c84990bb907960cf84f282df411c90740e781a6039a077c199034213ca073c1e500a6039c101864304e6014c299938881cf039c0f2805302de190c99582f9245e0d5c74a867101de09ce0f58631264103be9bc84da81cf039c0f280530c8603bc0f5863120aa4052077c5f30d424624139853327b24052073c1e500a605bc2ea85f301ce007401082d125ee0be4831895481cf17542f9850105f203bc0738b4e8a0318e49904421859e108225bd42109fa30a2210c64325a90796069805308420cf40b78b7f096e079227bc52529d2) (ReplayFast.packedGroup 6 0x4454973859283db51dc06981010419033606681eb28ee2eec0f6820da9de44520f6c0d3160a169c2d889a9065a1d8c0a782991905033606681ea83cb1fdc0d2835c83170cec0f240cd98b20e0c066414f8c46053c5b740cd874e00444c083650c7e1764a7792c90d3e0ea432e8561031607b42e89115065a066c276863d019a00842d9819528c21354a4a41ed80220d9413180cd03da126a066c2d9019a53dca7941ed86ca021c0ca819b0311062e1d485d9002226041b294e9041a548c242863b02b644541968b05150a320c24084f503da4b94043923b051a062c2e380d1076a15bc2b68fc90bfa3f1a1dac2c30ca6471a106c20d04020f0a1d4c7c322290e9e4c0833b075208cc3808715033e0e9a1d4c32d29de164c88a43a7aa0a548a1c1c1eb16f226021c0c2ad28350d6e32e866909b90bee43588d912da035c539427b84f640420dcc64103710be682892fa83f7400c53f41e78776113c72994b9010504c623e933308fd033e31b8639019d031e06383f6801f079c098800e818f10dca33400f801e00440638a7d28a24fdc561922b002250c2063c1fb018e004410885a917a108460088bb483f708e4008821128ce07ea108c33b18de08d20fdca8903f614245da85ad151507ee54d85ad14e5079e0078011151a00440079478826300442678a8481131bbc55c400f847a08e4008800f27024624b0d400f847200440078ac127023fea007c0110ce2003c11c938101a60d3c534808914922ad42da8a7909a250ac557408980224e0453480d3043e169c523864720ae1f843ae8088818f00445444089aaf62962007c2390666003c080938105f5003e199905106960d2411e82410472004400781e7139a022406381310322388a098c0110472090411e834906960ccc00781e7011206ec04740c7802208e4120823d06920d2c199800f03ce02241d38a4d11460414552913b0472090411e833320a20d241a580111146079c4e680ff001e022409880c7149a0414552821f011e2b1c61c8ab302ee29741648377111a143c28980fd1559031e06387ad05f104c6008823503760074a244089939a228c828838b026207ec10881231c1a011c0444211939a41441088f7b1f0e3e441368ec5219605e41ad8f5e84232734526905107023de47c5826f1d86432c37586a504222b1a1c0c9cd04d609a47608f7d219605e47ad835b86a229720fdc0ff06ae0d6c09181211df207ec77d435b81fe0d5c70a811f1c7e09a471e4131939a04c41ad8235003a022604486ef27022ae2044c6af0dd602221adca4d20a2388c0cb81851276297475d8377158e1a9411a80212bc2046a098c9cd20a20d6c7118197046a0074963813086b7432c61c8a8484230ddc52e41e786960044199905104721f947a381e6801f0d2c008833320a208e411a800f139a081c3f281e78dde0bea007c267066608d40ce801d20a208f411c800f011a388a007c349066608d4010819d03ce00741cd834b0022228c55f823d048208e400785431f5a2b0c2d68a7d01f20d5c21b86030422391a007c01106960ccc5268367157e195c11e821f05f61bbc007830b0d9e1ff41da85f30bc21a34563400f8022003c52682c914b90bee1a58011157200441998101047a08e4b0d83b50baa17cc3578abb173630c42c742d78ce2034c080834e8387070c1a4835f056e06840cd83af219a0ea2158cb43001e2cea0afc4e30a6d043ea7785d70ab60ccc15883e9270233543c283c502be081416b810f0d3a0d6a158c3810562175c17d43818bae0ccc1c142b1866649443d385d70ab60d6a117c4eb0f6d04461c086b10666493c3378785253a0ac434182bd022e0444117466f83820ccc358924f0cde2bdc1d78683023208be19993bf2aae3dbc11747dd8fba273244ad0551f590ed635783b491274294842488d8ca60c2ca7c90ac90f30b0c1b894a690db52140a28a9490cf07bc9c045c39f3201922bbc9eb13bd149e43385db0d5a183c2e193290aee41b4028852709de063c9d245278a4e13cc102849890cf219c434c4372021219e2ed90110ab659120efc63d03be0334ad4486580b601ec230911090bb0a4c99d485b858e4cf20d5c18d0312030c50041a9823a282c0d581a917dd216673b8e7b09d638d2311c50316d507760ee80110439177631185dd0c35215e2ed942f28ce0114aa7454783ee4832141d4010819012602492c521ee0a0c2a3484988b2112c3ed46e988321ba241bc0b12342434a415c6fb0f0e129c23388a926ad20a60c98195272520860828f528feb06440c987f482bf0ccc0af478581a60cdc1998785106d1e3e319878e900f008400d821c8b8b3f642338fde892f463445285e310e90fae1b28f6c87571aa49f641b98bae31d20afc5db19aa006ca1789ff057a17141c083ab032a404413d815f03710fa68089381092e0fa461543c58c82199c80893810ab6175c1f58205078a126c132827a8b8b17142e3951c8707426c1c18195033e5564ad847a78cd608cc3d389b92021198633086770cf64bc499685590c7e08cc98a900b077e30aa3f7c66b22551f7650d80df124d1eb60018f0b04de3c3a3d3c38102320c82337c2bd0cdd1e16358898906be0e044c141e584661e140cb81e50cc21e3e31d912a8f0b08cc380c70106411cfe1ed8a808e2b0674380cfc101dd1bbe56185a5157d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c34027811d078a3f6402d801700263e0c0bf8f0d07063cf40aa8fd7077200fc0bb8f6900ee4c2420b845b016e006401d818102c653cc0c98fdf1faa129c2f787890f1a1c4439486b903c24a7c0a9920526ca0f8c2aa82cd23ae13a40ec83050c4d0f1600b811d076a10d498443b5802e0dfe0098f8306fe46cc786437f80263e0c027ce57024207fa00bc11d1b76005c7eb83831e7a0f1c72b81211e1a013c1bf83bf085e45c41f89081081e12bc2ac8e3929ee539a1bfced100263e0c0c78f69032a3f7c7ec83c708da235c1c18f3d094e0f147ed81931faa0dfc02b80a500ea0ed47ea8f690b8e1cec7e843c780263e0c00b90771fad0f1622690fe876b3f8419a85fd09ed0e0e009814f83223e0a041c0c129cd010e0528aeb0105005e2128ed1002e395c22a803700263e0c1bf84f926161b54370850723c5005e768814f008601047d18f0d0ae2115401b83830e561e0c9b2801707cd0e0e0098f830dc6478c16cc16b075107fe0c88f3c829f004c7c1811d00e6053c1bf8ed1048a3e8c22a81ff0f064d941dc838283ff115405286e30f3e0b648f14017802e03740ff414f80223b440098f831fa6053c1d4c18f1ed1053e3018455014a004c7c1811d029e11d41bfc45d063f06547ef414f8f3a1b848f1816302d603dc7864013823a004c72b814f1e7a047c78686b702aa01048098fd91fae3f741dc8419002202bc6728f6901760dfc768816708aa0c7c27e8e0486ff053c79e811d023e3c340098e57008205547eb90131fba1adc7ec83b9083200446728f69017601dc22d805700320dfc0a78f3d023a047c78680131cae05547eb90131fba1adc7ec83b9083202bc22d82451f464d943c1879f0a7e11ca00cc08d04ce0ea412292b700323e8c7e883dd07be074439343a99fa60934301883704f250a200cc245256e3e8c7e8803d0ae2074400c437f80ee3f4c1268603106e0a4414c8fd0863f11541f0414f832e004c72b811d029e067c0c5c18b003601cc21a8fd9087a3f7422d80af082e05547eb8f691e1a05940d28fdf0a7a0e9c16aced11e6e46d20c5c1551fae3da478680b702ca01dc0d2819f1fbe062c20b843d086a3f747ec85c5015e14f402d83a71da200fc16a811b0f0a06743c78fd520e243a47e98fd1048a09d4b118fa319f60afca91857119464e942b242d5a346031a0c5c19f1fbe3c340aa8fd700763da40b281a525664c240088ed1030a02840f38fdb1f46067c7eb8571031647047ec841b1d6625ca0c5c03b094612e47ec85c50772106c8ff886b0ed9055621d8045280e0914a6b414f8026395c08e80c100222802009c1a5023a01740928ec71e1a03040a78fdf0026055425c9223032e1fbc7b491cd121a104c7eb8fdb086213ac6558fdc82ab004c02e81a5029e04947868ec7023a05540c582cf802203da0c5c011033a058c7b48fdf0182029ca738fd70062062c08d95052a464ee4a498ed103ce11247ed418b80ba4ba47eb85c51fb203046dd84a3096212ec0988ed1008e4b6a0aac05d034a065c763401380ba06940a78fdf024a3c3476380c1014e047431d86350c72004c768802b03160bfc18f82d5059e3f54a738fd706fe0ea47ec85c502aa07a60cb8f6882ab00ac7ef80a702ce079c7ed814d1faa00ac7ef805503d20ed47e8829b02a90ed603a82650b8e099c7f080810546444a1d4c0c11b7612e40cb8f6902ce079c7ed83c7121a3f342cd8fa30b8e1b9c7e8437f8182539c7eb802b00ba105c97484b9238210340cb8fdb168e3da40b181e68317004c768805d034a053c0928f0d1d8e030408e81970662488c2518fd90b8a062c0f4425d802203e20f4cf691fbe04c47eb804f01f254441db83c107fe3f6c3c484eb0f2a1112098c3b923220ffa009c05d034a053c0928f0d1d8e03040538055023a011c0ce81971ed20dfc1989223011617147ec84a300ee3f540238163002607a401383b702620ffc8879111052a4ae47e941319b76105c46b92e9026248da009cfd900ee3f4414d90e91cca1bcc00a8013221e1d0412e83ff04ce48dc974437f808e03041d4415586a201dc3b7835100ee05541bf90f12b690ea616780f8874f1154a5e91e2870710d47ec432d9d4e3da216cc50708e50a6613c9054851b05c4872957684c704d479e41eba4ea3f6a0c5d2e90022539a0a7c19f1d8d033625a8f3c818f0044542818b160a03340639115029e4fcca3b414f83162c140088a85019a07ac5dd80c7222a4f8c3a8911f04c60cb43ae905b04ce1a8416195d11906053c1b8941b215a333484794f1271a0a9c155846b0b0a4cd2131c18b160a004454280cd03d62eec063911504ce1a8415685b128761694a0d947706ce26a476e8c82818f0044542818b160a031c0f69476818f03340f58bbb03162c141468263055a0cb415286a705323eb4a3380c70aba215c1f742999302316406681eb1776062c582828d04c60ab419685db054a1a9c30885e1285e004454281ef042a333424c852919050a360f58bbb06d2053a131c011150a07ac5dd818b160a219c8ef420d8cae0dc42f1931c831707ac5dd80cd01a651dc9f7833b065a42441568c830316445433089a90bc6193c98e836d029d062e069947727de0cb462c85a5031626a20f6c867217507ae62c8981019a099c55840cd819a07ac4c081ed16f20cb41af86ab1ed6) (ReplayFast.packedGroup 6 0xf04251801302f6105c217843b086e3f6472b8fdd20ce116c369878707fe00541b98f3d096a3f7c1bd814e82f70f0425180171e1a004c0ef81cd09723cf4a9981e10db2419c0bd8e5683bf077c7ee825b8092460c7c141df83be096c72b41df9fb2005c78684a300264c4c87881df1ed20f148a4437b802e3c340b8853d078d077e25183c11fb2077c0528013002e3c34019806508b61b4c3c383ff002a07fc1b9c013262607849f893571ed208947ef425b878205ea0efc3c108da105c0bd88d6839b105caf584171fbe073420b83c1210249f48e08dbb21163b3c271856103be096c7ee847f28d20fb212dc4a3002e3c34009845d09723cf47f6853d08e2096c7c18ed102ee470a12dc0171e1a004ca9986fd031e1b849a58f82839b23048e04151802e3c347b4816b1cae00b402a80b700ee004c7eb92151fba3f147ec92e907721f4483386d30e1e1ad40e6815104b609947e8436b8d4e4b82182cf3d036e005c786801304b23f5c22793470a7210f423e425989463cf48a08fd92b2e55fa0dbc0171e1a55dc37e86e108a24d2a03ad5771e7901267ec8dbb00ea012472b843d2b2e11fc23e8fdf036e3b4401f808d266646d2024c0751fb2005c786801300ba029c16686d30db21e1c390804902c605c47689593238613bc9748fdf105607fa024c013060a3f5c16a84811a1e3f843048fd304b2012216ac01305a90c16009843722dd0b5629c81b2859b005c0318f0c80eb3f640d280171e1a004c7b480b702ca01d472b802d014e0b3438f871d0dae1c440328153078a4ba2166c1a51fb201d472b80a7002e3c347b48165002606cc29c847d082e13ec75340759ed2005c21e959708fa3f7c03a82d484b302b48cb41b78a7206dc2a58f82836f005c7868013014205c40d9871f0dfe065c0db4075802e3c34019807508ce016c29c8013016e05ac2a58f8301423f2c8fc91d50e3a099c3888153237a138c12c844914ea3f42131c4a703ff065c79e41b79e7a02d49ab4183894e098a0bdc04507dd05868b8816082cf005c7868013032a05ea0b0c5391fba005c78680131fae058472b957501561b64390816708ba3f7c2a2817b83363e0c7b481650365059e0098fdd1cae55d436e87a50a72109c3ed8e2f08aa3f4c9048ed082c33f5c29c8fdd002e3c340098435238210347ed801f08964a647c180af268e3b448da816303661c743ca8c3e82ab55d48bc8848809306647ea4017830605ec00b91e11fad005e06380170092395c0db8ed10056027c00981551fba152c2a08f831fbe07fc7ed84630776113c0b38f6902c20b343cb416181863f6c00b844109c60582166c6d72415059e0b381e683ff031c0c1817b002e470426382ce82ab05ec0c180170092395c0aa845d08b23f7caf58fda836f005c8b14183802e012472b8fd902f6060c7ee88d708b605547eb80ab002e031c29c8013238655a476883c120ce3f6c36e844d06f5060e0bd8fd9018e005c0248e570a823f7c0c18fd7036e04cc2638f3d094e108c60441b7802e55c20c1c0c70a963e0c2a08fdf002e012472b80a70b8a05ec7ec805b0a72004c20e803100ca1b4c36c86d70f0e20ac39091ff1e7a06dc2518133066206743ff81171faa44441b988e282f7031c00b84d1059d055600b80c70a72004c166957522f21f6a024c13f059d005e06385390026058c0bd8ed1008e05fc0bc8f831ed201dc0248fd702aa3f7405781b30e3e1b5caba8e570d6e005c0208fd91e7a016c1dc845b01760c120aac0491fae05ec768817f1f06031c0b185390026404c72b80a706d501260bd8ed102fe3e0c0c1804702c6031c0ff83df02aa14e40098dbb014e06cc38f87210dae01247d195e31fa609f6140934c809348dc6dd827d04f201247e98fd10b8a42a20ffc1ff02ab055472b41ff82f63b440bf8f83018e14e400981631fba02bc0d9871f0dae459c2158fdc82f7031c0b1853907063f5c1da8e5703fe3e0c0bd83c7082e478446b43c7813e004c8f4906682f70f1c7b4817b07063f5c06384370a920fb47c7847e87bf10b47d8922b08fd0f1e0ff8f83076a395c1c18fd700fa031c29c8013029a3f2c0c4871f0cfa0d8c36b86ff20ce105c1e380c70026150476b95691fbe04cc1df8f3d1fb202ec9ab43c78a9e4e2c46b41ff876a0e0c7eb8163018e05d47b481ff0a96395c7ee802b002610ac12e9067089a1b4c7ed870f26320f16271906c876b0e0c0aa8fd687070e0c052809f1fba404c72b438382c6031c29c838320261adc6a18fdd1fb2105c22d83a68707058c29c80131cae48547ee854b1f060dae0d9871f0dae456a12ed067013e484a097c03100ae004c053912722b61b4c387879303423f541b5819b253e3da2020c0c1008204bc12e437f9cae004c8ac4305815e004c0d983a70e463b443d2801908e50b3622a91631da107661618c872145055609f815482630ee43c4910f0e521e7c9b28fa3048a3f4c05886030dd1013e02795fb1225013e2d3858c802f10642138fd90d6e395a009c04f1da2076472b80171fba004c7c1819503223f7c79e82cd082e10c421b8fd90b8a3f5c2538130859b004c7c1801723063f720ecc0171fba004c7c1811d030310f42a58e8308f5013e0098f83030205fc786804f002e3f7408e9078830346d41bf40178302005c8da83b48303005c0098f8302fe)) (q (ReplayFast.packedGroup 6 0xec00a8fdb0092118c009841700ca1b4c3c391ff08623f620c5c43d01323cf400b8f0d031602dc0f4418b81323cf40db8fd3039a3f84151818a839b00547ed804908c6005c7868465032e14e47b48165045d06de14a818b833a3f5204cc099002a3f6c0978fd70776005c786803b00f6004c05a957723ba062c72b81b71da205447e982911fa20a641264151807e09147d181d102a1062e0f086d9059904be1038f3d002e3c3402481cd2aee1bfc38f812f0026096404981b30a720dbc0c542598092081c79e81cd002e3c3405a818b082e00547ed846300f6004c6dd878b26ba02840538fd31da2395c01f9237258a0a0415c8978839b128c25381cc840f062c5a98e5708463f6425c9140839b45047ec418b839a3da40cb8049002e3c340098f3d040e395c01680a700ca1b4c37d882b0315081e21b80151fb601141828ed12386096460491a31d5a48ac23d41cd809200547ed80171e1a004c05b84eb1d4e405c72b871308721bfc09a8f3d26ae062eabb8fd909464502097c0171e1a058c0b891c31da1022e2278ecc80933f7c0248fd9011604bc20f8fdc82cf1f547338744825f04bc7ef408b8026005c7868fdf0116395c01680a700ca1b4c38786fb002a3f6c0248fd908c2016c03d81671e7a02d40838793033606847b48fd506ea46f20b3c19f1fbd054695b8fd0811704bc0b08ed1011606940a88045002e0534adf91c282c3005c786817103bd04be09795948117022c097818b08f9022e00a8fdb00923f6423083bd025e022c7eb818b02c21e740b3840100b601ec7ee80af0896396c37685fb0afe005c786803b002a3f6c2f28fe10bf2306c2b5930683173f5c00a8fdb00923f6423080171e1a004c29c85411fba02bc225815508e6395c3ce87a10dc21c849a58ed1030345548da4167811604bc00a8fdb00923f641de84610f12443c3cf81610a7215047ee80af089611ca0b0c0171e1a00ec00a8fdb026211f47ee41318e521e54225936907c6138c2b58c1b0a6d022e0248fd9002a3f6c00b808b1e1904be098812e8117128c25a959b01163cf2098c417002a3f6c0248fd908c2016c03d80171e1a004c21b843b1fba395c057802d00ca0dfc36987130df606847ea8e671cca066c0cf8f691e7a02dc0b291bd224e42bc083412f882e00547ed80491fb2118403d80171e1a3f5c098843d1cae066c0cf8f691e7a0594097413180923f5c20b8fd9087e04c40a8c19b1ed104c600a8fdb1fba112c00b8f0d00761184009815102623e8c2b8930682a3059405787a10e4214fc0d94131802a3f6c3a382451fa5012600a8fdb00264e2c7eb83bb00323f7422c844b009210d472b95750da61df42214049803212cc0b084b3081a0f2400a80492122552429b40498966135a00cc4b30a8210c4241919f06d6135a00ac131002a3b4400c8f83002e3c340b8804903bd04c600c8f83002a3b4400b8f0d02e2077c050801308621afc25184b91e7a45b4146408ba0fe55da00ac0151cae43748da81310032005c0cd8b2e802b022c7ee80191f0614fc009808b1fba00547eb95750db21c8409880191f0602bc0b3413180323e0c0458fdd015e005c78680131fbe14f49af80151fae004c38f871b0dae0544aba8e5702623f6421a91c082631c6c0a88131002600547eb871f0dae55d472b910f1fbe00647c180170bde098c0c1882b02d7062c79e4131802a3f5c20b841923823f62045c0191f0600547eb80171e1a004c6dd804908623f148e0927d08fe11f499f85d5098e49a417b801102fa227200cc0192306105c8c28fd9002a3f5c00b8f0d002606540c781911fbe17147b48f3d094e02dc0459356803300547eb80131fba006472b8055015655d43698195031e064c7ef8f691faa117487582a30536171c7f040cda6ae0c7a00cc0cd1da200547eb803f028a01cc20b84351fb20ee422d801902620dcc200816b0df6004c0c881951e7a4d5c7ef416b8772005c786803b0efe1e6c9b283e31f46169412286e901623f4a00cc145019a3b4401f8073086a3f6422d80151fae0ee402d8417002e00647864151894600547eb87870df617bc0bd8fd880334ce47b48077016e0062066c0171e1a03340c082d903bd03360a8807d002a3f5c0098e57013e03340bd81e10db2456a066ce57094600547eb80171e1a004c7ec92e90b861b4c3c386fb23fe1714a9980cc82a3005400b8f0d031e3da40b581df0302054420b91c125d1054600b80151e1a063c7b4816b03be060472b80130fa2099c0a84181828a06020aed357094e022e382879123fd005600b8f0d0026022c7688015039a3f640ae8fdd03be02940b88f8320ee395c46b85c30da6064479e882b063d05760458ed1002a073421b825a81170f0402583f5246e081c28b804b011641b4a74815d002e0654597438382c6470a196c0171e1a06440cb832d1f050deeb0b806483d709bc14b85ff1f85077e7ee80a5002e3c34019801303d6395c0ef8fdb22ae4aa20efc1eb1cae0dec7ee80171e1a00cc0098015039a235c0ef41eb86f63f7400b8f0d0026011421d90771f0607ac226853f268d0dee7ee80171e1a00cc0098fd723c61b8c37c8373093e038a1b9c0171e1a02d405b81e91e79097622d84550832010a0efc45704b9073621791c082f7005c7868013094612e4a998f3c829f152c16a8f82802b) (ReplayFast.packedGroup 6 0xba20b0cc2b2701057606e804e82ab034cafc4151932e0d1444e414f8a4a063c0c99219072504ce0e08132829716ac2d78c448267558c09980a910d211fa099c3850a4a426c9c981331312040460941338a4a0e14037937482631314063412f8152031a079c3150235038e17d887507f621c206cc50911e903362be85750aba30aa05ac239137102be327931c81531ab49c0864124fe149c13b40a18c823c9a041c133010502760ce827281330044525409381b2035c521408b894e221a044c1891c9e052a03dd309035501d602380c302f203ca034c4cf018d01962ac857522e23e32025d25711310126012801f043900feb0d8088807702a494a802f0e79006632e92f1265a19dc7c6805122e9005e1b8931c802b065c0cf949109e5004e00b80491cae00fc00a8fdb002610c42178fdd1fae55d4369877d187d005e0248e5700963f5c2148019002e3c340248e57005a00fc00981d302f5006601f80651fba01a401d80191fbd01a60258fd7009210a472b403b802e3c340248e57005a004c03480151fb601d40258fd7077600ec7c186d30efa394c1d4407580ca3f7401f840d003e012c7eb80151fb636ec22781831da1019600a8fdb00963f5c1dd80171e1a012472b802d002602ac213957502aa112c99386d30daa14e42b5877d0262306c9b491ad1fbd012e01f83bf0096128c206404b807e00ec7c1804b230a3f72025c0491cae00fc2158c09009612e479e404b8026012472b842b002e3c3401680ab184a0192024c049007e00ec7c18015002e3c340098435028a41dc9848ed1204e00440ef889701be2392024c03f00763e0c219854b028a3a0c10d403f80763e0c0c88fd900763e0c79e803f094e0c7a01fc03f002a3f6c7ec804b0dfa1e5470480491fbe13ac7b4803b031e3e0a025cf3d002e3c340099532809300ec0ca8f82807f005c7868f3d016a00547ed8fd908c200ec7c18013007e3f740248fd7089e3b4402592e902ba0c7a025c03b20f63e0a024cf3d007e3f7401d8f83086e460a01fc0151fb600ec7c1844d08963b447eb804b23864ce40b18f69002e3c3405a803b1f0600547ed803f0dfa1c440a984eb063d00fe00b8f0d016a3f6401d8f830026033201dc0751fae00fc03d8f3d0092467401f803b02c23b447ec808b11ae04d4984408b802a3f6c1de86d7221e00ec7ee80af002e3c34009927b029e547c72b4049807601247ee853d015e005c78680130e3e06cc0b281e880f700ec0248fdd0a7a02bc00b8f0d002601ec37f871f26bd01ee00b8f0d016a01d47eb803f0092004cabb9357094645ac7ec40758076058476880491fba14f400a8fdb08c6004c22581551cae109405784730f421c840c0403f809200ec7ee853d002a3f6c00980751fb200fc7eb8155086a395a03ac41700ea00fc7eb4075802a3f6c1de804900763f7429e80af08c6004c225815508e6395c3cf814f221e49ea01fc4170076058476880491fba14f4057801308760dfc38f8383036500ee00a8fdb002e3c34009812f1fae00ec049803f082e10f42188e571fb2029c03286d710c900fe0978fd7009200547ed80171e1a004c045803f00ea3b44227934b02d61b8c28886ff2aee07fa03ac08b012604bc02480151fb6005c786807b1fb2028443280990dfe01d4974407b8116024c00a8fdb025e3f5c1dd80171e1a00ec024846300f6004c6dd80e3094612e40bd8f3d03c2015c05a809d0d824d740538fd302a2395a04cc093002e3c340978fd7007600547ed80130142219488786d7036d00fe045803f012600547ed812f1fae0eec00b8f0d00760124231801302fa3b440c58fd90142219404c910f0dae1e5422083d7036f0194acd814f1cad062e00a8fdb08c6005c78680131b76038c25184b91e7a45b47f6417d8776113c9a594b90881038e20683c9003e008c0a580e302fa3a7a0c1c14b26b211f20a5c7df0119038e9a6868509061a9c26b4099812600547ed804908c601ec02d80a10dd9022e01f80151fb604bc7eb83bb0092005c7868f6909d6405c38c87991ca6113c1eb8ed11d4e395c98491b521ba47ac23e403f802e3c340978fd70076012400a8fdb002600fc7b480b702ca13ac04c80e2807f04bc7eb80151fb6005c78680131b7611f429c816b1da2022c05380ad1cae3f4c01f8281269a09fc0a5408b811607fa0b5c44f268d022e23e85390126005c786812f1fae00ec00a8fdb0092118c03d8013016a1bdc045878b02c63b4425184a71fb24f4c2064075a6da098c03a40a1825e3f5c00a8fdb0092118c00b8f0d002602840538ed11cae4db479e80b5083605720a5c17d124902669a490168127052c72b8099087a128c0a78fd9081a007c0398025002a3f6c6dd813501263da418281991da23f5414a829b05463f4cb11839f1fc209f423240938296395c024843d012600547ed80171e1a059427590170e1e1c6c16a847c829f0124287801704c6129c0c1816a8297024c00b8f0d025e3f5c01d80490026052c20b80650da610c40db8fd8829704bc7eb8429025e017404980171e1a3f5c01d8049034a004c03286d90e42062c0a5847d029e058c00882fa836f20ac79e818b802a3f6c0cb95a50659026604980171e1a04bc7eb803b002a3f6c00980991e7a062c72b81b7039a3f64974837a839b12e42148c08836f005c786812f1fae))) (q (q (ReplayFast.packedGroup 6 0x31c00a8667270207bc2b2d0bb1605157632d84ba8aab4e7c2a743b389fa0ed213fc27f27021554063801507651556a77827f818e005432d8c77018e0054a0e827f0b6a306a2a4c0c7002a3d0213fc0c70cc6196c2fa827e87073b541c189bf1db10c569c7804d0005098618a82610a8706e40634315862a0f92130c31504c20cf60808f4084c33a8c13083150222263a130c315020209820e1c1c3067914fe9f09135159509ee44a827a8a6f0474a73928a868719541a1446f88de39c2297d3b3272211ac1b882c30ef61d6c367838f07224f8424c908e8a5333644298cd1002a339c9c8837125d64ecc235838f015a0a5c238452786960932292cba91935145e0be84f68a0313dc280817d17b1140606984f78a022ebc27b8bd70a2e16b45ea45178a2e2f6427b8bd70a0216dc5d7451789ee2f5c2808baf0a2e16cc5e94517818e1aa4283c4c500ca4b82280c50100d22f62280c50115c64e040f7801121762992280c06917b22f4c27b85b117ad13de06380a917a613ec5ec84f717aa16a42678bae89f72f4c27b85a717a913de063820302662f6406380a9125d13be12080da89db0b0c851928d0ea2143c3ae8f9526e9135692e93e08977031c00a8c7682cf29fc1bb8a5280ef01dc0b344b580ee20da258c07718e5126e03b91d4893301dc709442180ee1082203c077080d11f603b921a88e701dc8ae447180ee52ca202c077080911b603b852e88cb01dc361445780ee439a228c0772301113e03b947c888b01dc9ae444380ee4c0a220c077257d10ce03b878a885b01dc8c3442780ee1bd21ffc0770f250fde03b911087eb01dc37943ef80ee1f9a1f4c07722450f9e03b90d287c723bc5ef81a7133d0f86af782e887b3227c1ec873e87bf150406343c78d0e574498085b3076b32b41da9301078e17d406343cd8baa4ac21e3cc1b181602a461943bda7e62caa1dac16f29de0ed42d88c710a1232921dac3b518ed05be656816f076a0ef41e383c5144e33dc5c88beb03ee0ab47c985a5165a0f3417443c7878a314a0b7ccad077a0ed40b785cf18361904352835f0bae1a120b7c16f078b4e041d9d0110bae156c836952682df32b40b78cf707663a8c4d181170a0e33b21d9c3c5120a13441d943c5964e2e54652416f878a04042d282e90bee4234af2906302dd0f162d885a50e2e0ba21dec01115050eee9268778876b01a462043b399da141463843a989a6031a1d3c3a708d6117482543a7a092117c8264393896252421c2c38504da09bc6e443859b5209ac6d543839daa3a641368fb286ff19e434083b123910deea4a80f685e30ca417891d2819304dc064867504b9032609b91c901910dd64cb80d302a10dce31287b486df0dbc8028603206d0dbe2fe85ff20010d8e2c3902e86b3031c1a2853922a90d3e1d9840e865b194c8a141e583ca4c6a03bc07701a60cb440e8509103d0cb619687e320ae01da196c0110ece0cb4413938d10310cb63b38509102e4e34412431f8eca451218ac015018d01de18a8077018d0c4e156820c82b7037443c407982b6112203bc0770022131426986a9270e0c4c41788031086209c9c687690ec23eac9f6881e80ef031c18a807700f228344088509101d01e603c85090c2501de18f807700f32024286883880ef133c09d831f103201dc0dc884680ef01dc03c81f706b2209a18fc4cf02764e1c269831386261424400431381ba0c4c2848824862b2144284883e8627498c9c643058b620a6a17dcd6f1aca18046b942f381ee0b8e0a882d4849b047406381110b22167415e8a95256601cc280824c85b3130c0634217842e06fa16acd670d090326a4880c90c790b3e0258893045d0b3684290a3139d024e4488093128a037449442a38b4a16a4622429b8022137a14cc29b0b620a644ca429b85360c4c0828cdc8537169c2d583130533041459f428d809e004401f80dd04ff257cafb95f8809f013c48b890f04fb16c417442779e6239140908f0284e7276c08089de84e300440d5426386ca4b2212ec011069d08be11788ba84b7426412cc86727c108be28488bc843b14e406340db8ab2036a10dc37728b9081e1718546826717c409940f38c9a51b2052c0a52551032606480f283ff105c17941e9806e09720efc74313ca095c13841d386da17720e6c867283506de0c08c2c831700bc943885c830714245d7418182f605f61d580c682f7034c57d416ba45602a44b841579f1230220a7c76718a104ce32e86a7126e17549ef40658bae019206dc65d137215e2037c54b0905005600a85250d46420a00ad379002a053cab184cf08fd00560a79563002a13449bc847e802b045c099801101b601bc0a795630a4a0d3c0ab9363046a007401090df08f210dc21e8431098633ec45380150c0e389c0bd815102b62cba0abc01102660d3c00980db029e558c037852521be11e421b843d0862130c00a90111c4e055c348819902f60544597816a82f73c8470d8f1b1e3a3bfc027896e82af068c0ad81511dde3c8470d8f1d02ae3c62037c06f059e053c29293890d464a2206dc5250d464a6c9b7869a80df01bc71885250d461a640cc862d0a4a13d494d814f26f217048df83630d464a240a795630a4a1a8c34c901301b60d949bc816ba53604cc0a795630c0e045c23f84cf1f5d057605283a682ab034c01f815502ba) (ReplayFast.packedGroup 6 0x10ac2118de11bca41ac6f140b7847a0af411f86410d0219e431f867f0c8634cc05b8235003a008407c82d502a2052c6bf812111de02741c487031bbd052e3408a02816f08f411f8d33023218fc06988ef0c5e49b46bf81230326366a05ac0110296031c0bd863f016a31d405b8771042a02d20c0c65106ee428205ac0b51692052c063827f037e06dc05a8b5f176a037405a81810296031c3548539104607cc9f68ac8816b060c0fd814b03022ed406386a9041e0db42628c0909a606fc9f680b526820844622829d15ea50ec12f429d830219445da82c502f6037424382c7210a224c3fb875104ae186c363425f818e052c4b68a0d13f10846063814b09a606fc0c084c5181219441b68bb50d5214e40bd81d103ee084415c89d313f2202c06e81f28423031c0a584d3037e06042628c090ca22ed416286a902f61864308854b0bc21a343fb8af9058e0d741b289f8841f052c06384d30296031c35493ed037e2ed416281810d0e1a2c56f80c702961314604885b175d060e0c1850b0a01060e0a580c70d524fb40c0814b176a031c60693ad030507ee05b8bb083e70dc416182df0ea61ddc1c8850b02cd06065da81810296031c35481f30cba4b9c2629481181206fc05a8c1b184e2bfca5882c30ea21d7417540b58296197406386a90cee13140bd932d016a4bc20f9c0c7016e313400a91d883a320b417793ae82d339547c081231e75059e1b8875f0eee1fdc8479249071e4e449d982a1015a147424d4157894a111205bc14b016e055c9c2814b0d5605ec31f9065123d055e05b815702ce05ec0a58169276e0d9448f416991b6059e0a58c1b0d3e27d457c41578302004405b816902ce27f446d80b7002229fc5dc814b02ae4d0409784d3188a13140df82ad18121a2c5ae8b6882af052c9f1875107521d7426281bf0d16055c5b44167816e059c063801521920ed20dbc4c51811059e05b801102d2052c60d931703a20b2431f817b244a50bc848812f188a06fc32d86570afe059c53082ad06d242bc1c782570ef247c42ad938120221d8483493532c6256a4185830d29ee161c78a81211cd5059e0a581d102ce031c0db851683a3031c5af81b7802a0eca0b3c14b183604bc622863f02f6424498b81bf0cb6059a0b4c17b029618fc57f89d3147e2b7c32d8c1b262e04bc0df9225188a42445648167855a50bc2ad938120224d4cb18952703de56a489a94f70ea63bb49aa40b782ce02dc008821082cf02dc0b3801114a5059e05b81fb0d0e05ec0db812f188a178c968832d0fee1fe43fe80110ece1d843bd89c302ce54ac10793d702d20d9449641b786ee0b2405b81fb0c9e052c9a082a3036e302400883a9138606fc67781050bc20c34a7c92b4836f04c40a540b783f6052c0db84b7016e04bc9a083a9037e0f942a983770586193c7c48e6d0ebe1b3c3a987671d621ff49f092cf23ce123c95a81f3053a097a05bc1b7096e0ddc16181fb0c9e31142f192d1065a1fdc3fc87530ece1d849f0908523ce0c2c0b680b703a2088c06383e909c6097a1f4c5cf07d227ea25bc1fb1da625445b083e9941a052a0f2c5e30c9e07920fdc1fb036d0cde156945a842328fc0a583ab283107ee19b821126820a8c2a9801105fe099c327814b075206fc2938a6127c60b0c3ab87510d8e1f042a3849d03f50cde10893410022052c1b883a9037e0cdc9d987f70ff21d4c3b093e3018e13140ab8a52866f00440a582112682169462286a706e2193c0bd85e10b0a1844152838f0eee1de43a9876127c655ec52942118c9e04bc62285e304220ab400b4211825e311419b86cf0ffa4b441088b48866f052c3438167042209fc0df833707cb04c4604433785860bfc34382eb8d16492213fc3a9029508460a5817b0d564bcc9d1835f15f1059e0a5801102f6298435592f302ce294c09893a318120d7c7c4818312d505ee108817b0bae4d020c1c4d3037d05ee2ec856b1836060c4fe817b0cca09fc57f85d5188a1a2ca1d427f8cf609fa0c1c17b03062eb417585d518890bae0c185d905d627da0f2c36d03ca53aa175c1f70702060c33d814b27da2bca13fd3ed0295060e2ec817b0296060c62293ef0a120ea40df81fb829627e4063851715ea07dc26290d7020a30220c1c1830cf6052c28493ed0bb227e415681f728362bd20c1c18302f7052c9738bb10bae4d04341817b03f616946224215a5ce052a0fdc14b25ce0d2c293886d037d05ee19b814a82df4c24a5d818c8297052c0bd872e82d71424280414b830205ac00885d715f6311410a80c7185a09fc133938103de40440a581fb0d0e00541758c2f02dd07ee326867307161f8c3f587530ef64f840fd944a873b4cdc297427f802208546168c45270207bc13f820f138627f466685ff283509fe9c080c70d0e00541da820f219108560088c2d042a1f8c3a9827f270207bc9f0941884ff30b49c081ef27c2298453881b91821085657d90571859045e25383e881e308549c0409d818e045c1f2839d0aba09fc351826304c203c44fa86710c0a26c4268825d009e027414c8d7e873b159400a85ab073a12da2b2c55d002a4c022aec27f0d4617cc61b43e5802a0f9213fc011018e0054541856d0aba031c35186670c8a18a413f8263068a163c0f7912f1f7d09fe2b6855d04fe031c00a86670aca50447a0456d8aba)) (q (ReplayFast.packedGroup 6 0x190431586290d0218fc321815d1a6e36c411f84d71a86152c2cf8dbf1ad606346cf858702e21cb20aed607016f105c03186410cf218fc321806d016e059411e8243049206c40ae80f706ea357c6b08d5d1a4600bc053812300ce03bc369819d09b643b46b4829f1c16067c74e8d6c82bb01b405b8165049206c411e841700c619e431f864302c606246948215032e349494780c302f2136ca738d210a7206d469b843f1a7a153c0ae90fd08b234ea10ac165049208f40c48d2d016e090c695806d0362018c320862b0c5218bc33c863f0c8618b4ac893b90422349426d81b50a9e08542cf842f034234dc1958d350ae238c41818c1e842b190431f8643082a34e42c382e90a4a034c16b8105167106d669686410c5618a431f843108f2097c69c418980da02dc0b281b1048608f420b80630c8218ac31486810c7e190c0da8d931b2a086c1088d7509b60944a4a8189004208540558da5086211e46d0825f8b3e161c14c82e8842b00bc0e7863f246a1b4c87680971b3a0e6412e82ff21aa08546cb425180c618fc26d82111aea190c9dc802f039e058c20b8679018605e4a738d471b3e413c04f8571264a1b4c36a8da321da1b8411280970102153c6ce826708f20e6415f421b8d0235740c38121032e35d20dac06d016e05940d88681024604940da8187032e356a0dac06d016e05940d88123014e058c121823d082e018c31f8643042235dc26d802f246a14e436a86d90dc21c840da80c302f203e46a2801d0102099c71682651af506d66bc80a702c61a0431f8643292a062401081b50716097417f90d51af6085613a826484231a0432181970d8906c631f88ef013a190c11e86410c5618a431680d305ae472445888f7122a0af4859804f0a161f842cd887320b6178406384fd043638c445f4165816e18fc036841700c619046cd81651a66029c0e088ef22ce027406986d902f61c840b181b106b206cc1c58a5b120244dc48a41c19a66366c34086790cfe190c0898125032e0b54060837a8377029c32086810c7e23bc8b3809d01a61b4c36c817b23b61c840b18d7f1c4a0d64415838b14b64ab448a41658c7e190c03186410c5618a411f8245002636b421a8de30b0e167c174852502ca481c025890f2b8623e20b2c6410d0218fc174852501a605ec8ed843b1afe37840828571167102de03680b70c5218bc0c98191064a05ec08cc1bd018d02de036823d0c7e0e8c12e86290c5e06440c9832a80db1344063406380c6046405b862b0c5212e42cf4063823201b403180b70c5218bc19383992be504660368233016d044e0898d7e80db02dc08c806d038208dc11e8dad1a6600bc0b281bb081211fa0ddc1c100c608f40368d330c521a0433c862d1bc6108c05a84cb02f606ec72e83ae82cb34cc2bf84a302ca379405a83110812378a0e0c62b016e519405a806d0232018c0e08349098e120c0b241c1816e18ac31f946509c202dc03181190c56519433c81c11c0d083e69181231ab901b60318119016e18ac314863f047e0924a32859f00da52ec0bd84e126125542036c0b50c82131c0368483229e37940fdc4251bc105ee32086810cf218fc33f864305e5046615e8063823205ec05b80630c8218a419f88df016a08fc69984292c1505966f2842b1a65018e05b86790c7e07ec0c9819d03424d842048063182a1382031c0b703f619e40d0819d26c2102405a840b0332064c25186410d0219fc263848300c605946f282d5084a083a0b2c1a10332064c32086810c7e0344a878de71b36363c0b28de480c7047405a86410d0218fc1248cb70282018c6938d3d1a5234fc69181658a7a05944d68977134d018e2158da51ade361c6128062841f0fc46f041fb83f604640bdc17b239107ee05b867903f614d470b41fb8232377c32089d10abe031c26180b507da0f6c6f04119823202dc315862f0cf218fc11993d528e657cc0c981a129ca1384306854e836f0dd46ae40ef8c8218fc32183751ab502de05b80ee822734cc0918d9a81df190431f82d90c0902de07780b70c821a0433c863f0cfe190c12481b703f6044c020814b05c507ee063852b26c2468c21a801f081d06fe26180b4836f18a4317952e81df0af40bd80b70c7e06dc17488ef037e07bc12891c901de34b4314862f02320cac6bc819302463652077c2bd02f602dc31f81b705d223bc0df81ef04a2472408c863f036e0ba42c280b702f60af447781bf03de09448e482ff057217ec25186290c5e0cac0fd80ef1a82349430381a11a7a34fc0c98199019634a469384170fae39a498241fb83424d82077c0b70c5e18a415e817b0c7e06dc17488ef037e07bc12891c906560ae42fd80ef1b16181c0d08d871b12064c2158e611aea1b743d287d681df02dc3178629057a05ec31f81b705d223bc0df81ef04a24724195812301de064c6d340ef816e18bc31482bd02f618fc0db82e911de06fc0f7825123920cac15c86410c5a181c0d08193019603bc9d2842f1a0215c46cf41bf857218a431781bf2392090c69581191aee0cac09181931b2506fe32086810cf219fc32182511a66004c4038587254a378c8d382d4836f02dc0bd82bd0c7e0ae4320862b0d0219e433f864301a609741288049100e4a9416a815120aa29dc1684183885637ca0bdc4c7018d02de11f823d016e132c05a8d330852) (q (ReplayFast.packedGroup 6 0x23ac22c8d35052a0f9a01dc07900c600ec11c8dce80f301e4031803b1a62009c6ec842b016a15fc6d58e610db609543dc815880f3018c01d8d31004e376421580b5015615fc340863f0cfe17f46ee85971baa10fc22d80790472491c6d58e61005e1b5476486e10e4a375c81f8d4f051e171c13a81fd010a02042d8850b00fd01e60318dcf007715fc013807900fa17fc3018e030b2e37940138df9084602d421f80632c321904340867f0472023c01792351d921b546ff86e1078240fc6ac828f0e6a058c30b803a80fb01e42bf802700fa105c046829702f208e40ac80632c3215fc3e287cb0f0e1b7403392350012023c6db87cf0b2e36ca0bcc08d052e15fc03c802700fa105c1198de502f237a43e287cb0b2e1e1c36e8de31ca200243e7408d8afe01e4013807d082e08c4119864309be018cb0c8641011a023c077825502f21efc3e587490dba0acc728904f04ce00b418a4179882e15fc01386790b7216f404e8345018e058c0de853909a249546cd81c10a1e12f4956891c81df105c03196190c7e03bc0acc5bd0b72044e32180c709a20b5a077c7bf0f961d2436e82b5214e0e2c08e825c811f36d411c8de4811b00bcac593db0db607dc4f1407d8c8202d40d8842b02f101e6013864100f202d40d8960080f308cc32180271a7a180c26f80b10afe087c320841700f20274a71807d0b722cec68a87bf0ce61d243f087eb20b61d742979457052a0ad203ec101018e13448e48d3280f3105c0138d3d0c06018c32086810c7e19fc32185bd1a261f143c38d33047234ac10794d1085e0a3c69c903f212634ea03ac62b0cfe027406982f8807b169413e403b8b1e1904314863f0c8600ec13787dd146a17246b1402788fe01f403186410c561a0433c863f0cfe190c3168417086210dc01e825f07be01d40dd857f00f20a3c14381e32bca171c27883d1011a031c261854b09a203bc1d88027032e023c2c7916307c606da047c211165d009e33f80630d020a3c04781a3010e056401340ef80c61a0433f807d050e097c2e3828f04ae17843218367033a06640478163165e034416780ef062e044a077c36700c61a0433f807d050e095c320863f0c860e241c580ef19c22d644b18893157503be01e820f01de367c139c5711b25083e69585711a6d03be89380a71b063b246c2408f8c8218fc321858f22c60dd410780ee80f3097c8318078811b018c69f8dfb1bb63fe47004079882e097c1ef80750376178403e86810cfe09fc900827304ea023c240808d0a96007c03c8e4e84e7190414e80d304e60a8e51885b1146d09ce320863f16b22334080827306ee279a14ec63f043e190c51c89cd0466277c161857715c909fe03a83df0c5218fc20b825f037601f4031825504663d8c036825c84eb018c1c28d4f1a9209a46a641bb80fa018c32086290d0219e431f867f0bf2095404e8699062e414411a8287003a28d404683851a9e06ec6a4407587be10c412f807d00c6190431586290d0219e431f867f0c86166434a88fd04aa09d4147828720a225ec4758155063635c407b807502fe068a13ac25f0c5619fc83185cc84bf01f40da420f841e23ba012c59725460094207425187da37d211bc63f0a9641f2116c63f09c213742a0936083f718fc09b87368377348401d8d4c836b018c127403d845a34dc01e8d2a8307105c1f6407d80fa18fc320832320e901f623f807d0862060a0c4cd6d0b0e35820c1c62b0c52459203ec07d1a66378402881831bc6108c21b80b4830719047d840b78526398cac5407d80fa018c6e78d331bd2490c21486d3016a1e1c68784311bc501f603e847f0902105c26184d10a9634cc6f181c10376366a03ec0630c8218fc129859708621812031c063016e02d40da807d030645ac0c48d370c1a06c20c4c06300fa02dc0c1840d003e01cc0c486092ad906261248de5016e018c0c1824922d607ec05a4183846e01f405b86410c5618a431f859f0c0a18240c4807d016e190431f86050c1206d405a841f030634f211bc1b5046d01f60da807d046f08fc11e8d3280fb08dc05b8063082608dc03e80b7016a190431f860518320ae417485b5145908dea04867f0c56018c05b91c10b9506d632080b707da017405a81b508fe10ac10ac1b11be506d605b8063036a47048078412836b02dc05a864107da059602e821a80fb02dc05a80630c8218ac314864304ce01f40248245281e08dca208411043501f613380b700c601f40b281b5042a103400f8251011a3482128c0b700c60854206801f228202d4214808d1aa908b6018802f1b6108560da80b7016a085491b821b84364d4469c421b8836108c69b42159aae108c69041b5849243746a84165836a05940c1c2491bc905960da807d02ca099c05b80b5030634f42118df8836b01f40b28267016e02d486e893d030702dc031822d0119059605b86411ab205941f68d5482cb02dc0aec425016901f613380b7016a19040b2815d07da01f40d881831a6d06c6214813f884a34f203ec641016e018c03e83ed0d0218fc1248de105ea163c26e813f2a15062605a86411bf21094b06415d816e02d4320862b0c5218fc0c4815d1bde10a469c823f0b3e07fa0c4c0b700c64704209900f08fd059605b80b5084602dc05a86410836107c0b2817987da37ca0b2c0b7016a106c1fc807d00c6) (ReplayFast.packedGroup 6 0x46ac08588ef020e192c05e90bc811b365403186810cf20d241d8808100ce1b743d287d703423712040c6410c8600a401680311ac236fc8d480f88093018c01380432c3201e403e803b0c8218fc321805100920e2c199834907360ac40468dbd052a0ad43a486d7209e019c0168080811b0a4c15a87490dae1cc48278067000e00b40468d69060606446ad408d8c8603dc0c8817f1a8a025c6a940818c86352c0408d608093018c01d824f00a200ec3208049011a099c04791c905e2034c44d8d60811f051c028408d80a200ec024802700c6010cb0c8079028e190c8e480d31136358407b816302fe352c035c02b229a413a024c05100c6009c021961900f201f4149804905661d2436b873100d6042408e809a809301f41498051034a18fc321804300f202d4013864104ce0124403808d198e023c5a183390652226c6b7850306fa34246b680a50b7a58b411540a580f202d42bf84c30829023e31f805105fe051c12e408d8526190404e80d301de044c2c28bf91a2a447459d405180c600ec12940439a66010c04781411a45010e0478d23011a014469b807d007634b41498059004e34f405880790c864ee407b8163008634fc0558d4108be029422584551a76348422482252926138c69380b31fd102ae0558079004e34f401d8d2d00b201f414980511a6e02340478d230c8603dc0218d3f02c634cc05a862b0c5234e4858845b03d21a4c6908d3502fe01dc69440ab80f2009c69e803b1a5a016403e829300a234dc046808f1a46190c07b80431a7e058c69980630c8218fc259824f09b60bc429c854504ce34a425f81a11a690296699808f1a46023403e803b1a5a0a4c0138d3d016201e4320959f08ea099c3cf87a305e21cc43a68d2b056a21741c5809b85fe4722021c16308ba1014694817f1a42115401b8042811f02340288d3700fa00ec696829300b2009c69e80b100f2023c22e84530859023e31f80850c820a3404680851136027401d80630c8218ac31486430b36094c2f086d105ae3452046c07d004e180c69e408580f20212028c0271a7a01f4301807f011a34840138d3d0c82026c1008051089a46a4ad48d3a80a31a04031867f011a01e40138d3d00fa02c403f8d2100a2023c01d8d2d05260acc3a787a501360a2cacf909f08b235042e38d3a8137190c32095c0811f1904133826b03ba34ba046c08d004e34f481f8d3b00fe01f401d8d2d052602c403c86410c060acc3a4913f221e0efc69c85872125023681f807f00a2190433f864304ce07e203cc641082e01e4b008027027e01e6013842b00f20852040c17f01ed01fe01d81b480fb009c0318dd91a6210ac01380631bb234c4b0c803b1b7202d403f807d01a2373c0a0824f0c7e23bc04e86430096190431581ef009e034ca328b230b4101f601380631bb234c401d8db92c3201fc320863f0c863594040807d010a0dd203ec0631a9e01f436a86e10c82058c9b39215014a099c6e98dd70782370489f82650709020603180271bb234c401d8db92c320204042c06d016902060318d6500fe190431f864306ea018c6b2807d0db21c84369870f0df6052c6be90e31ba202049f895771b1a05dc6cc408180c6058c31f88ef013a373c251864b09b614e40d98d9922a605dc1cd854511aa36346ed8519263101fe03e86d50dc21b4c02a806300fe35940908d7d033a374414f847d033e376a03fc11d00c6190432193b901ee058c03f8d4f23c6185c6e9407f823a190c07b8063292605fc0608d99024635f203ec0630c82190c27c8dd300fa019c035802d023a35949dc861680fb018c27c8dd300f319040c140478076009c0318d3d1b8637646da96190806584201dc03b004e018c320863f0c86011c6ec803f00ea01f4047807903ee09a46898dcd055a41441998bfa80f3018c01380792c3200ec320863f008e181420b807d011e48d436d874d04723764340867f0c860204147828720a223ac19c81551bda35bc8db80f702fe369203ec0271bca011e03c803b00fa01fc042826720c6099c320863f04ea1814046806d0c8218fc321804f051a357c87a804701f2364c06081231aed023603a86430c8218fc01f81f71a26180c046833906360554055804e811b01d431f86410c8600fc0fb8d130c06181411a802100da018c320863f0c860a34a498d64810b01fc03e806300761a0433f808d06664144042408d80fe01f4031807900761904340863f0cfe190c046905111d60ce418d907500ea02040aa804f051e02ac301809b1806357c6d7838d1e6605fc6c940ab80c635946be8f3302fe048c6cc409b9cc21b743d2802f0856180c9ed809b0a0638ba046c07d00c600ec340867f010b0a1c040c6410c7e01d451a407f80fa018c12a407d80f200ec031823900fa373c11c80750856076c301808504ce01fc04082791bbe354414a85a2810b18fc3208d130c86499c1738de08103095c321863f0c8200fc0f7836723ca2e9a03fc2390c0618fc03a82e920ea190c320803f03de18ac33f807f06ce4bec31f86411a26154c3438ba7226a44843a8814d068633a49bb83b280ff372c314862f0c7e557c6ef8ba706a2065c6c7407d83b600ec11a407980f208e46994079807601d431f864100c634c40138d3d0c06344c4308643007e02c4340867f1a56083ca6881f7051e0a1c81f90511a76))))) (q (q (q (ReplayFast.packedGroup 6 0xa642c182e8808b012400380451afe360c6c3824106fa35e2022c63f0c82013c1468299008a0ba42c18dee8093000c00380631bba380c6f48dfd0162116c1208c011b8d011e0038da51b42366c22d83b90b06091c1398b54808b015c2ff8297000e1a0432180ad084237e46b6845f096a09c407b404380065024031867f0cf21844022403b8a8248a2013c025000e10d4af5867f000618ac2e540258006001c315863f004a009c01d843d045a137412094e5069d00ee01d8027800e009c03880250006018c33f86792349009e00180630cfe19e43088025000e1904340863f1afe10f4809806f042e0b5408f8d9a804b009c00180070c5618a433c863f008600949b080470816166c29884e10a9e08cc12081bd02f5011e00180630cf219fc30a80458c8218fc30240438006018c0038417087610d46f78dd51bfa360c6fc83a70bfe0a5c02b80b1085a115425a8d56804f0fe49b080070c7e009421d804309b605240134043800e0fe49b08025087619e42a7802707f2000ca0493610c5219e434a80070c7e090460c82e91fde19cc3f4870b0091009e00180631bd237946f08dcf052e02c42104025800e19e431f84dd09ae05142a740038006001c03186790cfe10f430c843b086a00940a480270c8218ac314863f21620a32013c0c7004e009401d8007000610f402286430c7e010450080430a8a573463b40438cf2010c2a74045800e00941208003004e18ac314863f087a10d421d90b103120ba201dc149000d000e0128007029201140138025000e018c340863f0c86091c984807b132e00ec12080e9000501160138025000e1a0431f86430286091c09c8073261201140018997031e1b22001c67f00c61a0414786410c7e357c6b28d6b000615c41378a2e804f00940038027034a050c023809d000e0174320864301a60b5c65f891515762cf406e812d0e1a44ca023c047004a42cc3f4870b004e01260039077000e050c0d2805d00c6190431586290cf218fc33f843d086a1864858828d025a013a023c5e1004a2d640038027048e050c05a813900e64c240228241032216dc2d78047009236c411b84251b69012603180491ba635f46b28db907aa101a024c295009236fc6a583d7220901260e7960f0e621d2487c8d55093e000a013c049004e0094003806301a60684038837e8093009c287809d0bc2190405a86d10b6e16d42b185f11a29011e32085b70b6a16bc65d85f11971010e012800700c618a431781a122020dfa01dc0070c8604f407b4027818e009400386810cf2153c21e8149048e05bc2c74025818e001c32080271bca009405a8425083e3784b018de2804b105c0318dcf004e379405880250a72001c320863f0c0610d421d8de31bc2116c1be847700261e7c11d910f1b5a0c742b8857f00ea344a013c007087a11fc012c6410c7e009c23c80b507da37842f881fe800f001c01280470075009601280b52c0e086a012c0250c7e00ec259854109ad0096024864107da00ec021804900a202d401280070852015202dc0a708e5015602d805508d6118c6fb8df10be249f202ac2371b3e016c0fd8d810246018c6e980b500aa17ec320863f0c5a01dc6f5819909e636447e28df109d6472c6b5814111de16d4482405b82ca02d2028c049004a02d4320842904a1012601d8047000d010e01d80070086011e23c80c68087009432083ed016a10a46f040259a7e010c692803b000e18fc0128eb5023a011c20b8431086e34e469b84a708ce47fc3c681e12a662e2c69140478c7e135c0238007244e47048074025808600ec00380630c8218a433c863f0cfe4d8421880b507da34dc17a80d30c22009446f81fe808734fc0318d310076001c31f80431d6a128c25c8d3900b6119c02384e1082e10dc69b91ff033a1e4469a8295084e02b40c88d28808f001c3208479016a0fb410d4043826e34ca01dc007004f018cb0f400780f202d40368051000e009c0218079016a01f4023803b0c06190431f86431b4a04942ff837511de058c04e811322a22d6448a403b808e001c013804300fa00ec31f864300fe180c6e18da51ade4a940608d8722be0c04183812311de42f4025404780a2010c03c807d0076009c31f86430092370c0238d6f01ee01ac0b1817f1b6a1fb46ac4047808e190431f828c808f009c01d80491b8601440218079016a01f4315863f0afe5194023806b1ade019c26d406b80c65864320864301ee0bc40b1817f04ce01ac6ac40678c8218fc321802d016e0bfc12e81c702a1012603e8603000f018c01d8253009218fc32184df00c6009c021961900f201f401d86410d0219e40408293010a0e2c199834907620ad415883670e920b0c36b8731246a019c003802d0062583c17086570ea21d7418691691b2635746cf93b9227d021603e8027007601e4021804901020a4c31f808523920bfc0c5808d012e023c0698c02812f19043218d9301a6226c6ae93b905e2099c4a6913f1b3d023e17f829300aa02d4202915f071a034c31f8cc711de06bc68484c309fa33a467e8487002a1ed468f408d85fe18fc6d2915f1b0e0c640698ded071a300a040c0632c32370c6ca808d011e00b404081411ac1023e03386d30db61b7437d874d0f4a1f543eb8dbd1b8a023c19c91cf1b8e0a5c22f8450811f18fc32184df23920bfc18c8d790246) (ReplayFast.packedGroup 6 0x1f843ae87e30ea601bc03c826700fe01d458b8c5d0a0101fe03b87eb0ef61f843ae905b1162201452d88cf27220e74a2b94cf052612c203cc09d00de0b6c03b87e30ea601e40b187eb0ef61f8482d807f1162201452d88f71112233c9c8838f16b2212c15582a708d6140c24d407f813a01dc3f5877b0fc21d743f1875300ea140458b952d25d6047c8514075813a01fa037c09d0119012609d804900ea0404130806f011b2cf448a8b95197d01be080806f0103230c47b406f867a040413080770fc61d4c03c81630fc21d7482d876709c6031c29c8081162e0b0c0378b7c81030984080807f80ee1f8c3a98c2080f322742b490a3129501de8598e4c80eb19c403a80c729821ac426381c308fe155203ac0490b1e07bc85d8101186901c600187a880a313f400340498276012408080b50b6e2ada024c0030276040406385d518ea5092012c00300e9001e0038025179d001e0638049000e0d2c62d86ab065e0d7c0e3948500a21302035cf65016901460348006804b004454180250752001a012c21d0049013e2d680b4804b01ac03f802500e2001c063804f0bf604bc0288855194a03740f98078809f00945818081000e031c035807f00ee01c41b8808d01ba52c40ec875300b21ddc26281f3071e0ab4027408d800e1aa42838ca48103031c012807700e202046548ca706262c4a040c0251606001c03580dd00fe01c4a5881d90ea21d4c02c905b0eee13140f993b30a52178c027407f818e01fc00386a900ee07dc038806b099e02d43108ca907024fb4589407f800e04cc003807703ee01ac26780b50c4216a4653407d85860dc43aa4077818e01c403e807f13b2204c29c806b00ee001a03fc3ab000d01f600180070d52098c0244079898a333a03bca1101ba07cc2628a1e80e3001c65683c7004a0ed40388b2700a248b42d68b2880e301c40038cad078e01ac32d80c7194a131406e8ccf279613b2038c003195a0ed420b85d7018e43bc8df406b81b2239a021c0ad08e100960be800798ee01f403b807118ee01fc040802504ce01ac5f28b2706e201e467985af016a00445538043000e33b4042c2a5008d01e663b808100e201fc012826700ee01ac5938b8d05922f941b8954104ae4f0c1a9404380ee31dc038807f004a099c035808117ca50ac5934025810200945c694ef008500960218081010a0094a778078810b020403894ef17c9010e040807700d62882012c07f01020094a778b26804b01c403f8043010a31dc2d780b506da0b1404080770bf653bc42a8024810b020451194ef19e5010e1b682c5010231dc03f80770afe550412b950329e21dac3b381ef0ffa1ddc9c08e11192a4514a958a21164e11ac24c80428103000c03b8c770092031c99980810b4e33e451140818006012403b8c770baa031c60b8081266633e42d38aa88103020463b807100ee031c35685d50c8e07dc2d385b503a202d41018be6810331dc03f80770092031c2ea8c1715a24fcc52b407f81a631da03cc011154d01de63b801100ee01e467a8aab00fe289406983bc80ff31dc069800300e201e45f48b2b0bb201241b2807719ea31dc06391bf195a122c5c7407d813a32b203ccc7700ee01c406985b10b6e2f9459383b50c9a0dc403c8a2100f70eeca25407998ee034c03b85b1164e0044553807117ca16dc1da83710586099c0138b8c80ef01c479692ff18ee02749c081ef18ee01dc03c8cad00f60ab4069882d15a101ee63b94ef01a6276203cc01101a6291203bcc77002201dc1da85b700f231da03bcc77002201dc03cc1ed155501de1b88c770c9a53bc0088077039a272ca25801727021ddc2f081ef03bd01dea778011055a272c12d87f90bfe4eca038c07100ee01e4676807700e201ec0888b2680f701240e3807100ee2e340088aa718ee0984656864706be0ddc1ae925880f301c4a1b807798ee0124080833322c2031a03ac35f126901c62a1804880df194c1bb90c7030244b43468347061901ae2ad827a80cf17842f183e080c70f6c05a405581a60d12028cb27025e2caa027cccf025e334a024c97f18ae14344c6404585fe0d1441d809d008a0bfc1a289e0808b1b2c022837120ae494c95693bb0fc217fc14b846b015a1d742f687730f76109c22180590611011617f80450afe0dc432686710022012400b94cf0bc21de43b085af0b0a02d4a2b83cd007d012602485af0169012615280110b560bfc1a280471366137c9d684d11221011e2ea9194808b0d14a1340278b56191c0138bf700861f3424a91e68087515c572875f0bc2053a013c5ab004e1f34a2b8ae500831d842ff90b8804f479c857876b0bfe1ff464a4025804a001e057838f0b0a001a012c6470ce20a940128291004e2b9475b888d08d600ee05683e6804f087c2c2853303de4eba012c67123ce53c43b481ef0ec2516429940078ef21d84a2b40038006018c33c867f0c22009401380070082091c01d40418006001c21a9409026a190434086790c7e19fc146804105a900ee0018007086a502421d843d026a018c320863f051a09040208c1905f6357c3788d6a804f009400180070c8218fc09a84dd097250243024025804a000c00380630c8219e431f867f004e1844a04803b0086105c21d806d018e14e42618545009e012402885ff008a011c6cf405180c6190431f8d7d1baa)) (q (ReplayFast.packedGroup 6 0x48dc3f883b1069608f40b084dd03fe18c42bc80170242080408f8e450ae238f2100ce210ae238aa090c0d1024a048413b85711e5107fe35881c703f6153c21880d12aa201c491b80251ec646ec9ca9011051907ee06881c706be066c0c341f99dce40041378fba83db3d4408f8f9c83d740d42758f7483d33b2c3fc41e7802229aa0f1c8b100a222ca0efc15900a2005a0eec4dd0d52076e26e835b0ced04fe20b813e83a3105c20040b5883202d20e7c41f0169073620e80b480c3018405a405f80be02d20e1c42b0169070621180b4837f106c05a41bb885202d20dcc3fb016906de2d980b4800f13d400341b5888e001a0d9c523000d06c62498006822f119c08b4035806a07aa0d1c071065d06862a48cbe831700dc0f341898ad60bda04bc149012e031a0c1c0d303031424096417b89fa034a0b3c3710eee059c1c8413b8226142409d4075858a0b0c03a4141818e005603f8015028105e6096816f83ee040a076c0a9232a0fb200bc01701d9019e00b806682db005c51a416b802e12ea0b2c0170ff5058600b88ee82b3005c1744155802e1aea0a8c01705cd053e00b82f48297005c1144149802e26220a2c017132d050e00b8aee8283005c63b413f802e16ea09ec017193d04ee00b8bd88273005c6304137802e2c32096c0171519044e00b8bc8821f005c64940f1802e20f2069c0171539027600b8b1c811b005c50d407b802e325a03cc017199501de00b8b7480eb005c56d406f802e2e0a02ac017198d01462d480b4809313cc0034027a9d2001a00bc02729de005a013c06f00aa020404e8055115601443238027252601545b84027818e01d400b826700a201545be89ed058a034c0248b1710ee009c65d4075818e01c400b406f802e53bc03c4045815a0a5c0464017818e011400b810f0372397c022938103de42ec0284017808a01bc054805101a64e040f7801700ea07b4576897515b101d64f989dd102a33340e6807d295611ac03d401780ea0114037801700a215ec9c081ef01a6142c28489430702257203ac045270207bc069806f002e014409b80f10a1e142429f82ed0fe501be0228051013a034c9c081ef00de42ec56e406f80de0114069938103de014404e91350eb61fac3398b230b6e06fa037c04501a64e040f78051013a02a485d8b44802f034c037809d008a02a46648b1f078a262c0dc80170a0101be069804500a24e040f790bb1d5e2b32022c051013a01540378a15197e211403a8bd301a62c5c0228163018e14e403b407581a6031c02a806f16fa027465f864700a22c5c1bb90bf21661f8c3b3912d02da26441af81c706b901be069805100aa01d40378079818e034c096407581a601e406381010692015402880751185040634b87f080f3015460940518426004404e88e1018e004403c84df020201440dc850101a6290c00b8a8280a3044c0284137a9de0f12089c1130bc204049c089e529de4152089c101075a03c607883c3040a4e02080c01100aa2f4203cc055018e02a403c407b815a044a02ac0550ad6034c02480c7068a02dc03d81010b620c145858b9518f9040603d80d3068a015406380b70b62317a03dc509026e034c1a28055018e02dc080809d0ad613dc2d8905900f6332209bc0d3068a015406380b70a1216c45c0408f89e2001a02ac05501a6040202ac0d3011e031c02a81370b62341c0fb866d226104de02a8304811f023c4f7816b011f034c04741358552561a047c09d00aa15ac2d882a313d201ec4ee405580aa034c09e87530ad619c402480c709a211e42ea820304ba305c04e8389026a514c09c88cd059a034409d87e10fd6416c3bd813f274a06941c88137011d04fe287819f0a8a1a3c87d888e827b15ac3f180d30092031c101809d0277034c30541398ea607dc9f180d30b4e44d456b41378ad6142427d41358b4e33e4544412d89a20122089c29707cd044617f82ed1d7d01ee9e083710ed21fe403d83552182139c003407b87160dc43b487790ff20d54ae78391218232540a68257034a143c2f084f313ca18dc0229291219e173200bc07b123601ec1b8864d02221a3400b85b10ff20ab45b8801129de096c4e041118bc217fc98f850f29d216c45b8952502c101ee2d8809d115604441b4809d0c9a53bc03d83608223027417e410b87ae02d2044c1c509a21fc40d08199012e022486c4109a4224922083c31f21b503f6366875881f338dc2758e8681e732cc05a407f8cb614b49ba84cf0326153403f847e81df07dc10340e9818e005402840038006098a06cc003050502f60018208816f000c99940b380060e5a058c00329f502be00186848157000c31e40a5879e254c06e892a813719641874097800631d2024c0b50b6a0122047cae114c64f8c4f7407f8be64d6a03bd05705860dc43f187e10fd61d4c82d875d0ef614bc9d980f3299e0e442f485eb22720aac24d4049809201fc0088077008a30d203bcc4902c6047404e80771036291c55d837120ae212c9568b590fc61f843f5850f08d61d9c82d877b299e02b414b849b286a144c550800701fa443452c4077823a027403b87e10fd6416c3ae8c3b013a22ac99790bb00720b0c326880d0ef64eec9298371255a4b2c29794cf211e11ac14b8589044202b41fb846d28150236235849a80ff0124037807980222f42037c09d00ee) (q (ReplayFast.packedGroup 6 0x6fc81681db082100a600b8077023a20a40c8819503263d4481a901f00524c242648435205a129c2664029823a3b9c01a8029006e01cc21d9028806b005c03b8ee703223d4402b811d0326407c0ca9035031e3dd40e581631052023c009823b047e3eec80080a303f21cd401a82950dca3f0c36f90371fe617ec1ff85f90b2e171c822408f83223d4408e8193203e0c0c14f818f1eea02ec0ca903520ee40a40478fbb048a4acc0518435022e40b2047c30308ca089c1db83b90e6640b40f08435081a128c086408d802e017408e8011024a24e478f808301820cc491184c9026d01fe00b84d300fe0226267801680ff021403f8089109e01dc0428501275a397a044c077002219442808a4300960dc408281a702424bac28e87790eea1c243b08ecb20b604ac186830903724ecc03082cb05420fba033d16b2382103400f83c92532019c047408582fa005a03fc50d018e315403dc4c5002d01e61ec8e8080ef031c00b84d300fd01d604f912480ab05eca6d805480df008440391ee80cf47040c7806700de01d40dd813d1c7501d682084eb1eed01be0e1815d01f1019e03381c302ba3a2a033ce930376410a02fc17b00ab39d401ec17b0079011e2bf85fb2ab624342179227086a407480c846f203d00fe48489190a2a149201ec1c3205900960e0805f0289005e0a4801706be031c0b48089004900e624386510d8d005e0a4816b007a004400b8055017a062401f816b00061acc0c1836500aa04ec023803906da13fc0f2815900ea01bc3fb84c700cd01be1b6818300ea1ddc3fb806e80eb0d940de835c80df15841b685d9228a54ac15281a500ce0fac0d981b1010e023c0da80b080ab04ec00b803f02d6011c01c8139025a01dc081836d06ca176400186b309fa01540d2835d0eee1fdc8a294eb054a0564335856100ce131c0d981b107d6023c0558087036a417a033c14b2b72194496c405586da2664a52814d01a203748f58160802f04ec02382ad02f2062441681ef03ee4e0400b4047807e059201cc17902c600fc03a818902d6050c03d805500f2140404e80c70a72011c1b2806f010a0a94157803904ae019a01cd50329e21da43b380390ec21ddca9686f72a55019e2ec828900ce2202042d0af041a50fc12b864902b1011e0468381055a50ec023407b807e03b401f8179031205ac03d80ef02260b6c0b686530a12040c080963f066e005c12b85d700cd01ee089816b028600fc0c4817900ea03b4077836502c6031c281850900f603c403780d101ba03540b081c523d60d740a6875f0eee059c083832d2a5a04d415785e7086501be3298267210a1d4482d875d223e53ac7b34047802e07bc10685d7021d00fe063803f008e02340aa8148808f050401f80790022034c05480170d5a04ec0fb806f105a0a942ea85d3232a077a01fc011030204ec01f80470eae1d443e0905b223e061c05480170a12052405b8085020607dc2b985d503a502160a0807a808f061c0a480a9002e44d40fb80b702a100fe09d8011029200fc0698155011a011c915814e808f050403c806f025e005c0fb882d010a031a01fc03f0292011c0aac0b7018d011e0b7812f002e05040aa80c707ba018c02382a5105a01da0b7c3d303de519c00b83dd02dd03d68fe80f4822b149428c811482f707040e78e7882f300440c1416d8a1201ea089c509022505a61a48024827b3a442758e92826f40a473c81cd2059043e99681588203043c089812d02f20e0409b40bd8a12023204bc1eb206501c61c98048804b025c0128c3900e21a5a01ec07b0a1201e2012c025056e01fc0808148804b01fc15b82bd033200f400881610d620ccc11e8243074609241d08025017a068c2df85c12702005c0cd854f08fe10c42cf863302da023c0a491db02f607dc27e816900f2146409e41a3807a08f41d182bd00fe1ac40e3819b8336068c0a441c78a9e4e5423f40bd874202f2012c249048608f401e82bd002201fc01286b10a5615849c0946507da11fc9b9814f01ee38740e18f2483332c8401e409780fe052201ec03d00fe025a01ec5d70079062603781878a1201da0b6c08d02a3142408140ef8a1204da076c509021d00fe0088180807b01fc15b82bd0022005c0ac802502da00fc01e815101dd02ce0c4859480ff01fc267834b01da445c3f88341016505167cd934f1e9d03b626284cf25ce0d2c008802501ee035e06b8f1b29b63c740e08b671c35035e0df84131e3901fe26284cf25ce0d2c00880250152496c07b83ed08263c6c0df8f1c804b0094008818700fe07240a292e710ea035c0548051113902961bb80a481af0094008807f039205149738875030e07ea03fc011004a0664973807f098a134c43a88a5038e024c05280d706ee012c29388b725a21fe43b08f891265035e01280110332134c358834b1de64b9c262818701ae07fc054824d057a175406580ed10e6038c4378063204907fe00892e710ea07ee027918c81af00940cc84d300221ac41a58ef325ce037c06b84c5030e038c0fd80a9057a175406580ed25f2062481241fb802221d402788fa838f134c2628784833300940a441878022009426784d1028904861b98f60814b029411740258d62071c0fd854f004a0484261847e824303440e3835f030e066406880712aa243743e981c706be061c0cb86b121ee) (ReplayFast.packedGroup 6 0x6c16c807b08f6001400d84b905b2005402f401b800e006c00fc0ef018d006e002811b004600840c8819d066204ac00a808f01b608d42fc841500260cd408390231ce23c6480d8f9708d20a84016812500b500560a2800500d23012002c0c7003601ec044841301e200440028025002a229400f807b011214e40158033009a012c0718e75203600b40c98f9b269e037c01a404d802203c400280f70e72064c63640338056009400f800500f603c404480111e9e3d2c5f880e2805703c40088005004a21d400f80890066004c2c3800501e2022429c802b1e9d00ce984801120a208ec11f8383050a218a015d30900ba406c7718033032605247cd811f02e221bc08582ba804b0044078800501ee01ec04480d6803f004400280f101ee01ec044801501ae007645280a501250016026801d003603c4044807b000a007c01280d700aa152c0b180150a72040c015404d802a0022015ce711e964d147cb402581e200440448ed6803f001400e80550a961504044807b0036536c0b185390022389c29b89a50186009c0128858803b006c03d800501e203bc00881bd003a023c31880f90056007c71394a1009a47ba015c5790aea43dc3419544803f022407880b3204a0704739401d8112104a002c08901e22d9c002401b80f603c404481dc800b03c4044807b002a03bc004808b048a01cc0ed801b003e1044015801d000a02d4099810d20490076078808900e6007c03d80ef03b6104400e8d43048a08fc00a8009261200442a581ab00e20e7c0808335020e3ee476f90fb1fe209b4445408b802a002407880892612017403d8011022215042a59013035601cc9598365003e103404581352022043407880891e9a40ac2538148811701ec0788f4b2a7243ec810808b2035044607880892976044205ad019016a406a088c00501e202240a592b30221052e00a800901e20224081815d2031044607c8005002a002407880892612004408890191dbe3c64a9c8455289a2712088c01501fe1424088405580f603c404480ef03b601520a4d02516ce39d20a2c07b018d00a60148a4f013d0446088812d161d043607f8063021901de03b81e6822301dc088413380ee082a00bc133002d050e03b91b0819301dc064406580ca005a09fc36b002d006600c8016827b01dc0d4413b80ee296a09cc2e5002d04de03b83a4826b01dc2664131a16a005a096c07705d9039603b80e48257489400b41178bbe005a089ccef002d043e1ca8016821b01dc4e8410780ee2682081c0770e05040603b860681ff01dc2af40f9941a005a07ac07710f503c6269801681df1aa400b40ed8cea005a075c65f002d036e32e801681a71a9c00b40cf80ee2f2a066c07715c1031603b8bcc818301dc28040bd80ee20c205dc077106502de03b8bc2816301dc5fc40af80ee2fb2055c077039502a603b88c8814701dc46740a180ee29b204fc07714dd027603b8a3c812f01dc574409580ee2bb2047c677002d023603b89f0810f01dc4f9408380ee2b9a03fc077106901d603b8b5680e30d940c680af010e0a02034c069002d01ae00b824709dd00f600b823d0486036a01bc017099e06da01ac16300fd00a603b8a3b14a1003600b833b069a065c0cf8070801301dc1c44005802e01a400240078752005a002c017075201dc00b80050022002478f8029000e072c262800d0826038c8164007800e40a40148005037639e49599299003602cc015c017019a15e433d9220800f00a483b8e7902c6001401e8195077e00ac773927702ee001a015c07726ce099c1f691fd025e03aa014c017018e1aa4006854f233e40b40148b6702f500a600b80c7001a1aa42a7919f205a06fc814400d802e13140ee4009802e00240028011001a197433b867b0d521364257802920524bc40594029a9ce0fcc06280a0801b002400893b9081d002681694bb02f500160148e79000a003400491c1007900260048f9d005615140c78007812e001a015c00d000a047426c400d802e00a4006887d0022131408e93b9000a39e401e94890376103c33d80f52051003601b8009800a00440148e79023a049449c8f1f010601ac25c93b90819001603b8017005239e408e84cf000a00d40e5819502c6002481a81911ea221f40ba817f1eea3b9c21780bb005640a403a818b0da640cc387800d02a500d600b8011005239e408e8f9d024a24e40468f1f032e4fb406080f70cfa5252002c011005239e421f80051f3a049449c80831e3d001600b902d000a160c81b857f212217e4097803503223d42004c0291cf2027c0538ee71f3a06440bf887c800b005c2678029013a40b421f8e79011e15ac09f87c50f961e1c36e800503a2002403a91251dce029c91b8f9d04324e640c891b302ee033a002c017099e00a404e808f0ad604fc3e586dd0f8e1c4421f8163205a42442648e79012a119c2309125206a40cc002815f03ae054c7ba409d80ee00440148e79023a072c07b8f9d024a3c7a047c029087e004473c80351ea2020c78f8125006f06447ce40358052004408e80ff10fa4ee44b44029802e01a4014803503da3c7c08e94ba806b005c098801700d2005c08e84d905ca26ba014c017005220a49f78191031e06540c987f5206a0c84119823f0bf254341b78cc909fa0122014c017023a00a435484c5099e01cc5b3801f2052)))) (q (q (ReplayFast.packedGroup 6 0xab44e44035818e01ec01b801b028200e401a804f158100d60a08037018e01ec00d8039023a000401d8497001601dc07c80348077006c0d2804f223a01da01ccac5157a2a8c00581b9020a07a495a4037806e02145214037810a4ffa019c50914822a3a000c001053601a40198011000200dc0db8a96806f00cc0088001036e4ff2019c069006500d601a82ad070d00d61068a888067031c07780198282175c2ad80190bf2497a000c085006600040608509019900ce0638085006e00ec01a8033000200f401c850913a900f62848aca806f00f401d80350002142408b8085006e2c1a01ec001010a397a01dc035000202146454035828a00cc0008085006900e688190c2806b050458d8b110ca203fc5668893210a095c3a8875320b61ddc346939d2186178458c95f113ad00ce0a08001010a2d6a000c14105860004060803300fe051406281050cb2121c16387070ebe1ec409381292492026c25584ad014e0a7c23384270f7a13f428185208067000406080330ea252c2019c65300020304161875d0f5e031c03d80c500720414924809b090e0b1c255837903aa12b4383851d0b16049c09480a707dd000600090a30ea21d740a080c700f600cc0828fab2a5a2e12019c0c70a72428c3a987770ea2416c6508c9d10820764329939127660dc484a939d0046146c27282a103aa0fba000d0a30eb21eac3a8875d0586050427e80c70a0601ec00084a10c3a121c40686bd0047428c3a987770ea2416c0ec939127660dc423582a1071e010c1c84001818e01ec851875120b61d6c161849d004a0224011803303b2194c9d9821f0c4e178400085510b361492019c0c700f6050435e40238eb21c2c3a887af020a196425681cd0251008600880d88017178400580210baa4ac40634021810a00042f18d1a8017021400085e3001600840288b3a804300cc00080850bc6002c04c85e113ca4e0412b81ef29e22b62005c001010a178409780d3000e15fc2ea810f0c22002c011802104963f9c3448567033a064c2c2858303c63cfc0918f84806700042f18085006602540978051012d00ce00085e30bc2021404a85d52562033428280828003004401a80010bc6178405085d500664ac40724033806a00042f180a10baa034c17f857f0d0e17840878611001600847f38689006500d60a280010022001c025806906e2178c2bf85e1006a2a8c0638105037203bc0908ecb0a1e14643bc8391034a153c0069227001e187a01ac68700d20dc417f857f0bc2034c2ea861108260084019c0090acd0006000801d80d20142000c5850001002e93e840f0796172a000c0350066178400085e30162001c05180d30baa18440108023003a183c00585e90bd615fc2c18581007607d40f8803d007e01160a280c4807f0b0c327857f0946026c209875f04961f64030848d091e115a01ec0b10baa4ac410e80ae80770b0c16e8e491f521d44835875d1f4e026c0dd82d9018900d601985e3025e17844f2825704b21d4488f95cf00e900ce019825905861d4484c875d211e193c2f585e9000201642c48221006a54b41b887790ff20e441c7939105560b0c29d803b21461d4436384a509ca11c201dc11f02e6126a01ac37105861d7c36787610ea61f643fe877927c2428c05c939107220e3c0fa82ab089e115c3c0848d092214ec28f403386e2000416185e30bc200d4847876100661de45ce838f01a61754498403586e20b0c2f485eb0c9e162401d87690ece42643b087772a5a0e4489c80348077193c2f585e9000201642c4803b000e00f411795cf007e09a498f403d8c9e17ac2f4800100b2162401d821f05fe1a1c004837104ce0b0c2f185e1005a4e4401f8b9d007a034c2ea8931021100fe2878371058644b492e814d0eee1f64a988485009100f62bf8b9d170e0b64065856680770b0c16e807d21ae52aca0d87510556447c36380bf094a10cc0d7847109d212248968b7c806b0dc416187690ed61d9c84c87c90ffa1ddc85180b927220e440ab838e80671d7c3b087530ece1de426a40018bc6178400080330162044c0464033825e53bc043400b817604bc05e40018586178c2f5864f06e200cc02b80010016024440690d70ec207f43bc872b05820e3a019c5e306e20b0c2f485eb0066161484740338ec21de41c8803b071d00b616187f70ff21ff43a987610ef60b7cac0952c800b01ac002402b807a0012006c00d0009009e0648004801f003c002402581da0012011c2490009008611e8004803b090c002401b800a006c0a38119015602241f6800501b6051c08c80ab0112050c03d854500ce03cc12091ec80370014063807b00c90056111829715c9004e03e94ab21ae3334a0d8057008900160028139018d001600d806d000a0b6408d81910662067c0448015027e05040088013003a00fc08a802710ea04f477f401d802600140ce819f002a04fc0a081072041004e00d806d000a0b6408d8021002a04fc11a8013004a008c20a819d033e02240a0804706c600740138511026d007600a814100360224002806d033e0b640ce811b00460094010813f046a011c20a801306c600ac0c883310022007407a8efe8057145409b402580360b64002806d002a04fc08d8021046a06740a08525026a011a00dc007002a04fc0978005002204c40758c05023601bc15c8fce802b) (ReplayFast.packedGroup 5 0x6000800b002e264a006c1f30045002603480c7002a0fb40608063028201ec06280850012001c06084fd0a12003406780a9019a04b441040158182142405b400b803a006c0a08005010a001c007802105b2002c00c80150049006667180190189005606e86570586121c08282c70e0e1d7c3d88129024e492404d84ad014e0ff422086d7224a00bc01880fd05c1002e32b82c311ee2454051880502762404005943f27662b9400a84870fee1fe43fe822129861d4c3d9877b0aae162c85183910952038406a80ad0a3a115a010c021001e006c1618141000a02140038915014604ec0058ccd287e4ecc57281ef054a1fdc3fe821f0ea61dec12790a307224c24068889d034a06140a6832d045d008600d8005001e0084012c0c100320682010c00f003605040028021004a05146714025801e006c01080190089008632b82c3090e04140dc82c701cd006e0428005003a30ea00cc00b24c1003e0638001025e01a403c83ed00f602140a0802900120094009800f1fc6008481c85871511004e00b8000800b04bc000c007000205041698019018e14e400d80010022012c0138085000a07bc009887f055a20b4117401387024a5c0094005a7020012013c005018e000408b884e8037000400d4005803200140a080010022012c042801b018e0b4c0408027115a0dc4a1d80f91105009e28488af06e250ec07c88848037030428480a88033000461e4005909e000600880850066000406e814101a200646648145018e00b40448005036e0682002c01b01821d2c2ac8005005628740138052805b000406e814119923314034804e803300cc00080dd018200d400c8b1b005a421c0a28c9c805b000401980dd018200b49d990ad08d60b0c426875f0ec21d4c3b3877905ba0e441c781ad052e0f9c92e8b80803300d4019800101ba030403480c7006e047c00c802d27660104a964019959a2c0407780c101f2275c156882d03ee006201bc00100660374060803500d2031c03d80ef07221de43b081b7003201f484381ef2702326200cc019162d00d6019800101ba050407f4033806a050401b8085013a00cc5214037806a050417f8028806b031c044803705fe050400080c701de01ec01a803b020a00f456280390242036c2878519007d00f601d80c700f600d401b81410002010ca6e800d013e041417f8a5f00120b2408480250c0600f47ab4043806e00ec08280c700f600d407782ff02820004090850f0a32009401fc00d0a9e00f608e800900423cbc7aa8125037e38a421c8f528077031c03d8035000203445518a91009e00ec27e800c8077149406281b7154200143a5802b06ae)) (q (ReplayFast.packedGroup 2 0x32e40078cc12876000c50b400d81d20214003800f0012002c00a801710be243c0068b38802f002c5848015001e002416180172956506c666807d21ae4f842358297015a015c3a883f50eba1eec8f9908e802f003c00581f7002e1424504401780060002006c0dd02b613f40064015801603ea001c01f0005) (q (ReplayFast.packedGroup 1 0x34000800711f1000600681410002002c6628cb90012003c0428b1924c217840018113142e07dc86b80c7020a01ec29240038012002c6628b1906e2) (ReplayFast.packedGroup 0 0x4400280130016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32688 : (runProg 6 (evenMask 217) (s32688,get4 s32688 0) p32688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h93 h102 h106 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32688 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4007 u102 102),(R Z7692 u28 28),(R u1 Z3 1)⟩,⟨(R u84 Z891 84),(R Z5259 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1788,Z5646,Z1788,Z1788⟩,⟨Z2888,Z6662,Z2888,Z2888⟩⟩,⟨⟨Z268,Z4772,Z268,Z268⟩,⟨Z1118,(R (R Z5363 u102 102) u106 106),Z1118,Z1118⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R Z5736 u102 102),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3206 126),Z6850,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z496,Z4870,Z496,Z496⟩,⟨Z1355,(R (R Z5454 u102 102) u106 106),Z1355,Z1355⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5841,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3427,Z7073,Z3427,Z3427⟩⟩,⟨⟨Z692,(R Z5005 u102 102),Z692,Z692⟩,⟨(R u79 Z1585 79),(R (R Z5548 u93 93) u106 106),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u52 Z2614 52),Z6202,(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3633,Z7408,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4341,(R Z7738 u28 28),(R u65 Z31 65)⟩,⟨Z932,Z5286,Z932,Z932⟩,⟨Z1825,(R Z5667 u106 106),Z1825,Z1825⟩,⟨(R u57 Z2945 57),Z6750,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4796,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5384,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5760 u106 106),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3292 126),Z6890,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z548,(R Z4926 u102 102),Z548,Z548⟩,⟨Z1388,Z5473,Z1388,Z1388⟩,⟨(R Z2425 u15 15),Z5954,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3472,(R Z7134 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5029,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1643,(R Z5576 u93 93),Z1643,Z1643⟩,⟨(R Z2664 u116 116),Z6322,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3692,Z7453,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4553 u106 106),Z7803,(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),(R Z5316 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1893,Z5693,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6782,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4819 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5411,Z1235,Z1235⟩,⟨Z2241,(R Z5780 u106 106),Z2241,Z2241⟩,⟨Z3323,Z6932,Z3323,Z3323⟩⟩,⟨⟨(R u108 Z588 108),Z4953,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1433,Z5502,Z1433,Z1433⟩,⟨(R u108 Z2485 108),Z6026,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3524,Z7227,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z794 79),(R Z5194 u93 93),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u65 Z1692 65),(R Z5601 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2748 117),Z6422,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3780,Z7533,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z159,Z4721,Z159,Z159⟩,⟨(R Z1049 u53 53),Z5340,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1990 7),(R (R Z5715 u102 102) u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z6821,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z460,Z4846,Z460,Z460⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5432 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R Z2294 u106 106) 108),Z5805,(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3373,(R Z6993 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4984,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u126 Z1544 126),(R Z5525 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6118,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,Z7298,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z847 65),Z5221,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,Z5624,Z1734,Z1734⟩,⟨Z2825,(R Z6538 u28 28),Z2825,Z2825⟩,⟨Z3858,(R Z7596 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4083 u106 106),Z7698,(R u1 Z7 1)⟩,⟨Z899,(R Z5263 u102 102),Z899,Z899⟩,⟨Z1799,(R Z5654 u102 102),Z1799,Z1799⟩,⟨Z2914,Z6716,Z2914,Z2914⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4778,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1125,(R Z5368 u102 102),Z1125,Z1125⟩,⟨(R u57 Z2089 57),(R Z5741 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,Z6858,Z3231,Z3231⟩⟩,⟨⟨(R Z515 u15 15),Z4884,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1362 u28 28),(R Z5459 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5850,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3434,Z7083,Z3434,Z3434⟩⟩,⟨⟨(R Z702 u110 110),(R Z5010 u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5556 u93 93),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2626,Z6222,Z2626,Z2626⟩,⟨Z3644,(R Z7424 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,(R Z4393 u93 93),(R Z7743 u28 28),Z35⟩,⟨(R Z941 u20 20),Z5292,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u52 Z1834 52),Z5672,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2949 121),Z6755,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4800,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1191,Z5392,Z1191,Z1191⟩,⟨(R Z2210 u44 44),(R Z5765 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3302 126),Z6894,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4937,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1392,Z5483,Z1392,Z1392⟩,⟨Z2433,Z5970,Z2433,Z2433⟩,⟨Z3489,Z7188,Z3489,Z3489⟩⟩,⟨⟨Z771,Z5037,Z771,Z771⟩,⟨Z1652,(R Z5585 u93 93),Z1652,Z1652⟩,⟨(R u52 Z2669 52),Z6354,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3712,Z7494,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4569 u106 106),Z7824,(R u65 Z67 65)⟩,⟨(R u84 Z1013 84),Z5322,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5699,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u57 Z3020 57),Z6793,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4827 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5419 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2276 108),(R Z5787 u106 106),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3328,Z6937,Z3328,Z3328⟩⟩,⟨⟨(R u108 Z592 108),Z4959,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u84 Z1437 84),(R Z5509 u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 Z2497 108),Z6046,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3547,Z7243,Z3547,Z3547⟩⟩,⟨⟨Z803,Z5199,Z803,Z803⟩,⟨(R u65 Z1700 65),(R Z5606 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2764 117),Z6450,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3795,Z7545,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4738,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1077,Z5346,Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5722 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3058 121),Z6831,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z472,(R Z4853 u102 102),Z472,Z472⟩,⟨Z1319,Z5437,Z1319,Z1319⟩,⟨Z2308,Z5814,Z2308,Z2308⟩,⟨Z3380,Z7001,Z3380,Z3380⟩⟩,⟨⟨(R u46 Z656 46),Z4990,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1554,(R Z5531 u93 93),Z1554,Z1554⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6134,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3593,(R Z7322 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),(R Z5232 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1741,Z5629,Z1741,Z1741⟩,⟨Z2842,(R Z6566 u28 28),Z2842,Z2842⟩,⟨Z3863,Z7631,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4215 u106 106),Z7707,(R u1 Z14 1)⟩,⟨(R u84 Z904 84),(R Z5269 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1815 u67 67),(R Z5658 u102 102),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2926 u116 116),Z6732,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),Z4784,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1132 7),(R Z5373 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),(R Z5746 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3255,Z6869,Z3255,Z3255⟩⟩,⟨⟨(R u79 Z525 79),Z4891,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1366 u28 28),(R Z5464 u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2402,Z5856,Z2402,Z2402⟩,⟨Z3443,Z7111,Z3443,Z3443⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5015 u106 106),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5564 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2655,Z6262,Z2655,Z2655⟩,⟨Z3651,Z7435,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4445,(R Z7753 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),Z5302,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u108 Z1849 108),Z5679,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2955 121),Z6764,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4807,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),Z5400,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2219 108),(R Z5769 u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3306 126),Z6900,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z575,(R Z4942 u106 106),Z575,Z575⟩,⟨Z1424,Z5488,Z1424,Z1424⟩,⟨(R u79 Z2440 79),Z5986,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3501,Z7194,Z3501,Z3501⟩⟩,⟨⟨(R Z779 u15 15),Z5042,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1656,Z5589,Z1656,Z1656⟩,⟨(R u52 Z2677 52),Z6370,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3718,Z7506,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4583 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5327 u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u46 Z1933 46),Z5706,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3030 57),Z6800,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,Z4833,Z440,Z440⟩,⟨(R u121 Z1270 121),(R Z5423 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2286 108),Z5791,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3341,(R Z6961 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z620 u15 15),(R Z4967 u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1461,(R Z5514 u93 93),Z1461,Z1461⟩,⟨Z2507,(R Z6062 u28 28),Z2507,Z2507⟩,⟨Z3563,(R Z7252 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z817 1),Z5209,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R Z5610 u106 106),Z1706,Z1706⟩,⟨(R (R u117 Z2770 117) u125 125),Z6498,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3824,(R Z7568 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4742,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5352 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2041,(R Z5726 u102 102),Z2041,Z2041⟩,⟨Z3071,(R Z6839 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z483,(R Z4858 u102 102),Z483,Z483⟩,⟨Z1328,Z5442,Z1328,Z1328⟩,⟨(R (R Z2342 u110 110) u125 125),Z5820,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3386,Z7048,Z3386,Z3386⟩⟩,⟨⟨Z663,Z4995,Z663,Z663⟩,⟨Z1560,(R (R Z5536 u93 93) u102 102),Z1560,Z1560⟩,⟨(R u52 Z2576 52),Z6158,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3611,(R Z7353 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z869,Z5241,Z869,Z869⟩,⟨(R Z1761 u102 102),Z5635,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2852 117),Z6606,(R u117 Z2852 117),(R u117 Z2852 117)⟩,⟨Z3875,(R Z7643 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4275 u106 106),(R Z7733 u28 28),(R u1 Z18 1)⟩,⟨Z909,(R Z5274 u106 106),Z909,Z909⟩,⟨Z1819,(R Z5663 u106 106),Z1819,Z1819⟩,⟨(R Z2930 u116 116),Z6737,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4789 u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),(R Z5377 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z5755 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3260 u125 125),Z6886,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u79 Z538 79),Z4897,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1373,(R Z5468 u106 106),Z1373,Z1373⟩,⟨Z2413,Z5866,Z2413,Z2413⟩,⟨Z3449,(R Z7128 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5020 u106 106),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1637,(R Z5571 u93 93),Z1637,Z1637⟩,⟨(R Z2660 u116 116),Z6306,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3670,(R Z7445 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4515 u102 102) u106 106),Z7769,(R u1 Z43 1)⟩,⟨(R u84 Z998 84),Z5312,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1857,Z5684,Z1857,Z1857⟩,⟨(R u121 Z2962 121),Z6773,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4814 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1221 84),Z5406,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2224 108),(R Z5774 u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3319,Z6912,Z3319,Z3319⟩⟩,⟨⟨Z583,Z4949,Z583,Z583⟩,⟨(R u84 Z1428 84),Z5494,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2454,Z6002,Z2454,Z2454⟩,⟨Z3517,Z7209,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z785 79),Z5048,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u1 Z1663 1),Z5597,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6406,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3754,(R Z7522 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4651,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R Z5334 u93 93),Z1025,Z1025⟩,⟨(R u7 Z1981 7),(R (R Z5710 u102 102) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),Z6811,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z453,(R Z4839 u106 106),Z453,Z453⟩,⟨(R Z1282 u93 93),(R Z5428 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R Z2290 u106 106) 108),Z5797,(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3355,(R Z6982 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z626 79),(R Z4974 u93 93),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5519 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6082,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3569,Z7277,Z3569,Z3569⟩⟩,⟨⟨Z833,Z5214,Z833,Z833⟩,⟨Z1724,(R Z5615 u106 106),Z1724,Z1724⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6514,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3835,(R Z7590 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4749,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5358,Z1108,Z1108⟩,⟨Z2073,(R Z5731 u102 102),Z2073,Z2073⟩,⟨(R u126 Z3200 126),(R Z6843 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4863 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,Z5448,Z1338,Z1338⟩,⟨(R Z2347 u125 125),Z5827,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3415,Z7068,Z3415,Z3415⟩⟩,⟨⟨Z683,Z5000,Z683,Z683⟩,⟨Z1571,(R (R Z5543 u93 93) u106 106),Z1571,Z1571⟩,⟨(R Z2610 u116 116),Z6182,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3616,Z7399,Z3616,Z3616⟩⟩,⟨⟨Z884,(R Z5248 u106 106),Z884,Z884⟩,⟨Z1765,Z5640,Z1765,Z1765⟩,⟨(R (R Z2876 u87 87) u103 103),Z6634,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,⟨Z3883,Z7661,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4011 u106 106),(R Z7694 u28 28),(R u1 Z4 1)⟩,⟨(R u84 Z892 84),(R Z5260 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1790,Z5650,Z1790,Z1790⟩,⟨(R u52 Z2897 52),Z6686,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z269,(R Z4773 u102 102),Z269,Z269⟩,⟨Z1121,(R Z5365 u102 102),Z1121,Z1121⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5737 u102 102),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 Z3208 126),Z6851,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z497,Z4873,Z497,Z497⟩,⟨Z1358,(R Z5456 u102 102),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5842,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3428,Z7074,Z3428,Z3428⟩⟩,⟨⟨Z695,(R Z5006 u102 102),Z695,Z695⟩,⟨Z1586,(R (R Z5549 u93 93) u106 106),Z1586,Z1586⟩,⟨(R u52 Z2619 52),Z6206,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3635,(R Z7413 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4373 u93 93),(R Z7740 u28 28),(R u65 Z32 65)⟩,⟨Z935,Z5287,Z935,Z935⟩,⟨(R u52 Z1828 52),(R Z5669 u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z2946 57),Z6752,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4797,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5387,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,(R Z5761 u106 106),Z2189,Z2189⟩,⟨(R u126 Z3293 126),(R Z6891 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z551,(R Z4927 u106 106),Z551,Z551⟩,⟨Z1389,Z5480,Z1389,Z1389⟩,⟨Z2428,Z5958,Z2428,Z2428⟩,⟨Z3475,Z7137,Z3475,Z3475⟩⟩,⟨⟨(R u79 Z754 79),Z5030,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1649,(R Z5578 u93 93),Z1649,Z1649⟩,⟨Z2665,Z6326,Z2665,Z2665⟩,⟨Z3694,(R Z7491 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4555 u106 106),Z7809,(R u65 Z64 65)⟩,⟨(R u84 Z1007 84),(R Z5317 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1894 u53 53),Z5695,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6783 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4820 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5415,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2273 108),(R Z5781 u106 106),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3325,Z6934,Z3325,Z3325⟩⟩,⟨⟨Z589,(R Z4955 u102 102),Z589,Z589⟩,⟨(R u84 Z1434 84),Z5506,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 Z2486 108),Z6030,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3528,Z7232,Z3528,Z3528⟩⟩,⟨⟨Z796,Z5196,Z796,Z796⟩,⟨(R u65 Z1694 65),(R Z5602 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2757 117),Z6430,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3782,Z7534,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4734,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u117 Z1056 117),(R Z5341 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1992 7),(R (R Z5716 u102 102) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3055 121),Z6823,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z462,Z4848,Z462,Z462⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5433 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2295,Z5806,Z2295,Z2295⟩,⟨Z3375,(R Z6994 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z652,Z4985,Z652,Z652⟩,⟨(R u126 Z1545 126),(R Z5526 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2547 121),Z6122,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,Z7299,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),(R Z5222 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,Z5625,Z1735,Z1735⟩,⟨Z2830,(R Z6542 u28 28),Z2830,Z2830⟩,⟨Z3859,Z7597,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4205,Z7699,(R u1 Z10 1)⟩,⟨(R u84 Z901 84),(R Z5265 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1805,(R Z5655 u102 102),Z1805,Z1805⟩,⟨Z2920,Z6717,Z2920,Z2920⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4779,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1126,(R Z5370 u102 102),Z1126,Z1126⟩,⟨(R u57 Z2095 57),(R Z5742 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6860,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z4886,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1363 u28 28),(R Z5461 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5852,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3437,Z7084,Z3437,Z3437⟩⟩,⟨⟨(R Z703 u110 110),(R Z5011 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1606,(R Z5558 u93 93),Z1606,Z1606⟩,⟨Z2629,Z6230,Z2629,Z2629⟩,⟨Z3645,Z7425,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4395 u93 93),(R Z7745 u28 28),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z5295,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u52 Z1837 52),Z5674,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2951 121),Z6756,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4801,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1196,Z5394,Z1196,Z1196⟩,⟨(R Z2212 u44 44),(R Z5766 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3303 126),Z6895,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4938 u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1393,Z5485,Z1393,Z1393⟩,⟨(R u79 Z2434 79),Z5974,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3491,Z7191,Z3491,Z3491⟩⟩,⟨⟨Z774,Z5039,Z774,Z774⟩,⟨Z1653,(R Z5586 u93 93),Z1653,Z1653⟩,⟨(R u52 Z2671 52),Z6358,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3713,Z7501,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4571 u106 106),Z7826,(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),Z5324,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1925,Z5700,Z1925,Z1925⟩,⟨(R u57 Z3021 57),Z6794,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4828 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1250 57),(R (R Z5420 u93 93) u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2277 108),(R Z5788 u106 106),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3333,Z6938,Z3333,Z3333⟩⟩,⟨⟨Z593,Z4960,Z593,Z593⟩,⟨(R u84 Z1438 84),(R (R Z5510 u93 93) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2498 108),Z6050,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3548,(R Z7248 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R Z810 u72 72),Z5200,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u65 Z1701 65),(R Z5607 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6454 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3799,Z7552,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4739,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1079,Z5347,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z5723 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z6832,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z477,(R Z4854 u102 102),Z477,Z477⟩,⟨Z1320,Z5438,Z1320,Z1320⟩,⟨Z2310,Z5815,Z2310,Z2310⟩,⟨Z3382,Z7002,Z3382,Z3382⟩⟩,⟨⟨Z657,(R Z4991 u102 102),Z657,Z657⟩,⟨Z1555,(R (R (R Z5532 u93 93) u102 102) u106 106),Z1555,Z1555⟩,⟨Z2560,Z6138,Z2560,Z2560⟩,⟨Z3596,Z7337,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z856 65),(R Z5233 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,Z5630,Z1754,Z1754⟩,⟨Z2843,Z6570,Z2843,Z2843⟩,⟨Z3864,(R Z7633 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4221,Z7718,(R u1 Z15 1)⟩,⟨(R u84 Z905 84),(R Z5270 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5660 u102 102),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R Z2927 u116 116),Z6733,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4785 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R Z5374 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),(R Z5750 u102 102),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3257,Z6875,Z3257,Z3257⟩⟩,⟨⟨(R u79 Z526 79),Z4892,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1369,(R Z5465 u106 106),Z1369,Z1369⟩,⟨Z2404,Z5860,Z2404,Z2404⟩,⟨Z3445,Z7113,Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5016 u106 106),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5566 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2656,Z6294,Z2656,Z2656⟩,⟨Z3661,Z7438,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4457,(R Z7754 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z952 84),Z5305,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1851,Z5680,Z1851,Z1851⟩,⟨(R u121 Z2956 121),Z6768,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,Z4808,Z387,Z387⟩,⟨(R Z1205 u20 20),Z5401,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2220 108),(R Z5771 u106 106),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3315,Z6903,Z3315,Z3315⟩⟩,⟨⟨(R u108 Z576 108),Z4943,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1425 84),Z5491,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u79 Z2443 79),(R Z5990 u28 28),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3503,Z7203,Z3503,Z3503⟩⟩,⟨⟨(R Z780 u15 15),Z5044,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1657,Z5590,Z1657,Z1657⟩,⟨(R u52 Z2678 52),Z6374,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3719,(R Z7512 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z87,Z4601,Z87,Z87⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5328 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u46 Z1935 46),Z5707,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3031 57),Z6801,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z443,Z4835,Z443,Z443⟩,⟨(R u121 Z1271 121),(R Z5424 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2287 108),Z5793,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3351,Z6971,Z3351,Z3351⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4969 u93 93) u106 106),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5515 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6066,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7257,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z823 1),Z5210,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5611 u106 106),Z1712,Z1712⟩,⟨(R (R u117 Z2771 117) u125 125),Z6502,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3825,(R Z7578 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4745,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1103,(R Z5353 u106 106),Z1103,Z1103⟩,⟨Z2052,(R Z5727 u102 102),Z2052,Z2052⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6840 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z487,(R Z4859 u106 106),Z487,Z487⟩,⟨Z1331,(R Z5443 u102 102),Z1331,Z1331⟩,⟨(R (R Z2344 u110 110) u125 125),Z5823,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3388,Z7059,Z3388,Z3388⟩⟩,⟨⟨(R u46 Z665 46),Z4996,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1562,(R (R Z5539 u93 93) u102 102),Z1562,Z1562⟩,⟨(R (R Z2585 u54 54) u58 58),Z6166,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3613,(R Z7354 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z873,Z5244,Z873,Z873⟩,⟨(R Z1762 u106 106),Z5636,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2853 117),Z6610,(R u117 Z2853 117),(R u117 Z2853 117)⟩,⟨Z3880,(R Z7647 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4289,(R Z7734 u28 28),(R u65 Z21 65)⟩,⟨Z910,(R Z5275 u106 106),Z910,Z910⟩,⟨(R u52 Z1821 52),(R Z5664 u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u57 Z2939 57),(R Z6738 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4790,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z5379 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z5756 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3261 u125 125),Z6887,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R Z543 u67 67),Z4901,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1375,(R Z5470 u106 106),Z1375,Z1375⟩,⟨Z2415,Z5867,Z2415,Z2415⟩,⟨Z3469,(R Z7129 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5023,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1638,(R Z5572 u93 93),Z1638,Z1638⟩,⟨(R Z2661 u116 116),(R Z6310 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3689,(R Z7446 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4535 u102 102),Z7771,(R u1 Z44 1)⟩,⟨(R u84 Z999 84),(R Z5313 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z1859 108),Z5686,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2963 121),Z6774,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4815 u93 93) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,Z5407,Z1223,Z1223⟩,⟨(R u108 Z2225 108),(R Z5776 u106 106),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3320,Z6923,Z3320,Z3320⟩⟩,⟨⟨(R u108 Z585 108),Z4950,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u84 Z1429 84),Z5496,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2458 46),Z6006,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3519,Z7212,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z787 79),Z5049,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u1 Z1666 1),(R (R Z5598 u102 102) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 (R Z2690 u20 20) 52),(R Z6410 u28 28),(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,⟨Z3756,(R Z7526 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4665,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1028,(R Z5337 u93 93),Z1028,Z1028⟩,⟨(R u7 Z1984 7),(R (R Z5711 u102 102) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3045 121),Z6813,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z454,Z4841,Z454,Z454⟩,⟨Z1288,(R Z5429 u93 93),Z1288,Z1288⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5799,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3357,Z6983,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z629 79),(R Z4978 u93 93),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u126 Z1539 126),(R Z5520 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6102,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3570,Z7293,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z840 65),Z5216,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,(R Z5616 u106 106),Z1726,Z1726⟩,⟨(R u126 Z2809 126),Z6522,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3837,(R Z7591 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4750,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,Z5360,Z1112,Z1112⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5732 u102 102),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u126 Z3201 126),(R Z6845 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4865 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1339,Z5451,Z1339,Z1339⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5831,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3422,Z7070,Z3422,Z3422⟩⟩,⟨⟨Z684,Z5001,Z684,Z684⟩,⟨(R Z1574 u15 15),(R (R Z5544 u93 93) u106 106),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2611,Z6186,Z2611,Z2611⟩,⟨Z3619,Z7400,Z3619,Z3619⟩⟩,⟨⟨(R Z885 u20 20),Z5250,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1773,Z5641,Z1773,Z1773⟩,⟨Z2878,Z6642,Z2878,Z2878⟩,⟨Z3885,Z7675,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4025,(R Z7696 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),(R Z5261 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1793,Z5652,Z1793,Z1793⟩,⟨Z2912,Z6713,Z2912,Z2912⟩⟩,⟨⟨Z270,(R Z4774 u106 106),Z270,Z270⟩,⟨Z1123,(R Z5366 u102 102),Z1123,Z1123⟩,⟨Z2083,(R Z5738 u102 102),Z2083,Z2083⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6856,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z503,Z4877,Z503,Z503⟩,⟨Z1360,(R Z5457 u102 102),Z1360,Z1360⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5844,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3430,Z7075,Z3430,Z3430⟩⟩,⟨⟨(R Z700 u110 110),(R Z5007 u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u79 Z1589 79),(R (R Z5550 u93 93) u106 106),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u52 Z2620 52),Z6210,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3641,Z7416,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4379 u93 93) u102 102),(R Z7741 u28 28),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z5289,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 Z1830 52),(R Z5670 u106 106),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u57 Z2947 57),Z6753,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4798,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,Z5388,Z1182,Z1182⟩,⟨Z2202,(R Z5762 u106 106),Z2202,Z2202⟩,⟨(R u126 Z3294 126),Z6892,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z557,Z4932,Z557,Z557⟩,⟨Z1390,Z5481,Z1390,Z1390⟩,⟨Z2430,Z5962,Z2430,Z2430⟩,⟨Z3486,Z7147,Z3486,Z3486⟩⟩,⟨⟨Z758,Z5034,Z758,Z758⟩,⟨Z1650,(R Z5580 u93 93),Z1650,Z1650⟩,⟨(R u52 Z2667 52),Z6330,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3696,Z7492,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4565 u106 106),Z7818,(R u65 Z65 65)⟩,⟨(R u84 Z1008 84),Z5319,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1897 u53 53),Z5696,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3018,Z6785,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),(R Z4823 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5416,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2274 108),(R Z5782 u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3326,Z6935,Z3326,Z3326⟩⟩,⟨⟨(R u108 Z590 108),(R Z4956 u106 106),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u84 Z1435 84),Z5507,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2487 108),Z6034,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3545,Z7233,Z3545,Z3545⟩⟩,⟨⟨Z797,(R Z5197 u102 102),Z797,Z797⟩,⟨(R u65 Z1695 65),(R Z5603 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2758 117),Z6438,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3793,Z7540,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z163,Z4736,Z163,Z163⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5342 u106 106),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u7 Z1993 7),(R Z5719 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3056 121),Z6824,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z467,(R (R Z4849 u102 102) u106 106),Z467,Z467⟩,⟨Z1316,Z5434,Z1316,Z1316⟩,⟨(R u46 Z2296 46),Z5808,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3376,(R Z6995 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z653,Z4986,Z653,Z653⟩,⟨(R u126 Z1546 126),(R Z5529 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),Z6126,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,Z7300,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5224 u93 93) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1736,Z5626,Z1736,Z1736⟩,⟨Z2832,(R Z6550 u28 28),Z2832,Z2832⟩,⟨Z3860,Z7598,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4209 u102 102),Z7700,(R u1 Z12 1)⟩,⟨(R u84 Z902 84),(R Z5266 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5656 u102 102),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2924,Z6719,Z2924,Z2924⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4781,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1127,(R Z5371 u102 102),Z1127,Z1127⟩,⟨(R u57 Z2097 57),(R Z5744 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6864,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z519 u15 15),Z4888,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1364 u28 28),(R Z5462 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5854,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3439,(R Z7097 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z704 u110 110),(R Z5013 u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1614,(R Z5560 u93 93),Z1614,Z1614⟩,⟨Z2651,Z6250,Z2651,Z2651⟩,⟨Z3647,Z7428,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4399 u93 93),(R Z7749 u28 28),(R u1 Z37 1)⟩,⟨Z943,Z5298,Z943,Z943⟩,⟨Z1845,Z5675,Z1845,Z1845⟩,⟨(R u121 Z2952 121),Z6758,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4802 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,Z5395,Z1197,Z1197⟩,⟨(R Z2213 u44 44),(R Z5767 u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3304 126),Z6896,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4940,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1421,Z5486,Z1421,Z1421⟩,⟨(R u79 Z2437 79),Z5978,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3498,(R Z7192 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z775,Z5040,Z775,Z775⟩,⟨Z1654,(R Z5587 u102 102),Z1654,Z1654⟩,⟨(R u52 Z2672 52),(R Z6362 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3715,(R Z7502 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4577 u106 106),Z7831,(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5325,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1928,Z5701,Z1928,Z1928⟩,⟨(R u57 Z3022 57),Z6795,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4831,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1253 57),(R (R Z5421 u93 93) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2278 108),Z5789,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3337,Z6939,Z3337,Z3337⟩⟩,⟨⟨Z599,Z4965,Z599,Z599⟩,⟨(R u84 Z1440 84),(R (R Z5511 u93 93) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 Z2499 108),Z6054,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3550,(R Z7249 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z811,Z5206,Z811,Z811⟩,⟨(R u65 Z1703 65),(R Z5608 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6474,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3800,Z7554,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4740 u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1082,Z5349,Z1082,Z1082⟩,⟨Z2030,(R Z5724 u102 102),Z2030,Z2030⟩,⟨(R u121 Z3060 121),Z6833,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z478,(R Z4856 u102 102),Z478,Z478⟩,⟨Z1322,Z5440,Z1322,Z1322⟩,⟨Z2332,Z5817,Z2332,Z2332⟩,⟨Z3384,Z7042,Z3384,Z3384⟩⟩,⟨⟨(R u46 Z659 46),(R Z4992 u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1557,(R (R Z5534 u93 93) u102 102),Z1557,Z1557⟩,⟨(R u52 Z2563 52),Z6142,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3608,Z7347,Z3608,Z3608⟩⟩,⟨⟨Z859,(R Z5234 u93 93),Z859,Z859⟩,⟨(R (R Z1759 u102 102) u106 106),Z5632,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2848 u53 53),Z6582,(R Z2848 u53 53),(R Z2848 u53 53)⟩,⟨Z3866,Z7635,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4241,Z7720,(R u1 Z16 1)⟩,⟨(R u84 Z906 84),(R Z5271 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5661 u102 102),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2928,Z6734,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z306 7),Z4787,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5375 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),(R Z5751 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3258 u125 125),Z6884,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z529,Z4893,Z529,Z529⟩,⟨Z1370,(R Z5466 u106 106),Z1370,Z1370⟩,⟨Z2407,Z5861,Z2407,Z2407⟩,⟨Z3446,Z7121,Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5018 u106 106),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5569 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2657,Z6298,Z2657,Z2657⟩,⟨Z3663,Z7439,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4465,(R Z7760 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5310,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u108 Z1853 108),Z5681,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2957 121),(R Z6769 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4812,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),Z5403,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2222 108),(R Z5772 u106 106),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3317,Z6905,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z581 108),Z4946,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1426,Z5492,Z1426,Z1426⟩,⟨(R u79 Z2446 79),Z5994,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3505,Z7204,Z3505,Z3505⟩⟩,⟨⟨(R Z782 u15 15),Z5045,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1658,Z5591,Z1658,Z1658⟩,⟨(R u52 Z2680 52),Z6382,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3722,Z7513,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4625,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5330 u93 93) u106 106),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1937,(R (R Z5708 u102 102) u106 106),Z1937,Z1937⟩,⟨(R u57 Z3032 57),Z6803,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z450,Z4837,Z450,Z450⟩,⟨(R u121 Z1276 121),(R Z5425 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2288 108),Z5795,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3352,(R Z6972 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z623 u15 15),(R Z4971 u93 93),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5516 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2516 57),Z6070,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3566,Z7258,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z825 1),(R Z5211 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1714,(R Z5612 u106 106),Z1714,Z1714⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6506,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,⟨Z3830,(R Z7588 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4746,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5356,Z1105,Z1105⟩,⟨Z2053,(R Z5729 u102 102),Z2053,Z2053⟩,⟨(R u108 Z3107 108),(R Z6841 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z488 u106 106),(R Z4860 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1336,(R Z5444 u106 106),Z1336,Z1336⟩,⟨(R (R Z2345 u110 110) u125 125),Z5825,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3390,Z7060,Z3390,Z3390⟩⟩,⟨⟨Z679,Z4997,Z679,Z679⟩,⟨Z1564,(R (R Z5540 u93 93) u102 102),Z1564,Z1564⟩,⟨(R Z2607 u116 116),Z6174,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3614,(R Z7357 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z881,Z5246,Z881,Z881⟩,⟨(R (R Z1763 u102 102) u106 106),Z5637,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2856,Z6618,Z2856,Z2856⟩,⟨Z3881,Z7652,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4327 u102 102),(R Z7735 u28 28),(R u65 Z22 65)⟩,⟨Z915,(R Z5276 u106 106),Z915,Z915⟩,⟨Z1822,(R Z5665 u106 106),Z1822,Z1822⟩,⟨(R u57 Z2940 57),Z6740,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4793,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1145 7),(R Z5380 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2141 46),(R Z5758 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R Z3263 u125 125),Z6888,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z546,Z4902,Z546,Z546⟩,⟨Z1377,(R Z5471 u106 106),Z1377,Z1377⟩,⟨Z2418,Z5868,Z2418,Z2418⟩,⟨Z3470,(R Z7130 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5026,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1640,(R Z5574 u93 93),Z1640,Z1640⟩,⟨(R Z2662 u116 116),Z6314,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3690,(R Z7448 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4545 u102 102),Z7777,(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),Z5314,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 Z1862 108),Z5690,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6779,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4816 u93 93) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1226 84),Z5409,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2230,(R Z5777 u106 106),Z2230,Z2230⟩,⟨Z3321,Z6924,Z3321,Z3321⟩⟩,⟨⟨Z586,Z4951,Z586,Z586⟩,⟨(R u84 Z1431 84),Z5498,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2463,Z6010,Z2463,Z2463⟩,⟨Z3521,(R Z7217 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z788 79),Z5050,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u1 Z1672 1),(R Z5599 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6414,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,⟨Z3757,Z7531,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z141,Z4667,Z141,Z141⟩,⟨Z1044,(R Z5338 u93 93),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R (R Z5712 u102 102) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z6817,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z456,Z4843,Z456,Z456⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5430 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2292 u106 106) 108),Z5802,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3359,Z6987,Z3359,Z3359⟩⟩,⟨⟨Z632,(R Z4980 u102 102),Z632,Z632⟩,⟨(R u126 Z1541 126),(R (R Z5521 u93 93) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z6110,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z7295,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),Z5219,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1729,Z5619,Z1729,Z1729⟩,⟨(R u126 Z2813 126),Z6530,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3841,(R Z7592 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z247,Z4768,Z247,Z247⟩,⟨Z1114,Z5361,Z1114,Z1114⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z5733 u102 102),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3203 126),Z6848,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4866 u106 106),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1340,Z5452,Z1340,Z1340⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5835,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3424,Z7071,Z3424,Z3424⟩⟩,⟨⟨Z686,(R (R Z5002 u102 102) u106 106),Z686,Z686⟩,⟨(R Z1578 u15 15),(R (R Z5545 u93 93) u106 106),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R Z2612 u116 116),Z6190,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3620,Z7402,Z3620,Z3620⟩⟩,⟨⟨(R Z887 u20 20),Z5257,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1782,Z5642,Z1782,Z1782⟩,⟨(R u52 Z2884 52),Z6650,(R u52 Z2884 52),(R u52 Z2884 52)⟩,⟨Z3886,Z7679,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4079 u102 102),Z7697,(R u1 Z6 1)⟩,⟨Z897,(R Z5262 u102 102),Z897,Z897⟩,⟨Z1794,(R (R Z5653 u102 102) u106 106),Z1794,Z1794⟩,⟨Z2913,Z6715,Z2913,Z2913⟩⟩,⟨⟨Z290,Z4775,Z290,Z290⟩,⟨Z1124,(R Z5367 u102 102),Z1124,Z1124⟩,⟨(R u57 Z2086 57),(R Z5740 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3211,Z6857,Z3211,Z3211⟩⟩,⟨⟨(R Z514 u15 15),Z4883,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1361,(R Z5458 u102 102),Z1361,Z1361⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5846,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3433,Z7077,Z3433,Z3433⟩⟩,⟨⟨(R Z701 u110 110),(R Z5009 u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u79 Z1598 79),(R Z5553 u93 93),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u52 Z2623 52),Z6214,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3642,Z7423,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4383 u93 93) u106 106),(R Z7742 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z940 u20 20),Z5290,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1831,(R Z5671 u106 106),Z1831,Z1831⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6754 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4799 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1184,Z5391,Z1184,Z1184⟩,⟨Z2207,(R Z5763 u106 106),Z2207,Z2207⟩,⟨(R u126 Z3301 126),Z6893,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4935,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1391,Z5482,Z1391,Z1391⟩,⟨(R u79 Z2431 79),Z5966,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3488,Z7158,Z3488,Z3488⟩⟩,⟨⟨Z770,Z5036,Z770,Z770⟩,⟨Z1651,(R Z5584 u93 93),Z1651,Z1651⟩,⟨(R u52 Z2668 52),Z6346,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3708,Z7493,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4567 u106 106),Z7820,(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),Z5321,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u117 Z1914 117),Z5697,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3019 57),Z6788,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4825 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),Z5417,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2275 108),(R Z5786 u106 106),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3327,(R Z6936 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u108 Z591 108),Z4958,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1436,Z5508,Z1436,Z1436⟩,⟨Z2488,Z6042,Z2488,Z2488⟩,⟨Z3546,Z7242,Z3546,Z3546⟩⟩,⟨⟨Z800,(R Z5198 u106 106),Z800,Z800⟩,⟨(R u65 Z1698 65),(R Z5605 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2761 117),Z6446,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3794,Z7541,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4737 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1076,Z5345,Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5720 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3057 121),Z6830,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z469,(R Z4851 u102 102),Z469,Z469⟩,⟨Z1317,Z5436,Z1317,Z1317⟩,⟨(R u46 Z2299 46),Z5810,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3378,(R Z6996 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z654,Z4989,Z654,Z654⟩,⟨Z1553,(R Z5530 u93 93),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6130 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3591,Z7314,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),(R Z5229 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1738,Z5627,Z1738,Z1738⟩,⟨Z2833,(R Z6558 u28 28),Z2833,Z2833⟩,⟨Z3861,Z7615,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4211 u102 102),Z7706,(R u1 Z13 1)⟩,⟨(R u84 Z903 84),(R Z5267 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5657 u102 102),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2925 u116 116),Z6720,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4783,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1128,(R Z5372 u102 102),Z1128,Z1128⟩,⟨(R u57 Z2099 57),(R Z5745 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6868,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4889,Z522,Z522⟩,⟨(R Z1365 u28 28),(R Z5463 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,Z5855,Z2401,Z2401⟩,⟨Z3441,Z7107,Z3441,Z3441⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5014 u106 106),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5563 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2652,(R Z6254 u28 28),Z2652,Z2652⟩,⟨Z3649,(R Z7434 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4431 u106 106),(R Z7751 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z5301,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1846 108),Z5677,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2953 121),Z6759,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4803 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1202,Z5398,Z1202,Z1202⟩,⟨(R u108 Z2217 108),(R Z5768 u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z3305 126),Z6898,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z574,(R Z4941 u102 102),Z574,Z574⟩,⟨(R u84 Z1422 84),Z5487,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2439,Z5982,Z2439,Z2439⟩,⟨Z3500,Z7193,Z3500,Z3500⟩⟩,⟨⟨Z777,Z5041,Z777,Z777⟩,⟨Z1655,(R Z5588 u106 106),Z1655,Z1655⟩,⟨(R u52 Z2674 52),Z6366,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3716,Z7503,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4579 u106 106),Z7834,(R u65 Z70 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5326,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1931,Z5705,Z1931,Z1931⟩,⟨(R u57 Z3029 57),Z6798,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,Z4832,Z436,Z436⟩,⟨(R u121 Z1265 121),(R Z5422 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2285 108),Z5790,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3339,(R Z6949 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z609,(R Z4966 u93 93),Z609,Z609⟩,⟨Z1443,(R Z5512 u93 93),Z1443,Z1443⟩,⟨(R Z2504 u110 110),Z6058,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3551,(R Z7250 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u1 Z814 1),(R Z5208 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5609 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6494 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3823,Z7558,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4741 u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1088,Z5351,Z1088,Z1088⟩,⟨Z2035,(R Z5725 u102 102),Z2035,Z2035⟩,⟨Z3069,Z6834,Z3069,Z3069⟩⟩,⟨⟨Z480,(R Z4857 u102 102),Z480,Z480⟩,⟨Z1326,Z5441,Z1326,Z1326⟩,⟨Z2336,Z5818,Z2336,Z2336⟩,⟨Z3385,(R Z7043 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u46 Z661 46),Z4994,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1558,(R (R Z5535 u93 93) u102 102),Z1558,Z1558⟩,⟨(R u52 Z2564 52),Z6150,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3610,Z7348,Z3610,Z3610⟩⟩,⟨⟨Z864,(R Z5236 u102 102),Z864,Z864⟩,⟨(R (R Z1760 u102 102) u106 106),Z5633,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2850,Z6602,Z2850,Z2850⟩,⟨Z3868,Z7638,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4271 u102 102),Z7724,(R u1 Z17 1)⟩,⟨Z908,(R Z5272 u106 106),Z908,Z908⟩,⟨Z1818,(R Z5662 u102 102),Z1818,Z1818⟩,⟨(R Z2929 u116 116),Z6736,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4788 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z5376 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),(R Z5752 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3259 u125 125),Z6885,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u79 Z531 79),Z4895,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1372,(R Z5467 u106 106),Z1372,Z1372⟩,⟨Z2412,Z5862,Z2412,Z2412⟩,⟨Z3447,Z7123,Z3447,Z3447⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5019 u106 106),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1634,(R Z5570 u93 93),Z1634,Z1634⟩,⟨Z2658,Z6302,Z2658,Z2658⟩,⟨Z3665,(R Z7444 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4491,(R Z7762 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),Z5311,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z1855 108),Z5682,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2961 121),Z6771,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4813 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),Z5405,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2223 108),(R Z5773 u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3318,Z6906,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z582 108),Z4947,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1427,Z5493,Z1427,Z1427⟩,⟨(R Z2448 u103 103),Z5998,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3506,Z7206,Z3506,Z3506⟩⟩,⟨⟨(R Z783 u15 15),Z5046,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1659,Z5592,Z1659,Z1659⟩,⟨(R u52 Z2683 52),Z6398,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3752,Z7517,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4649,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5332 u93 93),Z1023,Z1023⟩,⟨(R u46 Z1939 46),(R (R Z5709 u102 102) u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3033 57),(R Z6808 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z452,(R Z4838 u102 102),Z452,Z452⟩,⟨(R u121 Z1277 121),(R Z5426 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R Z2289 u106 106) 108),Z5796,(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3353,Z6973,Z3353,Z3353⟩⟩,⟨⟨(R Z625 u15 15),(R Z4973 u93 93),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5518 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),Z6074,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3568,Z7260,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z827 1),(R Z5212 u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1723,(R Z5614 u106 106),Z1723,Z1723⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6510,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3833,(R Z7589 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4748,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,Z5357,Z1107,Z1107⟩,⟨Z2055,(R Z5730 u102 102),Z2055,Z2055⟩,⟨(R Z3119 u116 116),(R Z6842 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z489 u106 106),(R Z4862 u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1337,Z5446,Z1337,Z1337⟩,⟨(R (R Z2346 u110 110) u125 125),Z5826,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3413,Z7061,Z3413,Z3413⟩⟩,⟨⟨Z680,Z4999,Z680,Z680⟩,⟨Z1566,(R (R Z5541 u93 93) u102 102),Z1566,Z1566⟩,⟨(R Z2608 u116 116),Z6178,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3615,Z7372,Z3615,Z3615⟩⟩,⟨⟨Z882,(R Z5247 u102 102),Z882,Z882⟩,⟨(R (R Z1764 u102 102) u106 106),Z5638,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2862 117),Z6626,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3882,Z7655,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4331 u106 106),(R Z7736 u28 28),(R u65 Z23 65)⟩,⟨Z917,Z5277,Z917,Z917⟩,⟨(R u52 Z1824 52),(R Z5666 u106 106),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u57 Z2941 57),Z6743,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4794,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5381 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2154 46),(R Z5759 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3291 126),Z6889,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z547,Z4921,Z547,Z547⟩,⟨Z1379,(R Z5472 u106 106),Z1379,Z1379⟩,⟨(R Z2423 u15 15),Z5872,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3471,(R Z7132 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5027,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1641,(R Z5575 u93 93),Z1641,Z1641⟩,⟨(R Z2663 u116 116),Z6318,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3691,(R Z7450 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4547 u102 102),Z7798,(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),Z5315,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1867 u116 116),Z5692,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6781,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4818 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5410,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2235,(R Z5778 u106 106),Z2235,Z2235⟩,⟨Z3322,Z6925,Z3322,Z3322⟩⟩,⟨⟨(R u108 Z587 108),(R Z4952 u93 93),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1432,Z5500,Z1432,Z1432⟩,⟨(R u46 Z2469 46),Z6018,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3522,Z7220,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z790 79),Z5056,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u65 Z1689 65),(R Z5600 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2746 117),Z6418,(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3763,Z7532,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z156,Z4673,Z156,Z156⟩,⟨(R Z1046 u53 53),(R Z5339 u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1987 7),(R (R Z5714 u102 102) u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3047 121),Z6818,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z459,Z4844,Z459,Z459⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5431,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2293 108),Z5804,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3372,(R Z6992 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z638 79),(R Z4981 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u126 Z1542 126),(R (R Z5522 u93 93) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z6114,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,Z7296,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),Z5220,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1730,Z5623,Z1730,Z1730⟩,⟨(R u126 Z2816 126),(R Z6534 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3854,(R Z7594 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z267,Z4769,Z267,Z267⟩,⟨Z1116,Z5362,Z1116,Z1116⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z5735 u102 102),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u126 Z3204 126),Z6849,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,(R Z4867 u106 106),Z493,Z493⟩,⟨Z1341,Z5453,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5836,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3425,(R Z7072 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z689,(R Z5004 u102 102),Z689,Z689⟩,⟨(R Z1579 u15 15),(R (R Z5546 u93 93) u106 106),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2613,(R Z6194 u28 28),Z2613,Z2613⟩,⟨Z3632,Z7405,Z3632,Z3632⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5258 u102 102) u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1787,Z5644,Z1787,Z1787⟩,⟨(R u52 Z2885 52),Z6654,(R u52 Z2885 52),(R u52 Z2885 52)⟩,⟨Z4003,(R Z7688 u28 28),Z4003,Z4003⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32688 ok32688)
