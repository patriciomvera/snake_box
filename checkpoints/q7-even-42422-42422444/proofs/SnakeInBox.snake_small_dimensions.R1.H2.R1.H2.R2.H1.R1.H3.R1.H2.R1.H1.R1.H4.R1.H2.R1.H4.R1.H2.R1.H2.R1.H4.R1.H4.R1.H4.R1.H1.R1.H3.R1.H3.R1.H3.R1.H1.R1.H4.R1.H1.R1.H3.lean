import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s31992 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131953878056971) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 134704670638088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839556) (lf 891813885987192840) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 132507192058031) (lf 8781541981979301953572) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42334217805837) (lf 116558702215196) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 1130493677161185312) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 7231871351402665394188) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 7969903268128231079992) (lf 3162371) (lf 3162371))) (node (node (lf 12147925139) (lf 102266795671606) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 1103500668310323256) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043093) (lf 8191327227616722354196) (lf 136903762043093) (lf 136903762043093)) (lf 3375405)) (node (node (lf 103914386137229) (lf 128656551526476) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029098) (lf 90162369576968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15772442787) (lf 8191327230915257237530) (lf 15772442787) (lf 15772442787)) (lf 3424613))) (node (node (node (lf 1597573) (lf 963886877550231636) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1130512367516958732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 972886377069330440) (lf 48933166964805) (lf 48933166964805)) (node (lf 679987) (lf 8191183122324250886182) (lf 679987) (lf 679987))) (node (node (lf 139275) (lf 981879282807144492) (lf 139275) (lf 139275)) (node (lf 8707709976289488486540) (lf 1130500274499485732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916739) (lf 7231952416195958210572) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 8191264204709729747014) (lf 3178765) (lf 3178765))) (node (node (lf 10256777044238822162438) (lf 1053944574500208698) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 103916265447589) (lf 1103500669115629636) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610245066955) (lf 828753594659684374) (lf 122610245066955) (lf 122610245066955)) (lf 3440955)) (node (node (lf 6375596055) (lf 1080989269256601686) (lf 6375596055) (lf 6375596055)) (node (lf 11732412989545260630046) (lf 972862187813158920) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504007367) (lf 7969786161343779700768) (lf 15504007367) (lf 15504007367)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 14630469643) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 1130534358286712852) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 7305577262904345001996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 7969903260431649685546) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 8634112148975479734316) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 1103489671985922086) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237829) (lf 7305604288900155785236) (lf 121510599237829) (lf 121510599237829)) (lf 3211543)) (node (node (lf 85231410240267290920763402) (lf 1080992565912485946) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505339063) (lf 1103512765085892696) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832803997) (lf 972881979022753814) (lf 14832803997) (lf 14832803997)) (lf 3195211)) (node (node (lf 1319057) (lf 16107995236) (lf 1319057) (lf 1319057)) (node (lf 1597507) (lf 855774093314916360) (lf 1597507) (lf 1597507)) (node (lf 16644882660) (lf 7231871364596804927524) (lf 16644882660) (lf 16644882660)) (lf 131951864545291))) (node (node (node (lf 581639) (lf 2031755) (lf 581639) (lf 581639)) (node (lf 8633913991695816810634) (lf 138004682096662) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 182524098150412) (lf 7453178237092054122508) (lf 182524098150412) (lf 182524098150412)) (node (lf 16712130745) (lf 8781541988576371720240) (lf 16712130745) (lf 16712130745))) (node (node (lf 1543675923) (lf 1117009267900710964) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 1130525563669954602) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 7305658332095684329492) (lf 122610110881991) (lf 122610110881991)) (lf 3211553)) (node (node (lf 18143888236557) (lf 136355146186824) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 999876089398525960) (lf 16711622839) (lf 16711622839)) (node (lf 1810649) (lf 7969732114849716273178) (lf 1810649) (lf 1810649)) (lf 3211609)) (node (node (lf 1351717) (lf 137999446966280) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1071947978161569800) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726093) (lf 8191147092427720228900) (lf 15906726093) (lf 15906726093)) (lf 1053941275965161483)))) (node (node (node (node (lf 548871) (lf 112159246352456) (lf 548871) (lf 548871)) (node (lf 3691372583) (lf 138004682096648) (lf 3691372583) (lf 3691372583)) (node (lf 56630687899719) (lf 1071957873766367240) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957436268718) (lf 6494019617145101828134) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 81000834017453136398098442) (lf 125354795368476) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915460059277) (lf 1130504672277626912) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 8191102043237306908684) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 7305793463174249873470) (lf 3227907) (lf 3227907))) (node (node (lf 12147990677) (lf 8633995060882726027318) (lf 12147990677) (lf 12147990677)) (node (lf 12550824099) (lf 1103512762938409016) (lf 12550824099) (lf 12550824099)) (node (lf 16711885015) (lf 747685501624123414) (lf 16711885015) (lf 16711885015)) (lf 3522861)) (node (node (lf 8117414157133615939724) (lf 1117012568583127124) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227823600260169882) (lf 104457765568520) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1603336999258325028) (lf 7231862355198526914592) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359079))) (node (node (node (lf 1204363) (lf 131955623100427) (lf 1204363) (lf 1204363)) (node (lf 3825606695) (lf 137998641578004) (lf 3825606695) (lf 3825606695)) (node (lf 1477229061188665412) (lf 999917870841004040) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2007267) (lf 7969876236634862157862) (lf 2007267) (lf 2007267))) (node (node (lf 253963) (lf 1080980470344876076) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 1103489671851704356) (lf 3288719403) (lf 3288719403)) (node (lf 14430134419) (lf 7305766414088694906892) (lf 14430134419) (lf 14430134419)) (node (lf 3293453) (lf 8191327257303536304202) (lf 3293453) (lf 3293453))) (node (node (lf 14563942549) (lf 112162668904506) (lf 14563942549) (lf 14563942549)) (node (lf 9002857885867424759972) (lf 1103512763743715396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956933029675210) (lf 999890383049900054) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309887)) (node (node (lf 14966595743) (lf 16107880534) (lf 14966595743) (lf 14966595743)) (node (lf 105015844192430) (lf 792721498568917000) (lf 105015844192430) (lf 105015844192430)) (node (lf 16577781959) (lf 8191183119025716002848) (lf 16577781959) (lf 16577781959)) (lf 3252619))) (node (node (node (lf 4630683653) (lf 136354877988966) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 137999849668630) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314784459) (lf 8781316788803793485836) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007253) (lf 7305739412282139934768) (lf 2007253) (lf 2007253))) (node (node (lf 2214731789) (lf 136355549380652) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 1130514568285077542) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406036) (lf 6125039689778361270292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326231)) (node (node (lf 102815008792731) (lf 136353132675144) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925158) (lf 76967290437640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1576312102422429726) (lf 909835981346619414) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3375437)) (node (node (lf 2886000675) (lf 16644882534) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 972867685371379720) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 8781397866791225835556) (lf 61030076604459) (lf 61030076604459)) (lf 918828887084204043))) (node (node (node (lf 4899086345) (lf 94568469331996) (lf 4899086345) (lf 4899086345)) (node (lf 26941055131685) (lf 1130496975293464602) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980237) (lf 6125039685380314759180) (lf 13758980237) (lf 13758980237)) (node (lf 2056411) (lf 7231979461982978293816) (lf 2056411) (lf 2056411))) (node (node (lf 12013707411) (lf 1117010367412355124) (lf 12013707411) (lf 12013707411)) (node (lf 1080961229026328720) (lf 1130507971886301232) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061571270) (lf 7305703368091958116372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3227943)) (node (node (lf 1279039888305635340) (lf 1117009269511323724) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576050203) (lf 738671705165299720) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 7453250302382673575962) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 55528894341157) (lf 138000118136840) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 909820588183601160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175177901) (lf 7305739405685070168100) (lf 16175177901) (lf 16175177901)) (lf 954863182198259723)))) (node (node (node (node (lf 286739) (lf 16644104264) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1130488178260787212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 972881979022753800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175194289) (lf 7453277330577507614758) (lf 16175194289) (lf 16175194289))) (node (node (lf 112710479126669) (lf 16107405340) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577765) (lf 1103490771094913056) (lf 130304007577765) (lf 130304007577765)) (node (lf 1974417) (lf 7453250294686092181516) (lf 1974417) (lf 1974417)) (node (lf 3293443) (lf 8191246185913173721150) (lf 3293443) (lf 3293443))) (node (node (lf 14295670933) (lf 1117012566569861174) (lf 14295670933) (lf 14295670933)) (node (lf 1387139475112869924) (lf 1130514569895690302) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 2040025) (lf 972865486348091414) (lf 2040025) (lf 2040025)) (lf 3473717)) (node (node (lf 2214846491) (lf 1117019165652992084) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 118753161560072) (lf 12685058221) (lf 12685058221)) (node (lf 125909316706469) (lf 6789149504627947126816) (lf 125909316706469) (lf 125909316706469)) (lf 3441003))) (node (node (node (lf 1597587) (lf 981902375571374166) (lf 1597587) (lf 1597587)) (node (lf 3288637449) (lf 1130494775867523092) (lf 3288637449) (lf 3288637449)) (node (lf 50033081294923) (lf 5903624713299868942348) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023651) (lf 8191327237512327004198) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 8412679162496524402732) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 1130514568150859812) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 7969903243938975268876) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 14496825492) (lf 117660227125306) (lf 14496825492) (lf 14496825492)) (node (lf 9002857885867424645268) (lf 1130522267014070342) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810651) (lf 972874282441244694) (lf 1810651) (lf 1810651)) (lf 3162439)) (node (node (lf 999903581619609754) (lf 126458467762266) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 860289795624386718) (lf 891800691847462920) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143297191) (lf 7969876233336327274528) (lf 131407143297191) (lf 131407143297191)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 136355146457194) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 138001057775638) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053962173263995018) (lf 882782497342144524) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7986667575) (lf 7231979457584931782704) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288604689) (lf 1116992775226048564) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 1130525563401519142) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 8191075026037589147668) (lf 1761367) (lf 1761367)) (lf 3277083)) (node (node (lf 120409073868947) (lf 14362001480) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974220161190) (lf 747674506507681800) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967070879) (lf 6051252716781923729434) (lf 14967070879) (lf 14967070879)) (lf 3539277)) (node (node (lf 12013838499) (lf 134699569741832) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 792724797103849480) (lf 13624729795) (lf 13624729795)) (node (lf 129207851638955) (lf 7453250307880231714852) (lf 129207851638955) (lf 129207851638955)) (lf 1026915282100977708))) (node (node (node (lf 221195) (lf 1116992773615435804) (lf 221195) (lf 221195)) (node (lf 11068262641749675245580) (lf 1130511268944838682) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14832738501) (lf 7969714092754625363980) (lf 14832738501) (lf 14832738501)) (node (lf 2056381) (lf 7305793459875714990136) (lf 2056381) (lf 2056381))) (node (node (lf 945853788618653843) (lf 1117018063993864244) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 3691421747) (lf 1130514568956166192) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621101254) (lf 7231979442191768993812) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3457321)) (node (node (lf 88521223397517) (lf 117661435084876) (lf 88521223397517) (lf 88521223397517)) (node (lf 105016045559979) (lf 855765297221763080) (lf 105016045559979) (lf 105016045559979)) (node (lf 15504023779) (lf 7305739400187512029210) (lf 15504023779) (lf 15504023779)) (lf 3539291)) (node (node (lf 99517413499013) (lf 138001057775624) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 882802288551657480) (lf 125908377247941) (lf 125908377247941)) (node (lf 8855504637150434525356) (lf 7969849213937586257956) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 12214255627)))) (node (node (node (node (lf 1106053) (lf 1026932871938015243) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 1130496974353940492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 126457193447558) (lf 972885277557686280) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177905) (lf 7231952430489609371686) (lf 16175177905) (lf 16175177905))) (node (node (lf 7526974222789667537028) (lf 98967589650476) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739076749) (lf 1130525562998865952) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 7305703363693911605260) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 7969885260326791331908) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283269) (lf 1117021362663014454) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387139475112755220) (lf 1103490773510832196) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1558297154224275482) (lf 882795691481792534) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408183)) (node (node (lf 2080595991) (lf 16107864148) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 828746997589819400) (lf 1564735) (lf 1564735)) (node (lf 9003074083391570215076) (lf 7305676353091263610912) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244399))) (node (node (node (lf 872488965) (lf 136353804247126) (lf 872488965) (lf 872488965)) (node (lf 1333096278577676296) (lf 1130507970007253012) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 58829979623499) (lf 6493920523659648335884) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056403) (lf 7453277332776530870314) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 8634058105779951190060) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 1130500274633703462) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 999880487445118996) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178773)) (node (node (lf 1269787) (lf 125356808634426) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855654) (lf 1103500669518282826) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810645) (lf 891813885987192854) (lf 1810645) (lf 1810645)) (lf 3342663)) (node (node (lf 10805829789) (lf 16644784218) (lf 10805829789) (lf 10805829789)) (node (lf 516129) (lf 747687700647411720) (lf 516129) (lf 516129)) (node (lf 16711999717) (lf 8781541979780278698016) (lf 16711999717) (lf 16711999717)) (lf 918820094950866972))) (node (node (node (lf 1105927) (lf 1966091) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 138001997414422) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 6272586616372495335436) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781975) (lf 8191237171017337569328) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879587985) (lf 131953475518516) (lf 11879587985) (lf 11879587985)) (node (lf 401455) (lf 1130511270018580522) (lf 401455) (lf 401455)) (node (lf 47834326425623) (lf 7305649324896429572116) (lf 47834326425623) (lf 47834326425623)) (lf 3473693)) (node (node (lf 8043618171440365453450) (lf 1053967664244621384) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 466999) (lf 882782497342062600) (lf 466999) (lf 466999)) (node (lf 1827037) (lf 7969714100451206758426) (lf 1827037) (lf 1827037)) (lf 3473749)) (node (node (lf 15235080355) (lf 16441851912) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 891803990382395400) (lf 15235375299) (lf 15235375299)) (node (lf 9224435015574619766954) (lf 7231916400593078714404) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 11543085067))) (node (node (node (lf 1269899) (lf 981870486714122268) (lf 1269899) (lf 1269899)) (node (lf 1351106279510409228) (lf 1103500666297057306) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15906480269) (lf 7305649320498383061004) (lf 15906480269) (lf 15906480269)) (node (lf 1941725) (lf 7453376419664914595896) (lf 1941725) (lf 1941725))) (node (node (lf 10182836931262867980292) (lf 128654940913716) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959873587) (lf 1130534360165761072) (lf 3959873587) (lf 3959873587)) (node (lf 1549287205854937160) (lf 8191237155624174780436) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3244331)) (node (node (lf 103914386186381) (lf 1117018065604477004) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399583387) (lf 999880487445102600) (lf 103916399583387) (lf 103916399583387)) (node (lf 15772475619) (lf 7969849208440028119066) (lf 15772475619) (lf 15772475619)) (lf 3342687)) (node (node (lf 810742502000967812) (lf 134703462531080) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1026937276964839618) (lf 999895880608120840) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1648378493627121710) (lf 8781532974780047196196) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 963872583899070522))))) (node (node (node (node (node (lf 155653) (lf 12483354682) (lf 155653) (lf 155653)) (node (lf 1026919682631049348) (lf 138003205521416) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1630279) (lf 909828284765110280) (lf 1630279) (lf 1630279)) (node (lf 131407411994799) (lf 7969903257133114802212) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 80999653353768227677749252) (lf 1117010365801742364) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 1130494776672829472) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 7305658327697637818380) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 8191264197013148352568) (lf 3187075) (lf 3187075))) (node (node (lf 14295408787) (lf 136351656247350) (lf 14295408787) (lf 14295408787)) (node (lf 12550856883) (lf 1130522266074546232) (lf 12550856883) (lf 12550856883)) (node (lf 14564384981) (lf 855768595756695574) (lf 14564384981) (lf 14564384981)) (lf 3440941)) (node (node (lf 6936696433977169445004) (lf 16644669516) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150620029082) (lf 91262015422472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 6125057710773940551712) (lf 1876069) (lf 1876069)) (lf 3457381))) (node (node (node (lf 1204359) (lf 981901276059746388) (lf 1204359) (lf 1204359)) (node (lf 3288653861) (lf 1130514566540247052) (lf 3288653861) (lf 3288653861)) (node (lf 40136939708425) (lf 999907975236206600) (lf 40136939708425) (lf 40136939708425)) (node (lf 1666396739890462770) (lf 8781478932684030279718) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253969) (lf 136350985158700) (lf 253969) (lf 253969)) (node (lf 8707709974640019669132) (lf 1103483074781839396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 7305739392490930634764) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 8781560015069509140550) (lf 3195149) (lf 3195149))) (node (node (lf 10256777044239291965446) (lf 131953878171706) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103916265447573) (lf 1130522266879852612) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610245066907) (lf 882796790993436694) (lf 122610245066907) (lf 122610245066907)) (lf 3473723)) (node (node (lf 6375858207) (lf 125358687682646) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309487) (lf 738678302235164680) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007335) (lf 7010591498306157215776) (lf 15504007335) (lf 15504007335)) (lf 3359091))) (node (node (node (lf 2483134469) (lf 14630871130) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 137999044263958) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385855918090) (lf 7453151215494289850380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9224480056518695862450) (lf 8191327239711350259754) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 783713206245867654) (lf 126455380754476) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 16040468655) (lf 1130511269750145062) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 7969687075554907602964) (lf 119311307415701) (lf 119311307415701)) (lf 3227927)) (node (node (lf 85232590831888008332066826) (lf 128655343566906) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802102669479) (lf 1130534362850115672) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832738461) (lf 999903577189629974) (lf 14832738461) (lf 14832738461)) (lf 3260747)) (node (node (lf 1335331) (lf 16644866148) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 882795691481792520) (lf 4765294659) (lf 4765294659)) (node (lf 16644964582) (lf 7305658340891777351716) (lf 16644964582) (lf 16644964582)) (lf 136349911932956))) (node (node (node (lf 1368199) (lf 6862963500321660567580) (lf 1368199) (lf 1368199)) (node (lf 8633913990596238000266) (lf 1130491477735243802) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980293) (lf 7969687071156861091852) (lf 13758980293) (lf 13758980293)) (node (lf 16711884985) (lf 7969903263730184568880) (lf 16711884985) (lf 16711884985))) (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409680) (lf 1130534359763107882) (lf 97318457409680) (lf 97318457409680)) (node (lf 135804250415303) (lf 7969741118750436147220) (lf 135804250415303) (lf 135804250415303)) (lf 3244321)) (node (node (lf 15944730714125) (lf 15704342600) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 81365337014280) (lf 16711622837) (lf 16711622837)) (node (lf 1810593) (lf 6789149501329412243482) (lf 1810593) (lf 1810593)) (lf 3227993)) (node (node (lf 3557138469) (lf 137999715434504) (lf 3557138469) (lf 3557138469)) (node (lf 55530505183301) (lf 792726996127137800) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906726061) (lf 8781442902787499622436) (lf 15906726061) (lf 15906726061)) (lf 131953475354635)))) (node (node (node (node (lf 155659) (lf 125353386082376) (lf 155659) (lf 155659)) (node (lf 6912663591) (lf 1103463281961631756) (lf 6912663591) (lf 6912663591)) (node (lf 98530627489893313900199942) (lf 882809985133166600) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957436235950) (lf 6789167522324991524902) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 81000834017453136196747268) (lf 126454307012636) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739125901) (lf 1130507970812559392) (lf 130303739125901) (lf 130303739125901)) (node (lf 1974477) (lf 7010528436916257636364) (lf 1974477) (lf 1974477)) (node (lf 3252619) (lf 7969876249829001691198) (lf 3252619) (lf 3252619))) (node (node (lf 14295474325) (lf 112162400469046) (lf 14295474325) (lf 14295474325)) (node (lf 12550824083) (lf 1130534360702631992) (lf 12550824083) (lf 12550824083)) (node (lf 16711885013) (lf 792721498568917014) (lf 16711885013) (lf 16711885013)) (lf 3375413)) (node (node (lf 8117414155484147122316) (lf 119860995244116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107381) (lf 107756703105032) (lf 12685107381) (lf 12685107381)) (node (lf 1603336999258325028) (lf 7305649331493499338784) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408231))) (node (node (node (lf 1335435) (lf 136353670029396) (lf 1335435) (lf 1335435)) (node (lf 3288653833) (lf 1130488178797658132) (lf 3288653833) (lf 3288653833)) (node (lf 1477220814650114056) (lf 1071975465952673800) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2007251) (lf 8191237165519779430438) (lf 2007251) (lf 2007251))) (node (node (lf 647199) (lf 1117009267363840044) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1130511269615927332) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 7969849200743446724620) (lf 14698569923) (lf 14698569923)) (node (lf 3326221) (lf 8781623067663315697738) (lf 3326221) (lf 3326221))) (node (node (lf 14564139157) (lf 1117009268303364154) (lf 14564139157) (lf 14564139157)) (node (lf 9002857885867424759956) (lf 1130534361507938372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956933029675162) (lf 972870983906312214) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935)) (node (node (lf 12819095707) (lf 16644751446) (lf 12819095707) (lf 12819095707)) (node (lf 105015844192414) (lf 828750296124751880) (lf 105015844192414) (lf 105015844192414)) (node (lf 16577781927) (lf 7305766425083811184672) (lf 16577781927) (lf 16577781927)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 15436144742) (lf 4630814725) (lf 4630814725)) (node (lf 96218878664867) (lf 138000118136854) (lf 96218878664867) (lf 96218878664867)) (node (lf 129207314768067) (lf 738667307118805004) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007221) (lf 7453313364872084783152) (lf 2007221) (lf 2007221))) (node (node (lf 3288473613) (lf 16107536428) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 1103500667102363686) (lf 12819226791) (lf 12819226791)) (node (lf 9002984002601856041108) (lf 6789122476433113088020) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3162395)) (node (node (lf 102814874558611) (lf 13690830920) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974287311026) (lf 693631310173929480) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1576312102153994270) (lf 999907975236206614) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3440973)) (node (node (lf 3422871587) (lf 16108044394) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 999889283538255880) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 7010528450110397169700) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 954857688062918700))) (node (node (node (lf 9740205138888510980100) (lf 98966515908636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 1130500273828397082) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 6493974566855176880140) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056379) (lf 7305766438277950718008) (lf 2056379) (lf 2056379))) (node (node (lf 14161191059) (lf 1117012566435643444) (lf 14161191059) (lf 14161191059)) (node (lf 131953275027600) (lf 1103489672657010736) (lf 131953275027600) (lf 131953275027600)) (node (lf 999917878962176198) (lf 7969786154746709934100) (lf 999917878962176198) (lf 999917878962176198)) (lf 3260711)) (node (node (lf 1279038238836817932) (lf 116561923440716) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814629418) (lf 747678904554258440) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913040483) (lf 7969759136447480545306) (lf 6913040483) (lf 6913040483)) (lf 3440987)) (node (node (lf 99517413499043) (lf 134701985955848) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 972870983906312200) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676941) (lf 7969822192339821985828) (lf 15906676941) (lf 15906676941)) (lf 1026920777309929483)))) (node (node (node (node (lf 548883) (lf 1105992) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 1130491476795719692) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768159698950) (lf 999903577189629960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194289) (lf 7969786164642314584102) (lf 16175194289) (lf 16175194289))) (node (node (lf 112711552835717) (lf 16644276252) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511117) (lf 1130512368859136032) (lf 103915728511117) (lf 103915728511117)) (node (lf 16107798672) (lf 7969759128750899150860) (lf 16107798672) (lf 16107798672)) (node (lf 3318163) (lf 8781541996272953114686) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626117) (lf 119858981978166) (lf 99516339626117) (lf 99516339626117)) (node (lf 1387139475112869908) (lf 1130522266477199422) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1794139) (lf 747687700647411734) (lf 1794139) (lf 1794139)) (lf 3506485)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (node (lf 12685058205) (lf 122052099096584) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 7231871362397781671968) (lf 15906676933) (lf 15906676933)) (lf 3457387))) (node (node (node (lf 1597603) (lf 1035945571099918422) (lf 1597603) (lf 1597603)) (node (lf 3825508361) (lf 1130500273425743892) (lf 3825508361) (lf 3825508361)) (node (lf 58829174317131) (lf 6051198665889813790732) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023635) (lf 6789194546121779052586) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 1080981569856520236) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 1130525563267301412) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 8191327223218675843084) (lf 48933972254741) (lf 48933972254741)) (lf 3260687)) (node (node (lf 14497022100) (lf 8486484160886587736122) (lf 14497022100) (lf 14497022100)) (node (lf 1499191) (lf 1103503967784779846) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 999895880608120854) (lf 14832853205) (lf 14832853205)) (lf 3211591)) (node (node (lf 1318945) (lf 1117021365078933594) (lf 1318945) (lf 1318945)) (node (lf 4228325409) (lf 909815090625380360) (lf 4228325409) (lf 4228325409)) (node (lf 135805189808295) (lf 7453376406470775062560) (lf 135805189808295) (lf 135805189808295)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 16644964487) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 138001460477974) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058123378647646346) (lf 972854491231731724) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712130791) (lf 7969849220534656024624) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 100067638165556) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1130534359494672422) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 6125057704176870785044) (lf 52232775721031) (lf 52232775721031)) (lf 3293467)) (node (node (lf 6862900449933387776138) (lf 1053962166686400584) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515577) (lf 765688905285599240) (lf 1515577) (lf 1515577)) (node (lf 14967038111) (lf 6125039693076896153626) (lf 14967038111) (lf 14967038111)) (lf 3375445)) (node (node (lf 15235063971) (lf 137998104625160) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 828753594659684360) (lf 14161600707) (lf 14161600707)) (node (lf 9224444023324234498250) (lf 7969759141945038684196) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1026915279751708683))) (node (node (node (lf 352267) (lf 100066027552796) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 1103490770692259866) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15906480325) (lf 6493992581253686394892) (lf 15906480325) (lf 15906480325)) (node (lf 2007277) (lf 7969876246530466807864) (lf 2007277) (lf 2007277))) (node (node (lf 1220629) (lf 125356405981236) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 1103500667773452336) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568553951430) (lf 7305766418486741418004) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3522857)) (node (node (lf 103914654638235) (lf 1117012568046256204) (lf 103914654638235) (lf 103914654638235)) (node (lf 105016045559963) (lf 882786895388639240) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772459235) (lf 7969822186842263846938) (lf 15772459235) (lf 15772459235)) (lf 3244383)) (node (node (lf 125906229502117) (lf 138001460477960) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 891809487940616200) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 7305793448880598712356) (lf 1957999) (lf 1957999)) (lf 102259413696523)))) (node (node (node (node (lf 1138821) (lf 1053954470104891403) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 1130500272888872972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 999906875724562440) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974449) (lf 7305739406784581795878) (lf 1974449) (lf 1974449))) (node (node (lf 7527046280383705464964) (lf 1116992774689177644) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6936768500368374268044) (lf 1130534359092019232) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 7453277316283856453644) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 8191246189211708604484) (lf 3227913) (lf 3227913))) (node (node (lf 7822230220957683957892) (lf 128655075131446) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740197) (lf 1130512371275055172) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558295504352788506) (lf 891802890870751254) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424567)) (node (node (lf 4228112411) (lf 16644735060) (lf 4228112411) (lf 4228112411)) (node (lf 4228341815) (lf 882790193923571720) (lf 4228341815) (lf 4228341815)) (node (lf 1892455) (lf 7969759139746015428640) (lf 1892455) (lf 1892455)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 14362001419) (lf 1409359877) (lf 1409359877)) (node (lf 1333096279248764936) (lf 1103489670777962516) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 58829979639883) (lf 6789068428839538032652) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056371) (lf 7969786166841337839658) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 119858310889516) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 1103483074916057126) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 6051225691885624573972) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195157)) (node (node (lf 50029725442067) (lf 8634112156672061128762) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015777091763) (lf 1130522267282505802) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810637) (lf 972878680487821334) (lf 1810637) (lf 1810637)) (lf 3408201)) (node (node (lf 1319071) (lf 126459138850916) (lf 1319071) (lf 1319071)) (node (lf 3825606689) (lf 765702099425329160) (lf 3825606689) (lf 3825606689)) (node (lf 16712081639) (lf 7969903254934091546656) (lf 16712081639) (lf 16712081639)) (lf 954848891969896476))) (node (node (node (lf 73735) (lf 1966219) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 138002265882646) (lf 129205167022243) (lf 129205167022243)) (node (lf 182524098199620) (lf 6493947545257412608012) (lf 182524098199620) (lf 182524098199620)) (node (lf 16577781943) (lf 7453376415266868084784) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319057) (lf 12080185396) (lf 1319057) (lf 1319057)) (node (lf 401453) (lf 1130512369530224682) (lf 401453) (lf 401453)) (node (lf 52232641372183) (lf 7969732111551181389844) (lf 52232641372183) (lf 52232641372183)) (lf 3490077)) (node (node (lf 8043618172539877081226) (lf 136354743484488) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 466997) (lf 891789696731021320) (lf 466997) (lf 466997)) (node (lf 1827033) (lf 6125057707475405668378) (lf 1827033) (lf 1827033)) (lf 3490133)) (node (node (lf 12013887651) (lf 16844505096) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 909818389160312840) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224444022773874507946) (lf 7305703376888051138596) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 963869285364187188))) (node (node (node (lf 1400971) (lf 136349911416860) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 1130522264061280282) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 7453223273088327909388) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941693) (lf 7969885253729721565240) (lf 1941693) (lf 1941693))) (node (node (lf 10182981046450943836164) (lf 16107601972) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282405043) (lf 1130507972423172152) (lf 12282405043) (lf 12282405043)) (node (lf 189121973370964) (lf 7969885233938512265236) (lf 189121973370964) (lf 189121973370964)) (lf 3260715)) (node (node (lf 88521223348365) (lf 125358016593996) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276715) (lf 1071938082556772360) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007363) (lf 8191210137324945391642) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 1026919682631049378) (lf 138001997414408) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 954875284410613892) (lf 1071953475719790600) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1648378493358686254) (lf 7453376408669798318116) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 963872580610506763))))) (node (node (node (node (node (lf 286725) (lf 12482723851) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 134705073340424) (lf 1368103) (lf 1368103)) (node (lf 47833655337027) (lf 972878680487821320) (lf 47833655337027) (lf 47833655337027)) (node (lf 131957436268774) (lf 8191327236412815376420) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 81000833945388945089052676) (lf 117658213859356) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 1130496975696117792) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 7453232280287582666764) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 8191327247407931654200) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 12214403126) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 1103503966845255736) (lf 12282388643) (lf 12282388643)) (node (lf 16711885015) (lf 972862187813158934) (lf 16711885015) (lf 16711885015)) (lf 3457325)) (node (node (lf 8117288054694580748428) (lf 1117010369559838804) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227824150619963546) (lf 96760244649992) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 195719848542276) (lf 6493992592248802672672) (lf 195719848542276) (lf 195719848542276)) (lf 3506533))) (node (node (node (lf 1335431) (lf 981901276328181844) (lf 1335431) (lf 1335431)) (node (lf 3825524773) (lf 1130525561656688652) (lf 3825524773) (lf 3825524773)) (node (lf 48933166964745) (lf 1071965570347876360) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023669) (lf 7969849215037097885734) (lf 2023669) (lf 2023669))) (node (node (lf 385041) (lf 11543314476) (lf 385041) (lf 385041)) (node (lf 8707709976289488437388) (lf 1130504672546062372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 7969822179145682452492) (lf 14698602707) (lf 14698602707)) (node (lf 3244301) (lf 8191327255104513048646) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279781031942) (lf 12482838586) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973625493) (lf 1103503967650562116) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245001371) (lf 891803990382395414) (lf 122610245001371) (lf 122610245001371)) (lf 3506491)) (node (node (lf 10805829787) (lf 126458199326806) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309471) (lf 747685501624123400) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911047) (lf 7231952427191074488352) (lf 16040911047) (lf 16040911047)) (lf 3424627))) (node (node (node (lf 4630618117) (lf 1053967664244621323) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 137999446966294) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 7969660049559096819724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 7010591507102250238000) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 1117021361991925804) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 1103490771497566246) (lf 11745452199) (lf 11745452199)) (node (lf 121510330671253) (lf 8191048004439824875540) (lf 121510330671253) (lf 121510330671253)) (lf 3277079)) (node (node (lf 85232590957989897477251082) (lf 16107651130) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135802505322663) (lf 1130534363252768862) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 972885277557686294) (lf 1826911) (lf 1826911)) (lf 3293515)) (node (node (lf 2617548835) (lf 128658296356966) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 891802890870751240) (lf 5033730115) (lf 5033730115)) (node (lf 16644964580) (lf 7453232293481722200100) (lf 16644964580) (lf 16644964580)) (lf 10469212171))) (node (node (node (lf 1630343) (lf 8043555121041219354652) (lf 1630343) (lf 1630343)) (node (lf 8633913991695749628042) (lf 1130493676758532122) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832738507) (lf 8781343810401557757964) (lf 14832738507) (lf 14832738507)) (node (lf 1121531563521802424) (lf 8191327243009885143088) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812127763) (lf 8412679166894570913844) (lf 1812127763) (lf 1812127763)) (node (lf 131953275027628) (lf 1103483075587145776) (lf 131953275027628) (lf 131953275027628)) (node (lf 122609976631495) (lf 8191102047635353419796) (lf 122609976631495) (lf 122609976631495)) (lf 3277089)) (node (node (lf 18143888187405) (lf 1966152) (lf 18143888187405) (lf 18143888187405)) (node (lf 136351858475188) (lf 693635708220506120) (lf 136351858475188) (lf 136351858475188)) (node (lf 1777825) (lf 7305658335394219212826) (lf 1777825) (lf 1777825)) (lf 3277145)) (node (node (lf 6778363941) (lf 134701314785288) (lf 6778363941) (lf 6778363941)) (node (lf 55531042054213) (lf 828755793682972680) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177957) (lf 7010591500505180471332) (lf 16175177957) (lf 16175177957)) (lf 12080021515)))) (node (node (node (node (lf 286731) (lf 128649974579211) (lf 286731) (lf 286731)) (node (lf 30239724199971) (lf 1130484879725854732) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217785703672605851654) (lf 891817184522125320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407344877742) (lf 6789194543922755797030) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95117487743109) (lf 1117021360918183964) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511141) (lf 1103489671583268896) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679505) (lf 7231889365801174908940) (lf 1679505) (lf 1679505)) (node (lf 3260675) (lf 8191237178713918963774) (lf 3260675) (lf 3260675))) (node (node (lf 12147925125) (lf 116560447045686) (lf 12147925125) (lf 12147925125)) (node (lf 6863008549520194945170) (lf 1130511271360757822) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777877) (lf 882793492458504214) (lf 1777877) (lf 1777877)) (lf 3391797)) (node (node (lf 8117414157133615890572) (lf 1117018066141347924) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107373) (lf 108856348950536) (lf 12685107373) (lf 12685107373)) (node (lf 195719848296484) (lf 7969732118148251156512) (lf 195719848296484) (lf 195719848296484)) (lf 3457383))) (node (node (node (lf 1597579) (lf 14228185172) (lf 1597579) (lf 1597579)) (node (lf 3825524745) (lf 1130491477332590612) (lf 3825524745) (lf 3825524745)) (node (lf 1477229061188648968) (lf 666609712141336588) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2007219) (lf 7969885243834116915238) (lf 2007219) (lf 2007219))) (node (node (lf 647215) (lf 116559775957036) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1103490771363348516) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 7305793435686459179020) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 8781650096957661364312) (lf 3162383) (lf 3162383))) (node (node (lf 14564139169) (lf 116560715481146) (lf 14564139169) (lf 14564139169)) (node (lf 9002839869819446395028) (lf 1130514570432561222) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956933029609626) (lf 882802288551657494) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3547567)) (node (node (lf 14966579355) (lf 125358956118106) (lf 14966579355) (lf 14966579355)) (node (lf 105015844126878) (lf 855771894291628040) (lf 105015844126878) (lf 105015844126878)) (node (lf 15503777959) (lf 7969849211738563002400) (lf 15503777959) (lf 15503777959)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 15435874315) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 138000520839190) (lf 129204361732267) (lf 129204361732267)) (node (lf 981896882577490058) (lf 747674506507763724) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986798679) (lf 7969822198936891752496) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 16644407340) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 1130522264866586662) (lf 16040452263) (lf 16040452263)) (node (lf 9003002017000365523092) (lf 7231844334202947633172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195163)) (node (node (lf 120409073885339) (lf 136353669611592) (lf 120409073885339) (lf 120409073885339)) (node (lf 1107986675685277862) (lf 720652908340805640) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12913148743045081579550) (lf 972888576092618774) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457357)) (node (node (lf 11208532131) (lf 16644915306) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1071946878649925640) (lf 14161584323) (lf 14161584323)) (node (lf 131407546245323) (lf 7231889378995314442276) (lf 131407546245323) (lf 131407546245323)) (lf 963864887317676076))) (node (node (node (lf 1138699) (lf 8043600157037493141532) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 1130504671874973722) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 7231844329804901122060) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056429) (lf 7969849224932702535736) (lf 2056429) (lf 2056429))) (node (node (lf 12013756563) (lf 119858847760436) (lf 12013756563) (lf 12013756563)) (node (lf 131953275011216) (lf 1130511270421233712) (lf 131953275011216) (lf 131953275011216)) (node (lf 1108007568621101266) (lf 7305739396888977145876) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3309863)) (node (node (lf 1279039888305586188) (lf 8486466156383682871372) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414164371814629402) (lf 792714901499052040) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181475939) (lf 7969786158045244817434) (lf 7181475939) (lf 7181475939)) (lf 3473755)) (node (node (lf 125905692565667) (lf 138000520839176) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 828759092217905160) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676909) (lf 8781478931584518651940) (lf 15906676909) (lf 15906676909)) (lf 131953609588747)))) (node (node (node (node (lf 548899) (lf 954875280248963148) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 1130493675819008012) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 891820483057057800) (lf 127008023044291) (lf 127008023044291)) (node (lf 1974509) (lf 8781442903887011250214) (lf 1974509) (lf 1974509))) (node (node (lf 112711552966797) (lf 7896017206044386557996) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 1130514567882424352) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 7010555458514021908492) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 7969903271426765963326) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670533) (lf 125356540198966) (lf 117108525670533) (lf 117108525670533)) (node (lf 11363446580124630417428) (lf 1130525565012131902) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232909840411) (lf 792723697592205334) (lf 52232909840411) (lf 52232909840411)) (lf 3522869)) (node (node (lf 4228128799) (lf 1117021364676280404) (lf 4228128799) (lf 4228128799)) (node (lf 12684992669) (lf 720660604922314760) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 7305658338692754096160) (lf 15906676901) (lf 15906676901)) (lf 3506539))) (node (node (node (lf 7158066364012550996100) (lf 1035945568885194763) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825606665) (lf 1103483073708097556) (lf 3825606665) (lf 3825606665)) (node (lf 50032947060803) (lf 6124985642184786214924) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023603) (lf 7010555475006696325162) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 117659287601196) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 1130534359360454692) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522516036) (lf 8781623033578455236620) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293455)) (node (node (lf 14497022112) (lf 8634058113476532584506) (lf 14497022112) (lf 14497022112)) (node (lf 34638441930775) (lf 1130525565549002822) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832853197) (lf 1071953475719790614) (lf 14832853197) (lf 14832853197)) (lf 3227975)) (node (node (lf 1297054836638056464) (lf 128657491050586) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 4228259873) (lf 972865486348091400) (lf 4228259873) (lf 4228259873)) (node (lf 9076870067985174806694) (lf 7969885240535582031904) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 112159246352395))) (node (node (node (lf 13221666949) (lf 16644964363) (lf 13221666949) (lf 13221666949)) (node (lf 102816082649251) (lf 134703328296982) (lf 102816082649251) (lf 102816082649251)) (node (lf 1053962173196812426) (lf 6051225687487578062860) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130775) (lf 7305793455477668479024) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879456909) (lf 102266661453876) (lf 11879456909) (lf 11879456909)) (node (lf 3288719405) (lf 1130500274902138922) (lf 3288719405) (lf 3288719405)) (node (lf 52232775720983) (lf 6493992585651732906004) (lf 52232775720983) (lf 52232775720983)) (lf 3375389)) (node (node (lf 8043492070650799079562) (lf 136354072313928) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825655861) (lf 792710503452475400) (lf 3825655861) (lf 3825655861)) (node (lf 122610245099679) (lf 7231844337501482516506) (lf 122610245099679) (lf 122610245099679)) (lf 3391829)) (node (node (lf 11476983971) (lf 134700106678280) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 855775192826560520) (lf 15235342531) (lf 15235342531)) (node (lf 9224444023324234498218) (lf 6789194542823244169252) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 1053936877918584843))) (node (node (node (lf 614411) (lf 1080966175619760156) (lf 614411) (lf 614411)) (node (lf 1351106279510458380) (lf 1130512368456482842) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13758931085) (lf 7010501415318493364236) (lf 13758931085) (lf 13758931085)) (node (lf 2007261) (lf 8191237175415384080440) (lf 2007261) (lf 2007261))) (node (node (lf 29139004465157) (lf 126455917625396) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557187619) (lf 1103503966308384816) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 7305793440084505690132) (lf 1777753) (lf 1777753)) (lf 3162411)) (node (node (lf 86322065875085) (lf 119860458373196) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399648939) (lf 891794094777597960) (lf 103916399648939) (lf 103916399648939)) (node (lf 15369789635) (lf 8191183115727181119514) (lf 15369789635) (lf 15369789635)) (lf 3277151)) (node (node (lf 125905692565637) (lf 134703328296968) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 909823886718533640) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076833871) (lf 7969876235535350530084) (lf 61030076833871) (lf 61030076833871)) (lf 954865384644313146)))) (node (node (node (node (lf 1204357) (lf 131955086163979) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 1130507969470382092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 126458200121478) (lf 1071964470836232200) (lf 126458200121478) (lf 126458200121478)) (node (lf 811091) (lf 7453313359374526644262) (lf 811091) (lf 811091))) (node (node (lf 7527046286980976582794) (lf 100067101294636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486564) (lf 1130494776941264932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 7969786150348663422988) (lf 14430150867) (lf 14430150867)) (node (lf 3260681) (lf 8191327254005001420868) (lf 3260681) (lf 3260681))) (node (node (lf 10256632915856606773254) (lf 16107618358) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103915996995749) (lf 1103492972534120516) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610379350171) (lf 972867685371379734) (lf 122610379350171) (lf 122610379350171)) (lf 3359035)) (node (node (lf 6375596059) (lf 1117012568717344854) (lf 6375596059) (lf 6375596059)) (node (lf 4228341807) (lf 891797393312530440) (lf 4228341807) (lf 4228341807)) (node (lf 61029808136231) (lf 7231916398394055458848) (lf 61029808136231) (lf 61029808136231)) (lf 3309935))) (node (node (node (lf 2483101701) (lf 1053962168901124186) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1130514567077117972) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 7010429357724455305228) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 7305739408983605051434) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 1080989266438029356) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 1130504672680280102) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 6125012668180596998164) (lf 119311307530437) (lf 119311307530437)) (lf 3227925)) (node (node (lf 50031738724379) (lf 1080990366889197626) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957927) (lf 1130525565817438282) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810589) (lf 999900278654697494) (lf 1810589) (lf 1810589)) (lf 3490121)) (node (node (lf 1319069) (lf 1117021365750022244) (lf 1319069) (lf 1319069)) (node (lf 466977) (lf 792723697592205320) (lf 466977) (lf 466977)) (node (lf 16712081637) (lf 6494001601647080685604) (lf 16712081637) (lf 16712081637)) (lf 963856091224653852))) (node (node (node (lf 188423) (lf 2031751) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 134704670638102) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 182524098199564) (lf 7231817308207136849932) (lf 182524098199564) (lf 182524098199564)) (node (lf 16577650871) (lf 7969885249331675054128) (lf 16577650871) (lf 16577650871))) (node (node (lf 1450129) (lf 1117004869854134324) (lf 1450129) (lf 1450129)) (node (lf 401425) (lf 1130514568553513002) (lf 401425) (lf 401425)) (node (lf 65426780905495) (lf 8191093040436098662420) (lf 65426780905495) (lf 65426780905495)) (lf 3522845)) (node (node (lf 1286173) (lf 15301640264) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 909804095508938760) (lf 12416639157) (lf 12416639157)) (node (lf 14967054497) (lf 6493992588950267789338) (lf 14967054497) (lf 14967054497)) (lf 3539285)) (node (node (lf 15235113123) (lf 137999044263944) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 972868784883023880) (lf 1613893) (lf 1613893)) (node (lf 16175177963) (lf 7453277329477995986980) (lf 16175177963) (lf 16175177963)) (lf 981883684142137396))) (node (node (node (lf 1663115) (lf 112160655638556) (lf 1663115) (lf 1663115)) (node (lf 103915728511147) (lf 1130525562596212762) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854107422429315212) (lf 7969732107153134878732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1810621) (lf 8191246182614638837816) (lf 1810621) (lf 1810621))) (node (node (lf 10182981059645083369476) (lf 16644472884) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550840499) (lf 1103489673193881656) (lf 12550840499) (lf 12550840499)) (node (lf 189121973370952) (lf 8191246162823429537812) (lf 189121973370952) (lf 189121973370952)) (lf 3309867)) (node (node (lf 103914654638221) (lf 126457528238156) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911211163) (lf 84664140349448) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 7969885237237047148570) (lf 15504007331) (lf 15504007331)) (lf 3375461)) (node (node (lf 1026915284114751620) (lf 134703730999304) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026932878448541828) (lf 855785088431357960) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132507192090855) (lf 7969885242734605287460) (lf 132507192090855) (lf 132507192090855)) (lf 981886982677020730))))) (node (node (node (node (node (lf 548869) (lf 12483387450) (lf 548869) (lf 548869)) (node (lf 3691307043) (lf 138003608223752) (lf 3691307043) (lf 3691307043)) (node (lf 47834058006599) (lf 999900278654697480) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080995317913796782) (lf 8781623046772594769956) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81000834017446539126980612) (lf 119857237147676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 1130500274231050272) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 7969741114352389636108) (lf 7449731143) (lf 7449731143)) (node (lf 3219847) (lf 8781623057767711047736) (lf 3219847) (lf 3219847))) (node (node (lf 10537312389) (lf 7896125297933001785398) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 1130525564609478712) (lf 12282388627) (lf 12282388627)) (node (lf 1777879) (lf 999883785980035094) (lf 1777879) (lf 1777879)) (lf 3506477)) (node (node (lf 8117414157133615939732) (lf 117661971955796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224218816401005428890) (lf 101158828032008) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 195719848542244) (lf 6789140497428692369440) (lf 195719848542244) (lf 195719848542244)) (lf 3539301))) (node (node (node (lf 1597575) (lf 1026937272333533268) (lf 1597575) (lf 1597575)) (node (lf 2617548809) (lf 1130534357749841932) (lf 2617548809) (lf 2617548809)) (node (lf 48933166948361) (lf 972888576092618760) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056437) (lf 7305793449980110340134) (lf 2056437) (lf 2056437))) (node (node (lf 647185) (lf 112161729380396) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 1130507971080994852) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 8191183108030599725068) (lf 14430134467) (lf 14430134467)) (node (lf 3260685) (lf 8781650087062056714310) (lf 3260685) (lf 3260685))) (node (node (lf 12416458901) (lf 8633995063081749282874) (lf 12416458901) (lf 12416458901)) (node (lf 103915996881045) (lf 1130525565414785092) (lf 103915996881045) (lf 103915996881045)) (node (lf 120410684874907) (lf 972868784883023894) (lf 120410684874907) (lf 120410684874907)) (lf 3277119)) (node (node (lf 12819112095) (lf 1117021364810498134) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 765699900402040840) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16040911015) (lf 7305739403486046912544) (lf 16040911015) (lf 16040911015)) (lf 3506547))) (node (node (node (lf 2483200005) (lf 131956696973323) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 137999715434518) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206375243971) (lf 8191020978444014092300) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007269) (lf 7231952435987167510576) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 128654404042796) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 1130512369261789222) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406084) (lf 6051252713483388846100) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293463)) (node (node (lf 85232590957989897410068490) (lf 16644522042) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855785096552530086) (lf 666609712007053320) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12913148743045081579550) (lf 999906875724562454) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342667)) (node (node (lf 2885984291) (lf 16108011622) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 909817289648668680) (lf 5033746499) (lf 5033746499)) (node (lf 1925227) (lf 7969741127546529169444) (lf 1925227) (lf 1925227)) (lf 810742494416699403))) (node (node (node (lf 4899020805) (lf 1080958479038251036) (lf 4899020805) (lf 4899020805)) (node (lf 1417261) (lf 1130494776270176282) (lf 1417261) (lf 1417261)) (node (lf 15906480331) (lf 6051252709085342334988) (lf 15906480331) (lf 15906480331)) (node (lf 2056427) (lf 8781623053369664536624) (lf 2056427) (lf 2056427))) (node (node (lf 10403094675) (lf 1080981570393391156) (lf 10403094675) (lf 10403094675)) (node (lf 1080961229026328720) (lf 1130504673351368752) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653068487) (lf 7010555462912068419604) (lf 135804653068487) (lf 135804653068487)) (lf 3211559)) (node (node (lf 1279039888305635348) (lf 2031688) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1531963) (lf 720657306387382280) (lf 1531963) (lf 1531963)) (node (lf 122060556402848) (lf 7969741122048971030554) (lf 122060556402848) (lf 122060556402848)) (lf 3342681)) (node (node (lf 6778429477) (lf 137999849668616) (lf 6778429477) (lf 6778429477)) (node (lf 55531042086981) (lf 891806189405683720) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177933) (lf 7231952429390097743908) (lf 16175177933) (lf 16175177933)) (lf 837769595577647158)))) (node (node (node (node (lf 548875) (lf 16106717195) (lf 548875) (lf 548875)) (node (lf 56628540137507) (lf 137998104707084) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821732469624815622) (lf 909831583300042760) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974511) (lf 7305703377987562766374) (lf 1974511) (lf 1974511))) (node (node (lf 95118293082253) (lf 128653330300956) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 1130511269347491872) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174915729) (lf 7305676342096147333132) (lf 16174915729) (lf 16174915729)) (node (lf 3285391) (lf 7969885257028256448574) (lf 3285391) (lf 3285391))) (node (node (lf 14295408773) (lf 117659958689846) (lf 14295408773) (lf 14295408773)) (node (lf 1482805) (lf 1130512370872401982) (lf 1482805) (lf 1482805)) (node (lf 16711885013) (lf 891800691847462934) (lf 16711885013) (lf 16711885013)) (lf 3424565)) (node (node (lf 1302559) (lf 125358553464916) (lf 1302559) (lf 1302559)) (node (lf 12685107357) (lf 111055640641544) (lf 12685107357) (lf 12685107357)) (node (lf 15369789605) (lf 6494001599448057430048) (lf 15369789605) (lf 15369789605)) (lf 3359083))) (node (node (node (lf 1335443) (lf 14227767307) (lf 1335443) (lf 1335443)) (node (lf 3825606693) (lf 1130493676355878932) (lf 3825606693) (lf 3825606693)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 7969903258232626429990) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590002182) (lf 8043744281021662281772) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1130512369127571492) (lf 7449485359) (lf 7449485359)) (node (lf 8043744303020015894674) (lf 7969885229540465754124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211535)) (node (node (lf 12349341844) (lf 1117010367815008314) (lf 12349341844) (lf 12349341844)) (node (lf 9002857884217955877012) (lf 1103500669249847366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224362949183415074970) (lf 891809487940616214) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3178821)) (node (node (lf 14966841503) (lf 8634112174264247173210) (lf 14966841503) (lf 14966841503)) (node (lf 105015575691422) (lf 882793492458504200) (lf 105015575691422) (lf 105015575691422)) (node (lf 127008828350631) (lf 7305793446681575456800) (lf 127008828350631) (lf 127008828350631)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 131957099675659) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 134702522892310) (lf 102815948431523) (lf 102815948431523)) (node (lf 1053954476615417994) (lf 792710503452557324) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798647) (lf 8781478938181588418608) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 1080963978207084596) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 1103503965637296166) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834291348) (lf 7305631310497920057364) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244315)) (node (node (lf 120409073901723) (lf 14227767368) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107989974287311014) (lf 738667307118723080) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967070935) (lf 999917870841004054) (lf 14967070935) (lf 14967070935)) (lf 3490125)) (node (node (lf 11476967587) (lf 2031856) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 765703198936973320) (lf 15235326147) (lf 15235326147)) (node (lf 131407411765419) (lf 7305676355290286866468) (lf 131407411765419) (lf 131407411765419)) (lf 981879286095626284))) (node (node (node (lf 106507) (lf 8633895967397272535068) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 1130507970409906202) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 7305631306099873546252) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056413) (lf 8191210153817619808312) (lf 2056413) (lf 2056413))) (node (node (lf 14161240211) (lf 1080989266974900276) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1130512369932877872) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068102) (lf 7969822183543728963604) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3408169)) (node (node (lf 88521223397525) (lf 1117010369022967884) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414162721943142426) (lf 828743699054886920) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181492323) (lf 7010591495007622332442) (lf 7181492323) (lf 7181492323)) (lf 3490139)) (node (node (lf 125906229436579) (lf 134702522892296) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 855780690384781320) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906480301) (lf 7305766427282834440228) (lf 15906480301) (lf 15906480301)) (lf 12214919222)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026932874287022156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1130494775330652172) (lf 127005875364007) (lf 127005875364007)) (node (lf 117661100425350) (lf 909834881834975240) (lf 117661100425350) (lf 117661100425350)) (node (lf 16175177905) (lf 7010591501604692099110) (lf 16175177905) (lf 16175177905))) (node (node (lf 6346382602072256233604) (lf 1080962878158569516) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 1103500666699710496) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 7231916387398939181068) (lf 5839167571) (lf 5839167571)) (node (lf 3178761) (lf 8191327250706466537534) (lf 3178761) (lf 3178761))) (node (node (lf 117110136348821) (lf 126456051843126) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387137825643986964) (lf 1130534361105285182) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275530) (lf 828752495148040214) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359031)) (node (node (lf 6375612447) (lf 128657088397396) (lf 6375612447) (lf 6375612447)) (node (lf 851282596235411612) (lf 738675003700232200) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 15369543845) (lf 7969741125347505913888) (lf 15369543845) (lf 15369543845)) (lf 3539307))) (node (node (node (lf 1089541) (lf 131955757736022) (lf 1089541) (lf 1089541)) (node (lf 1333096279248781348) (lf 1130504671472320532) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 58829040083011) (lf 6272559594774731063308) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056419) (lf 7305703380186586021930) (lf 2056419) (lf 2056419))) (node (node (lf 1433745) (lf 8486484153190006341676) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 1130496976098770982) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522515988) (lf 882786895388655636) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3326223)) (node (node (lf 118759605141652) (lf 119859250413626) (lf 118759605141652) (lf 118759605141652)) (node (lf 34638307581975) (lf 1130534361642156102) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853149) (lf 882806686598234134) (lf 14832853149) (lf 14832853149)) (lf 3260743)) (node (node (lf 10805829789) (lf 16107913306) (lf 10805829789) (lf 10805829789)) (node (lf 516145) (lf 999887084514967560) (lf 516145) (lf 516145)) (node (lf 16175128805) (lf 8191246169420499304480) (lf 16175128805) (lf 16175128805)) (lf 116557292929035))) (node (node (node (lf 13221798021) (lf 1966215) (lf 13221798021) (lf 13221798021)) (node (lf 129204361715875) (lf 138001863180310) (lf 129204361715875) (lf 129204361715875)) (node (lf 1679437) (lf 6125012663782550487052) (lf 1679437) (lf 1679437)) (node (lf 16712130743) (lf 7969876242132420296752) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187981) (lf 981883680853655604) (lf 1187981) (lf 1187981)) (node (lf 3288719405) (lf 1130507971483648042) (lf 3288719405) (lf 3288719405)) (node (lf 48934106488855) (lf 7231862348601457147924) (lf 48934106488855) (lf 48934106488855)) (lf 3440925)) (node (node (lf 8043618172539944263818) (lf 14630469704) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825655861) (lf 828739301008310280) (lf 3825655861) (lf 3825655861)) (node (lf 122610177982622) (lf 7305631313796454940698) (lf 122610177982622) (lf 122610177982622)) (lf 3424597)) (node (node (lf 12013854883) (lf 137998641561608) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 882796790993436680) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023324234301610) (lf 7010555471708161441828) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 131952938418187))) (node (node (node (lf 1155211) (lf 102265050841116) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 1130514567479771162) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14832738445) (lf 7231862344203410636812) (lf 14832738445) (lf 14832738445)) (node (lf 2007229) (lf 8781532985775163473976) (lf 2007229) (lf 2007229))) (node (node (lf 46732801187861) (lf 1117021362528796724) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 1130525564072607792) (lf 3557187603) (lf 3557187603)) (node (lf 48934106603593) (lf 7969876226739257507860) (lf 48934106603593) (lf 48934106603593)) (lf 3195179)) (node (node (lf 103914386186389) (lf 8634103159368411021388) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399648923) (lf 972858889278226440) (lf 103916399648923) (lf 103916399648923)) (node (lf 15369789603) (lf 7305766421785276301338) (lf 15369789603) (lf 15369789603)) (lf 3318163)) (node (node (lf 125906229436549) (lf 138001863180296) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 972874282441244680) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503516619794991923246) (lf 8191237164420267802660) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 954865381221548043)))) (node (node (node (node (lf 1335429) (lf 136353133158476) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 1103490769752735756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575395639430) (lf 909835981346619400) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811059) (lf 7969822193439333613606) (lf 811059) (lf 811059))) (node (node (lf 7527046286980775231620) (lf 102266124582956) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707655931444491223180) (lf 1130496975964553252) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698586323) (lf 7010591487311040937996) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 7969903275824812474438) (lf 3326217) (lf 3326217))) (node (node (lf 10256777031044682629126) (lf 16644489270) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 99517816152213) (lf 1130514570298343492) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510733373595) (lf 792724797103849494) (lf 121510733373595) (lf 121510733373595)) (lf 3391803)) (node (node (lf 4228112407) (lf 119861129461846) (lf 4228112407) (lf 4228112407)) (node (lf 4228309039) (lf 909811792090447880) (lf 4228309039) (lf 4228309039)) (node (lf 13208400238163494748198) (lf 7305703374689027883040) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342703))) (node (node (node (lf 4630585349) (lf 131956025802763) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 1130525562193559572) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 7231790286609372577804) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859763) (lf 7969849217236121141290) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 125355869110316) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 1130507971215212582) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 7231817312605183361044) (lf 117112149942421) (lf 117112149942421)) (lf 3162391)) (node (node (lf 50031738707987) (lf 126456320278586) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091751) (lf 1130534361910591562) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832804045) (lf 891817184522125334) (lf 14832804045) (lf 14832804045)) (lf 3162443)) (node (node (lf 10805813393) (lf 128658162139236) (lf 10805813393) (lf 10805813393)) (node (lf 401441) (lf 828752495148040200) (lf 401441) (lf 401441)) (node (lf 16108011748) (lf 6789149506826970382372) (lf 16108011748) (lf 16108011748)) (lf 1053928084040663068))) (node (node (node (lf 319495) (lf 2031627) (lf 319495) (lf 319495)) (node (lf 8633859947400709554314) (lf 138003608223766) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495237412451287052) (lf 7305604284502109274124) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1117028512710705334) (lf 8191246178216592326704) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1204243) (lf 112162266251316) (lf 1204243) (lf 1204243)) (node (lf 132503030849709) (lf 1130522265135022122) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748167) (lf 6494001592850987663380) (lf 119311441748167) (lf 119311441748167)) (lf 3178785)) (node (node (lf 18143888236565) (lf 15435874376) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614297269) (lf 972854491231649800) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826977) (lf 7305649328194964455450) (lf 1826977) (lf 1826977)) (lf 3178841)) (node (node (lf 8338730055520019054755) (lf 134700912082952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336097181763) (lf 999890383049900040) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906726117) (lf 7969786163542802956324) (lf 15906726117) (lf 15906726117)) (lf 1026919677798285323))) (node (node (node (lf 1155085) (lf 1117009266290098204) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 1130534358689366042) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 6789149493632830849036) (lf 5302214727) (lf 5302214727)) (node (lf 1126034063100707004) (lf 8781541992974418231352) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10537312403) (lf 8633913996089433210934) (lf 10537312403) (lf 10537312403)) (node (lf 12148170915) (lf 1103490772705525816) (lf 12148170915) (lf 12148170915)) (node (lf 14564384981) (lf 8191264177221939052564) (lf 14564384981) (lf 14564384981)) (lf 3326251)) (node (node (lf 121506840682637) (lf 1117021364139409484) (lf 121506840682637) (lf 121506840682637)) (node (lf 102816351084699) (lf 87963077885960) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772442819) (lf 7969903251635556663322) (lf 15772442819) (lf 15772442819)) (lf 3391845)) (node (node (lf 1026919682161262724) (lf 138002265882632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026937276495052932) (lf 882806686598234120) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507192090799) (lf 8191246171619522560036) (lf 132507192090799) (lf 132507192090799)) (lf 1026922976333217803))))))
set_option maxRecDepth 524288 in
private def p31992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c36848b9846209a44ff8687856a01cc33486670906172445c82450dee1a1c35780af01a2298c28a8a9880132a845328a8115662ac407280d100113dd61658f4c95cf3dd44f6823315cd3dd6118822f13e13dce338866d05963dbc14e866b1ee20ec419f8a51149a08bc5234f71805e3d2c01986690cce06bc22a8a4d148e290c52d8a5f04d2172428a88b8955f3dc45254aab9556278c2118aae9ee32a1456a8a6915c22b7406882af00e20394004c4890a2a00227b7c66b0cce07541324b0b8b36104a054c0a91ed63db45858ab5046628227b6c66b067e0ea27b5c0a9156a2b4c1138a089ed30b1c1d6468f8d1e1b1408e4f6384323cb6199811c8d0718ec317834d075502a634180a9051e2be450483ab045608d47968ad29ea3066408e4f4182e23d6a341c68301723da2341ca27015208fc7b28a9b01920b04037868315c63d8c7b480bd035e06ac5a28a6114fe0584072805d1e6e3d047a880af05622b4c10c8333023a3d3e7a786be9ed302a479d823e9ec702a411f82c11e9a289c054823f1eca2a6c0178f4b14fe05843418ae30ce219b415181cd15a60ac402f803301923d0403786690cce06bc22a8b4514c22cfc79b80e50a2a3d8a3a1c7af0d991a0e51380a9047e3d9454d80c91e820b0403782670cd619a4333827b04ca2ad4017803300863d2c53f816101061a8434186cb075a06bc22a8b4514c22cfc0728515028508fe338866d0cd6199c15082a500f60b1c101c1cf04c902a67a28ae3015208fc7b28af904d6289c0698f4515c608fc7b28af9015209ac513807704d22ad4027809702e229fc0ae80a91e8a2b8c11f8f6515f209ac513807704d22ad4027809701361d0c2348b3f0a2a080a7b3c7ad0e611d0e57c826b144e1d0c2348b3e9ec7050c05786cd16571ebc357474395f209ac513817b1482038c0398b2a8013050c36686d10d0e1a3c3578743015e002421f4b2b88ae157c23a8b4516563cdc0ce8f629ecb069c79dc66b1e6b0b041d6423f81523d145718a9b1e823cd405a81af03562d145308a7f1e6e3cec11f80cd14113d8e1e28143087e3d86368879b0e8508fe072805d00e63d44057823f1ebf05047a786ca9e6b3cd41d5866b0c7618bc1a68f5d85960eb27adc66b0cd23cf603c81569e773cec0b08077144d3cd63358f3d1eb23cd457c83ad016a0b8a7acc66b1eab069c1d64f359e8a2b8c0548269156a09ac513804f00ee3cf454d8a091eaa057404b8f35067e3d5e1158ad29eab016c0688f41055201cc7a681af168a3cdc7a9c0af1ea31ab47a7c6830dbe06d27a6c66b07593d2e0d58f249e7b0b0457c82cb1e7a2b4a7a3c6c50f361baa79ec22b14113cae3d786ba915f186c17340a9815219ac1d488af075902a67a380a8915f3cac16582c115a62be4114822316162ad43e7c35d03f502a633487cf0152199c31c862f016a06bc0d581a7168a298453f80e51e7a2cfc7768b3709e6136c4574f498f661e8a7a3c6690cce18e431781af03562d145308a7f0a2a2cfc7768b3709e6136c45a4f458cd6199c79fc07b1e7d3d0e23484508ddb01f422a46938d261bb279fc2c704c1080e2af8b44815302a479f8a7e83f707ec00f820281533d0454d818f0152028c79588bf0cd619a403c815702b605bc0ae8171003a00bc06f8a41144e010404186a50d161af40fe8ab503ce03e27a0c19314c13cfe0cc8a609e7b29fc54d8f3b1e6e01c4338866f0cd2145443281430312061c368804d01361a3c22b8743087e0f1423a8b2a9e7705740af81611482289c79cc04d012d3cde3348667090a120459b8eed167d3cd633580b5016e0ec2799c06305963cc60e682189e5719ac1d48a09119a3cac33185b9161608b41198ad3156a018c16581cd04353cbe05a80b707593cb619f8b0a9e572334317862706c21992794c0211e4f00cc0fc4f258cd619a4791c07902b50eae33583a9875603041d44f218cce0b3c3064f119e221c7278fc6490a02199278ec1d703b2190a78dc0f302611c363d8870c9e33192c17d832a9e2f074c01a4f15871e042478a47178f661c5a78ac64505fa0d8c1954f138c921274281854102161322788c7b30e153c3e24c84b69e1b124406147a58f4a188a785c6d70eaf1eac3ab47698ed21ecc36a46958d2a1da428b4f098ea63c1e3d987689e0b03641714f038cd60e0c1c2830904bd3c0636b870f8f561c3a77fc543012302440df81889dfb0b1c12e4efb858a097a77cc4f71def125c25a4ef5803a00c41fd41d183a2073c7754ef387063bac03d81cf058e097a778c1cf05060972777c3d108993bb603e83d108a90e1e335838d070d3bae33583869dd31e6c36245a980ca10642d085a90c853b9e1c582fd0651074e0e881d30c8513ae32c84eb1dcb019420c4ee380ca105a770c07d0cce115276fc6310c7a13b276ec6670cd6250a76dc0d905d53b6608081eb00693b5e161860a889b01f422644f189e218cc2754ed58ac619fa769c5590cfd3b464ff8515140d3b3e27684eb0cb23b32765c07d07963b2a766c06507921062765c46308993b260fb81ef00693b1e2a183950cfd3b162a1867e9d87075412e477f8f621dfa760c53b0cfd3afe21c851a9d7b18cc31583611d7714443324eb981de055275bc4a1094600d275ac2f907360daa759c1d5058a0882758c49b0a2d3abe1058359046d) (ReplayFast.packedGroup 6 0x299406a8333067e0b045338a4305c6017c0e28fd304ce09fc3628a691efa1e6c15890178df6091280ac6671119404e531871d1d762774115901194ce0cfc1da8a6e9d7729b41ad8eba9f4f01dc06a828f1f4d3aee079863b0ce2189c195866711ee189c3178ebaa01f07541628264a01b299c1158a6a8d231bf400b87770d21402e15f8218a0131c44803c7a10de11c767fa871ca00b2984800c6130c113b7615f8f30923719c433780c1016a069448d82e28e3b1c7476e4afb834e3d9433886270c763f8c7a58f41065600bc00e823f03f1246e147818c80db01b455c471d8cce19ac1d4900115f6246c17c836d0e3a1ecc385900306c623e418881e7137e16f44e550038cce2732800c6270c5e199c1a983591d7624627ffc6b5015d1d563d887549ffb0bcc1894ffb85e60db27fcc26515ad3fd67fa8edc9fef299c537863b0c5e199c3358a4306a20cdc47f8ff58736246e333891a9fe70bcc1884ff194422c427f7cb1109062c5a7f6c0790cce19ac1318261005e03047924feb834a3d027b9c0790cd219ac7b94fe980f219a433580390076287451c8f7381ce05d40ac40d381a63dca35dc6bb0f5e1a627f3ca690b9229da7e0c2d31fce00247e08229046a279a7e0c2d31fce00247e08abd045627c2768ced113b93f9e1678fc10cce18342d386829ef30aa41558ab690cb01745708adb10ca06847bc4fc7890a12047e34fe584622a727f1c0e71e953f863338fdf8b4e183279cc0b501723ce27eecfdd1fbe28340af8a109fbf05940b08a2a9fbb28b4531816314253f6e1678fd98cce3f5e30786089fab0c940fc4fbd85e63ef27d9cfb3148606445224fd3823a03940708a2a965709140578b2b0ded1bd63d686f49f8319ac1d4836111993ec67e08fb114313f462ad84ee9f9f19a43338add1dda2b6a7e6c6690cce11445108457007202127e5c1c90b3a0842374c7a90dd13f1606780cb13a53f06137826b153d3ede3718f8f8f521a6a796c6690cce27fc77689fa80db00240368fc114923cb40c981a11f8a2a0a036c66b0cce01b4038807314ce2adc0d58f8e9e5b00245248fb700ba02a47e482af0cd63cb27e4c6690cce120c2438fc795923bb45634fc58abe2b427e1c05d015e3e1c0924fc1819e279a7dbc0df01ca3eda7dfc66909a2136c2ab8ad09f7b0c44788836c9f771ecc38e4fb9819e032c7a189d29f6f3d2c5334a218cd2199c03e8eed08a211a45104fb581a2033c4f04fb3832606645314fb184d228527d7cac90b3a2cb27d6c7af0d453eae334866714ce29dc2ce8eed14e93d263118f490ef93ea606b8fa7809e025a7d2c6e71f471ebc37b4fa18322058405780851f3f1ab43d686a09f3b120c2438b2c8d171a2c7cdc6b1015d3e663d487349f2f017c0308ac69e8701dc33486671e853e561e38f9389b6104a7c7cf25058e3dd60178264960f3d045434a898cd2199c24184870d0f2bc47768aee87773bb459a4009801208fc7a282cb015219ac1dd8a191eaa1a1a45cc05d0d1d219606f80e51e9629a2343cad5019601bc15782cb0cd62a141d6818f035e06ac5258ae11eea29a21ddc0a90012219411f82cb0cd601cc15a88b91f1e0ea41d68333031e06bc0d58f93160e122454480cb04d61a1c1dd8a448d0f017415a8073015e1ac434586c3023a1a1c0728a7c8d0f01743348667023a048c00880e509b61a1c53a8eed14ed3e4e5098a0f144a2844068805d1f2312247c64f8f85963d6245cc0a900120b2c3358a1b1eaa22e27c6c0e50d1d3e2e361811c9f0706847bdc05d02393dc603e80c291730ad403982cb0cd62a1c1d680c9031e06bc0d58a4d15ee3dd45354865847e3d1416580630ce219bc33586690cce0cfc7ac83b1043202e40c781af035600cc0e181cd0312115445c8f71150e29ac50d8aa115aa2bdc57881610a2a09b44324f7180ba3df47b88f7b0d0e09a41358a149ef70abc54a8a2314ee2cf40688f7582c212247bd4f718ce219bc0c4866914322a7c5348a8515ba2b8413781610a2a219245cc0b91e8a3dc452540098596018c00481cd11720b2c054866b1eea063c0d781ab034e0ea41998f829f133e1c057468f8d1e02ba7bbc7a90d852c1e54c83bb160d2a261578a51151229b402e80e501a204747bb8f878d861ea43584f8380ee3dbc7c38f7d1f063e244f083bb13e13e2602e82af019e08d45368f7701ca1a3e34786b29f0f3df45438a6b15aa293457b82b500ba0394244811d0d861a2c35880af019a27b27c2ca6d046a27727c1ca51046a276a7c0cf7f14fa06845214f7f8332067452f4f7d80e201cc5344009859619ac00483ac9ee701dc0bd8f3895cf1eb435f4009801219c433682cb00ee3dbc14e8063015202d40c781af0356069c7b98073056a3df410c833f15cd3df65508a4714ca2a0455980d109123dec517c07702ba057c04b804d145d3dee02e8f529ef3136c0924f7794a22c1c02e8489015d3dce0d381ab035e063c3358ad514d2292c5708a85055e01c4072805d09120344796c0af0d621a2c3618f2d07512abe165806311730cfc10c40098ce219b416580771ede0a7405486690cce007c01780331e963dd405a818f035e069c04d809708aa115c0ae8aaf005e3d2c0e186710cda0b2c7b7829d00e60ad47b9805d001222e45358af715e2039424485150b92110c7b081428da3)) (q (ReplayFast.packedGroup 6 0x994133802f0066073c0ac8455153a05745648075073e1ebc3518083142e40c41188ab8873f1abc1cf80aea083081c7e3891b03562afc7f581390c4e063c060805b0cce01cc15980af0d621ea439a904115921724569860d0b363e542d28ac6a08b00e401d8a171ee628c2820c2071f8e246c05c805b0cd2199c7768455158e0f041e584db0816108c5614fc78cd2199c7e347318e623cde24484371e6d1cc6811891b0356411439887350e6e1eb43d4879b0d421ac4362905915ae410415a8437162d416682287350f521ac481181a5031e016c82d8a85019a416403a8437015e417615d8ae2a0b7411439a87a90d6204e431381a5031e030402d866700e60acc05780cd1f6a2a1c82c8f938b923e4a822d04520b12c2e06080bd017219a43338b111dda115458780330782136c5858220a0b30ccc48d81ad0356030405e80b90cd218bc333866b0c72086410f803308aa2c442d68b2d09e60e6c82ac4db126141168118333123604e431380c1017a016c82285c9043e166c2d68f9515b53cc606080bd1e614116199891b018202f402d821f0b363e5421b85ad166d4016211840c9fc3166c10d491b8356294c0d28a4512360ed4526491b835a297c82181ab14a6081c524902314960acc0d28a45019a063c02d8073015e1ad43bb879d018202f4333891b148e073410d859b0bf6401248dc2071492408c52581390c4e02d406080b90ce219a433686670cd6078421b8a610b92296c228845505c600c4151809502b110de0608fe0840f04e431381a5035a06ac0c780c10172016c334863b0c5e19ac1028351040e41545228a5314be033415b904320b2411448d80af141e1ab435780390f5a1ebc3508685044e291c8108a4b039210dc0ac815d010609044805059a0aa08ac5265055834a411c82a9057819a3ed45435055a08e081c09c8627034a06b40c780c100b608ac1138a87040640f43cd904aa0a7122479b50518c222a6a827c6691225413654a8eed1525412e37286c5031e02e402d86690cd6047406f815902ba06d2824ca8520422a027e9c0b5018203340638a811fa6284a7c9d0011535081e09c8627034a06b40d5818f018202e402d86690cce081c19b8a8b162a08ac1138209041603345748aa720422b5c039861b0c122c5c24485c9015e2c443588eed08aa1ea458783c10e6a3e4a823c0b50182405a103c1ab040e08ac81f42079236283c01c81ad14be410c0d58a53056e069452280cd031e016c0609045015e1abc3d786850d5a1eb435081390c4e02d405c86690cd6081c21b815902ba020c13382e2886f069452280b90cd2199c01880df01ce115400b8a2914b610dc0b2808492373dcc1138a4712363e9a822c07300de292c8188a0ea08719a43338481090a296c7768a58a08306ac0d28a8b019a06b458a818f00b619a433390411472038408f84db161e3bb45888075090202ba820c1ab034a2a2c06681ad162a063c05c805b0cd219ac7b980e7143a0564037815d015e12042428fcd162140fe57483371499246e48d8a46a07b0ac40e480730cce1acc37580af0422166c2fa860d1e6e2d1281dc0e5033201cc1b48337207305048018aa19eee1b3a37ec7770df9080e333866b15422b5403d8202a043073c8105037839e0a8239cc72b0e7140d615380d520622adc15a8ad320671844175503180ee199c335827f04c140be3338fc915a640b616190009f3f3e7c057502b809e0a14814c1cf03f1409e35780ae9fd703340638a831fd6285a812cad506d22ba2811c07b14d94086333866b00f609ec131501d839a2aba807c05b018e403a808c0cd018e2a1c5408fa71425403e041806b1f1e1a92801c0e502393fde1b4824295f719ac57d4f8580c63b7257dc1ab1e691ec6039824282af01e4338866f0cd219ac15f82e3016a03540ab86f19e4a039c0c64627945601e438e86710c4e19a431d86670cd61ec40d2815702de1bc447c832b06be2732378ca2b0f620694792802f1e82199c33589431fee01e438e863b0c5e0c3c80188c71f0a1bc457d834a8de30bcc338863b0c5e19b41a98fbd06220e6438883510f42081453686f105420b4c11b5003834a3c9400e802f1e8218ec31782671fda07e47d88aa11eca03641a882bf05c53fde51580790ce2189c334863b0cce19ac0f087b1034a055c7928f4102de00bc1978f8511f2078c4634f858ce219b4333866b054a0a8c53dc2bd04c929b6333866b201d1ec638e8a2b0f620d8480147b18c7618bc0978fe306951c7e3d8871e94573fdc5358a7b145629b40938f8494db277438e8ff714c629ac11a822b202229b27fbcff70cd6407416083ad203f02d480b501d94f628ac38e863b0c5e04ac1a54ff79fee19bc3358f6505820eb480cc1af0acd3fde06e90191fed406e37e87770d5140565328fdd81aa3f4e14782e29edf16b420e4ebb823a00441224a7b8e3a0ccc0798ebb1ede04b452189dd14f6017401d8fdd14de3fdc0cf8fd30d7e1eb434b901514d6036480cc2bf202f186c1755015819e01ac212842714ea29c4809c5ad1d993f7619f8f6520193dbe7d9901314d619c433780f3030e3aec38e8361202a3f747d38a6501aa01dc199901914de3fdc15f8a431ede0b8c02e8fd314d23df413386c50566071c3cd9016a033404c53586710cde03cc0c38ebb0e3a0d8480a8fdd1f4e) (ReplayFast.packedGroup 6 0x28fe3619002947329f40d48a6294630e641038545037606c2516c335040e030405c86690c7618bc333866b0c72299c5418f5903520d4455f8ad10d3614545648eed08aa2b1c279803309b6099455b836912611a6e334866b209e0e6c49b4681818217d63339000873f03940388f5e866b19ac1cf833307520cd419b85f514721a0c1038a6f01ca01c406680b900b619a43338a2d00d61a5c3d68681002e0f0422a869b162128b605a80b9006e00e401f8a1d145a2c3234dc20714de01c4066818f00b601ac34b869b0f5a1ea434086e3002e06d41e28a31161928e606080b90cce19ac0e181c91ff11a0e0d9820703621a0c58684270ab62c4a341c20714de03940d981b1019a063c02d8683023e1afc3d686df036a28c605a80b902be058451c8a1d009a28b623a80988d0702f4268855b1626135c3418b0e8beb081c335833307520cdc53780e5036606c4066818f017a016c0ae81b50dc61ea434d86c30bea047c268855b1626135c2138b0f161a1a0e1e484168beb19c433781b3040e06240ae866b06660ea419b8a6f03621514066805b00d600f41158a3f207d0cd6335839f06660ea40668207031e299c55f807101ca0cd41cd8abd0bea05747af45f5840e299c05a80b90cd621dc0af81611462285c026812b01322b3423a8ac3084e24921cfc0cd040e063c05a80c100b60e7c2fa8a6700e2400c35f86c50f5a1e6c35086b30d0602bc5168a9d007a08c455c82e3206a099c79b8a16945b081c5338071019a02d406082d915723e9c1718a1704ce00e479b46839f8e2b440d78abf076a40bc55c45f5840e02d4060822b0bea405c53545f5831e08ac066805b00e2400c362879b0d661bac2fa82270d0517d602d818f20061b143cd86bf0f5a1a845168aab019a02d4060805b044e0b8c17582671fba17d415c861115653f7603880c10172199c33581c3000a099450c8f3782c2020a2fac6b300e2063c05786eb018219a4333866b0422166c3068ab30bea26d44a1813d111d2ace571902115692aae02d818f20061b143cd86fb0dd61acc03880cd016a030433381c9056202bc108859b05c618341338245048640f42fa8369035e2c5a516c0cd031e02d4060805b145a01c480186c50f361acc37586fb0456089c341903105c60bac7ee8267153e07241588611048a02bc10885f515691a0e0c780c10cce080c0e482b1015e0844544859b0c1a2be21cfc1b3040e19c43378189073e28b403886710cde06cc103818900b6063c5169003044e08ac36187a90d9e03940ae80c10d06050c0a08515147e080c57b823d035e409251fc0c120623f745598a9f035e40ec5534a2d840e0304115822714591a0e0ae80cd031e1a0c48dc79b0dca06d2341c6710cde06cc103818902ba03340c780c100b61a7448d822b044e28b434180e5207128b680a8a6a923719c433781b3040e06247a1803d01822ac4115891a8d0719c433782070312061c060805b00d608ac11386831562246e7ee8af08d07013406080b90cd2199c3358eed08a211542368aab012a00cc7ee82611faa1a0c812439f8ce219bc0d9820703120574066818f00b6299c03880e520061b14361879b0f521acc367814102860e7c7a18ac8873f01c40c7863b0c5e145456881af06a22afc7fa839d087602ba103c0c1017219a4333866b035606b40d2820712360e7c5168feb157e2b44541904520822adc7f6826504ce00bc019815908aa05745648075076a2ae482590310f36285c3538082945b408c51f8f931e6e28b27c9c07300de01d47c5ca191ee73d0c56e4a2da0460e7c48d81a50356063c02d8f7315ae2a140668f93015e1ac451687a900063e2a7c9d0230182199c15d82ad15c6400456a4a2d923606948118a85019a06ac56b839f031e02d406080b900b619a433586ad0d621eb43d486a10d86047406f83b502b22b540ae82e3145a099c0414f739f260e7c48d81ab031e016c7b980031fd204741598f889ee73e4c51f839f123606ac0c780c1017a02e402d86690cce19ac7b98159005e00c406f8455023a1b143cd86b30e6e02bc15982b504362c4458b859b0b623e545874f93834a03347da80c71f262a1a7b9c1a51ee6415c0d58f7320b605740d2818f00b602bc3568a2d0f5a416436f826b036a2a1a82dc2b305522ba27b9c15d0356063c060805b0cce416c7c98a2d015e0acc15a9001162d28b61cf891b034a063c02d86ad0d621eb43d486df0d86047407081b514263dcc5164f938272189c0d280c10cce03345098f431f262a5282dc15d034a41641338156a0b3031c51f839f123606ac0c780bd00b6020c35286a30f521ebc36186af024602bc26884db05660ad45878b170b62107251fd023073e246c0d281ad0356063c05a80c10172016c334866b162a2a6457080cd00e60acc82c80af0d5a1ac43d687a90d421b0c08e83b501be000c0708af702b228fc171815d1ee6099c0418a24a0b3408c0d68ae100e6030405c86690cce19ac82c8b3d1dda115459a80310796121c0ac8b27168a057401f84231e8618245128613201e09ac57b50598182199c23f8483166a2d14398c5b10c190e7e1cf81ad0666081c568902315c204e431380c1017a02e43348667043200cc21b8455168a172459e439f840e06ac0c780c10172016c33486670cd61cc47f58abf1f8e41148208ab71fda))) (q (q (ReplayFast.packedGroup 6 0x166c7d78ecd163e00fc20e841909a20f0400b820f1f863e72558c0af0d6a201e3bb879d0bf5200e28a880710062b72403c5151561200e052866b1f2219ac1b483b9100e200c54a80c301b240be1db8af09563199c335807b1561405619b8f9c956329b41328ac9039e089c5584edd80fa19a43338455004e3b743045011a0223f6416182cd15ee08ac56850119fb20b3416182a7017614540ce80710cd2199c7fa8eed08a23d0c23184550782286c30786670c0a166c802900f958e08ac577500580b612143458aec9437033c0638a1a95db016c39a840d08462b0c1158aeca0032b547fcc22b156d3fd616682c31fe32bc47f5c22b15913fa6334866700fa11540138edc947f199c335807b04ca009451f4edd8cd2199c03e8edd08a128fe338866d0cce19ac03d826104ca030c0e78a3e9faf009c0614f91875a2c427b9c2691f813b7624780c2947f035c152439f8cd601ec33382c904ca00cc3348454840f199c1648fd6814b199c0608207073e033c06380a514d628447a19001147d2c4e53080e500b62a3e268811e8c27199c30487310c262bba052c1bb01492a065a284db14c1254e31c862f080613cc3348a4b15c2136c4cf49359e862892348cb15143a14547c8443795c2286428a8f72866b184c56a40a5873e031c0668335204619a43338a8514263d0c54a8b13153617240528399086e14540348952814b0e7c06680c714263d0c54a833520462a145898a9b0b9219a4333866b151602941b483c5126a2a3c21a8475124d02961cf80cd018e284c7a18a95066a408c5428b13153617240678a87014a081c7be80bd0ce219bc31d862f15160da452280e50d2240445408187039a0a3c0278edd1faa0d2a348c05b007a071c348824896270e7c06680c10cce2c4c3044f3195263cc43e74fe1800e01aa7eeca5314b63f4e21e84448d6f1adc057486786d2199c33588669f3b297c28a8a5a9ebf3d7c15982b5161e1cc458b4f5fa0462b5c56d8731145d3ce67e7848315c53cc60b08a20961719a43338b0f162a3bb428a8b1095573f3c28a8ae0954f136c08f4a9f88ae114252bc05b023d0e7e823839e948f02d406082e2947f0cd481182071473189c7f38a7e888b17242224a2f8566417250ac6b10f521cd41e0803300b6108c7f0840c92871344341c0e5023d10de51c8b15034e2a621cfc3350d060e7c574843700110e7e19a8683073e2a2421b8af8873f0cd4811868315aa081c5358369018219a4333866b073e2bbc7768af10e622be4433c5c912851cc63338730887b0acc1b48013002a051c21e8248873f081c19a90231efa1a0c56a82b3031e016c05786b10f521b0c103868314d60cd48118ad506d2063c02d86710cda219c5438a4d01ca04741cf833302ba057c0b08a3314363cc414e8f3890cf100c317866b0c7206a452684f320aa2bda341c335086e016c10383350d0600248118f37076e408c7be86690cce28e45378b1715ae2c5452980e514ae063c55580af0d621ea439a86690cce2c445858eed06662c3c26d8fc28d070b6c19a90230cce0304341860900123cdc33881b3040e19bc33683b5142a29bc03f816103120a844334a15876a2c5c50a8483090e3fc250ac3b5040e29bc19a90231efa063c02d80af04621ac455387a91e62294c361833320051a0e103833520463df40c780c1017a016c338866d1ebe002479b8683053a0a840e68f43043608642d683330f9e02bc35883b50f5229bc51f8a528f9f3e7459b847f167d1a0e0d98207066a408c7be86710cde08c43e7807f0072062450a826b076a29bc529868302c2403a50ac33520460ed456b47cf866a408c103818f016a1f3c5238aa714ca28545178a9f06d20e7a3e7c335018202f431d862f039a086c10c85b70f9e0d2a7e3c6ad015d3e467a18b109ebf10dc19a4f37a0b60ab456b4b13819e184c5434acd8b4a2bba555c6690cce12042428b111dda2c3a531ca6305720aec55f4a6395a60adc58b4a599e86289a1ddc3bb167928a60388ac3142e00fc0b080848d0316748024335866a030405c86670cd629243408a4b04ca073c1138a468d030cd45248a2914c208ac3408a4c94530cd452482b11556297c8218207148619a43338a2914b6295e28a8a518b9226d2514ca63040e290c038818f0172016c33486671dda115452c83c10796167452b803f0846103439987350f5e1ea434286b1002e02bc07180cd045a28a4522812714a12aae19a82070c7618bc33581af06a2294c5218a490456089c5268a472042292c1b48aab04162402555c335149208ac5268681040e290c0d78a53044e291c8108a4b06d2298c03882b703522914066818f00b619ac5668aab127d2b3653086690c6e18bc333866b049224ec37b85b50f5e3bb43578a5b090602ba555c6690c6e18bc3338a610b6a17247768a5a94c7030405c86670cd6070c0e48265149528c633486670906121c8264a2d8b922b5a19ac335040e03045188a39145a29bc7ac8a62947306a40d78a8a945b01c45188a2d066a063c05a80c100b619ac51c822b044e2aac7ac83a9150e412419982eb1fa60ac47c890509557411c5744a39962a3d6454c4a31945a0cd41038a3114722aac05a80c10456405c57b4aab80e20cdc15b818f016a030402d81a920061b143cd86fb0456089c543904905c607241b482670485) (ReplayFast.packedGroup 6 0x16c7e788030e6a1ea435880af054e3b745174335811202941038335144a121c3e784831e72019403d8a6d1f9208ac57882bd14b1289619a82bb0336022403880a500b619a405786b10f521b0c51290231286292a401c0a500b619a42ab84d1081610944014a25866a02245128a9f0112066c15d807100b602bc35887a90d862acc56cc0a500b619a452489439286155a559c2bb00b602bc35887a90d860e6405286690aae13441158aab80b640fc0918a4c953f01ec05286670cd62a6615e8265004a296606e80c2944b0aec038819b014a19a455b8a25149528562688556866b02241038ae300f629b45698335142928962ab80e5066e21962688fc2866b2b8c03d8a6d15a6089c5594207833601c402d8667144a408c16687310c122b6c10388650e6a1ea435880af055a0cd2512c0a5038624d480042078d22081c56d469188fe1a4249dc2ad056e2ae249ac2c9147d219633480a50aae134402d86670d220f1c209840b0b36109430682c91007156c56f4691840e2b720e1c667205904fe07283371f85022633486672022022409f8eed166a070c4328803162a3dfc5a282b5090e01c4052805b0cd602bc35887a90d861a4456882cb07620ccc8018a5e90072194038819b10052196063893490072d1415a86670cd23bb459a848700fa016c05786ad0f5a1a844018af71e861cbc51248038cce19a4776893b168a2cd424382b500b602bc35687ad0d2e1ac43d4873510062d1459a848700b62b442ce8fe10819070e044813f15c201f45368ad110ca070a49dc6670cd23bb459a84231d962c9a432c0a5057a10da09fd01101122d1459e813f019a033c0638a9915ee28947b28b15086a2b842e4836910c9248630d8eda90cb199c335806912411ad62ce893a886b0af4818413fa02202245a28b3d090601c409c80a500b619ac09f8b15086a2b8415a86b515a20b2c1d883331f023e347ce46b581121a460e18681814a3cea21ac0a50cd63da209fd01101122d1409f902310ce2b8209fd01101122d1424180710336016c15d80af0d5e1ebc37b8ad1027e2b842e483690392092209fc08915a240445a2848300e2066c02d82bb015e04fc0e1c22b15ed04fe03d86af0f5e1a1435687ad0d420224038805b0cce19ac15e903104c209945128267038600e458f8083086a04ec00b4089a022029409f80890d021ad443280c70d220b2c21b800890cb0224808813f0d021ad41f482b500fa414c0ce807100b619a433380af0d5a1eb4350886500122ba4397869090cb04fc3408803814a1c9e15f84368d6b0674038836910060afc81c807d0cd2199c401845500660afc159905300b602bc43286b30d6a1e6c3bb87270f3a0e842fd833300c6166c10e4a29818a030a401c0a50cd6200a432d0530566016c05786ad0f5a1a8457c807d0cd2199c52c872f84d62a7c58f4681811204fc808872f10ca1a040638691058240e2340d011027e0224397886507d201f4334866708aa0f2c1e082a71dda414c0ce807100b602bc35887a90e6a1a04160900f200a16740364681a0220fa402d8b0b157e1a045864865847a0e641b482d10cd6186c4a2472f827e0294397843720711cbe044901110ca0fa415a86670cd204fc776807d20a6067403880a500b602bc35686b10f5a1ea4350872f201e3d0c765845108aa115c01383c101862bb406d859d14522a0a397c72f027d10de03e86690cce10da432c13f01120294335836910073fa44a2472f8cce19a403e80a5086f0374107cfd708a90226052866b0112083c8118f5d15ad083e044820f086e0b1c15e8abf0d1708ac5744437841e04fc03e86690cce19ac7c843e981522c5a107c0890cce19a409f8eed2022414c0ce807100b62b8c55b8ad705720fa4817868b041d0fa60448ad705824002107c6c3014a19ac1d8833310ca292a044c13f00fa4044829819d00e2016c33886690cda199c10782a708a2115422b803300420f041e5808920460afc5558ad915aa00fc21180cf086e02bc03f86ad05421eb4350872f010e0fa47d8858303f9022609f807d0cd2199c107845500660a9c3358803057a098c04490399e86286a044c2672022199c334813f00fa1144829819d0cd640d47a1808909162512044c07100b602bc35687ad0d42199c03e866908a2115c09e80891f9a285c2ce8ab0a06b2b4c50ac22b15f1200e8088ae31006031c21b420f827e01f48089053033a01c402d86690cce40bc107806320462aac51780af1d962b6450a8454a05f01f405286670cd60314063843704ca405601280c2841f40441cc8a630cce19a409f807d20a60674038805b0cd602bc35687ad0d42083c4018f9184ca00cc22a4b1f8072021a401d01120a601c40ce839914c6016c05786ad0f5a1a8431786670cd204fc77686370b6a01f43358aab156e167449f813d086e00e454f8084841f01f403886690cce19ac571826104ca099c01981cf08a62ad422b8469007a021c513413f8a2a200c09f8b1105960b047f8413f8a2a200c09f82bf205d04fe28a813f15ba0da45649015073218ec317866b06a2240209fc803054e02ec808851520a60674038805b058e29b415e8b1115922bc406780af0d661e6c393813f202a0e8209fd01120a601c40ce8803054e016c28a82bd15e2033c05786af0f5e1a1405d8a6d15922cfc05f813f1562)) (q (ReplayFast.packedGroup 6 0x2b5245bc2c7147d080e0048ab915f219c433486370c5e19b4333866b080616742da89af1266089c101823d0b92090457888b71e860a82101cad5058e080a493c6bf10870314044807100b62ba40cd893715f20aec05786af0d621acc3d787a90f361b3437b87410d861dd44218687124e408c7e98ad4924f2ba40cd808915722a542a48af69087031449b8089124e408c4218ad4926f031404480a50cd219ac49a9025126d1a1e33486670d0d01b6115806c952b0294334855709a22aaa549c0a51269249e201862f0c6e16d43348ab9124e2be2545caf709b62932421ca8715d104ee531813b1ed5031606282bf00c60224052866901ba210c0614a878cd219ac37d4a83815e1ad4357468389a2016c3418a4a94af0f1c2224a2d8336067458a40c5814a19ac79a8a1301ba022405286690cce070c1f48a57161e01947768b11107a030c15e80c4907b19a4333807b145a20f252bc3e9157e19a431b862f080616742da89b090f319a404481390ce219bc3e78f431d96157c2ad818916363cc4598842710f1284e04489438c7618bc1a8869a927b037422849278b3a26c237dc369126d1ad63d7874088a301ec15e80c2866b01f4228424985c2030a062ca5115ad0226052866b0112031412480cd019e23fc79a83348493029433582491eba1bec12490230d6a03143348667161e2ba477687311e6e3fbc49346fb849202242af86fb1eda1c9e2ad81348df70b4c35a8249057e184c0528727018a3fbc4a142498cd20224052855709a204e412485f30df624f409d855f1f6601b4509822b1511284e038805b015e1ac43d486c3045629340728a56927b1a0437dc2490be61ad406286690cce2c3c49e8eed1fdd092606283e904920fa435fc2cf014a3d32124c089018a19a4052855703861ad426880710cce2afc5878ae911fe3bb449a8f7903222c445298ad7124e10ec07281c914ae1afc36287ad0f361b7c37d81b5027a09224a1cf5f124d250628384ee927b298c493c0890cd202942ab84d1018a01c402d8a5301ca0664491c0af1f0e047a003c0af0d5a1ac43d687a90d2e1cd40358007081523fe2af8a8a8d6b100c04480a50d6921d606e86ce8d6b19a42ab862f0c723f42218c6691dc104fe335893c82770abc15c8ab8818b0224052863b0c5e199c33583990276031406680cf018e0cd409f83690d6a01dc21886cf1442157c54a8a8303860d445228a9b10c70cdc2e488fe8863022409d80cd018e1ad403b80cf066a04fc1b480c5014a1b3c7a184308d9f018c15f80c28d6b157c5094431880618dc31786670cd6070c2da855f152a2a6c54185c90d690cd62af8a86827f157c5428435142504ee19a8369027e04ec21886690cce0224776823d027219c4337866d0cd61b3c0e18aef144201fc135855f05422a4c0c4816110c51b3e333807d0cd2114477681390ce219bc3358a2100fe157c2458f31031221d2218c089027e10c419a443d859a3b72218c07d0cd2199c22a83cb08a20da4335855b0916248c2128423164504ee3348089014a04fc2ab84d100fa199c22a83cb0782114422b8eed066a0acc0cd807100b602bc35686b10f5a1ea435087350d8610c458d803f02762b643938aef144209ac043413b827e01f43348667011211541e58eed014a0f042ab84d1066a0acc038819b00b602bc35687ad0d621ea439a8431163600fc35787af0d0a1a840e4801702763f32218c05b08161094211855b164504fe19a83690336022403880a500b619a409f855709a210f42188b2d00ca296c072811f0d861ea43678141124e157c54a8161076a288c5788077057e2962398c2cd0e61249e52d83990c7618bc3358ac906a217d619b890088630cd409f83690cce19ac218843b124e122c4a0443d880611fc3e78ff51fb104fe19a82b30336022403880a500b619a405786b10f521b0c09f88671286296a09fc43d066a0acc038819b00b602bc35887a90d8602242fa8a9f027d2ace1668fde8beb19a40528b130aad04fe3348089014a155c2688335056601c40cd805b015e1ac43d486c306d2199c56c813f14c217d456f87e784562b322fac2c30be904fe0cd8071027d17d61cc80a50c7618bc33585f5166e019452c835114c20cdc3f3443d866a0da4044866b087a219c4928803884a156c59d443d900610f459f8a9f859a3f6221ec335056601c40cd805b015e1ac43d487350d5e1ebc37b86cd01120294334843d15860b3454f855690072acc7f88335056601c40cd805b015e1ac43d487350d5e1ebc37b86cd047a0e6404480a50cd2199c21e88030aae0b4426884130b362b7e307860495870cd415980710336016c05786b10f521cd435787af0dee1b34044843d10052ace3338ab3205a2cfa559c335056601c40cd805b015e1ac43d487350d5e1ebc37b86cd01120294334843d1006155c1618a9f89a2102c2ad84251685200e052805b0cd2199c2ab84d10816104c212859b0c1a156c5a143358336022403886690cce19ac19a807d1dda11540198803144a29b41cf8265057a403c2439034944b02942178fcf090e2b8c76e855f05862a141da8ad4900719a4052855709a201f4333845507960f040198eed0732016c335880314da0e7c1328a63057a02bc35887a90e6a40d4807805b0816104c211859d1585200e33480a500fa199c22a83c1085e) (ReplayFast.packedGroup 6 0x1a0c530444380b62b7452d8b3d00e6136c491441995e22b542e48af8840f100c4258669014a18bc20186390dee022453180c5086e01e441e86690cd602940ad80df08061f3c02d8419015e1ac43d486c30ffa02240628a63086e19a43358079014a056c06f883d08061f3c1158206883318e4317840309e618dc2da8075167e296c59e8faf09b620d2103caf1207e293454580751f85022600a80a50cd219ac221808900c60b343988a7500f23d6c0ad80c301ce1d02044c207033e0654044855f1489081e062843700f202947ad883d0cd219ac0ad802301ce219416480df1276016c103855709a2106455b8a49159201cc08f86c50f361acc43c80ae883319a405280c5088610dc03c866b02b6008c01887e70456106457747e7888608ac3f348798c7618bc1a880150c4e10ec34d47e7818a2b32103c0c5088610dc03c80a50cd219ac0ad80230062081c56385a50831081e0628443086e01e4052883d0cd219ac0ad802301be00c449d822b018a2bc4577903f149a081c03a8fc30fce134420f4865814a030c3a0c6710cde2192221c0a50ce219bc334866b088601e47ad815b0046039c3a082cd0186219606d80d703191d0620184431096031441e8fd905921d047f8484b814a19a43178639033e06540448a450aae1574277483d814a03340678b0714351d061e3847f00ea24ec334866b00f202940ad80df00b602bc35786b10f5e1ea434286c320021d043feca491f7e047a3a0c6690cd601e4052815b01ce037c02d81c9002e00ec1158a328def25042ab44438cce2acc0628437802a4032090d05b1e6e2b52062c0150c4e029433486670cd6070c0908a6f07d201e40ad8031018a17241ddc4551621031609080c5057a2b5a090c1c3014a048481182bf077610da090c015014a19a4333866b0886048403e8eed088b115453a803102b5048622181c314c6005431380a500b619a431d862f0cd61bdc03c815b07760d44011803101be0af4222855709a21afc3fe85c915922cb452d81c9066e1d0409047fd95ba292c0cf85488d7f016c5308ae315a62cdc0cf833703921afc3a0c6c50f361bac108859b0831111615e866b002a189c04484450a923f3c5648a5b066e2404120889d05be24722a4c6690cd601e4052815b01be0054313805b00ea120c2e48ab714960cdc08e86c50f361acc05780cd018e2a147a08a18888b0224334866b00f202940ad80df00b62b8c5a286bf00e6414c362879b0d66152405744438cd202942218557080618bc31c8940888718bc0e18637080616d45318015014a016c33486670112110c217807d08aa00c41e083cb1e4a29c453f8fab0846121c206884d0e6a1ea435880af018e3d0c50844438c5e070c31b84030b6a298c00a8627014a18ec31c87cf0e820eec1a884f3057a110c03987fd0b923ebc59e844514b51ff6334866b00f202940ad80df011229845408ad3066e3f0c2a4c0cd018e15223a0c62f0c6e100c2da8015014a29fc533872f01ba167403d82bd1096030a1ddc6710cde19a433583ba8e5f005451c46fb80e63f0a21bc0150c4e029453f84371fcd111626d89a4888718bc31b84030b6a111422146f7802a189c53f8a671fce40841138a648d9b0cdc34746bf80b629843098ad28d23067c5308a5b0d0717245254613866e04722a4ca9b1e82289a222cae30b3a2ada221cab714960cdc48b43bb80f23d6c0ad802301ce030c06a80d90319090e7b38696818b005405286690cce19ac5378ad700f23dd40ad4089833e068c52f406d859e3d6200ac015011219a40348956802b031400a806d048602a4004814504563f22121c6bf00d9081e578848115ed01b604486690cd601b437d8015040e414c33486671fde0fa458a8eed090e21e2103ca9f040e284c49b4207802a03140528207059a184c76e847f15e1081e0628a1315d101b600a80c50cd2199c0369053028a080c2438483040e157c43c8a311dda0ed458842078cd2199c1dd420395c601ec5368f56828b2a2457c406d802a0314052893515ae01b47e7842f0902081c570406d890a1a445128ae0802b03141018015028a002403641458d7e005610180c5011201c402d86690cce249c2a490231e6e02bc35787af0d9a1bdc3a088b70d061cbc0a283e9161e3bb4588883d0b9211142218013002a115c0a1824502ba099c1358a1d01ae02720a2cf37124e01c4334866b06d21ff40a381450022038c072815d0486099c135826914423f74432472f8d0622dc493807100b6080c062854920463cdc05786af0f5e1d0435687ad0d420224334866712a60fa452b8b1100fa3d0c3978a1c92a71a0c0448a8690cb29045138ab500a626ba341c92700e2016c10180c50a92408c79b80af0d621ea4361886515b61a0c499c0631edd21962a4902315ae249c10180c51e6e0224052869b204601c4334833312a6292c2ab80e510c922de54f8549924e01c402d88b714c602bc359879b0eea1ac43d486c3011224cc56c854915a126be06b8096926708ac10148b7924e080c062893320b622da49bc22b157d24ce10180c515263fe2493c19b032223fc51648b7811201c402d86690cd602bc35787af0d9a1bdc1158abf06d21ff40a3814500220574121826704d609a450b8fa91539210e22b84928407031404480a50cd2199c421892715f2080c34388b714a2)))) (q (q (q (ReplayFast.packedGroup 6 0x25a04ec077013916663238598899f192426744cb8c92132a263c649098d133632484cc8baf199c2eb45db8cce176a2e9c6670ba50cae325832a8663192c19843298c960ca2332c6450cc90e263358388870b19ac1c243818cd60e0239ac0791d71055603c815482a701e40a9415980f2056220ec0650839010e21780428e630054796472f8c963b9a394c3d11dc51c760318eb28e0b005450346ff802a280a37bc01513fd1b2e00a89fa8d8b00544fb46c3802a27c235fc01513cd1ace00a89e28d6300544f046af802a276a356c01513ad1a8e00a89d28d2311e433f468b852e19fa343c07101c6057c0a046838afe00d2340c5e10cfd189e38886138f421c120c2c4791da9060e0c2867d030517d637c87a90d86066c02f8337200515262cb83fc883f019420f44e18352155a22ac0db092510d63bb8728878308a41168bf48087029457d804282af0eac05240af8e561d1a021c043014a19ac16083ad035e005433486671da226d2021c0af014a19ac16083ad035e3d947d9807502ae408421a8f4504ce00544ee89e11da2278c4e980e500860584064808302861a840adc7ad0d95055e00a8454815f029433582c1075a06bc334866714863e740ab80af1369055e052866b05820eb40d78a431f3a3d9452286710cde19a421a8189141e058444340af83861a0a052c157014a00540ad89ff13e601d40d28f5b02de05747a0801513da276c7e289d313ae0ab402e819f00820f0404186a30f5e1abc05784810abe281a1e0c01504ce09ac7f689e882b700544f9815707810476070811c82af056c15f8921002a27cc052813902ae1c740ad902309c1055e199815b2046029400a89ff13c2276c4f48075032a017415981c31412120c2e4815704ce17e43cc879f0f521cac36186ff1d75106e03c81ad14b1056e05280790cd219ac20d81a502b600bc2a486670cd629ea2a4c0a50c7618bc1a881390e3a138600a89ff08ab27a42e481c31411106e10380a50c7618bc1a8841a888b039c01a443780ba017c524441b82721c7400a866913ce27fc4f089db00be0adc03a8195066e070c50484830b9227a47f69021086a099c4f189d30192010c0a28439122502960628207086e0294811855f083510de00a89f3086e0f02221c1cd03f910de00a89f3002a27fc0e18437014910f615f82ea886f408c00a8a0910ce27a220cc48109062d12052c0c5040e02942af801513fe005420c8a06883700544f48ed1150d029605283c187820fa220cc5151285105e283856687d300544f643c1802a0ed44f043bb8d6602ba052c0a5018b00544ee40a5802a27cc00a89ff0386298c06286710cde18ec3178351077606a40529021086a062403880150cd2199c4f389db141227844f189d300be0cdc241804302c203244378fa1087221b2052c63b0c5e0d440e180a4877718ec3178351002a19a44f389db1da20cdc4894207802a27ca101c0151411029600a80a513d1031633580c50cce01ec54c41459f3e021a062c015038628e404489f30c7618bc1a8866b06d2031456485f514b5031631d862f06a202961b480150cce19ac4f389db10c62822044c9e9002b02240528015028a031421e8008828b005403e80a50cd2199c33581450405005604480a50cd63d7400a8627018a022410382c7059e106405490010b923faa103c66b014a0eb40444203886e03163408089802a029433486670cd60224537807902b600c41dd80150112294c53786690cd601e4052815b01be008c01780c5107a189c03a8203157e408c56b81210b920fa416683c1040e06840c988ff1629081e02d8207015d0f0623f8731161d081e02d86b10f521b0c7b14203818a1a2c044c0c5014a19a433380891dda080c8118121087a212c33386691dda01f400a80a50cd61114333866900fa02943358145002a029402d866914d6290c7be8a7f019e121c05786b10f521cd421883c1079629c4211840b09a2136c2ab8a7c8407031404486670cd201f4052866b086e05160ad803108a9022600a862701120514811869101120514811872f0cd219ac03c80a502b6039c06f8031018a20f4517820700b6080c5968a5b15ba01cc20b80af20a6106c59e441780c6016c35887a90d86105a101c089028a408c39786690cd601e4052815b01ce037c01880c5107a28bc103805b00ea080c05787cf0902120c5a2841b8aae157c27081308407005431390230d06018c02d86b10f521b0c10185c915b6105e08f84d1082d080e35887a90d86018c02d8b37023e13442d6841a828b031405284371eb605140cf8195037a29120a2c0c5040e05147f58686828b022453180c5040e10dc221823d0a92051424182028a933fb413380750cd219ac03c80a502b6037c7ad815d107a016c05786ad0d621eb43d486a10d86152411590450106285c1428fe48a93016c52686131571110e334866b00f202940ad80df0062008c2a486be840f022406280150c4e081c811872f107a1a4439786690cd601e4052815b01ce28bc20187cf00b6110c3628add147a01cc01d80af0d5a1eb434b880300d51b16334866b00f202940ad80df145e0054313805b00ea1a0c05786b10f521b0c547855688871cbc334866b00f202940ad80df08061f3c00a862700b6110c03a80af0d621ea436186830d8a1724540811e8d8b016c5538ae08d07) (ReplayFast.packedGroup 6 0x19542848664993f327c0b08da29eb70b140ea821a9eaf014404d41db83b607743214f5180e60aa47ff4f4d839a086a7a0caef072a026279dc0e512453ce603a84810e7d3cde06580d116993cc60d5837d02a53cb606c8f1f834e030a235c53b08d619fa77ec61b05c93bee15e827b1de7073c12e4ef1894e139c1ea86429dcf129455a48178ada162a405cebb018601e47754809901620241f2881690170f9c1f0880a9497292c2054ee18bb617842264edd80ca13c276dc515087d3b66135808320361ec2768c5c908813b0e0cc80e5028117e62e485f89d7701ec16380c29d733bb477785e10ba91aee21384b30d7601aa759c0e101ca30ba755c2c1075d1aee35d80fa9a0f1a2c0fc492380ba248a550c0e102c606640a08aa1023d340e02b8034968b071c13687b0968715ec59fc65b0c852cf605b8608967716642f585ed013d2cd60c98f8902452cc617d839306551f3e1be87ce85db195c1af866485cb0bb405b82e4965b150c04a818c964f0d8c1954b238ad6161a58fc5110a7a159a58dc10906552c5e29c867e962b14e42634b13894a14aa588c0e702a52c3e16383ae9617127c2634b078a162b8257dc5dd0cfd2be61e88ee495ef17a42df4af18ef61e42200c6690cfd0fe61fc802108012bbe06b809a95db014423683cb07f52ba638a831095c718fc2cc474d8e9a1172570c533093e132256fc2fd1dd52b7624f84cc95b707cc1974ad98cba13ca56bc49d09952b5624e84c895a70bec1964ad18f1e1c02566c3f10b312b267888ffc958f19741a54ac384a60e1a55fc5730ba514d629a84490a512ae629b8ab4956f197428184ec956b05342954ab38aee15d401a4aab893e14a2124c2df04912a9e1c6867e953f06fc0dc80c2953b042c2644a9b81ee05aa54cc751152b1c2413b4a9384a61752547c25307012a2e3a6876c86df0bcc1b74a89839e097a543c07500de1172542c07500e62a062b685ca94fb126428d4a7b803a07e2538c5350a5d29be1e48ee294db014404c4a6b864a014c0ff4a6594d606645324a6b94d6340c0d08d7a94d7067c0cd81a31a0d29960ce819b1a8529860d48a5f81b6030a52dc1650105295e325864703fd294e2bc85d294a314f40c64a4d807e108c2068a4b848601aa524ca451cba109c72a4a458846109472b4a438bde11f2520c5230e6928fe0cf83371ef528f625285310a9e14a251cc0e7034a05bc0a949e78bbe279a519c1531e7a03bc29446838b021a0a518c2930cfd28be1ea83d30c8528b61c98328853f0a5414f45178932145a513c15d061e03e2512c2fb065128867f9862704e5287606e901693ff03744ff4a1b85820b8a50bc1610369284e2f085d894230b0c1714a0f81ba186c2494a098c3219fa503c56b0b15280e148828d1da927fe160901693e70b044f949e9835e27a24fdc60b0c1215e42ec49f78786102a4f9c1af14b127c60da80851f5a1b824f6c7b307fd138628984e093d30b3c06149e78ae617624f1c6bd0d4927862ee85d893bb3aac2448ea882ff3e3c35e8f7702fe01aa4edc2f306d5275e29f84c886370c6c0ff49d3823e3d1c10849af9dd2005a4a9c6150cfd250e1998364928300cc1fe493b8c8a19fa49bc11f15ce1ae249ac4db02492486167860a9237047c550814291ff0ccc7e148b78a7e19fa443c68d0e1506160c28098853f11e404d429b853e19ec14d48798b2e0ffa437c08312361a9a436c0d7012d219e1e483fc90cb035c23a809a90c70f241ff484b8dfa091241ec5e3054105fe07d84f7023d05f60be817f0cfd1ece1e783cd0c8511ee027829908f6026a345c2990d151ebe38b870a869f198c2e14347868e18d41a7414580de0512275c4eb09d91eb61e885a88f57043476c47a980e63fda2a6c4890a991e9e0308fca8f4b12047ca47a38cd63bca08ec19302391e860328a588f3f01bc58f479d802a3b423cdc0531fa901ae02d806a828301c40a0408780de021a045c06f011509160398244828701c40a1414780e2051a207c061081d1036030840c810701bc041444180ea1102205c0610815104e030841288230184208421180be0842092c05d0249047e02e811e82470174091443f80ea10fa042c06f0109091e03982468f031eac3d2471b8f561c6a3bdc7ab0f011a263d486888ec71ea43b146bd8f521af239fc7ad1f8d1cb63d6873e8e2b1cb438a47098e5a1c22379c72d0de51b7639686dc8edf1dec3b7475b8ef61d6a3a7c77b0e9d1cf63bd873c8db71dec36d47938f421e4a3c6c7a10f191d363d0874c8f071e843c1468d8f661a323c7c7b30f1d1e263d987888e571cac3cf47798e561de23b3c72b0ecd1dde3bb879c8eeb1e6c3ba47658f361d92372c79b0dc91a163d786848c471e9c311468d8f46188a00bc68d002d1a2634480168d0b1a1400b483581ca01747a8468783221a1a401c06320151ff632a8f1e8fcf01ec77d47cf80f63bf23a3c07b1de1027e03b809e813701dc04d432d8c960cb2197c64b065d08660318218889f01f4227445380fa114a2eac6670ba908860318220843b018c10e421b80c6086a10fc063043d099603d826484bb01ec12e425f80f6097a130c07b04c11d0603d8ec284c701ec13143838cd60e0a264c649099114ae334852a8bb3199c2ec452d8cd214b2297c6690a5d14a63348528813301dc04c409780ee)) (q (ReplayFast.packedGroup 6 0x301c2af8135073a329c60388570e5521265ce879b871a054a395c72b0166124c2ac8e8300ca1e6c4248f7320ee2d6c2108b58909302cc2498063004a36a483b8b510c3641a45aa8223169d1e6e39580b30926157c2ac8e8300ca018c02c8027003201bc3cd89e517b22e0c5d284210c36183c4a984d701922f5c5e88be106460ff415784870b7a250c59a479b8e5602cc2498065004a1e6c42490690c363a345e248498166124c00c802707fa0094834861b0c1e16dc2de88490b3a2fec1118bcc8f37157c2ac8e8300ca3dcc30d860f12a630ac191879b182a167460e479b80ca10843cd8bf298573dcc2af85591d06019430d860f12a60c8c6158bf108422fca615c07f00de019402c82ab1e6e1e6c60a8b8b175e307426b8193090e248c837801308251e6e03f8f3700ca00942108045171a2ec40c98c2b10de099c137879b178930ae05e8065004600640ae816102362e745208b148e5702cc249855f0ab23a0c05e806500c601640138c2114022e445ee8bb5032641dc5af806f01923b1460c83c30c36183c5fb903918560aac2438f9b204e1adc7cc86b50e56104c2fb84d10b8e155c2278513184e116421f4ec58166124c0318bdd004a41a430d8ec5179141de05980191e822bbc832c5e90cfd4186059801920c13dce0328a0113f210844fa4ec584462fda746c22317e53a0e05e80650c7218bc33484ef0aad209e41383e89ceb02fc012826704ba39d45a7826916a5215e24588569ceb09ac1378bba9cb302fc05e866b075a02926d4c0270032192432383fe980f01946148c071846108460d8d7599fa34f6013801908e213141fd4cfd824e159a653c39d194e156c67e4cff808a09ac0a24cfd8256301a672c0bf01660baa668cf730111209e0138431102b010c37b4809901220541f18826994f0e746688ca699bb02cc30a84670925334621180650ab63342653c39d0ab6329c09581291b51329e0328ca719a304ac73e4ca78ac214346534cc59d1a27fc72c4ca7994e04ac73a4cb9892617ac2e24ca7819a00540318059004e00641ff83fb0c8e17ac22b846308ea19fc0958fe51aea388469e8e83194e03940cc907896f3191c2f58ec4873b01941ce907719f91ab61158ce8873b2de4211842520ee4194356806300b234046728cb919f215942b08cd120fa11cc2318cff198a0e7429484bd10f2089c66e507d804e006483dc50d07f533fe0728193019a115c231847519fe311c83cc47f0413058410450778ab641d62af8130a0e7018c5b580bf01660ae41558b7b20662db25bccb7920e6157c5b3507396f206cc838c55b026141be39b8f991dd23e6c005811ea0db18f431884eea0d717142e185710b3141a62cb8a6aa0cf14fc56a5065804e0064324864707fe28ea675c22b19d5418e0c98c2c90f3009c00c8878a0c3060404b505f80ca018c70d861b20193f9605e8023003205dc7f2838b023508260378039010a1a943508f770e7e08247bd49e382ca278a6abd05f1aae058c637505f82ca057c62f505d804e00642f385e507f9416e0cc8f3a873b02f401181551fee3c8a1b5c499096a1d4c7838fbb0a321a1c1ce836aa0b302fc05e83ae97bf018c5ef8bcb04462fe282bc1e71fe541568288b67168e05845b25051a0a22d340b18b94a0a305940af8b4aa09f07a42c649e3810a278c07d504d85720aac604861117d9412e2b58584a093009c00c859307fd41162f6867ea087195c1b08664a083135c6894a4d8786293281fc06500c62f6481ecdc30462383a818c655206140ee111822717ed40e60328c2b0b3a308281ac2f103ce15ac591864f1e9140c6032849d09dd40be50e8e64a05b195c332502597260cdc6094b2d872a2cb2810c38b0cfd3b161c98ec4a03714dc33f50179ed63ff2808c22b044e3752571c5ed03e62b8c194500f80ca30041138de8a01b0194600900b84563922802c019004a07fc1c881fca007009c232851f0899400632e8a2e9db30c0c1c683828da70f0c210840a8da316b47a6446d88da148e1e5844c8283148c79140059e3a0862001c36904d600140a0800300223b62002c6d30da21bf435387a9000a020a7fcc09701363fde1c78ec49feb14540a34ed985523b627f8c19901ca04927f7c3d90c853fae05980b10796015401a4fe9856208427f3c19f02493f960bb8b109fc30e540c48a5101ce3c8a7efc063043600ac06147698ed205a20b6c08102d93f7624e8fd98cba190a7ebc3e51fab15b42c24b3186ba2cc27e9c4a50a522be42794fd187c616127e7c49f0abe15942958a3915c13f360d38eba9f9719ec33c8189030e013404d4fc988b63f1e3a787849f8b15cc12685d49f7f0e542f78095054105b60b68f0b09713ece0f282db04f13ec62868ae09cff014404f4e779cee30242118e7e9f5f2f4c70c84231c353eae7058e1d0b92388a574c56d0b0e2ba43c34fa980ee01ec2f681f305453e8628786649c2b172470a4f9f805608627cec5110cc9188e3118f958eb612d27c8c5e50cfd3e360d981669ecb3d943894f898b0e3e1e3c187109f030bc41894f7f8a723de627f8ad49baf331c0b08c32992b09b41348c9498eb31d41358dd69eeb15b42c34f6980fa01e42998f689edf10e42e54f6b8e2a1d727b4c49f0a5d35be0f28b22993f327c6b74f658eb612da7b1c1bd03113d7e32a86649ebb) (ReplayFast.packedGroup 6 0x3ec0248047182a2f1409880b308f601944fc86cb02f91ae60328b8d01c21ae45ce8199126e27ba35cc04100ca2e34070806317b202fc05e802302aa3c8c0ae80fb0d721af457386a5147e047c60680a303260df40418bb117ce099c1358a459e0a2fca4f8c4f500ca2b84410854f09e127be020816301f5212605e80231091214e0328b8d017a008c0cf8199181a2e74424c17306e6054a41bc02700322912343c065171a064c070806317b202fc05e8059106e06d437186e11eee1d0c08e8a3f066630341d3836706e61a1c5ce483780ca05945ad80bd01660194011801902ba057c4248096903f05944f847cb803200941908d068d5b08243e580f30d5a04c40328c010cc6214a356c20900ca2e343e58bb100c62f64245861b17e61ab4199833720b230323e5c065171a157c2b28c2309aa3082356c065171a02cc02c80190326034408e8f770dc606d40ae816501322d6a1cec63d09990826356881f04120e742b2812b16cd0e7610486ad103e15945d54209906e1ab4104881f073a01940cb87cb0d8627bc5b78c0117fe12141e1856116c62d945ab89d520c206041c88cf696cb1aac0598059004601bc06480450d6e413415b82b109262ff45f28457010a05740b08f3117312d8e0328c01170e136c24280bf0e72104c2cd859d0fa230223e5c6ad103e01943e5812b16e9275633f80b308f241dc24947cb903e15843e58511197120ce05984930bca20223e5c39d0f3a207c10486ad106e1f2c419867e8f3b151405e8065004e008c31c862f0cd21abc2188f2509e6136c3ce8830906704ac4ea47d18c1e182a3e6c6af13b215843318cd48f971f2c0958b628f97136c24281970f961f3419080590cc604ac5a3907300de03241dd83651dd20ccc09147cd86420064012829703f11f2e26d85450cf612140cb80b30032198c3e58f41091641aa3e5c0bf0f9628740958b6c8f9703441558ce10f9604ac5b947cb8cf602f401187cb072a0e341c88cf702a62d1c5b2806f1e751f2e3e6883309fe16643e583e50fa1338673a838b071e33dc5b4826f168d20de356881f00c62f4c0958b6a8d5b207c0328063106e1ab470d812b19c1335665c867e8d5b20dc00a881f00ca33542b086ad19da2bfc33f8cef19ee0c9c8074cf780460064286811a99df00640128395072607e480746ad817e01940958a1d0d59335640f8cd519d7198c65c4cd599aa00fc41b881f073a02fc059806500b2009469c861519ba15940d084931cf2369c22b85ef0bc211e424080cd04be328c71e82b1028a09ac1738e48997302cc30a8cb899ab20dc104881f00ca39c40958cf4906f108c1ce8209103e335426d883699c7151c3bc86c899ab34dc0958cb68413207c0138019041241ea669c19703422dfa104c81f0412198c2458852999708ac61c4ca7845608c46694a31844e335242bc0bf016628c4171483380ca18f431884f2898302f40118f23071e0552104cda9103e0e74032802700321304672883307f6115c231847510ae33b469c8e7919460684240820896ef1d7438a83188413019460080c700c6386c69c86c300b215946d3867f1fca08246b84857804e006441983fb08c6339426086c31b52207c1ce854510ae2dbc5c38c0309b619fc7f28507173214b428a883090af20cc40f839d00c621e441b84db1a42089c68b48378a0e144441c4833903e130c4198565199520ce0d9812e90571b243bc854a8983207c01380190982215a40fc027003220cc40f882b106e2916238853907f520de032882d905a30042138e70905b10942108bfe9057207c419806519de301473d8d3d084639ca40fc8330a7220b41ce85451dba20cc29d85390a7a009c00c83fb1056008c41b811b06c60c94031881f07c2306471482271be920ae0118019148a046c1b1882b107129160328a4516ea109c67a4a45884a10845b9483780ca2ddc67d842319ed0826072820890670e74653872b106620dc2128ce3148a33aa671c54500c633f46714ca7873a20dc2a2806500c6329c67e8ce0994f0e7439588370a8a01946538cfd19d1329e1158832928708ac716483790661cac03188371c3e08ac726483780ca018c212900d1c3520ce1ce85451dba01944a18c01180a134c2108bff106e018c5e980651802009c00c848b0c1e0ff44198c0892870e74522894296f71b2c33f4a458a8a33f24a1c39d0a8a3b740328b7516c62ddc26d842116e620dc0318b6b00ca2dd401380190916183c1fe8b7b106716dc2ce8832873b0e74395c0bf14390e76653872b128610942118063073a38a41158a44873b0e74653872b1286109403180251bfa39347099069044e377a6fec39d194e1cac4a1842500c600946fe8e1f20d208c46e34dfd84561caa6bac1e90632301e7c3858c92871cac65380651286018c71680bf180e08ac6ba4c07994e01944a1839d0e56018c7168e7b004a41a41138dfc92870e74653872b1286157c603813499cb02cc239905d0925301e3958427073a329c0128c071c4e33948348c1c9c4f186c0328063004a2924707906916b1301e3958427194e02fc0328c0719ca35d650e8a4899cb01940318c2b8456389a603c39d0e5600948348c1d180d20ae27b882a983b0b4c115903e980f01940318ce51c1e2d661138dda928701947528e7d084e35d474d48578a760fea395c39d194e))) (q (q (ReplayFast.packedGroup 6 0x2e7a203c6c1080e409a36fc6e30dbe3ddc39f8407880e047a07ec0f502fe04b402380b300320054211876101fa0a54546879b1b3a0a7c2b088568f37018c00a82950456364a07ec761008e108c10480f502fe04b407080630f36364c63480fd1b061cac1188d8e8f3702fc50e876101ea05fc104879b025a08ac0708c6b044e03f46c2479b8ec2011c21180f502fe04b41158d9c8ec303d42b080470846082407a87610456064c066803b01c202fc01380190ab614343d8879b07f6115c245881f017e02cc11382eb10f231ca3cdc19301c21e6c7bb86e3036a059450e8c968f63064c0668015017e02cc00c82950f363ddc37181b5044e057404c809709160bac575868b1bb11e6e07d8a3f19890a566d482948ec3064c06680470846082401d801501ea0384031855b0a1a141c28887610f3603ec56782951c551e6e06680150166018c00c8f770dc606d40ae8099012e122c23c847515821a2c835476181ea156c0c9820901c2011c0318761190238ac0b28f4f01f51d8607a855b032608240238063004e00641fd8457103e322426d88388d5301bc03a8c8481fb031c01d8027003200942cb80fd07fa07f435e845704ce1a943cf40f5841203cc09882090abe011c07a80e10d52011c21280bf00c638c4115902e8d530684242854989b620ac07d40f58412152402384d702fe3c6c2b1855f037a3b743de88391dba135c07080f3017e0d8c3ed80f501ee208427d84cf0ec21d7c7958ae701f6287407e8bde8a93082407981310412011c07080bd0166008c00c855f1dba30a40d0848509b603ec36481bd0ef21ef42a3851302aa2e840b1851516be309c2348098886b18cc3208350841b010403780e1032605c406486a50d423ddc344873f041a3dea14acce50166006423a8f41106e19fa0bfc4350aca05fc10440fb8342136c08f4047808e159407d40478412011c0bfc0f30265011e14a80fb008e1cac6728da900ca1b2c0bf8597200a3b5207ec019004a21e42cb81ff09620c3c07e43df84de020a14ac0fb008e1cac0328063025a29244a1806500c6109c61540fb808e082403280fb0f36367c1ef8549052a1aa405980190132019454886cb0a7a215a354c549052a019454886cb08ee215a2a4c06515221b2c05f80b30032025c04d854310ae185c17343df80ca00ec63780c707be1524352808304ce1ab22a4c0651a1e03840318d951eee28fc4ff8daa87bf01946378d0f01c2018c6ca803b017e02f4059802302ba355c0a98367044e362c171826704f6366403180651b2a072415880c700de016401380190f621be437e86890d52089c3cf8d8b08ae0f7c2a48dae8f37011c07d806500c608ac6ca447b817e02f41b983a6886b0824079812e85d302f40598023003205e43cd809681f703ec0c98065032e352c10480f320e105fe60e80650fe903ee023820901e602cc00c847b0dc60ba407d867b1e82122c23a813102fe025c288829720d505fe05f80b300ca00640128b2d07260b9c0fc87f881f703ec066803b00ca1b2c03184351a4a2b14070817f0d0e38b221ac0650d9603cc113843502621a1e2b089d4886b019400c802514ae2ab2174c20901e610d452882e9026214443e14435808e0824066803b0dc23eb403280b3086a1a1c52d808504ce115c249905f0d5a1ae43fccc1d0feb2d6481f46b98032009419081f88d5b02fc05982e28d0f019405f8063190608ac50e8c98886b02fc05e80b300ca018c011815d02ca355c641815304560e3421a447b808e082406680bf017a02cc0328023036a05740b280fb1aae054c174838d06e632a41da843585c63262174c0bd02ba008c0328209008e03ec6ab81550a62059465182e919ca32b42138ceb195d0ba60328a1f16f503ee0af815d00ca1b2c05e80b30046006404c853b08ea03ec1748155086a2c644ea44358166006404c84690a7601943658427086a18ac597855b0a5110d60598019013214ec4ea42e980ca1b2c53989d481f702cc0ae8019012e057c05e806500c6008c14b838d02a6357c1138d64808f01943658209017e02cc00c89f918022e3407086ad008e308407d8bb10326047c7bb86e30ac210d406480d116b62fcc4ea82931e82122c17444358ac201945c6819313f21b2c0da868702ca27545ad417182ca05c21d0c0b300320a1404b417d80e6072434241718192021207dc065008e04b4610408b8cba0d42023c065004e006402384b1096630541fd80fb02e214ec045417189ea3c6a045d04900ca27e4365867f00ca2e34070806317b202f40118853023e1b1c21a808b173a054c4248367181a0adc19b83a0811701945c680e1023e1b047958fad004e00641fd8457011611d45ad408b81c201045508163011603e41b38267061e0e5a07dc0470962009c00c8065096630541fd845720922e3407080f3017e05742a180fb16b601040be8171173a062c0cc8395023e1b047d68085019629120bec06516b603cc5d8818d01921a1a0b8c06513f21b2c0b9867e81f7009c00c847507f5011e03284f501e602f401189f10d722d6c0238b9d02aa05c4098404780ca03cc4f886b916b613d44fc86cb016600640238099012e17bc07d847702fa20c409e8aa70ff105f62f79067104604f455387f481f71ef483387ba808f01945c680e10332047c3608f2b0d722d6c27a80f302ba) (ReplayFast.packedGroup 6 0x1bc039861303c609da35ec07500e6215454387490f1e172c2b785b910991ae603a806f0bda17a44238a850f2a1d3c22f83e3101d1ad642785e90fa911760f4845d04ed1a960e6821888bb1c1c3a7845c8d1f1a3c2f285eb10391a3e34788190bce211a347c06f00e61a3c35285e70bc2213c3eb8a8503d21ab654a87968d4b1a3c0378073103a1f242ee81e9103609dc5688a848d1f17a42f7881c86930c0c1a445878fc617a43e385e50fbe17743f08a850f221dec2b681e50b0d1a1e1c583808d0b0afc10f460784722c8c2e3c77f0ddd001e017801d03fd00060038001001e292a293c33d043913060e6821c88f73b842ea440785fa0e2c1c1440581ae02721efc2c90b9e181a1b5c1c91fd10d06029811a85eb0f9c40b42e981ee0f9c51d42b78a72132214ac65d0cb6107a0a0c0ef028108360e781fc841314c424f852a82ff06b4588417d8c861ecc0b8c57d0069056e2d28ee481fb07543f340f9a07a08ac5ac40e387222b8a059c2e30bd20baa02cc53d072a4192024c2530539011e15f821a8033018c0238049003201642128d270e5608ac69840598d5e018c4ec8b91170610845c58ce50e562e1441b867f01f2088c5c040418a86063200cc04902fe011c10480190846010402c803b0ac2156c2b286af016619fc3438ce51a1a351c62880cd032e1854421881e80b336a452a40418ab61594031804100b2065c694872b045634ca02cc06300b101062b2806300820166684872b0456342a020c42300c6010402c8d230e5608ac69640598d5e018c14a8c4d0e5608ac6274041819a00ec0318165103e21bc22b82670d5a1ae4020822b0462344a020c42320fa34b200cc55b0aca0124357817f008e08244ec8b7f1726334c07e83a100321d840208b488033121435780b300320a547a082e91716115c2348b7d07862e3c071815f0a2a10fc7b081428083012435789d9008e05fc07e83a10aca156c5c98cd3090a2dfc1048041019205940318b8300b21cac5c282ab204e3eb41ef80831702099c35c40fd8cf61f3207cc597200903d6315862509e502b624c84b4814f010440f404981ea08240bf804701fa0124053820d07ba04b483e84570e56010403784f501c2018c02c80ad174a2f445ed819302ca03240b8847f078e278c35286a10d7a3ddc344815b0e5a1cfc07c80fb05ea10fc154836a815b01fc02c80ad17522ecc79b82ab08fe0f1c0be81a10d0905f602c80ad008201fc03780e100461a3c20383371f5a05f45d68085174e05747989050815b010403780e1032603240568170841b396409680e100c60a545ae8b4d16a201d423f872b16aa0aac3dd84db0ab62d82053c049014e03d2056c6a51f5a3ddc203811f015a1014106411d8a4a0552053c46320f9012607e80f502fe0824023872b023a04b43cd84c1056e009c21880e10ab6143423d83c30092029c40483410c8e20cc1d040a78326115c2348527014e121440f8b608a4f018c02c852717a208345aa45278326038403180d1103e2d443d88b60868302cc00c8f41068111ee0c9806317ae2fc460d82ab01a2136c24289228683009c227844d0cee10c440487b70ae611ec29383410676190a260c0e10166018c00c89df174a2ea415584c10ab62edc0d0848509b6248c79b84691e81130666e802708620e862b0867e856f0e841e182b7090a13042e383b50d0b156c5db45c78ab62fe2260c55b18250e865d78bf1076a302a08ec04701ea03f43cd872b02fe04b410480e100c6016408e84c108fe0f1c15b8bd7175e2fc460582ab0326034436642b781c2018c02c8049056e2e945d48bad0556067c51f83370d1e1b0479b8f2b0d0a05f40e28ba707422e8a15bc04901c2018c02c81930b8e2fbc5e88a3f066e0adc360868f1e561a140be80c9038a2f8c5aa8bbd074340ac51383a08b8f018c2e383b517a9171e068819301c20164155868f0f76136c2ad902489832ecc5fa83b5181d047602380f501fa1e6c395817f025a082407080bf00c60164012811d17662f6c60b8bf503260f0c02480d10556101c3a18fad0d0a05f40e28be9178e13043e7825d173e0d9c0af8ec28983099c1428a5b16b90dc61b88746823b05fc72c804701ea03f43cd872b025a082407080bf017a02cc02c801908fe0f1c3da86770cfa13041748f4108ae1b7c02487bd074e0ccc3e585c70d82047441a8b948b8f018c02c86b50d0a11042e387c30fb607240e38bb88fb7018c5e781c517751f0e05f80250512097a3dec6770cf602cc00c838d1ff11b7e070806300b22f5c5d78bf11736064c06882ab02be1b7c0da44c18f3604b407080630ab614342608bd717e2306c15584db175e1eee0c980d11245130633d867d08fa02f40118019004a20243db84c106e611ec294815306ba18f41ca87b983f216623dbc0f320a2060c3dd83e10f711ed6023817f1cb203d407e879b0e5604b410487b51cb21584286851119aa19cc32389f508fa20223dac47f01c2018c2ad8687140a277c4f289eb0f63068426d80d10556248a3cdc02700ea1e6c21886f68f371e6c3b080750f6211dc234847913fa19fa3d8c7610f6a143434387b707c227d23cdc76100e201d403789d10d462d2c5ae900319ba19fa3b0c07100de01cc05f80bd004600943b08b4b16a60de412e839502a51d860388075016600641748f4108d2)) (q (ReplayFast.packedGroup 6 0x841e5809f040231dc356c3e3129d13a62c387490d5a223c174879b05d2161c3a486ad10d613a4434479183d20f9c7e482f489d321f44218893111207a41f3844f05ea00cc01083d707961e1410084e91be637dc3ad8885092e134c25a47498a6e0e3c3a446ad85d21e6c17486ad11f210bc4c088c7010226fc1f385310e951d46298893a8e9b0f5c7f746ad85d21e6c3a8842f05d2161c42980f7109219f428f8eeb05de0c0c35680810f2224541ab83130e9a1c42356c97b0d5a07a43888783115e205a424c751085e0ba442980f702ba212445a80810f221d2c1f0895c916b25ec0f4844f006600841e5811b0402335c457c3e512951d4629887508fab079c17a475190a6212417488a701ee0574421866b119a22fc49d83e7089e00841eb83cb023614ac2748cf519f204e41b988b509a633c41dc87d48e9703dc22f874b0ea21d5c36e84b91536125409c852a8f2307a41f3879090a70ba43cd885287b300cc01083d890a70ba421788f30ada237c1f388990102117c429874a90f3020422f47b983d2020413b43178e2a0c5a356c8a7121607a417883168b0f0ba42c387b90d5a14c4449838f029a3d8a356c2e90f721e6c11e842f1306273447e88cd138607a404086ad15011ee6335844f07ae14c449d83790a551e6e3cd844f00660f661ec83cb0f71213e1fd85988ff3013c04c42e9871a19ac24587f905d2213c49d851f070a3bac1848303115e21e41d748af816a113c0108099054616f40ff484f9336122c4e687f9109d1ebe19c87af1f01213e47e884f0c8e22bc47bc0f7112522be4c189c307ce079c17a888d8f0a1e1c38a875b10aa0c5a43cc0b705be113c1508021013121be14e82a110af013c3cb48558c4212e23cbc0d701311e4617a8fc708bd0ba6174879113350ba617487918c8a213a174c2e90c8e213a174c48b0ff21e44227803100420f2c08d89bd11ee25fc44682e9109d1e4611e848b0ff210bc298884f0c5614ac09c88fd1306224c07b89c315020f9c3c887970e1e1d5c36e84b902ce18841de831290a71dec2c2484f8a6220fa424c4ad02a214aa422c1e71645210e1e8844e8ff314dc0a687f8907f19ac55348398ca616d241bc6590b69111603e84c709920f2c2224835857a0992419c0310dd920860608820906300840ff482b894e00d2414c53b127513a6282865509d1209e25c88238eb61e12410c26500661bb240fc0dd05d5207601a830b103712a432145cb8ada172c7eb4819893229f478484b4901f19144e7480d804a02fc132436f86de3c447f945cb95e2172a3c0c7810f22172a404c3e51df1200677185b48ff314ac3158669154d1fd61aa8f808fcf0fd43f0c1f50b311f6e0d280c28faf017459a47d581ee12ec78581668fa72ddc25d47cf83aa0b1413247cd81ce046a3e5c2c90c111f2629e8fe080070ab400147c3819221ba053c0c9014d1f0664a8c748f7b03340da40498bc601223dbc22d20211ed60ce8ff48f6314e47e747a98c923f723d3c1bd163d1e961608f2c8f3f0374457479d85661ea22a6c1a30a991d0615a87a68a4f01843d241d783ae149a08ec1ad02391cfe1c98b1a8e57178c7e2472381ae3d0236cc5371dcd0a7e06b829e8d9b031c3cf439f80e2199c334807514ee3bb453a807314d2408c533839f14fe18dc31786cc876319a433581590062199c79e86ed0356029205ec66b004a199c05f8265004602f47928f7d0d5e031407280650d96009c33486ed0dee11fc41380630d7e0aac3ce87050aae13440cc80a51eb23ed447f83b08d0f0bf434346bd8bbe2afa0a0c1ad02810dc616383708d73140481846b587223ea2354c10916611a3e0d68a408c270b143a045878d7a1ec222ec6130bba177c42385870d1e01bc03a80730bc611743eb461390b21ad4309806f00ea17a42f285870d5207ec63d46a98bca17a439f46138b0e1aa434784570cf21cac35c87d70c261b6439186df10021ed43e0876d0ec20cd23dac07100de05ac07b80f310520cd4227849f079613323b6c335089e00cc1eb8ab504c51ae633d86790ce619b44a946b58b0e1aa43da80d70d6a1ae434784570cf201c403a8f57013a026c02687bd0fae184c391876d0dbe20043db883f0a3629f424a84cd10511ef634785e508ae026c027807500e61ef439f8dd08f7b115c04d804f003e03f412f82bd0e7e01d46ee8bc7045637123dbc14d0a591ed62c380d70d1e115c39587b181361e6e010844e8ec319ec33c8749829a14ac3208eea8e7f079c0f187d28e571ad435cc6b90d1d1ad6347807500de01cc35a46df80e201cc1b746bd816e097c019844e8d53161c347807500de01cc35486b5909e1ad42f2884503d209dc383874f08be0f8c40646a98b0e1a3c35c86bd0bca1b7c35481fb0c2e01cc03a8dd11c7201cc03a823117d11aa636f85870d7a1a3c35c80fd0d5202dc12f81cf0c2e1caa354c5870d1e1ae407e86df0d7a179439f861703f601bc03a8c7b0d52088c64d473f81fa1a3c22b809b003e013c12f82bd0e5701d4395873f178e08ac6ee473f8446089c5fa472b9b8a38441188bda8dbf161c34786b908ae19ec038806f00e6113c19a803300420f641e885250dbe2bbc62c46df80e201bc07e826304be02dc16382c901360e0c6328c5f18ae18d4366c59d0b6a213235ec68f0d72115c35e85f08c27) (q (ReplayFast.packedGroup 6 0x14f434842e985d20e3c29e866b127617c431689528a0b0c0c320853d071e053455c852f0aa201f455680b7037a3f2a174c62d16ce0ba44e586d90c5a2d9c17e899911f6185c4db42e985d218b45b389ca88df1d247b580ac85d318b45b3830305fa0bbc174846f136e141430bc8cb03d209541f2896488df0e3c29e866b127619040a6852f08de3d8a282c4990ada239c46c88cf0ca2188a174c62d16ce2662020c0410a0a273417480410d5a141436c838f0c2d0ba635680410a0a1b644ca8969131210e44a683e305d2116a36cc54f0db1141629e838f0cd624ec2f8864512a501063568041172912de3c1858c84ab2d8c0564041808207761b08f5c81232a141c189f91dd60cfc0ee8254808319ac1c7853d1696272c5c780910caa1414335838f0a7a24ec3228f15037a159c2a28a9108f22ad4020813901e61db424a875912ee12dc1f28753158a22823acc0f312ee12dc1f287590ea61e0c7838f750a3207a446b476d8c8613bc77885a11dc91ab65c586ad0ed9185e30b89b88edb0e3c4cd876d1372273430bc61713051db61c7853d029a27e400f83831dd60b1c0128a850ed91ab655f8139029a1ab44da8997093226045be46ad957e05341c78f150ef61ab44c3861712e11ab624d8abf02720e3c356861712b2252a3bdc99f12ea22ec4c588ed07ce125c0f488f88d5b22b44b581e51d7e1dac3bd86ad102d2afe1c7853d0cd624ec1c189f91dd62afc0ee8ebd13b12e2e5c58b9495230e3c0a48a90972b122c4e74349871e05341a4838307460e945c34b938292155c3d34b8b8cd60e3c29e8b4b13962e2c335838f0a7a2d2c5c7849912b225925c7c66b071e14f45a58998971719ac1c7853d16962e2c07e83a3074a2e1c4db4b8b871e14f4335893b06922d2c4db4b87871e2a140a689f91dfe40525bfcd6f16923eca5bec4b50ea63c1c28c85450f4d2dee24c849b13092dde24680c282e315ec0b84af193fa00d2048c09115e12dce02b83fd16df00cc0fe45558c421462048c38f029a129436c8537070627e4297855507460094019844f0122202a0a5cb4313fa052a578c38f029a2bc436c491186aa2442578c55515691db6578876c8e5b129c5a146a18e5a1a825b3c5e710f92d9641182f496c7208c40b46958d2a1df247cc8f905e92d861dd87750a8d2afe1c78abe841f01f4107462387ca188a5acc1e711312d460858b4d8a1e13225a5c5e712751db629b814d0eda14b213bc1e9209e09dc5a4c7090f0d0d2629b814d071e2a1455a81b7069214b42378188967f21a47c38f74966b07a457448198972208c7ea479383d2274230bc43907ce02b440c875902721e4c30b8eea9663150408b84cf065e015c3d983fc963f28bc20f4b1b90461632587c3e712ed2bc65778a6103112b8e2538ec895a3129c3214ac59e0e1462089c11303ee0cba429c2f103c6214a55fcab5016a069c7e54ab59dd62c3c1c14aad875e3c0a553c01f00660fea550c6470ae22cfa54ac3ed0b312a4605c8348950f29d41c04255804a077c12a80c2950b01e401589f894ff0e0c1c2807b14e929de03c807b0709052e1c78a75006a052c4fc4a7586120c2c01a418b80f201dc0c54a738aee077a534cd8d076a377a533c6ed08f9296e1b2812e94af191c7c84a4b8796113a522c6470cd60c242bb8642948310e422d4a3f83c60c424dfc49d0a02131a1a4c0c1035e3c0a07ec65706060e3c1c080fd069126064df83e7130105f63358035061205f2513c3cb08a5025e0268096943f17a441f4a059f0e2c8a4f8c66b13e10d261b08348804f009c2c349fd8cb615f432149f99dd60e0c163825e93e30c0c3d449ef8c7e0e024f2c533093e131c57089e3879626f602a83fc8f3717943cd44458cb2190a100c9bd102d009e2458201093e14cc295844f0066009c010850d0889277e02b805309990f662f283d88b8f171c11b49d98c8a19ac18186570c852756181838892ef23e47ea495987ca3f5c47ccf950f09231e33e853d02aa3baa457c4971339229e1f38818910308642da42018402161a43ec66b1fed1f5602b83fe8f2303cc18c47618caa190a3a5c48d012d161e24583348403161c4cb82010bd2179c3b0858711021d2c1008587085e1e442b687d503d221f404086ad08bd223e62084db188d21f62f3896a8fab17a445647918bca263a3a5c58711c5185e11e8a808b0f08042f385e9085e1d8430b888f0bce19e447c87910e96161c4c0474b8bce179433c897701021d2c1f089588f2317a44634617885e185c3ea887d0f2208042f485e70ec2179444482010cf2185c3ea887d085e02043a583e10bca257243ec2010bd2179c3b0887d0c2e1f5410085e70bca25ec0f488af01ee223440b47d58402185c4ea88a707ce10bc7e487d4914f179c2f488a693ab17942f488be8c2f185c10085e911311d8633c876d0ec1185e10085e70bca17a447988df07ce0fe40fd81e505b6185c6ec488785e2221c3fa468d85e2193c34649d185e20c424decf870631080624582009287196c1a649379eca3e0247fc6db1f1922d632e84ec90d30bc4429c35506211d26178835503d20c4222fc45f1f8e162a2c3c3e701021d2a274c45f05d33f1c7ea42018b0e1d24274888105d21e6c1004849809e027a100c4e905d2161c471874912d622b44c7808103d2263c4b5844f0066) (ReplayFast.packedGroup 6 0x15445db41078c8e179446c84f50ae62e1c0de8a9f1232286c3078107175d2a7e32385e511b22e6c50d8a9e976f0414786825716cf17fc2ea4273848209ca05ec149017a18e458a4b138a9e2c4a50dc5670a4a060a05ec639017a132409386c283f3014c0fc47b78b6e122c3db86470bca23640478b67072605243348335014a286c5714b678c8e179446c87b71443233447e8947118a0b6c0f18a2096c706f45284ae387d22d8c35147b789161edc598810b1f611ede24585e50c8e199c0a48393071e14f457187b70ae617945ea8b6712322be4466896713920b6c72a8bb71cad2f562cc8ecd119a259c4e488fd05b6078c6ef8ddb176f141c5d9c40913552ebe81485d496631794323866702920e4c1c78573166216642918bad8c1e1af25d3c3ef094213325cfc5fd0ba9206e32c881a952317945484b9b8ae62a7c556c5e50b32015455647c18f8238d4645826f1b952ae603e8ab8955b1794556884e97332e6471d8c9d04da377a5cccb9904d209bc6494b9998fa09ac6e949b587d202944da86b297270e6c4694261857a0982378c67f0de206225c7c2bd05861752571c6670bca191c33f85730bca0e3c1c98ae3153e0f64308884f0baa007c5c5c2bd04b92e1e5988a2b153d2df66f58ca504de39325b3c0571e4e0fea50dcf2f14352d8e7a28fc104d602225a5c1cf04c52cc6515891895db0bf41954ae39df62b162f285730c22175253dc1ab1e4526760178a7a8c2f267430b89a6957f38bc613822b1cc502f605e8189031a01e44c380e71fc601540528ab9879600d255ac4530aea2ab61e58598953f1af42f2857310ca2a4600f8033109d2a16070811e94570f6422647b78f6e260a4fcc2c704c926d63338f3f19a1265e2e48244930f00cc0178f4b12ef10c4052497187ae1132089c04f15dd023e089810b0226150404788f98a1a133a0dbc64711f2191c4568ae2822723842f28647036e25dc1c981490c76044c4b84981816a155a4bbc1b7011e17944bb85990aee15cc131848b119a23f44cd8967130623140f183e11b9925de0db804f12e3122c577496f8ef62b1c165821a92d735b41da8d58918b23144664959928e0e6c48f49198ae6179435e85d9039e219247cc2fb1fb11d0622586bc836f023c2db85e50c8e099c1ca809511f214f40a486670c6e19a42cc8453050a0a3c0db86f7014a02241f48203075200241548ee50b920ccc35f86cb03921d047d28244915f2dec457898891f30e5404785b70bca191c2ba8599050a0a3c0a4808907d20aa40398639006206f4358860f1e86080c1ed86f7014a120c20e85c91e9613443578a2b01ca1eea047c08f11c3179432388d98cd60e3c0a4476d8cb61004321436f83c60dba311c76d0c45235e1ad88e891a3078c11b48cf83c63fca462c9cd0482251a047c08f101922b632e881a90cb17642ff825c86030bfc180803488030c1420041b7836e19fa406c05110c91db6456876c88030c1c01a41b9859a086a047c597011d06de79080a4811f02541ca85e50c8e06e40478aed079615042008452811f0e542f2808f053a191c40a8148811f06e4406808f00a201dc4628541021606dc28684c8836f042c75b84bd0496030c0db8130918b06e40288095072a179432383fb0066099416380a5029106e61ca85e5037122b6118822317a522861ad88fc9023197425483070c8504162a08eb7006a0414264480b916a13c43e4c4a71dc91ede4b383e113351dee32e834c8edb38343db8bec80030184000475986b623823a9c53d12751b6607480eb0c851ae62f186670cfd18862a18a428a0b24741cd894489e72a7c061808f0f91119e2a984f286933934602822b1c3d052e2f1839502950ba61ad835911a106fe2f183950373191c0a5c667029314f433f409b8a7a06f42488109065e0634027809a81fb122c4e7804109ea410c24580fd139d0456233867e81fb232c07e8041022a272c27a8f5d06a61b6447d81e9166a3dd4310877d1e0e26dc17786450a7a06e409c85190a8a06f42b3411581fa01044e584f5022a0bbc31a866506a62cd447d4115871e14f4335893b0c8a06e41a48b9281fb19ac29e864b071e19fc0de847902120632048cc0706210106020853d0ea61d640208f13008219240488b6701fa1d4c0de853d0ace2a442ab40918122273a07ec38f093e05344fc80330ed90246020853d012219045a84091871e14f4335893b0be21d4c2828041029207ec08a80fd074a0e8c5c3877b071e14f4335893b0be2045407e83a3074a2e1c32b8665037e155c1c782e9012104563248f7f093a1ae408a814b0b7d1dee2ab856682930e3c29e866b127617c4020814908e626fa0a4c041071e14f4335893b0ea617c432481b905d205340a485568edb14f4227852e84ab02dc05a83ae82970e3c542866b029506e629e838f0cd62ad40dc825485d314f4174816f0acd1d663208a9c8ea7143402047498792107a356c4911015188e5df8dbf04563752282c0410a0a19245b3838f05fa045c335850d056e18cc5984617887225ba282c041071e045c324853d0cd619fc2f8850d05d111be00c881085d311cc26742558c2e0622020c04105d2188c335853d0c5a0e3c33f8b6706060bf4282899b11fa11bc4dc88cd03d20954348c3e7130511be462897f136624641f3846e8c47010417489ce8c2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121c5268c3f00ae165c6284f51866608624e9c3911e31201e15f8a1c8dd30b0c81942118b360b1461b82bf18720b34624805d054e201c7a84011833e017419b800d1f363f0c374801104210036005800d13a53e3615382bf058230d461e81c9066e3e061088f471fe13df62128f7b8ab631127b9c0dd18713dae03982b31f3524f615582b1187224f461b4f69945e3b8a681c7b31a05147e05b860a87bf0b242e783df089e0cd4019851f04ca287c12f4f65858a407a7b1c22b168d3d862318a4a9eb314947764f57846230ca147c28f10193d3e2648a9d16213d2e49f839b122d3d2648a839b1271227e27184df0c85227644e839b113d3d1627284e71e390e1e1c683869e83026414d4f3f9dd2005a79dc6470c9607340ff4f3781c222e2663c073198d3cc63608fa30f393cb6026811a9e57015408d4b018c8a192c1b282e9160117e615a85f89e4f248c6108f218026102a1c3c38703560e0278ac1bb0acd14760d6851d1e7924b6486839b125924c6498839b121d3c2e0b087c29cf3007c73c4ec7893a11120c5c117072615040c54dd786ba2b4a6abc5eb0a7e0fc45cd4d51803600ac0ff4cc7856622e2660c5ef1d8d1186040846098d301dc03d8c69054132ee6eb8cba98cf319c6a88163198d31a603b801b00f600ac2f681ff05352f860b18c689777355c6604b5597762f845a7826916a92f86135826d17792f3e5e785c917c13c1624e84ff09dd3c0e26183fe9dff01ec03c838d07092b7e03d807907162b7a5ddcb53177609bc5f14efb806600c41864ee78bd224ea1cec53f07e20e74566427f871a09fc1608eeb0356030a3f0c07b00fa279a1fbc5ed07ee1f82770c253071a0124762c2a301aa02625a4c57703da2b3213cc37f0c85072e13c8b490b1507160e281cb06213b0e0f388889d7b11847e3858c9d4b079c7de4e9b819a01aa741c05703fe39e601983fe9ceb122c1fc424384861ef272cc4691c7b035c2494e398ad638d67a485849c5f035c23a8a6c9c5b067c5424e2b8cea38a60dd85530acd2d9e314867316cd389e323864910c537f62f18df78af21752468d00911a1374e073811c9ba3079c59f4941803e250204fc04d013d372e17f83289b8b14fc1f884c6915b22b401a4daf894a25c26d5c4290eaa02b25c6c05b171926d6338866d053a26d25c6c05d00c22e326d4c05b019e0aa41dd4d9d8cf219ec0c44025806600ac012801f071e2a1a6c9c49d1af719742774d718cf219f41504d6592ee0f2c0524ab7893a2ada34ac4990ada0f9c2c284390d29357e7bf853909fe355602a84c6973f15e45cf4d4b8bfa294a6a3c191032e06546bd4d3d82ca057c62b4d398c960cac33886429a6f0b2c10c4cc98592099219cc64f04160ce2636c0db0acd317662e816302be31b262ecc5d02ca3552660ccc1188132f665e8c349983333c0b08cc0997b32f40b08cc89a5b3e7c0614d29807a01aa693c2cf0c11349601683fc9a4700e4041411f81ca047a68bc1db04b934362d3821a9a17144c0aa4d09879e0ff2683c50d0acd33f678e8bae99f70ec40624cf781ba124a678c4d709f133be01c806a99db02d42494ce5803a3392675c2f906d93166039807118b1339601883fc99c300cc018830d0f6533761ca85e30ea507560ea82c5043132062ef8c8094e311245384cd5859a087a669c0f71f013346180803502020caa652c38b065d041e1ae82fb020e3292662c6410c6a13b205ec64b017932e625484ee994b0d744b74c9786b60d644694a5f834a01e452f4c95834a054a025c5e70bde0b9200bc3c50096005a645c4e709ca076a58fcf1d04390d0e0eb841f163e00cc1a1821c9913068426a8a848da712143694c8580f60b1406147bd88fe0f1c20546bb832e1ef201dc03b0d7524d60d089349907035c234809900421132640c5730ba91d563aa873a8b9b17342274c778af22a4a63ac39b1ff531be31a86330a5619f41c14a9d8a822a72635cbd30b3a300219cc2f907360ce2547c38d151d3196129868698bf2a4c12989ee9527178c54945b18b6206e2628c1ff03fa313e1c882fb189b0d741954b9f8bba2e7a310c0950c412d462a08b508fcf17bc3f34acd8bd62b32024c38d00912c4e2988b1295db0e2c5764b0b8a662c2a615c65706c23e7259bc6690cce2cdc0548eed0149061606b8184984301748374c1d83262a1260dc07120b5305e3bf858c981f03dc7fe4bf982222f7a5fac3910cfd2fa602a83fa97bf143415b4bd5818218225dbc5d50c2616d25d7cba11ac2089c6b34b9b80ee01f423e4b879dca13ba456c40111592cc645a8641158d2b464d5896709ee266a001c0cb00052a7e283906c9523126425c4a7b835e0eb2470cf55025d114e24f84a31e4503fe22980a48137385c1138bfc811f122c04d8395011e1794323853d11c206f40a48a510312199c33480ff14f6288619a80a4943715dc54849198cba2b4246ec2a3054a0b7c13247b7821606f4286856703060504264473f8cb608541a6409b81360d4c3db83930bca191c0a4863b0e7d1ede450809a88df0d6c46e4107839a1dea05ec2fb1685026e24580bd0726179432381490c76026a05ec48b0c8e1794047853d0f6e13d408380bd08de236448c8a20820f122c32385e511b21edc29e808f020e288248cc5e50ae62cc47b48ae1161601540bb83ef0412) (ReplayFast.packedGroup 6 0x10f461a40478c3631045a3821118860d1461f84231882186c1088c43068a30fc1e180231892121c0928b4700b610347cc89ff04420bac61e8c31057a0334023434588c6124a110c61b168e2834505822705ca280c61942119882008c62484870c3604945a383c7042203346188221081a1ccc7d182eb05ca0af41338c3703920ad2110cb47084a1594622421180ea008c62482b91882121c30d8b4700b627fc17582e5057a099c4cb8c371ffe17240e4884a82a30af41754125900e30d42cd86e9189216746208af90c36283c76682e5001e290a078cf1d043503be1578f9a801b0ed461c82bf056601cc83180cd0666018c0098c2d001a1f5c6638eb300f2106c3d0888e801b037415f801318421b3c0068c4881db121c15782e301da30dc0398147188a109480e8c3d185a135c0cf8f2681db3d6c0a340a38ae61662023cc37032a3daa011c023168e004461c860f008d008e0088c390026008c0a34047808e08ac61a4047816e169c3054023859a169c7ef401185862872007c53b09250036016807d188611fc0ad8c408003004c014802300621a4c6208047185e0004243848508fe31246238c430a4a11345bb82cd058603bc61a4001801a311c000800f01da30d43498c41185a24f405181511892167400880f11879028e00780ed186a00346238693188230b406f80a305c630e47c882c3057a04946248c370d8e16742084151801e03b461a8c2d127a037c16782c9187a30dc0cf83370df5003e0068c470d2631040078c2c81e30b04077cf63187103b60778c2d01da0afc61c82e3059630f40cf821081df03b415f8c39059630f407783b5186103be616800d188e1a4c62080ef09ae157462240ef81da0afc61c82e3185a0b2c61e819f058a30dc039893d01be00bc7b240ed801a311c000ca290d2631046168023005229846188193168e0004007c4d71ef500060068c47008e30bc3498c41185a24f406f8923000201d42118c43187e1494765400d805e003461a80f105963d440068c3501e20b2c61681a10d26310426d8047185e03bc076893d01be00bc5068a0b126a1b2439c8a291f8601cc03a800f186e310c209837d0b361f3c11085d1068a190a078cc3d0d26310406f8c2d01e224d436487391eee003461a81a109b6017449e81511f863dac526415185c630e415f8a2881e3003461a8f8118720b8c1998c2d034200bc10e8211043100367b18c390d2631040a88c490b3a11ec61681a109b6011c617893d002603c403980a1001a30dc0088333187a0df41d340f19ec630e43498c4102a231242ce80f108f71a4c6208c2d01be0af41608c37187a0cdc7a3893481e328a407841519ec630e461681a10d26310426d893d01be0b0c5148923008e30bc018802f00e601d461b8c430b9e09940a886ec81e330b449e81a10d26310426d80df1245011e02380f11892008c014801305862962023cc39008e051e7b18c3481e3011c61a8c2d01e211ec61c82e3028e2d1c19b8ccb187911ee07886931882011c61a859d185a0af41608c37187a07247c683371e8a135c7bd8c4681e328a46168047186a051c19b8c3d01e2004c1d741478d261ed462040f18d2631042438c2d033201c449e80df066628a445c4047805e051c07882e3008e30e2078c139028e03c40178d0d08f503c63498c41004600a40178013090e12146248c47059a0884061830701e212b42548980828f04e43498c41004600a40178013028e0b2c514821906660c1c07884ad095211ec24280c31302311a0a3c14705c628564038c38828f166c61e85a30b4e051c3498c4118921ed6243847b985a01c40cc80df127a22e20a3c693188231242438c2d033201c402e893d01be00c400983331f0230e417181d5204e1adc61b87430e720da40a3851308f61bb462183c70f6a104c50a8c468d2730b43498f95186a0cdc61e8b470666004c1d78ccb8582332a7cac5ad1f293e4661680230052004c7c84f9580623b927c8c9f301ba30f4367833718691a4e5a38f91187200c4772822b0d253e4661680df00623e4415f82c1057a30d461e8c371dc63b94268859b1fce3d1e7a3836a9f2300a400987a09f030afc0178f509ecb3f0c686c333043928a60118029002628a22d9c5af0b66190a49ec029004624f462482af18720a9c0098a58927b24f4153802f1a1924f60118c35002624f27a2c2b909b616747c04c21890e120c6208c4300fa1e824cbcc3d0da3067c61642b5856a265a349c5ad18691046349836a80272d1c0098c35018208ac368434383b60992171c0cf168d06a62d6821a802703045a380131e9a3082009cc2d0b4e31242d68c41090e2d1c1718013188e06bc0d4834285c72d1c05a80c1043207540e68c33046208cc61c8c3b05d60b8c05985bb05460e441b24343868630c2009cc4109b631242cd818f0666048c36487390822104c034800f002622e415782b518723d9461b441189b610421a1cb4701820d0c19986a5184330cc11886d1943a30e21a1cb47019a30f40608a0d14161b446198231046630e461d8f9118920aec6108c410b5a086c7ad8343186e13447a28073188e12243eb4f91816a03048194c21831e0aec2438c2109b6311c0d68c2f1d6601c445c4c2198421f5c0398a4d801e30dc209859b1eb51b465a380cd0182073435286d11e9a31042cd85a71892)) (q (ReplayFast.packedGroup 6 0xe3433d8c8305120a5c14987971e5a38bc24580df17d60ed401e83a903ba41aa01ec05b00e2350474a8e3f1be23a2c08f83c5038e00f44d74beb80e238ec6ef8e631cae34c40e38f3f023d2ea67bb811e802f141c2fa8e9b09a22e4408f8ee9002e2d7c144829717d6071c5e440179722039402e8071072a2d7c64182971c5e309c5e48017183117d619e85071d3613441ca839104ce17d40b08191142e1f0c37180391eee1b5608f8b908beb157c28384d120ea34445da811f0d823ba47d6869d0d9a329422b85a11b6211642118dbb1dde36d22d0cef51e550cf61ca8391071a099c28385551862157c7bf8e2f093a19dc338813519aa2ea424e84d100ca139c76683c90b4204d40818d0d067a33bc78e81db0be90cf6015807b061a0cf42fac6d518a632ac64985f5190d1b5636a8cfd1722344401c8f0a99fb047c7bb86e3142e36b46cd85f51b2d335609a817f0206127466a84e71d9a0f240328ec119fa00ac186833d20d22eba67ec1030cee19c46778c4119f93b0633885a099ab12745d4cd23190a0d922d0c49d19aa16845d446d5833606646a04555893a2c520b3c1670dae1b543878f070aaa0c4a759d0171e1d3a6e283854f147a1294714c4ed09e2196457c4b93972623526d4cc211335021e06480869b270e6c6754d8f873621ca6c2c63f01e1357e17984ba9a97032c0a244eb8a9e13aa691c65509dd13ae25284ea9a1b0cec1d44d09941614ba328c651123d33be081810f0069285e0c88a16986b14cc61a4cdd81b603b24cbc03f132d17e624185f899ab1924763433986b20ce24dac66b136933460398da881fb160c07e40418b060102001c19b00052d3629c8b4c81df0e440774a1181ba2842571c23f15c5332e3338cdc994b031c6774c858a06364a62cc2c11ea91b4e26986d298a3018c6424aab8a662aaa45cc16f117131262ee8d4a988f01bc62c4c45893a357a621c53911f127f6183834c90cb177443248dd8bd22372427c5e5109d200632988008f6f14f43db48c78a62231a233c65d08cd244618289fc91d724444754c4180a63c5a50bc0c9142d047e0cc811e987f09ac6914ab183563aea0d1c1a3156130f6165821e9877140456d4c398ca210242b5820b0b3d21f62f7887c986f0e547734a9d8a1a2a72618c50d186130d65858f61155530ce2f7883e986312747678b14985f141c2784b178c922c5a616cc6d0925308607b816697eb26e409e8892975319642774ba586ba33440868f1891df078c0f288ee968f14fc2634b2b80e62caa57dc0551e052bc67b08a3c888b15c42224ae984b6077a078c34b069a0b2c078435f86be289256dc49d15aa131c02a83fd079213ba0dbc2fb036d29862f0887c8147177c0514a598dde08e2526c40309dd28a678c8a25021a110a341c68313c128560c981b481230bcc0484a0d8b4e3352505c15302b206b429440138906004a501c3930ea527b602a89ec8fa703dc3e94997884e1aec7db8e9a9303120476d493d831201340c345f5839217d43ce482b81d620aa49ac2fb017a2bc248dc0e702a91e5e02687969173039c0d28154911f013404c484b895a12ac76448078c960c044bb864288db176423682a28f6b079c2e883188f431e843da8ba9044e363a3dac23104462e923d0cd85174608ac6c146fb805e00740fe46eb8bc6094c1c682a28dd3179c76046e78cce2bea2ffc5ff01851b461c88301065d1b1e1f385848d270bec1ae810d0659189e17d835d158d17467c385888a9b141c2938215042e173c2a684a7082a13ba2e7c2fb06ba2b1c2838a250e5e0eb42aec67d1c5115361ae854d00a604ca2a6c03502023142293c2fb06ba1dea25dc1e715d111ee3978f2e88d30e4456d443d80fa018c16680c2883711a419a44118c6619041a5440d8c8e41121b5c5e90bde124a18dc5dd0d7a34242e942e3893a371215ec0f7202e12ea15ac2710c4e0c42110c64b17e908462f68598828f039448d41258bc6094c2ec41198892284a077c1f102320cba076c2cf1e3d012e06880ee80270f14768400d86ca198c0984001968e004c0068c3500020cfc61d8235142900060008b471e6630cc1188f72808f0bf4652400d800200345a34013987a000406d80dd18620ed461c400d84563dca000c047028e011c5a38a0d1416000462085ad12663b941ea800d098224640eb8235187500367ab8b4680032d1c0008047001a13047ab400d968e000400982cd18920b1461b82cb187a011c0068c31046208d46198c3b025a03b2000c013059a31241628c3700e60b2c61e82a70176018c02385ab0426012c6218125187e0f0c0004125868a2e7c7b0404b989230dc03983c70003166c24382e3168e016c0008a0d141608c411a8c331876008c61f8423081a3e643688f9a8047015c2cb831b1a05004e031804705c62d1c02d80131ee2310c03a804b188211fc1e38231046a008c6198c3b18923d3480e82af0b3630f4616819f1f363e6420685271efa311a025c0630026030c01685ad1dc9011e61c8013008e084461a806508a230dc0e4861b001e008c6248a0f024a0bac172804b0582099c61e82210dce1bac7d18775056a1e746218c2f0e52134457c8c490b4237f475c8f590a261534623422185ca2d1c506822706d630cc1168333051a30ec49d85c503e60d92108c2bf0b5a3f7a023c61b008e) (ReplayFast.packedGroup 6 0xe3433e814312023d741a9891310e6234c09e803d1ffa059c38988ff0acd00f60798f7f0079059e2a288d305e621cc489813d1eba0d4c7fe81670e163eec1dc836c82873a6c1ca839102860e6c0e3886b11da04f467587210e360ce447a85bb11f5071e1cd8f5d06a609f42dd85bd038e1c6419c888b136226ec09e8ea4838f0e6c38681c71d8621a213ec89107360be47ae8353038e1c6419c89b7027a31d47de872103ce1c3c1898c0f01e63dfc4c785b91325071e17c870d0e3e0c4c67580f3027a3dfc15641439eba005c1c8838d11aa050c2de8944828724e41a9892503ce21a438890070f1a050c49f85bb1289050e327820b0ad6167c212823880c70a5c13e848b002e13d40318c450aaa16dc4338c8480c7018c00b84f50cfa159c0d9829704fa16ec74d8391038e0e544508bf51336224c0a188fc80c7005c27a829704fa16ec430848b0cba3a6c1c685530abe018c09a806518923c3415482170c020cec1448a9f0b690aa62a2848b0b763c3412482170c020b4411e85b70552266c4e689831372270c21c85ca8553253c4ab895d12961a544b1427d8cba005c27a839507220acc78284f109de1904254855f03ba0aa413e85c085670e5400b84f50cba0acc1c8855f09ea3b342aa8ee5048e04c2159c7c909d90ab64c580f711d909f600b84f5051209f409842a99e5604c214bc1dd139d071e0ee81c6851319dc33884e51de216a213ec01709ea0e541c884ef153e12a41a08210848f00c4010811a838f0e344a3419d9dca41b20a1cc0f1e023082091c60314a502fe5d486e280cb3bbc4b884ee80c719740318065017e13bc1d68641011500f6469887301ee243200bc38d1d360e5401e8f3d0a0e0e4433b8671067a005c0a181231ebe35cc1748507033a04d2091c14304fa0e3474d8395007a3cf41498c47002e141c6b580dd051a099c14483330246316412341238a0e34146318d61038e13446ac8f35032603246bc812305661b043eb8fa31f5a2e845d782450d9a1b3c219807d1afd0a261c68e9b072a00f479e80170a0e050c14680dd175e018c15f8d2c848f005c283838d1d360e5401e8f3d028609f46b58d7905660a4c6238c6301ba13442af81271dba36046618d0509e23b7c5328ba11c5a01742d880c71eee091c6bf419d8abe3b7476f8b3110221e9400d811b0265050e00b833d071a3a6c1ca803d1e7a141c6b68143033a0d4c1ca8391174208c409a81331ac2157c1a084a9116906761c68e9b072a00f479e8507002e35cc1c68e9b072a00f479e8507002e2e841c68e9b072a00f479e8507002e050c6b680cf033a35e419f822b1acd06761c68e9b072a00f479e8507002e050c682805d0cba0ccc2688399033e25ac09181c10abe3ddc76e8d8109e2331476f83510b6231446bf8d6b09023daa0a1c507071a3a6c1ca803d1e7a005c6b68143033a35ca123c4811f35067674d8ba107220d9433e86770ce219ec118822b1ac2359c34582830d4a0b3426081cd016e37f42dd85b9092607fc010805714cd050e1a98f5f07220e3474d83951e7a0ba46b9403d8a0e157200bc19d007a141c33e80171e2a3b746368e9b09a2099c2788edf0b62050c13e8293051a287415382470a8e3a52123c13914ca0a5c3b981c7048e047c6a78c531722031c2fa42478d821b247d187790f3a0ab474b419d807a141c33e80171e2a3b742b38c6d1d3613441c684f11dbe16c462c81439cca398c1448d30807b141c33e80171e2a3b742b38c6d067a3a6c268838d007a13c476f81430b623aa46a6819d023e1b243bc83ad059e27742a541439dba13447e682970286353c0ce8481055a1dd46688b908287134476e8fcd052e0aa433d8edf085e176474d83950722099c0cc811f0d821b247748fa30ef20ab40a1843d090610ec756824719ba04f43df4143823e1b043a1819901ca050c36a84831d5a337400d8029104a1f7408d80f71a011b5608f8ee9033210f66688c28852f390c6958289833a1be201ec507002e3a6c268839504ce00f46418289052e10f40cd85470ee61b5472186f91a551dce7028d1d0df314542408ce3023d1b5626881c70f3a1be47bb82310da9151e7208e031a9a071c798811e887b3a5c74a819d0a2a12042a387731eee047c6a0403d8a0e19f400b8f151dba31b474d84d1007a3a5c0ce8d4109e23b7c08f85b10d923a543bc82ad8a2a12042a3403d8a0e19f400b8f1518da3a6c2688391007a032c21e8f5f166226bc47582ad183612041748e8491d734ec6a7851511d526be21e85071ebe19f400b8f151dba31b474d839109e23b7c2d882e91d0116c633d89ae887b032c156819b05a6141c33e80171e2a3b742b38c6d1d36134433d812709e23b7c21e85b10bea2afc4d7cf7107a23bb412685d50c063b922d8cc29045638c221ec0cb055a066c1698c51053607342d88eb9087a17d46808e4302c6000a2fac0710a2a12045b08c1b00b62e4221ecd4d13ba306a01ec2ad09a232cc6298b5f019e306c2408489045632c465a843d190d005e283855f026a17d42af8507002e00f46388297052636341188da0807b141c2a985f5002e13441c68267007a314c08f86c11f4626bc64e827d051a324c63e81c7044e1e746438cab057e0eb24d7c231076a31f4655901d0456321a01ec55f002e141c098805b067a3a6c26883950722))) (q (q (ReplayFast.packedGroup 6 0xe741f88b4903ea006254ac07b00ee0a8a368c1f30bde0cbc368863f15291b460f986b5065e1b4431f87e69987140c24e8b46997b287c65dc3a90149300e2f6864720352f966018c090b922f925d4cd5716922ea46e241eb83d61b4265bc56d1c6932d61f8893e86030fb41804cb3837a042c286813093a3079c4e84cb186020ca2459c2db116520d61518835054932ae3348531115932761158e449923107c1e984c6833b15c40ce40fd8a8603f261fc0c7187d27761c689dc8beb19c42fa475580e21d522a6c6590a992076335881c9877195461d49358c9624d213fc07704fd321e2298f4e950f178c7704a7794ee2a1a63ac13d18e90aa631982a898fb17a458b4beb889e2faa1d6c0bb075931c60888f7e98cf04e40b44c63857207242e48b2a97c3009c2964929997a34f45f08d5287370e6c49441a38912068a2bac57505393186088804698bf2fac57044338bde10ca62cc5531861133606b8e2f013213340958b4698a70e342f4866b070e0a74150862d00b21fe2082c3ef020931461ca840c981f12a46074c4f8c0214a2626c2fb022231324d7c5ed135d0b9e06080b505cd31065188c2995ba2f7a613c6470cce15cc4084c219eb606e42ea4c19843606e43954c0f8cba2e1a2bac7f9054112b632e849d095906762ba819c808319ac02042f58cd60bd25fac5310cfd07f6019802103f92fae24f8533176f3424073852e895b1924321866f09910e9640a8ae283e3007c1c881f1065e013446e43a387460e9406144ab895612b42278c950a592ebe29f8ba90992131c1f58adc975314fc2508a3115ba0fcc267457b8afa18f42bd8add099115566228554974b35542644ba1988a13fc2aac3fd0aa92e460d780c28f570e4417d8c4f06ba1eac1944b77871a317a5b6c03119292d7e27f855496b302542a18188844314ec1104925924a0e6c4824aab945e16a20c6c38f03191da63b4851a8fbb04446eb454185d60a6a0c6c10b0a8206f4286818d101a1f724f2c9e51555229e1ca88a696630a7415180d505d51ede77d8f68855318f432082a8830715043db8a9d021614340de87dd0ace014423a814103051c361b1872e8033006438647bf80321efa300c0190c011be600c86f88997006426547db80321f6a01ec01900792b7e00c8c4095bb00646774adb80323372558c01915612afe00c8ba48d070064341454d80321532368c0190da1212e00c884a905700644154171803205c2403c019100d24d600c89348bff00642ff4ab980323dc2559c0191a05008e00c802281db0064076427f803209fa3b6c0190ed92a7e00c8ab2903b006440e4a8780322a1a53fc0191a59297e00c8a5e94eb006455c41b7803206da082c01902090c0600c830094e300645bb46ad80321ab2200c019080113ce00c84f294cb006453a4a61803229fa0bec01902f9294e00c8fcc88a300642284a4580323aea3d2c0190f49092600c82489467006478649f3803227ca3d5c0190f55030e00c80c2806b006401a4a3180323ada41eccf519f2136c65b42f58c9620f2020c53d071e01643738040844317bc11040fd9866298407e427384e60bd2502c64b07261b9a4f7ca330a5927a62bc8bb6914f17bc04a82a284e709cc3c345d7885e229a29ac38b0dcd123e00c8a710a6a11242ee837d0bae123c4f449dd84a627bc092495b92b60df4538495b8bc2112408c85d70af22482348c94d0d22256a0a8c3eb168d036606c8150935f07cc152496b9cf6387c2ce8e8692c7178c2ea494f99be28c45b6494b8a621b9a49fc53315b924e61138d1e90bb144c22648558a9e3f4a0c3c6470bda3b520c1c1870e46060a409c85506251b3e3678d428fdf136c698401990ba30ac3f7881306b2006247fcd351cc2135c73348eb84522ef2464c5c50b7e22de3298664915b17a4110487784622f72435c6cf1a8120f61c586e8904b127c39a437f8c860dfc68b47dd8a82133a3edc6470cd6291440e415f82be32ea3e4c5c91c951efe03c87da82bf319c0b2815f18a9000e0b080028f3b14c429c84ae8f1b00244bb42738e1209ca3bcc00901491dd6264866f0b651dce00b82a48eab01bc03a8c608a4314844b843ad81722b7c1d6474385b6232a2e5c0e10b951c7e1c683808e370b6c464471980e601bc03a8c908e1b3adc26646f9923222b236ac4d709aa397a367c6cf09b6135474746cf9d22135c74b46958cb60d2a265ccef09950d2e17d835d0695180625684ab006902f61eb80bc8beb19b481182a08b97067c66341c78b76071a2d8c3411e5616622c4c3610cae3e82122c1c9056209122aec5e30b0209442ea454b871a094c41e454789aa047a28ec0b7092510f66c78876887715ac0f385888867192445b43b983ca2d621ccc96709ee26aa1b6d00904750cf61298c8082ff05040bf851d09910cee26984d51a7d0b3e0f38a0505110ace27b8ef90eaa10a2156c56b1fa10aa67b485b4852f0e54449428986b6415a13ec7170671071e2de8655093a14044df8d2315b60fac77241678fea3c446c94143893a140c2638ecd190900f624e8f790a06321467783c9098d006e00d8d24802f0e541c88017007a03cc7bf806391fa23dc4cd403d807a018c1cd82f9002e3a6c1ca839111fa0d54189870b1f762fd46754063871a005c4a3403d80c6247c00bc063002e13d474d83950722) (ReplayFast.packedGroup 6 0x5b4478841d109227f44cd416d8562165c04f410d865a04445e8409f865a0d4c5e882b111e22cac04f8c2b0e5e289433e867b01e61f740868101153e170c2cc83bd083a286c556884f07ba0f341318bb7115e0904466898302da224a120c87f129a09044558c8e965730ac24585c2865b2f4417d8353056230ac590848b065a07bc0fb88f1083a1bf44cd88490b2e27f6466896713a726ac4c188931392102404083e1195923c61c881f314490ac60fe8c2b138507260e482b1165520d62f685b1068215cc41a4831898e0fbc56e4401954e15da078c65d080203c22bbc5ed0aee07b42cc48258c7a0fdc518479d8cba27f237ec5390a1a310451883ef098d1bc629e810b07e223e2375c82512362f7a1dec5730bca286c4278599006233320b6c3bd02d9184e29c803c8c030d6c478454d8ae62f92136c26d1c6d150e0e68c208a6b150c2f586f087eb0fb41fa840083fb07f41ebcc2b10c107f65e885830a9a2f4461583530dd607f44e983910f5603cc080810d0222289401981e10c0222bc59086fd0916266c4e68b65130507f63758bd105f630ac2c1835307ae07f4514894283fb273c2c181fd0d5219f41c583271696122c4248b7311f2160c34888cd1126260c04088c5191907f62c186fb03fa196c17d864b0cce15e4321879d139e14d441843d798562f441a985830dd60bec3258a250e5e2b4c3ee86930cf619c4080873f0d6a05c401a83cd07ae250c30985d9139e122c3488bdb118a37325edc1e511991bae61586ea91c3085c4704bd1985622825dcc43b1046202244bc2db112d2c8e0f28d3491d72c8c5ed88eb17712c8e117822504662f423bfc77f16452d965b284b8888f111c3104c7786062a3a597c72914de11f21f3c98307ce266a590cc2b139d24a64368cde914f26444e4454d8c4e149c16585cf0a9a3d32418cc490e5224a23b6c6670ed91806334860080ef01ec03b82a08dfb199c05e8c488dd7160c2e0460d818218322bfc251114d11260498ade81ab2c845974093806620c2024c38d04a60124375857f00ee024c53280d514ed091637e824484ff094c67c4125889204944ee863d04fd180e1298c770c0633e2574c30915d12e2e00b8396906b2e2c41a45cf8c4e173c165852689730f9c25c4c538a1a2faa607c0811f651db62bc876c8ec319143b04ae98b022ba25e7c3f119c507ae00f81ea93a30d544e849af8062303a4adc391135d15fe2bf8bce82a312840a847758cd2199c77680a50cd60b0453d448f816a314a1bfc6490ee90aee7f6837e83470aec0d1427f891e256a06ac0d504fd2c862118b208d5b0dec3564d3b973e170269ac1e7112d34c67c3904e9a5b2efc2118de89a570f9c2c64d259df61d32627ca75189d06360c68182971701345c544cb893a140c26548558cba2152290c5210ba5348e07c8d051789317e31e86371b092fae62f8ae116160f2c5f54d1f8a0e067242ac53110a904161fb8104873b0e541ce4d178416264a602cdeb180a08c4726446d871a094c2364d11926224942048f4a950f2a1c02886ea9a1b093c4c64b8b931a223c05b8264958b183c76586bc92531774494452b8a6214aa4b4cb8b158922ae4b480811155026e04d8de49a13286c1314935837604c2300c601126907660ec8a9f0176086a2a0c07b00ee02c405d85409a0b03e47468bd89a070404086803488ef020421c845e85bf17a405b82df058e11dc2ba476f8ede3afa65ac21d0982372a00cccb500310976060825c9a0328c45ef49919766259a4a6c985132210244a6469192f21a4267ec251131920ae41584ec99cf2a1c02686ea8bab17fc2ea496187ce38e24a4cb5f1335097e060825f19e9209e4b0894908722552363c3e7104e1b1a259ce510966339a67cc381075e33d61c081ab1dd5333e325866b07160e8265fcaf91dca219601988649757333c5d58cbe999f3a2460584251d152eae2138421181924ae5d58ccf1b491d86253876084832654120892a90cb15fc4324cef834e04d24c6cec5053925e6677898d07c20f944bc4cef87c60f944b446818cce1a025fac66917e9333e2118da690cb177443285d2999b29d4432831a997f30442118e8e979f111c509434385360a942f18342945f28bc2774ba78bc22f922aac4ff16be0f242aa49e7888e279a1e0c3c1179e3eac11a8ba698bb03745048492844f089c82a4bbb977641542118c5d000233340b08cbe999b33342118cce936b27e44da4b6b96d2088c5b54ceb85a2030a4f4c03107fd24a62fe89e88bb7176c2f8422782be089c4944ce3968e355c5184cdf8a7e11f266ecb9f190217025f2c60b0ba921de43b903b179208ac6ef48779c2621dc6e34b6f80aa0ffa3e4c59716dd0f061e0822904562f921e0c3c11c661f2472743c1845a0f021a4c3491807300c114822d17ed300e5ee82351c252fee7248e4708462fb223bc47705412dbe5b783fe97c711c41fc4bdb846a08cc1168dbc87830f045fd85c917c52f3e7048e151c212e9e5e78bda95e32bc47394241848222aa5a1c49713512bc660284231cf52b361f082b2873b19a46014019873a355c1f8853f0bd62e9c533804f00322d2443646d195e22d7a35acb4302e21db2180cd57073a2b34081810f153d038e1c886d10d6a07cc0718329021a0c0266ac07b00ee02c405d82eb0541331e30e84b8998b)) (q (ReplayFast.packedGroup 6 0x1b3c690413b994a2f4a086c5c71add02a63318e5c8113027c1eb406d930a24bc15e88e880270e9405240098cde19a4333866b021a115c13380090f9e004c0f6827b0b2e0a144fc8cc91486298c2178eed0e623e5c3628cfb07d21a8c1018487008a249c6a540138ce218ec31b862f0c7217b41148475054a118c40a40098c6e1f9c338810d0bda0024151847516750026338866f0cd218dc3178667021a17b42cb8b9b002600241508a430c36070c77680dd04061b2c061887519f6022416086bf0b6a081c2ce8369027d00262cb810d08ae099c7d3813b1e86157c05286c519f6022437b870500da00241e2898101521afc3a285c9048904ee08682671f4e3d0c0528cfb01120fa435886f71fb6064406882030012172424181c90d7d004e2f6866f0b2e04341d8839f0cd2199c22b818f035200c453389770dda3e9c0d781a71fb61b1404483e90d621abc38286f704061e3409d801301a201748298a82835317b43378597173607b4086826710fe09947d383ed031e030431b86391e860f6c05286f701120fa43588403035206bc7ed841901a22cdc21b8c630d7d0fb63348667034e106c0524265818219c42f68a1d054104363238395012a06f45968b5901ce0fb443e8cc10a6a261c060826502190fb61f685730fce1f8443f857f00690fb61f68446837f19ac4108f24824b06fc09243ab893203dc4434387971e15d2108c5c1011e256c4478a6d04210d3e3738a210cfd0cee3ad8cc6859b118c765834512820fe46728feb160d0b0e0668f528453191c2cc866d0c85084e327891e841f04844d541df931225cc1f089548337104443b4121867621aa062c3c508b2260435080848087224c6d488fc800700cc3358003008632ec35f86690c6e18bc333866b085e3bb4398841b0c36183c57182030b6a081c2ce8f4a808719a43338d370b0e0292001c0210cd600cc00186c30086087469b8803040e02941f48959045e16e43598e590bea110a021c02100061b0c0ef86690c6e18bc333803100661afc09080c5102a010c7768a750e6216d436284210dfe14442e140c580061b0c06286be824319a43338d2717aa2cf4052820f0586031611483e88007077c01086690cce19ac0188033024218146938cc917aa2cf42d28207014a0224792820f0d9629d406282c30d8a0fa42108e590dfe1a8c2b280030d61048609081df0cd632ec33486370c5e199c0108031006610bc7768a750e6216d43628421069e1bfa090c0210cd2199c01880332046200c69b821901120fa40908207014a03041668fb9085e29d4792833504061cc436280c508ae01842438e59033633fc35141df8cd60eac4928206824b15cc3f38647071a04941298a9313ce29dc532892115860e1c30187350ed9046632985be814717b42b981bf04a6028c2368119150d048e105835510a60b6c468407b80f616e429c88f90c66143c3328363093e06ec61585bb093a19047658123175e1152091c94108e629c4091821303be078448e89c113962cfc47d42a9977a376c2128dde80f702ec05c80b100fa01ec24e863d0c7218cc324850b0b76199422a8a130c120aa41b08a7e915316f44b341b1866a06c437382830c1e33720d8c07d1ae209340d842e1945616f4047802700fa1794323863b066a183c640872b0506254c2b18ed3092206c60d880c2823b16f408e844d066a0f64170836505d2183c5bb861192b2385c0c3cc9d17f9047608e88a9023a18442de836505d21b0c2de808f0ff2165c2f286470c36183c2c3854b19021cac3a38959030e0e847698e6917fa39bc6d18c9f132e39b208ec5e5023918462de808f0bca009c08ecab50a46028a013c8a9089a00c40aa8159016a1fe419e811d004d0cf61c685e5067a094c30882a091533ca4226487f83ea07b401a485181c23e0a424ca65071120b642588069023134c72e47cb9ca638941158c108f6f18ec338832e8c4723ac311433186c60cc2106c7b7011e08323dbc5bd041b07ec10680530726013c5b147ab9c5e15da391c1e9140d139e3db8ee28533139c27281d28227013c391811305323b4a011c01b19ca250401146d58f9a1cbc5238b108d9f2b9c7b384db090a3c8407d446589a6399208ac4650229134e36a8d3309a634ba208c4110d9e1eac1118d0509ae2e0a3d5cbc509ae2e02367c0f9046208ac82042eb81820baa2bec2db1151104620884d71a2a24e45c2433b86761b3a175c0b505d50a4614882e483bf00cc2be81df0f9620023a6c2e501ba0daa396c66b0752029421782071a221cc2354c6e90e9a11344a5844e8c7f0754342829a88d300744f4421188d207cc31f8210882334146ed43d7905a2bc21e0c0c3034e10421decca316ae108c650432d80b6018460042b18912121c73e42419a5a379a0fece1b090a38820e4c05f0391027e1eb809e820f01f403d83c110a1027e1a98bd105f6027c32e810703fa18e433586371a72189c2938217042a29ec681841515b107f6083809f17a20bec32583530e5a07f42db8571102206dc56985b904820154158803483fb027c5e882fb0c96041c39683530c4e149c3d582151452340c1c588e0820f027c5e881070b9d027e04f8b210b6e07f404f8b210b76270a158c2fb0e7d0906512867b20d505b616d88bc821b28747df409f97a21aa45e88353056230ac595810d013e) (q (ReplayFast.packedGroup 6 0xe8c04541818c8e11120bdc3b9117e078c47941778c5a0ddc33f416f8cb219542e041618c9640820acc07f1d79051e04f891e8157062449e80d7015504fe37689288227220c204887a81f703ec1a98349022603ec580813f0766051c37f816117ba08cc0ac8dc682c31bfc112822d17920566193861b05223b520a3cd97045a2ed209fce25045a304209dc359123d044e07d81130582300a089c35319de0eba07dc35302260ba407d8f8510060afc00f802b006632c41c8879e81f704ec0ea835302260ba407d868712b2304209dc1d506a6044c17480fb0d0e08d44ac8e5282270d4c09f813b046a08cc0898dde827f22dc342413b86a62fdc1178bc9022722dc26040fb87523ccc39740eb981208ac72740e598d63022071c1e51129031e5cb8d5b0456357204bcd17121900e601c80971b2102fe1be89f8815711e41b58aee814f11640534039836600e409740978aca021e01c8132810b11c429c83f880d7144c765405d81c2152201cc0391a4100fe31a8f9c807300e407580e90062021c01f8e1a807301ac70c80391c3e01742138bd280bb038c02e855f1c41017602e8d630072387c26a85470d923ba43b3869d09f212c45e98085031e2af46528c7f012e02ac447405d80ba00e470f80bf1c4213540d080e3010a28e4035803911722c2c5e983670a26021c70d818f15762af43df82a701ca046c1c581851daa31fc0378ca5018e1a5c79c8b611c3a12241e881150b9a388a072c2a7009a014c63f8dbf00de3294063869716c21bd42448b450406388a071c039026902fe01c855f0269021e0438d208157088479640878072387c0358e190842135c4a88039010e063c04280ab18fe025c2f7840315762af427880af802e3b4a055c0391c3e01ac70c84210806021469084d712a213c42a785530abe246c6c880ab1ac5021e69080871c3a11fc0358e190072387c21084d713ee1cdc3b284fc810f063c042888f18fe100c01c8e1f1a42135c04381fd0abe36440558dd31ac502ae05f8a16810f063c042888f18fe00e470f806b1c32108426b89f70e721a7c09d406b8072387c042806b1c3638bc63f822900d6386c01c8e1f17a610945e983cb08c602147178c7f00d6386c652869d0eca021c2588be8810f00e470f8cf11a4101ae0358039010a29bc7ae80e3097e021c2458dc50b89021e7668055031e219c2db849280d70f2407580e9007f2aec55e85a88073021455d8abd007e01ac01c8e1900aa130c1e480e310c62fa4074853b0bd62cbc7728571103500e6055818f17a601ac63f8039018e01bc02d85650ac2156c6c88e21032e039470e8481078a11640628d6300f203ec05786ab010e1ada07dc0e71c3a021455d8abd087e11042898159123606ac70b83b51c1a28441738fab06f22822043c087054e0b5406190471c1903160b080c481cb00fc28387288157099c0c7808517a601ac63f8039007e2aec55e85650ac2156c6c88e2106d6065c3e183a1107e058400b8d630e523b8c07383d3141501ae0c7808517a62aec55e8097111e17bc0358dbf07420a4c1188e0c80d7063c042888f0a76025c55d8abd0d1500fe70d80850aca15842ad8d911c4200fc70c80551c5e130c63f85070a22348426d824517d20fe477a85a1154e00b42c98c4f199e05640d38882807f15946c8855b1c422f4c0668e1b084600fc035813f0d2d02160558e19010a31fc0bd8d9102ea358c0c881810a7a05740c78abb157a2f4c01f80cd036a1b8c7c7806b084e254c70f849308f20e82055c08518fe05ec6c881751ac606440c0804d02ba063c23a80fb17a6386c55d8abd019a06d437186e51f1e02ac6df8d29046210947068e1f053e0e82055c80d08ea2aec55e828f050a044c7068e0b03fa3342042c0e51ac605dc0de8d9117a602ac70c805515762af40428e1f09860e84239859307f1021603c80c702ba063c04280fb1c36109465286990d3a3eb437281b50d7606547108e17156227cc7058c3f1c1903ee5378f5d10ce023c24940858072031c55d8abd08ae11cc0428ed30d4e388437286ba81cb06f46c88bd30072031c0558e1900aa05740c78a170dc61b847c78f771f5a3294042845701ca387c2128e1b09263b342db886681cb130c2ad8be91c420f246908e1b01ca03ea055c0ab018e2f4a055c0ab1c3e3484022815d031e15946c88193142a1f0c3708fad010a115c2498a0f040e3832055cd210156134426b8e1b008a05740a380850d4e1b9450a81bd1b21051e22c8242815701140ae816f0e6e1a9c05580851c36115c22c8e1d1dde144c13d8d630332051a13dc8431dde063c55d81771296124a0b7c15d1dd21b9408f8a151ac605bc6c840ab878610840228abb0da6103c20587bd1c42166c05584871c3a157c7118d91142a1f0c37186e104ce3ddc7d68a11023e02147068d6308ae09ac1ef8e0a84cb0c7c1a0424588ea31fc2318e1d08fe0f1c12284130b36070e2e185c10c36070a122cbd3018e00e422b80550e663eb4366808504ce05740b087c91ac61b5431140e380aa218c1e483fb1e56038c77285b90b6e1c6c1728e0c84871ca470e420d884a0832114ce1d17a6348421284d7041b090c652420784ce09ac1378e0b041a36fa101c2c91c1507266a884488387165c31141a989c6137c55541a782c2358a0c7c0dd1c1a036c1df8d90827f) (ReplayFast.packedGroup 6 0x2262f285bd0ab2156c2db84910916009c0218647011e030c50f80c9018206bc2a9834f083a022408e89c9128e041c4d5411d9e9a086c3d5829a820f228421a89670812348c098859701e6131c4cd88fd056613dc75981de811310743e78283011103262ab8017069e29142ba40c38bca16f404785590ab616dc248848b004e0cd432380c30182155c4d7815501920b2c162834f13aa2e2a064c09d01920e5c33f83a5069d0326181818481871794248848b0b7a023c2ac855b0b6e009c32380c3172206b42a9834f083a0e5c4ea804f15120222043c94713360af447e40438916158c02185b70b7a009c2f284910c36183c0438353013e0ba426081bb03e603b40838b4b075233aa043c11d0abe159402185970b6e16f42f28647010e0324009814711b205847948ee512ce0f5c0938c2f099e23344e9899a828f191c2f2811d0086021c06480131daa15942de81bd0253186c2cb858f0b6e191c1cb8321063a259c1eb841d1dca246426083a90c2103262af8043004e1794323807d0b0e113c3cd8bf5109614ac018839301da3252043c11d0c8e287c0648086823b16f4021808f10ad032602181f3004e161c227839d16da0322043c647002601642db8647143e010c0f9855f0b7a009c0dd89ef010d010e2de804301a7027c09d40438ac615942f2804301da16dc06980a39dca3b3405140d38086157c069811d06ba13c41d4820e823b21842db896701a607040dd80c307ae044c16581c2822739b4735842517f9034e02185e50ac603b44ac85cf06ba2b4c3ee88f10252034c466861b15a22df2076c66b02c1028e1ea859880db19344d54043804e122c0de855f0aca06cc076813900da30d447e89831126259c021899b0dae03dc1f0870f0eae1fd40a3881280db191c2f281bd01da0ec476a8027038206ec245855f0b6e01b42b285871e7a1bac0aa873506f20dcc00e8031109e186c307863105a22c7c4dc89cd130610e405140ed804e16dc0de80c9010f021c47e40c98ac6157c2458be1095614aa043c9c90abe159424581bd0b0e26e44e68983112610e42b780a30426247c1d5899b1862021a051c80b010f10744d588a71d423a7c26a8d4880db218406140579c9e37b41188c08809f087c7ad89d4804f122c0898647023a252c04385b70bca15cc01380a300ae16f4047854300a6013c0fb806d083a1f84248860f19020dc445480ed0ab603241cb836506f20dd4637835081930e5c450837912563ebc1968e77077a2eec6a382b9056201bc0648f5281db14c42b3855101d904760138021089a2eb2089c5e5004e028c0fb806d0b7a1f843338647011e124430785650abe158c76a8c811e2a03b60618259072d028e01385730bca166402880550b7a186c2db89c9003e3084036801d010e1074323860f158a32044a580a3011e03b4113837904ba054a051c5730bca009c2de861b0b6e007c6108087083a1594044c19b135501b6044861b004e07d42b985e50b32014414d824d0b7a0a9414b867d12b622841ee83f70b6e2724051801f1832021c20e87e10922030c0dd856709ea01b445484091a45022630d802703ea15cc2f2859900a20a6c12687e11466154456240278b7a259c0138561004e156c04440ed8226348a044c60f0c8e1b9c01385bd0c3616dc0438573083a179464086bd09223d6c2b2808901da2b1422689710b320a0c7948321063a0c9c69c865f013e00e44958bfb076a061a076c5730c8e1b9c64086bd092202242db8f5b0b7a021c3f0874101da0a0c8148321105a0d1c32f40ed804e15cc3a0850d109d02262f28ab106e2166429183cb04120fea013c7e1004e158c08e808918da294c0768c808113009c08e8c6d0c1e1af404481bb157102262db860f19021af432386e7004e16f40438573083a179412c872b029e2b14515859917560c840448958829f1cac6408259083a1d043d883fb031104762af8027804e159c307814f035e04720a7c5b7004e183c64086bd0922191c37385670b7a021c20e87e10bca053c225855101861cac12b81890dfa0fea0c4c5730fc216648148321105a0f5c04f865e829f183c35e8c810c8e1b9c2b986670bca2b1422685570b320304141874702c20f62013c5bd0c3616dc0438573083a19f429e85310a72183c64086bd09223d6c2918c83089a25c42ac80330062063c5d58027031209640a78958831f0b1c2b985e50b3216f42db80870fc2199c323818f1de607cc41a8130831f0e8c1bd865f0d5106262f285230b32320c7ad84910b7a191c01382111de6101c15d865f029f0d741a340278bca148c2cc85bd0c8e3ca401381b0823b32042488a44810f191c2f2811d11b2021c5d68491029e113401083d901320cf20a7c5730fc21794323894b1626053c1bc85d4823b021c2b986670bca191c2db81890b32047432e88550c1e320435e8af9092236bc2338643148a0b8208ec5730bca06242cc85b70a8616f404780870c8e2e2c1d4894b023a2eb20c4cac50b7a023c04386471716252a043c5bd0bca199c0c4818f03e615cc3f081b70b6e150c65f83a90b2e07bc4b4850716be021c19289590f962eac4cd88a305b612ca043c3a912b22eac04383591205021e0c38086831f141c2b985e50b32183c562874109d506260c486670bca0584298850709e23bbc5d641898cce17942ac8160830b))))) (q (q (q (ReplayFast.packedGroup 6 0x2c432e849d098613bc45a83c91dca0ff400e877512ee0a7416381af14e1007624e8649003a1ad2004c0b100121ea4281819c8013140c3378637001219a433585ed016202bc04f8017093a12b42638a27014a1b0c6bd833f116a1dd40d78077047e1e5c2798105049607b453940b1860a0bec31d80170c2602c405d8c6901662c5a057c5e30c922adc33380ae81e311342ec402989520c1c04f879d0d8616ca00ec031003a00a4017865d02022b740788ef508d2084c08984a9060e00bc04f8aa50301084e00e8029005e084c004899c81e300bc014803115ba007432e81e101e2044e095882b0cba32e4254830700620074014802f08d226bc7138c27033a2a8440e811281e303c410d4181830225ba10dc79d0cba404c65c40f1860e00a401884a9003a027c57d86470d86060407842138c8e0fd42c886f8842328d451b867e841f19444d5420989b63512103c1d50d0a0a72101cd310f25044e0898775136a25da0fec71d03ae30f438f41f78b2a2bdc0fd41d98af2169477785d281c7076407188e483b3079c0ec41f58c9e1e24346859f092a29320d4c357035106ae0d58ce483e710946f441ef934a245c4c9895f092e13dc1ab893683d7222c07b899283bf34ec2e241518c72359458a413f800625da00ccba90de2054400c83f10bd6043c585813e83b3078c45841c3929e329c5b541bf841606620dbc20b021906d62b989630a9a147c1c341b18b5a130208cc1191f3906ae0178029175e11a20d4c2f10f5d069e2b589d103ce3e22086c2db03ca04320ccccb500710656049841e8323079c18c87b506761c4a0c7c1e7182d06264988bab12a1061e29e8c50830b19a40df41618c321d320a3c4c10c7d03b631880ec826f15c40ec4129813e325a074c0e904c9029e6ab80a6823b00ac0f5411387a210c43d641078c821cfa026c04d0e9503fe2538a2e81db18a462f40d38a2204d2068c6670cd2000c07f40cd8cd6034402c8a1f071a033416f8a8e81a3094c3168b67019b0e3413f40c98d1e09e2062c1e306da28fa061c1e70b1a3e1c18a40a78a7e3312051c66317d902661f181e7180e2742047c3631f41021e1d4880680bf079c3bf405799c226f2022c80910460ab2021c5391875009e29d8c328027004c2988043004e153c20b40278b7a16dc4e48057132216f42458045004e004c2f285b7112614c420e866900be32ac0b08405130623344628081191e0b6c1308c9880bf16f4454848b008a004c32388930a62228402f8a1f1306266c1f089ab09ee021a02fc8a11306266c47e83e1119a078c4d584f70fa5015e45485bd0b6e27245d980130a620114323848b004e015c2de848b130601142db8893083a1014466808105b6186c64c4057943e314a022c5bd011d004e2de80130b6e229c2018057185d004e02285b715f2030c2de848b008617943238491083a028c77280310042023c04c801300be04d409883250681017e1d081a9002e0c74794404580ae122c0138045066a183c06240458c1e16f42db89c90186015c2458043004e161c30d80cd008a016c02f8e5b1cbe398403a8827014e03247ad8e0f01f208b410582b90b2e39247cd8a491eee04ac697885119d103267308e370b92034202fc04500b6010c30d80cd004e161c2db8057077e36cc6db8db900ea029c157822b1ffe36543bb8f5b0bf23662022c0430c36033401385870d96030c2db85bd00ae122c2f286471762308c6128c1f17e6029c1578075104e03442e48be71eb6348c5ec85970192017c60a83a11ea6057402240d192fe26cc4ca83e1056636ac30b84f509e103360668bb101a22fca066c0cf019a367a062c0c50902122475140c59d42120c75340a78086065c0d08d0e808b065c42b8b5b008a029c0628b75173a014c19387cc8193010c5d880571846065c2cb8c150186122c2b384910a7a1fe45ad8045014e03145ba8b9d00a61f3419281348187015c0218088813b27344c184391371022629c8d0680af156c2de809d004e06bc02185b70c1a015c20e80890c3626ac47f88a71b720ed4749409d8aae015e2458027066a03b406485b70b7a022402185e50c8e12442ad8559011e186c04e8ed300ae165c4b3811316be183c2de85e51142041c73b80c306c9015e04480ed0192122c01383350b7a023c2f286470c1e12442ac861b013a3b4c2ad812901a622841cb805706ca27c406140d38b7a0224307861b01a6015c2f285590252166401380ed09160cd42db86470c1e124430d809d1da6154c2ad8323023a2b5455385cf043904a62ad819c82270c841938136819312442de85530492023c24585e50c8e15640644089811203b62de8860818716dc02185e5135e347c2d881308113186c044409d8bca16f432380a5011e06bc1d280c9080902262f285590ab6122c0218647011202740d7834f026a0c8c49a409d8be6179451985bd0112155c248848b0ab2023c2db8211013a03b42ad8027066a191c4b380d3028e030c1658779069e04a42de85b702260c8c56a8a1b0c4e0872089c11312b2053e17d8ac6825316f409441478b6e16f42f280a3002604a452b40c38be616f404485b701a6259c2ad80c3023b156451985570a4e17942db848b0b7a124410880ed004e191c1d4834f05a231c41908d08811316f4044836500861c9a083c0a31e523b92061c1c307ad) (ReplayFast.packedGroup 6 0x1444176400b92ce0d74058809f00520f5c2b2812f0162027c01483d70ac21b0c005864b064e254c615800b064e02c404f802907ae192c36183a10b2a1712005c0b105f60ca433d80bb001641ac2cc85b701d902ee32b8f9c801702c4014809f05f60ca41c88a2d0d2621b456987dd048219f4338867b0b82171430d869512862fec1d682150b46002c23e823112f22ffa058c0b10167196c32b803180621702058c35d05f6192c1a5834d075a02c4335838b0e5e1ecc0e68abe81630d2c1ae82fb069a0b2c1d6864b013e3d5409786c3022201544f681010f6604dc01a8643020e3e74018c0130b8500a601483d507a60084018802d00660bec325809f06ba1b0c37c86b5083900a61ae829505f6192c04f8ee31dca1b0c014814f075a02c4797847b15da2b7c029863d103a07341a640b181623b94771809f0d86053c1d6864b05f616bc10b85b3113e0f0409a40b19dc60bec3bd40a38982081a050c82510621322047c359011e027c482408f813e0d4c047813b1eba144402f890f121a13dc07d8132811f027c1ad88d280bf143c04781110c6618d4264867d164d01160778a308007255c4dc80030b7626da001c0031856244a001c045135a26c405088ed00be1e2c00140a19362082c02289ad014222ec1ac810c814326c4105833306c60e441ac8198812b082c02f81e714b1000e61c899f0a12000a03ac0a317ed000e001898b06b2195404788ed01320bc44ba9067198603cc1ee80c2808b16f44db4003937202540f089b703ca01d445d839106be255c1f284b10b06000c4ba80a1133e16ec02289b081430d8c7ae40038722191429d82f504421a041d4863b0d36000c0f883ff161902564dc8957136e01d41f2809516362024284899e812b16ec17689b11226082c1ac810d1176020e1c88363033101d647689b912ae0f9403a89130b7607744d88bb9133d01d64e887110f0616ec21d89b080e709ac1378dce80e300040c980e1183a248c3608fad05ae020a037c63d13c100fe30083e50eb100ee12981250369002e32d864b0db202f401a400180761f64037807305b6000405982748003217c00081e30366079404a81050fbd000616d80a1007e0004038806f00e609c438187070e1e1b6c05981b301622a6c1ad807506321fa40798fb1001502ce01f87070db601c4037816881631f9416d806f00e609c4050885f06c602cc05887011f7601cc75a8859100a16ec1c581bf109902c603780b0816701bc1ac80b18fda004c2dd81130fd50286615885e80eb0d54178806f00e60b6c0f182b4807f00043e2403b8076217c000807100ea01bc42087c5014220bc53e87710dba2a6c0b587e501e60e441b1803f164d028642f80010f8a00ec42080bb00e201d4037853900ee20ec24d851b0ed21dc40d986dd02d603cc005403b80761f946558858807700ec402838d061e217c00080bb08ba1d4201dc0010f8a0d9c42f8645000202ec01d85330a162c1c07980a10fca0e4411086b917d5028603880b102ce027c3f8403b90be01c4037882f00761c9436d8a9b02d21f940d9809586c6034a01dc85f00e2364c61587f0801714e42868c4317be38bc76585670d1e1d52000c85f0c8a01c403a80730a7a0004665839500161d4c01d868b051602546b481751996002c1ca833101650256665800b0a7a30dc72c403b8c8a332c0058cc10076311c38c8095066a1c6201dc06f00ea00ec1ca8ccb00161d4c1438c7b0502326c037807504622d7201dc3951996002c3a98287050201c4037803b18b6315405087cf0446315a050c3951996002c3a982870e1a02ca01dcccb00161914660803b029a0cd201dcccb0076025629287a6807720844198f22801701d403780730cd20e7c0058a1901e2288a005c39f130e19a404a8f93017e2882000c07500de01cc000839f1fda3e2a000c64501fe280c1c9810900762de42f085e7108e03f428880a108f20e4c0ae806f00160002050cb4b04c60bfc197400b8e3211ac005403b81fe0e4c01d853d0c8a254c71e403b81fe04241c98b6280170284005806f00e62d4c649803b1919042608480ff81fe1f1c03781050fbe1f8c2dd811396fe2132082c0130fc503fe28880b300de01cc1c78183020a1f6408987f70fe61fec27b80ff0b721ffc1f2827682270d6c36f87210e1e233a082cf5d06a61f64038807306de201207fc38f0fe61fec038806f109a10742048caf02f235f2078c833030902ee1d8839e816711743a940b195921b7a057c5a70371002600b8f1309fe2d7c7bf8c45015e0b8c1f7800902061f842f6887f19fa00d2004c539015e005c00484ff05c62d7c3688a2702ae1032057c0af16be118c00480af002e055c21940af9efe2d7c26289e3139e002400b8649197a31f2045c3c9137901de00b8433081a30ea028c4150b8100f681b82a4803b00cc2f1858104a203c2004c01d001202c400b849d190a140c55b8c4d007a1054028866f0eea25dc263823f08ea2e82028cc85082a197424e864903a635440038ab3099500f6642864902863b943379000803b00f400e85031e2602c432e8017093a192456b84c7021e19e43378a95131a03fc0ed8adc807b00746428503001202c400b849d1282339400d83c9007a2b7401a8ee50cf20dfc028808b054a1e94098401d8a0612742f78cc313ae0fcc00b8a950012)) (q (ReplayFast.packedGroup 6 0x115c03881590e2a160c1fc801b0d662efc33083190622071407982ef05ee2b840678ecb07fa2f1c01b83bf076e11fc1e38ba3178200a456d8799037217ec5e6400183ce020c22b83e3011e160c05780010cc6379c28583f88003160c0f3808307c616340b28787011e02bc00a86f3046e081403485c50c36183c6f18dd50572121c095812d03861e8468a81930132000200ac22b015e079c04183e3011e0594034805b0b0600546f38dc10cc617042cd85a7025604b46fc8cd71b12346415784870326038407680b10002136426e877705e232dc2fb4015815e115c2c183f9002a142c2e040158b06115c1fc80af0a1602bc2c1845707f212f411581e701060f8c2c687870e2a023c0b28069002a171430783190622026417780ef1b920abc2438039025a360c6898193000103be2d185ab00c902be0418165084a01a402d81e708ae0f8c2c687850e7a01c40ac808f0b0606bc50788771bd625040578aaf1c0e37c40e4859b01de38142af8a688393160c0e441658106079c22b83e30b1a1e1439e807102b21e1c38a808f0b0637cc6f484291282283c6ed8d2302ca07262e08361043905962cd84f51282023c6f4808300d2016c1698d230b4e2abc7008def01de37fc2af8f1b063102ee15783f9096216ec1668dfb1a36120c0cf80bb0ec613ec26a8dff0abe0ed46c541598106100c20e8a6f02ca10aa038c1e701060f8c2c687850e7a160c03884030392005421540718106079c1f184570b0601c40e980170b8a185430d81590549072622b80830806073421581650aaa0fe20b2ca0f0b5a07246ec407189a2079c04183e308ae0c3c2c181fb011e074c2e2861b0c1e075c6f38bc31be606bc6ec8df900ce01a4243812b025a335c6c48d191d7a059403841d78b06079c18781fb0106115c1f181d307f2079c04183e30b1a1e143a78c851e26026443884611135074e04781d30ffa0fe46f341d38106198c0d7804307f10736041808f08063b94766842b07aa379c2e085bf0c361d846ec81d7039308ac6e041bf83e62efa0dcc08f179a2f142ce8606835f06bc5e141b79132234c0db88f4836b07a418c41b180f62d320d7cdf3084a37d20d1c0cf137906765378dd88297142c5a48bce807f00fc0a54199807e3492064c03f0191015e01f8056822b00fc08a4023807e008a0cbc03f0531061601f84e6830700fc0e44181807e1ae20bec03f068505e601f8bf482eb00fc62e4041807e010202cc03f00b105ae01f8ade82d300fc6194167807e3da20aac03f0dd1053e01f86e6829300fc6704143807e3302097c03f1915049601f88d8821b00fc0a44105807e287a07ec03f02f903d601f891081e300fc78e4005807e001206fc03f03b5035601f8952819f00fc3d940c3807e074a05ec03f0cfd019601f8642808b190402240538026273a028c03f01f9012e1f18082804f009c01fc03f0096049201fc0510106049421384f5007e203c32386490abe122c1fc810d00a63b8c4998033026204d45608a6b04462aa2029c0510106049421386470c92203c24583f914aa00fc2af8a8d021a183c59482af019e13d431284d10a9e019458e84830456030c1188ac1066606c4554405180a2014c5004051807e0414028855b15e50146407848b019e00fc025805b101e18942af855b02862a5c30784d11682297415781931c56153c0328b390906306c07680f114f2037c0ae81548097012c04186470c920fe402880538ab600fa025c48b101d00fe40786470c920494041803f009639d4028c0d5084e109458c404b809600fc0418125101e191c324848b07f201442138053126608ac56040538c4a18ac2764051828600fc02986470c8a0142029c6250c5613b4771404b807e020c40781050c8e19245798e75021900fe3248647007e39d4407403f807e014c092880f0096020c32386450c92053a025c04b020a2bac323864b04622aa404985071dc5012e0968a8d032e0414575805b1632183c2428b2900963ddc52a84db02562a1451d4053824a203c0828af50c8e191411585c1159e16b40b4403f810603d401f812f024a203c0b384d1020a293c57281a10c1e2c24157848900b6041457280cf017a3ba433a86770ce608c4542822b15460844029803881eb04bc07a8125020a191c324808f15ca2bf41e487d504622a8a0b3c08f160900fe32586470c8a192401f412f824a203c097816702d32ccc32386490106108c24583f91649059e32386450c9229bc0418b25029f122c4bc413b884a020a09bc427010504be09b8a4f024a203c3238649025e04ec041842309160fe452a4137901e04bc26d813b026d050e1158933159504ee32286490c96122c041846f159a1d6209bc6470c8a192457f8a6f15fa122c348412f901e191c324848b07f2191432588d70d222bf2092c649101e1914245864707f21a444fa41138ad61ed2086c10513d6109c575410994be04c2029c0531e75041e1f28082820b186c4074083820a259c04185bd12c9020e4ae8107011e002c2cd8967120a06dc10580831149041e46d895d12ce069c6158904820b257c4b385bb12c904060f289c281ff068405f40fb83d607ba000c0011e6d03c600082c281df00040d1404b8002012a076c0010f75030e00087d6817f000449140bd80020eea05dc0011f3502c60008ffe80530004344400b8016) (ReplayFast.packedGroup 6 0x233444989830102266c16d8013138604041f38c0f03961c0c30e804313561d5c01484b4814b14f41c980a5130623344cd894705b6004c4e18101140a09cc4e640a58cd6295c020409981c2053a046c0c70091018e505812c80a718dc2dd85b90ca60b340528f6d1fb616d2024c44f0259006e4e7801b006f0384082401b811a04e402489cd139e026402989c3071a19ac01b8687047a009c4c1856d1ede006c3ca8c7d16f61dba01bc08d0272014c4e18049139a273c01b80af00c6009c0218b7b1336260c25c8f091d7d02be4e7838d0cd631f2046c9cf01320e341c2823d07060bbc76c8053138601244e6856d0cd6006c0138c7d041e2dec4c184390f0101264e78099006e0e34057825318ee0e14024808d034a296a046cb771dfe17fc124808d0a9501264e78099151e00dc1c6866b01b2012467340d998fa03a2046c2530e3e0c2c1c6838513ba02d40468d0b0256299202ec0d9023a38a402e4077887206ba026c38b05fa1e8c026825f1a15010e00d81a08013010c03b8008823f26f426340e7834a342a03bc01300ed031e073844f141501de02189ce809b00bc18481d1039e33d468540439efe070c0df804d0a72010c0b48077075204fa00ecb9916aa04ec00e404d80be070c0fd8103093a2d4432a8501096213447ae8b5f0a7231640268c31024e071c08e84ef05ca342c80988770f4213ec3af876315ce1b8c0bd80c7023e285c62541c38b72127432a85010a7226fc1f78b86837f162402985890013273c00489c280db27244a380e1038606fc24c856b0cfa1b1c00d80f300da258417782f906560d7448f41c38a76260a0dfc539133501f603e812c829b05342b340419386273c01b8041031a006c56841b9810a04b45258b14800307ec00041af80b6145c5458a408343004c4e1419f91ee23f20c9c0d900b9063e286893482ef19ac07681770259060e2b688cd03ca260c23b889282f303b402e407f80fe270a0b7c0f302cb021407684c882b306d47c387228107108c04141558842020a0a6c5130aad051628984ae8267144c19a40038a5a000a096c52f000504ae2258002823b153c00140ff829a000a077c537000503b6299800281c314c400140d9894a000a067c6690005008e2cb80228197023c25d40c5811e0312055c67b015503260478d5e8033143400c40bf811e08ea008c3cd002102ae33c80aa800f001c0c1404d809a101205dc35b0f6902c633580c88137023c6024073811e026a00ec01d00e6323c1348c9880e701cc13640af8132319204ec409010501a631e85208063030c034401d9b9e31e41358dda8037273c004c01d003600244e688170f0a1d3c0188003091602ba018c009091628f4217801b003a273440b87850e9e116c4c1400980363a6c004401b81060f741f2894880130074018899b0b1a1e1c384848b0012233433385dd162e31145af858313063b2c5d08ce500362194341838b024a08f447e87b9112500c600185dd003a00c447e804701ee224c1ad81250b1a1e1c38a8ff3128d011e4468a910b161d7430f83168063160c00585c10bfa31242bc8b9f03aa20dc2458eee803b160c0238667139e17740f288cd002e05e40aa801d03ce23f4005816f0062077c2fe81d90af209344404047939e07840f288cd008e01fe0f388fc808f17a400b8179000600244cd849901060f944e6881901e61edc197804702aa0bfc4c1809d11ba01fc27440998c3602642f48125071a041416f80270d5a21ba04cc61b0bd20e340bc8013138619ac63e8027091e08f41298691013102be5208982813327347ea877d0f1e02745404095848e04ca042c49f000501c60cd89a280d3277c0ff4067927e000a030cd510a810176294800280b70f8404140378a7a04144e7402989ee020a00ac0330239004625f8b6e800b29bc04181e7011e00a400a8565011e079c0418a6f005200541ee818f0e7600dc0df858303ce020c1ee818f0e7600a40478a6f002a00dc0d586ef024e0d843308011143a0aa400283f91282157c4f282191d96348c0cd81c3084a2e045e38bcb05ba0b64070847f01fd00160418a6f05521acc1ee847108e6118c23a80bd000a348c21282d900c100460148361011e079c0418a6f002a049c2c1800107ba063c39d803703561bbc35982a7010a016c02e847308c611d405e806100d210946918cd91a36370c6fd80110c3627fc06c8e011bde373c24183370b950186047823b08562da45c08bc7169e135c070847f019602fc60d819f172e2f040b98373192901762c181e7010600041ee818f0dde00a439d808f14de005401b836100b6115450785bb1a46066c4b68425012a241a02dc2a714de2e34041808f040a28340ea82cb047208dc0338069084a380468d8def033e016c4a080bb0439016e23184751bf631e42418073028900de1ee8083011e10a46f5812719b600dc68e4005843e001410c83cd003e01ec1ff40378abe381424281a100b900a62c185c50002122c4c140159746361c6c58663084a3632000c08f0106079c1f1858d0f0e1bcc000823b047208143c2873d085a13d4169845700e2056438a874f0b0600542e085c517860fe401b8411005100de3c88ae08053000c7658a411892269a00ac08303ce0f8c0008bc30106079c1f1858d0f0a1cf4000842d09ea023c3c386f3047608e4155842b00c2))) (q (q (ReplayFast.packedGroup 6 0x9544bb806514ca030c06f880700fa038c06d80b5016e01745c5815302362cc4172816d080a05ec0af843d0f82232a02ec033003e00ac017817101da09544bb806501be056c6fb807d100e0bbc071800909da151408c8353021a19f400b848d00ba266447d88cb139601dc59a897a800f165c003416f81a20402029c92d020e3d2200ac0530029052e0a5801480eb01d400a40a981520052069c0d3002905b6414801482d70b3400a407b80f600520b1d02d0029056661b8014829f200400a413d90720052096cf5d0029047e3d3801482333d7c00a40fd8cc2005207cc655002903b6329801481c716ec00a40d58cc60052050c665002902661b08014811b03440fd40458b2e3a0a01ac0150b7205b2018c539010a047c0b24023802a143c29c838d0bda2ea466a80a1003e07b40224019806a00c401180150a72142c2df800901a21384020814d0602009c00c80c1031e07e42c781cf174d008e00a80350b7e142c29c802301c618cc6e28c2c8047005429c850b0012022408885bf0cd6198409384cf07e2008c28e8cf7043e066c4d44035825600542dc800901a200d40bd81fb0e860b9408b8bbd027604dc0ce8dda806b19ac018838d0069018e00a8539099201ec0984035802a14e4329800901c610cc06a80408063005406780ed010a006c08c8035011a04ac0b284c7174a0344081806301f2194c2bd803101fa0fac1e58099025a02c43cb8a0f053503e600a8119006a02340768063071a033c77385be80c703b40428119006a02340958165098e040c031846313c503a606f816b0535027e532824f0e3d023600a850f01da021400d80a1002a03b404284c707de37145d281650bda16f40f685b9008a02342ae82511dae147c7a04045871a343201ac01501da021400d80cf008a16f43a182e50a1e05942638ba502060fbc01a80f9002a143c004808f01d2027a07cc00914dd03a600a85bd01d22fdc5f98b8509ae26a2074c01501d204ec2cb866101e221da074c0150b2e198407880f8813f00545f685b91c9a0444045c13b1c91011600a80d1023204ac0768085098e06ac0b28009027a39fc4de89410116278c1e7806313b2011404c80cf0abe03a409a4045813e011209ec0d103f605ec09580ed010a131c0048a6f09161d0c1728117177a04ec6ed412b8a1e005208cc015010a2d4208bc1fb02f61d0c1728dde822b144400a41118a7200243a48c90820323ec00a85bd11e614e42dd848b11be012c00a88f50b7a23cc61588d3025206dc82581050efa09f446a4069802a30ac004872d0b7e005429c87e10bbe320449d80691852157412d839681d3005404286150cc205dc03240e39f42005206cc0150a1e14e40048c43162a049c020808481ab049c0d840c7802a032448680d111c626642de85bb018e263a068c01506c6017a064cc2b0029031e0d38992815f023c0838190814b0bcc1788900813f147410c4091822a066442e4081809a0ea203ec5b90029017e00a807d001601340478f5d1262017c2888f9d125a194c0148d11083a39ea03fc07f0102303409b8e8e810305540418c1080ff3a2c605813b1d1101f600a8f5d1f3a194c288800b009a0ea4047807997fa39b409d81371cd61d24734404d802a1444026406f802a16ec7af841c80cf2fb409b8e46809b00541c582fd06c60ca40268595002a0e2c1b1866b00ce24ea026c01506c60134033c5630269013600a866b07160d8c06a8118808b07ec1728d2310ee066c45980e31bba31cc1068bbc80870054042812d1b8a0b345a3404199da053200dc07900f900564e78013003601044ac809f014a00545ca89c300fe251c7f989830e22012c25b4041803600544e188fd128e0a24064870b139a3eec4ed823d03bd005600a8b950086006c00583a901a2002418780a50a1a2fe431986411356059c0904015972a273c02185390036002c1d480d1115a031c004830f014a005402084a102823b8c6bb8111080a33cc6548163112501065fc80428037273c0218539172a006c0208045071631840a78b730df601340888066808b23f445089c300de006c0208b951126260c040804b008a08f413b406f80362332022c0430a1a270c4e7804b03d22e5402289cd030605bc10040458086012c0f48b9f139215ac0ac845f01e610bc0378bde802b0054022830f011e270c5ca8090808b02bc0208946802b23f406c88cd015e010c0c58117002a011454e40d9815e099c063c18d008502be04780c7139e02bc1c8804318fa18e45fc40c791fa2e544e180c70123260c02589c300fe0242063c0af0036251a057cb95139e224c46689830102010c00489ab1386079429c804b018e021405789cd0ada205c22f81cb0f0a10bc1df86db18ce04b2057c9c30096079404080af139215ac16d81ca815f020405740c79386012c0f280810306273404e89c9015f31245cf842f047a2a6443c40a592b2002c47e406381da018a04cc08502f102360768085011901b680c814c8087273c04c806d11fa266c021801311421d744e18715014a251c00d8041119a067c0da40a580260a244e14043808626ac0148ef68133266c0098107138501b6052801b1336122c4c1894700da273400989c30916260c02189ab092e00a4587406d8026270c02183910036053c04c803f00da224c624813d0732175a052c48b014a) (ReplayFast.packedGroup 6 0x157c0888120809b17444344047811e080a022c08f036d00d60478112803b07f400e400d801a0072017c4cd003900a60478cd2803f023c6ba401b81fa007200bc08f062500560478318801f023c188400b824e0072001c01d0006049c017400381b6038c249801d01b6038c0768003001e00541b58169001602641d4813f017a005c0c2400b80160884040813e802b007477e80e300fa035400a801b003e002c026808100a6394c09b8bee803f07ec00f8ddf026e2ef200fcb230051006e00a8efd00fa038c06881fb0036007c014c8ef1179007e1f480e301b6000c007855f00fa37846ec834508e611a45378ddd017a064c28a8d5d034a05cc685401b80fa005406881fb1dfa038c06d8003001e157c5918de11bb20d142348a6f1bba064c0dd811f0a2a342c6ae401581c61d0a001c01d0abe0354278801d01c6157c03e80d50366034400f804500063bf400a801b006a034400288968037204423284d30fdd005606889a1000a239a001c01d003e11c400a8473017a01f473c80d50356038c06d834507ba0264068855f01da0e540b48149192a0c3400183a9028a01942b480290242031c00d8884805310f45c9892d1e9203dc05d401f803a049c04c80d10abe01f406a81bd0a76007c0b483a900fe0624029843d172624b407b883c803f0074071855f01aa3bf400f80350afa22cc08380291d32082474e4015803a035437f80150d8a0554365402f80f62f7a00cc91d13a21c2c7dd801918ea251200dc0d111f600bc4e080f7020e011a008c12b0a7200240208493010a006c0088c2880bf0024537801d02560264004872902ae03f429c84c70c82059a02ec12b0a721324251816501ce04c2024c01d0132247446580d1020204ac01cc08f10a61c4480382db03c60bc406880c51d5e271c03e8117138204dc101402f91f6079c4e0401d822a0072012c0ef02b1007608c805f02520074581802502c60284076861b0d0a0bac1728ed70b7e3aac20e81871cda25ac47a8f4b003203ea00ec02500be04a400e811902c60284342862f0c6200e430d8a1d19ee058417285bf058205b43f38027051a052c04b8073005224c2012c01d004a00bc00989c6805f017c01288f5025216fc4dd8119014218d405989171ba2271401782db118603341d48f4b00f100be2df80a1004a26ec02f88f50166245c03789d10e22401c0f381291c9a022c05f402b859e2402012c05d005e012402f81290b7e0d24311859700ce00ac28e874315f20444310802480bb017c094802f00de183c02e402f80be04a4017801300de0284059848b043a13044a0802b013500be02f812902c6087401980691dca04b40178e4880d301241658163043a00cc4bb8743028e16fc2bb81871c5d012602487d10c46017c094803904160174034805f002604640ca406982c6247202ec03901d603942ce900a8093058c10f402f813a26a2015c02b180204dc738402b82aa04ec5ff40258232017c04a841e803f0d4c06f810d009201d2008c491003e00ac0178011153e0094019805d0a720024532866b01b602d40a6808500ca03f40694011802216fa02ec491002216fc06e80250066004477280db016a02dc017802b003e2a7c02e857701ae01a42cc86790cf631b42a280831b3a294409c80ff01e6053406480f90fb6087c24a814f0a321dac3ab88771a4615f40aa8a908107017400f802b005e2a7c0348599004a19ec02680b70236020c019801f02122982034c0250b2a04940418033003e00ac0128a65039e00bc05a88c718da19ac06d88490d1e01a4061408381920952034c0fd026901762468aa6804b0094059808c8093020c0544025804a03440088013016e182c05a80db00660174004853918da053424680851966321c034804880bb02d405b83a70066004477280dd091a1004553807f125a227401e805b05b6037a01ec39b1215009600884910b7d0046246803d002219ec03e80e3006600ac00f802514ca027c1c0825b0be1009603e8033003e0ff40768011014219e407180db18da01740a080ab004a0344043408d81320282043c02f003e003406c811a80bb01f4019801f07fa017406e803d00fe004433c866d01da036c07a80f10186131c02980df076a1e8202ec0110cf619e4336807d005600bc00f817101c603b405b80331dc6056c06e80d718da13940cb812f023a03d4043817d0122176a01ec0ed0142026412a40118022009604c801d80fa038c464401181a2036c02e803300223b8c09a84e5001200bc00f800d023e046a008c05d00fa03b406d801d0022034400680a0803b017407680db016a00bc00f80dd01ae007401e867d002e0e541c880a1001a046c0a68084803b035c06e805d00fa02dc12a807f004a3d2444e81e5003a023409ecd2310ee04ec0aa8bc2803b0754352801c804b0954320807d005600bc00f817101c602dc019804d03f6054c09e81d519f22124012867d0d1e31b20a9c0b70b4e2ba4304414f81be21dc086c155026e2fca06fcbf11caa04ec72b405d80fa00ac017801f02e2038c07680b7006609544bb80f100ca037c0618a6500ba3b8c0a789fb103e09540b580778336062202ec033003e00ac017817101da09544bb806514ca030c06f80f100fa002473c805d00fe037406b87731a4621dc44e813b16a901760048033003e00ac017817101da)) (q (ReplayFast.packedGroup 5 0x1c000801301922454327820b005206a43898f490eb6009c01b897b00b62a42003c0c900160034003891c801b00040058013117e048c48a4001800a0324005800f01ee0034439800d00160004028802a8003003400a800b0b06242c16789010cd601640004015801a0046064891c801f002c422800b03ce1e1c38a8014801b002c083856b03ce0132005c00b002623ea005c8f311f60324001800d0016238c08380e311ea160c469820b001e1df438b833911aa041400e8be317ad003e00180e311ea15ac47181070b09003600180e311ea15ac47181070b0a000c07188f50192234c327820b001615ac47181070efa1e1438b87890eb60ce42cf88d50276041405680e08017038c06480448013033c01240078246232a002c0c70007000c2458003196604540718111000e14e4082800f01920344004800d0366002c0e081bb17be310c02e864112820874008810103f60012008c0c91d5611441c44005800a01c2006c007022a14e4001810501a2003c0fd80e3022200240448a0f001a00c4036814d018204c40d6804f137a05ec09e400d8006183c08a8539001e283c00380e30192006c3358033005a00842508d01043a2c5407983dd13c6068c18d82ef02de001c08a853900060414068800f03f6038c0888009002e1c443c1800d00e1000e29c800f01a2001c02485bf02d2000c0088093022a14e400785bf01a20124030800700c6042c1c681810af6000c0b4801b0cd60024020808902ea1e5c0dc80b10535003e003866b002601246288022801b3f54825801f1181001e064802f0a7204ac00780d11726003400384c71966021421e803501c601f400c8f48806b00bc0078009025614e4068800d0ace017c00384c7010a05340608a1d021e02e45188cb30c7a12540798b930a8a0ea40a889311e96087c03b81e103ee073c00a80bd0e221c2c1cb87831e0e15dc7588f490b7e10bc01a90351eea122c4f0804b1211003e005802f001e000c09581110012344429c84cf196601242df8e2f028e029c2cb8cf71a45003e01780031e96004c7a4856b01a22e4c245803d009616143c38715014a079c007402f875200bc0218003096214e409581110abe002c0b284cf056e01ac02a80531d2a3a5c28a8d7880ab0694229405389f61d7c573805302763a4469f8c8919e5014e6098b8919122dc2021c0d1075204ac006805f000e01fa017c3a90256014c0328131000f04ac1d4853902a2006c0688043097e01540a48567000e32cc0bf802e8087004c2458056805f32cc29c802f02060024068812b00220124180804300c2053462082eb01d1019609583a900be01fa029c12b0006) (q (ReplayFast.packedGroup 3 0x1e4e58dd10021000e0008003000a002c00080c91376245c08382f113a2079c0658711008e27143c188c30cce34ac0a1897c800b002c0038005001a0024000888a8007000c4c9400d800e00340718890801b002c004c0f7015d001e4e0800101c626ea000c007001a00040098890800f001c06480010bda166c1ca80a30012082c35f818680130004064801312390006064800d000e0004444800f007e002402c848b0266055a006c00d0016001c0648015123a000c2f6801b022a057406380f70b36193c105802903521c2c42d8505071a00ec4e5856f0d1a07d45a14015801a003e00089c0801b000c063800b01ee) (ReplayFast.packedGroup 1 0xd10002000c009807d138d000e00180e3138200140058007022a00fc46580390021)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31992 : (runProg 6 (evenMask 217) (s31992,get4 s31992 0) p31992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h32 h64 h68 h75 h76 h84 h96 h100 h103 h104 h112 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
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
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have good : Claims4 f s31992 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4411 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z915,(R Z6014 u68 68),Z915,Z915⟩,⟨(R Z1764 u100 100),(R Z6841 u68 68),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2858,Z7551,Z2858,Z2858⟩⟩,⟨⟨Z267,(R (R Z5020 u63 63) u127 127),Z267,Z267⟩,⟨Z1106,Z6296,Z1106,Z1106⟩,⟨(R u7 Z1992 7),Z6963,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,Z7755,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z5430 u63 63) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1271 121),Z6554,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2271,Z7167,Z2271,Z2271⟩,Z3527⟩,⟨⟨Z695,(R (R Z5749 u63 63) u127 127),Z695,Z695⟩,⟨Z1495,(R (R Z6750 u68 68) u75 75),Z1495,Z1495⟩,⟨(R u121 Z2551 121),Z7392,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4554,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z6076,Z969,Z969⟩,⟨Z1820,(R Z6865 u68 68),Z1820,Z1820⟩,⟨(R u57 Z2947 57),Z7594,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z5250 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1126,Z6360,Z1126,Z1126⟩,⟨(R u121 Z2117 121),Z6993,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,Z7820,Z3372,Z3372⟩⟩,⟨⟨(R Z517 u12 12),(R Z5528 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1325,Z6614,Z1325,Z1325⟩,⟨Z2332,(R Z7217 u75 75),Z2332,Z2332⟩,Z3593⟩,⟨⟨(R u7 Z723 7),(R Z5804 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1579 u63 63),(R Z6775 u68 68),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u116 Z2642 116),Z7440,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4647 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,Z6168,Z1032,Z1032⟩,⟨Z1894,Z6894,Z1894,Z1894⟩,⟨(R u121 Z2963 121),Z7674,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),Z5303,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z6418,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2173,Z7061,Z2173,Z2173⟩,Z3424⟩,⟨⟨Z620,(R Z5581 u56 56),Z620,Z620⟩,⟨Z1374,Z6698,Z1374,Z1374⟩,⟨(R u126 Z2393 126),(R Z7261 u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3663⟩,⟨⟨(R u112 (R u76 Z802 76) 112),(R (R (R Z5861 u56 56) u63 63) u127 127),(R u112 (R u76 Z802 76) 112),(R u112 (R u76 Z802 76) 112)⟩,⟨Z1659,(R Z6797 u68 68),Z1659,Z1659⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7493,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z4111 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4732 u60 60) u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,(R Z6232 u75 75),Z1073,Z1073⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6926,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u116 Z3106 116),Z7717,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5380 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,Z6484,Z1224,Z1224⟩,⟨Z2220,Z7100,Z2220,Z2220⟩,Z3470⟩,⟨⟨Z654,(R (R Z5703 u60 60) u100 100),Z654,Z654⟩,⟨(R u76 Z1430 76),(R Z6728 u68 68),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7316,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3726⟩,⟨⟨Z864,(R Z5972 u68 68),Z864,Z864⟩,⟨Z1723,(R Z6817 u68 68),Z1723,Z1723⟩,⟨(R u126 Z2806 126),Z7519,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4470 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z922 20),(R Z6028 u68 68),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1773,(R Z6847 u68 68),Z1773,Z1773⟩,⟨(R (R Z2875 u103 103) u127 127),Z7567,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨Z271,(R (R Z5046 u63 63) u127 127),Z271,Z271⟩,⟨Z1110,Z6312,Z1110,Z1110⟩,⟨(R u7 Z1997 7),Z6968,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,Z7769,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z478 76),Z5460,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1279 121),Z6566,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2278 76),(R Z7189 u75 75),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3534⟩,⟨⟨Z702,(R Z5766 u60 60),Z702,Z702⟩,⟨Z1499,(R (R Z6755 u68 68) u75 75),Z1499,Z1499⟩,⟨(R (R Z2584 u52 52) u58 58),Z7403,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4579 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z975 20),(R Z6104 u75 75),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6878 u68 68),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z2951 121),Z7608,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z5274 u56 56),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),Z6370,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2125 121),Z7002,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3378,Z7837,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5541 u63 63) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1336,Z6626,Z1336,Z1336⟩,⟨Z2342,(R Z7224 u75 75),Z2342,Z2342⟩,Z3611⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5815 u56 56) u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z6782 u68 68),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u116 Z2647 116),Z7450,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4702 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,(R Z6184 u75 75),Z1049,Z1049⟩,⟨Z1905,Z6900,Z1905,Z1905⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7690,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5310 u56 56) u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z6428,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2185,Z7069,Z2185,Z2185⟩,Z3430⟩,⟨⟨Z628,(R (R Z5661 u60 60) u100 100),Z628,Z628⟩,⟨Z1389,(R (R Z6714 u68 68) u75 75),Z1389,Z1389⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7272 u75 75),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3671⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5868 u60 60) u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z6802 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,Z7500,Z2735,Z2735⟩,Z4211⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4936 u63 63) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1077,Z6248,Z1077,Z1077⟩,⟨(R u104 Z1954 104),Z6933,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7733,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5388 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u96 96),Z6500,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2236,Z7121,Z2236,Z2236⟩,Z3501⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5715 u60 60),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1461,(R Z6734 u68 68),Z1461,Z1461⟩,⟨Z2507,Z7337,Z2507,Z2507⟩,Z3733⟩,⟨⟨Z882,(R Z5984 u68 68),Z882,Z882⟩,⟨Z1735,(R Z6823 u68 68),Z1735,Z1735⟩,⟨(R u126 Z2813 126),Z7524,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4506 u60 60) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z6040,Z943,Z943⟩,⟨Z1790,(R Z6852 u68 68),Z1790,Z1790⟩,⟨(R u116 Z2911 116),Z7582,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z288,(R (R (R Z5055 u56 56) u63 63) u127 127),Z288,Z288⟩,⟨Z1115,Z6322,Z1115,Z1115⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6976,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z3325,Z7779,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z482 76),(R Z5486 u60 60),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6580,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u112 (R u76 Z2287 76) 112),(R Z7198 u75 75),(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3568⟩,⟨⟨(R u7 Z707 7),(R Z5781 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),(R (R Z6760 u68 68) u75 75),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2596,Z7413,Z2596,Z2596⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4590,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z982 20),Z6120,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1873,Z6886,Z1873,Z1873⟩,⟨(R u121 Z2955 121),Z7627,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),Z5279,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z6380,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z7023,Z2136,Z2136⟩,Z3385⟩,⟨⟨(R u76 (R (R Z594 u68 68) u75 75) 76),(R (R Z5558 u63 63) u127 127),(R u76 (R (R Z594 u68 68) u75 75) 76),(R u76 (R (R Z594 u68 68) u75 75) 76)⟩,⟨Z1340,Z6640,Z1340,Z1340⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7244 u75 75),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3642⟩,⟨⟨(R Z754 u75 75),(R (R Z5831 u63 63) u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R Z1605 u127 127),(R Z6786 u68 68),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2658,Z7464,Z2658,Z2658⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4716 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,(R Z6196 u75 75),Z1056,Z1056⟩,⟨(R Z1921 u103 103),(R Z6909 u75 75),(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u57 Z3034 57),Z7697,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5325 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1177,Z6440,Z1177,Z1177⟩,⟨Z2189,Z7079,Z2189,Z2189⟩,Z3446⟩,⟨⟨Z644,(R (R (R Z5679 u63 63) u100 100) u127 127),Z644,Z644⟩,⟨(R Z1393 u75 75),(R Z6718 u68 68),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u112 Z2431 112),Z7293,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3679⟩,⟨⟨(R u65 Z845 65),(R Z5954 u68 68),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R Z6807 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2764,Z7506,Z2764,Z2764⟩,Z4230⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4964 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),Z6264,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 Z1961 104),Z6942,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z3199 126),Z7741,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z436 u75 75),(R Z5406 u60 60),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u57 Z1239 57),Z6512,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2240 u75 75),Z7137,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3512⟩,⟨⟨Z680,(R (R Z5724 u63 63) u127 127),Z680,Z680⟩,⟨Z1475,(R Z6739 u68 68),Z1475,Z1475⟩,⟨(R u121 Z2535 121),Z7355,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3741⟩,⟨⟨Z907,(R Z5992 u68 68),Z907,Z907⟩,⟨Z1755,(R Z6831 u68 68),Z1755,Z1755⟩,⟨Z2821,Z7535,Z2821,Z2821⟩,(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4531,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z6056,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6859 u68 68),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u104 Z2920 104),Z7589,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z295,(R (R Z5207 u63 63) u127 127),Z295,Z295⟩,⟨Z1121,Z6340,Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z6985,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,Z7799,Z3352,Z3352⟩⟩,⟨⟨Z486,(R Z5504 u60 60),Z486,Z486⟩,⟨(R (R Z1314 u30 30) u58 58),Z6602,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7207 u75 75),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3574⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5787 u56 56) u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z6769 u68 68),Z1553,Z1553⟩,⟨Z2611,Z7427,Z2611,Z2611⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4614 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u20 Z994 20) u52 52),Z6136,(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z1879,Z6890,Z1879,Z1879⟩,⟨(R u121 Z2959 121),Z7637,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),Z5288,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z6408,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7050 u75 75),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3412⟩,⟨⟨Z599,(R (R Z5576 u63 63) u127 127),Z599,Z599⟩,⟨Z1363,Z6658,Z1363,Z1363⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7250 u75 75),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3651⟩,⟨⟨(R u112 Z788 112),(R (R (R Z5837 u60 60) u63 63) u127 127),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z6793 u68 68),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u116 Z2694 116),Z7473,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4078⟩⟩,⟨⟨⟨Z88,(R (R (R Z4727 u56 56) u63 63) u127 127),Z88,Z88⟩,⟨Z1064,(R Z6208 u75 75),Z1064,Z1064⟩,⟨Z1931,Z6920,Z1931,Z1931⟩,⟨(R u121 Z3058 121),Z7709,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5360 u56 56) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 (R u20 Z1187 20) 32),Z6464,(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩,⟨Z2204,Z7088,Z2204,Z2204⟩,Z3455⟩,⟨⟨Z650,(R Z5694 u100 100),Z650,Z650⟩,⟨(R u32 (R u20 Z1399 20) 32),(R Z6723 u68 68),(R u32 (R u20 Z1399 20) 32),(R u32 (R u20 Z1399 20) 32)⟩,⟨(R u112 (R u104 Z2482 104) 112),Z7303,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3712⟩,⟨⟨(R u65 Z853 65),(R (R Z5962 u68 68) u75 75),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R Z6811 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2770,Z7514,Z2770,Z2770⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4994 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6278,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z1966 104),Z6952,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z3207 126),Z7748,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5414 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1248 57),Z6532,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2264 u12 12) u48 48),Z7149,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3521⟩,⟨⟨Z686,(R Z5741 u60 60),Z686,Z686⟩,⟨Z1481,(R Z6745 u68 68),Z1481,Z1481⟩,⟨(R u121 Z2544 121),Z7366,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3757⟩,⟨⟨(R Z911 u84 84),(R Z6002 u68 68),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1759 u100 100),(R Z6836 u68 68),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7545,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,Z4386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4418 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z916 u84 84),(R Z6016 u68 68),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1765,(R Z6842 u68 68),Z1765,Z1765⟩,⟨Z2864,Z7553,Z2864,Z2864⟩⟩,⟨⟨Z268,(R Z5027 u60 60),Z268,Z268⟩,⟨Z1107,Z6300,Z1107,Z1107⟩,⟨(R u7 Z1993 7),Z6964,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,Z7756,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5452 u60 60) u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1274 121),Z6556,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2272 76),(R Z7179 u75 75),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3530⟩,⟨⟨Z699,(R (R (R Z5752 u60 60) u63 63) u127 127),Z699,Z699⟩,⟨Z1496,(R (R Z6751 u68 68) u75 75),Z1496,Z1496⟩,⟨Z2560,Z7398,Z2560,Z2560⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4558,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z971 20),Z6080,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1822,(R Z6866 u68 68),Z1822,Z1822⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7596,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5256 u60 60) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1127,Z6362,Z1127,Z1127⟩,⟨(R u121 Z2119 121),Z6994,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,Z7822,Z3373,Z3373⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5529 u56 56) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1326,Z6616,Z1326,Z1326⟩,⟨Z2334,(R Z7219 u75 75),Z2334,Z2334⟩,Z3594⟩,⟨⟨(R u7 Z725 7),(R (R Z5806 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1590,(R Z6779 u68 68),Z1590,Z1590⟩,⟨(R u116 Z2643 116),Z7444,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4648 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z6172 u75 75),Z1044,Z1044⟩,⟨Z1895,Z6895,Z1895,Z1895⟩,⟨(R u121 Z2964 121),Z7682,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z5306 u63 63) u127 127),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1165 71),Z6420,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,Z7064,Z2177,Z2177⟩,Z3425⟩,⟨⟨Z621,(R (R Z5583 u63 63) u127 127),Z621,Z621⟩,⟨Z1376,Z6700,Z1376,Z1376⟩,⟨(R u126 Z2394 126),(R Z7262 u75 75),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3666⟩,⟨⟨Z811,(R (R (R Z5862 u60 60) u63 63) u127 127),Z811,Z811⟩,⟨(R u1 Z1663 1),(R Z6798 u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7494,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,(R Z4114 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4923,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1074,Z6236,Z1074,Z1074⟩,⟨(R u104 Z1951 104),Z6928,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u116 Z3117 116),Z7719,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5381 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6492,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2223,Z7103,Z2223,Z2223⟩,Z3471⟩,⟨⟨Z657,(R (R (R Z5704 u63 63) u100 100) u127 127),Z657,Z657⟩,⟨(R u76 Z1436 76),(R (R Z6731 u68 68) u75 75),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z7322,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3727⟩,⟨⟨(R u20 Z875 20),(R Z5976 u68 68),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1724,(R Z6818 u68 68),Z1724,Z1724⟩,⟨(R u126 Z2807 126),Z7521,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4303 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4490 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z926 20),Z6030,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1787,(R Z6848 u68 68),Z1787,Z1787⟩,⟨(R (R Z2876 u103 103) u127 127),Z7568,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z272,(R (R Z5050 u63 63) u127 127),Z272,Z272⟩,⟨Z1112,Z6316,Z1112,Z1112⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6973,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨Z3322,Z7772,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5463 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1280 121),Z6568,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2280 112),(R Z7191 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3563⟩,⟨⟨Z703,(R (R Z5767 u63 63) u127 127),Z703,Z703⟩,⟨(R u126 Z1533 126),(R (R Z6756 u68 68) u75 75),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7404,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4582 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z976 20),Z6108,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z6880 u68 68),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u121 Z2952 121),Z7609,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5275 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z6372,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z7005,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3380,Z7839,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z588 76),(R Z5549 u60 60),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1337,Z6628,Z1337,Z1337⟩,⟨Z2344,(R Z7234 u75 75),Z2344,Z2344⟩,Z3613⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5816 u60 60) u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6783 u68 68),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u116 Z2648 116),Z7454,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4706 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1050,(R Z6188 u75 75),Z1050,Z1050⟩,⟨Z1914,(R Z6903 u75 75),Z1914,Z1914⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7691,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5311 u56 56) u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z6434,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2186,Z7072,Z2186,Z2186⟩,Z3441⟩,⟨⟨Z631,(R (R (R Z5662 u63 63) u100 100) u127 127),Z631,Z631⟩,⟨(R Z1390 u75 75),(R Z6715 u68 68),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z7275 u75 75),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3674⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5870 u56 56) u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),(R Z6803 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7503,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4214⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4951 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1079,Z6252,Z1079,Z1079⟩,⟨Z1956,Z6935,Z1956,Z1956⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7734,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5395 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1233 u84 84) u96 96),Z6502,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2237 u75 75),Z7124,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3503⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5716 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6735 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z7339,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3737⟩,⟨⟨Z895,(R Z5986 u68 68),Z895,Z895⟩,⟨Z1743,(R Z6825 u68 68),Z1743,Z1743⟩,⟨(R u126 Z2815 126),Z7527,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z956,Z6044,Z956,Z956⟩,⟨Z1791,(R Z6853 u68 68),Z1791,Z1791⟩,⟨(R u104 Z2914 104),Z7584,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z292,(R (R (R Z5056 u60 60) u63 63) u127 127),Z292,Z292⟩,⟨Z1116,Z6324,Z1116,Z1116⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6978,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨Z3326,Z7781,Z3326,Z3326⟩⟩,⟨⟨Z483,(R (R Z5487 u63 63) u127 127),Z483,Z483⟩,⟨(R (R Z1311 u30 30) u58 58),Z6588,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2295,(R Z7202 u75 75),Z2295,Z2295⟩,Z3569⟩,⟨⟨(R u7 Z710 7),(R (R Z5782 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1545 126),(R (R Z6761 u68 68) u75 75),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2598 116),Z7415,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4602,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z984 20),Z6128,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1874,Z6887,Z1874,Z1874⟩,⟨(R u121 Z2956 121),Z7633,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5282 u56 56),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z6392,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z7031,Z2151,Z2151⟩,Z3386⟩,⟨⟨(R u76 (R (R Z596 u68 68) u75 75) 76),Z5561,(R u76 (R (R Z596 u68 68) u75 75) 76),(R u76 (R (R Z596 u68 68) u75 75) 76)⟩,⟨Z1341,Z6642,Z1341,Z1341⟩,⟨(R u126 Z2380 126),(R Z7245 u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3644⟩,⟨⟨Z758,(R Z5833 u60 60),Z758,Z758⟩,⟨(R u32 Z1612 32),(R Z6787 u68 68),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2659,Z7468,Z2659,Z2659⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4722 u56 56) u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1058,(R Z6200 u75 75),Z1058,Z1058⟩,⟨Z1922,(R Z6913 u75 75),Z1922,Z1922⟩,⟨(R u121 Z3046 121),Z7701,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5326 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z6448,Z1182,Z1182⟩,⟨Z2194,Z7082,Z2194,Z2194⟩,Z3447⟩,⟨⟨Z646,(R Z5683 u100 100),Z646,Z646⟩,⟨Z1394,(R Z6719 u68 68),Z1394,Z1394⟩,⟨(R u112 Z2434 112),Z7294,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3707⟩,⟨⟨(R u65 Z847 65),(R Z5956 u68 68),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R Z6808 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2766,Z7508,Z2766,Z2766⟩,Z4231⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4965 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6266,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z1962 104),Z6948,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z3204 126),Z7744,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z440,(R (R Z5407 u63 63) u127 127),Z440,Z440⟩,⟨(R u57 Z1242 57),Z6518,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2241 u75 75),Z7138,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3515⟩,⟨⟨Z681,(R Z5730 u60 60),Z681,Z681⟩,⟨Z1476,(R Z6740 u68 68),Z1476,Z1476⟩,⟨(R u121 Z2538 121),Z7358,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3753⟩,⟨⟨Z908,(R Z5996 u68 68),Z908,Z908⟩,⟨Z1756,(R Z6832 u68 68),Z1756,Z1756⟩,⟨Z2825,Z7539,Z2825,Z2825⟩,(R Z4375 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4539,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z6060,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1815 u100 100),(R Z6860 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z7590,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨Z296,(R Z5220 u60 60),Z296,Z296⟩,⟨Z1123,Z6348,Z1123,Z1123⟩,⟨(R u57 Z2095 57),Z6986,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z7800,Z3353,Z3353⟩⟩,⟨⟨Z491,(R (R Z5505 u63 63) u127 127),Z491,Z491⟩,⟨Z1316,Z6604,Z1316,Z1316⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7208 u75 75),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3575⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5788 u60 60) u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 Z1554 32),(R Z6771 u68 68),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2613,Z7430,Z2613,Z2613⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4619 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u20 Z996 20) u52 52),Z6138,(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1885,Z6891,Z1885,Z1885⟩,⟨(R u121 Z2960 121),Z7639,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5291 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),Z6410,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7054,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3413⟩,⟨⟨Z606,Z5577,Z606,Z606⟩,⟨Z1368,Z6660,Z1368,Z1368⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7253 u75 75),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3653⟩,⟨⟨(R u112 (R u76 Z791 76) 112),(R (R Z5856 u63 63) u127 127),(R u112 (R u76 Z791 76) 112),(R u112 (R u76 Z791 76) 112)⟩,⟨(R u32 Z1623 32),(R Z6794 u68 68),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u116 Z2697 116),Z7475,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4728 u56 56) u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,(R Z6212 u75 75),Z1067,Z1067⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6921,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3059 121),Z7712,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u32 (R u20 Z1193 20) 32),Z6468,(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩,⟨Z2207,Z7091,Z2207,Z2207⟩,Z3456⟩,⟨⟨Z651,(R (R Z5696 u60 60) u100 100),Z651,Z651⟩,⟨(R u32 (R u20 Z1405 20) 32),(R Z6724 u68 68),(R u32 (R u20 Z1405 20) 32),(R u32 (R u20 Z1405 20) 32)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z7307,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3713⟩,⟨⟨(R u65 Z854 65),(R (R Z5964 u68 68) u75 75),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z6812 u68 68),Z1706,Z1706⟩,⟨Z2771,Z7515,Z2771,Z2771⟩,Z4278⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5000 u60 60) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z6280,Z1103,Z1103⟩,⟨Z1969,Z6953,Z1969,Z1969⟩,⟨(R u126 Z3208 126),Z7750,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5416 u56 56) u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1265 121),Z6536,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2265 u12 12) u48 48) u60 60),Z7154,(R (R (R Z2265 u12 12) u48 48) u60 60),(R (R (R Z2265 u12 12) u48 48) u60 60)⟩,Z3522⟩,⟨⟨Z689,(R (R Z5742 u63 63) u127 127),Z689,Z689⟩,⟨Z1484,(R Z6747 u68 68),Z1484,Z1484⟩,⟨(R u121 Z2547 121),Z7367,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨(R Z912 u84 84),(R Z6004 u68 68),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1760 u100 100),(R Z6838 u68 68),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7546,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,Z4387⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4419 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R Z6018 u68 68),Z917,Z917⟩,⟨Z1767,(R Z6844 u68 68),Z1767,Z1767⟩,⟨(R (R Z2872 u103 103) u127 127),Z7561,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨Z269,(R (R Z5028 u63 63) u127 127),Z269,Z269⟩,⟨Z1108,Z6304,Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z6965,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,Z7763,Z3319,Z3319⟩⟩,⟨⟨Z473,(R (R (R Z5453 u63 63) u100 100) u127 127),Z473,Z473⟩,⟨(R u121 Z1276 121),Z6558,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2274 112),(R Z7184 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3531⟩,⟨⟨Z700,(R Z5759 u60 60),Z700,Z700⟩,⟨Z1497,(R (R Z6753 u68 68) u75 75),Z1497,Z1497⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7400,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4560,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z972 20),Z6092,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1827,(R Z6868 u68 68),Z1827,Z1827⟩,⟨(R u121 Z2949 121),Z7601,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1128,Z6364,Z1128,Z1128⟩,⟨(R u121 Z2121 121),Z6997,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3375,Z7827,Z3375,Z3375⟩⟩,⟨⟨Z519,(R (R (R Z5531 u63 63) u100 100) u127 127),Z519,Z519⟩,⟨Z1328,Z6618,Z1328,Z1328⟩,⟨Z2336,(R Z7220 u75 75),Z2336,Z2336⟩,Z3595⟩,⟨⟨(R u71 Z733 71),(R (R Z5810 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1591,(R Z6780 u68 68),Z1591,Z1591⟩,⟨(R u116 Z2645 116),Z7445,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4679,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R Z6176 u75 75),Z1046,Z1046⟩,⟨Z1897,Z6897,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7688,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,(R Z5308 u60 60),Z334,Z334⟩,⟨(R u71 Z1167 71),Z6422,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2180,Z7065,Z2180,Z2180⟩,Z3427⟩,⟨⟨Z623,(R (R (R Z5585 u56 56) u63 63) u127 127),Z623,Z623⟩,⟨Z1385,Z6708,Z1385,Z1385⟩,⟨Z2401,(R Z7268 u75 75),Z2401,Z2401⟩,Z3668⟩,⟨⟨(R u1 Z814 1),(R (R Z5865 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),(R Z6799 u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7495,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4929,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1075,Z6240,Z1075,Z1075⟩,⟨(R u104 Z1952 104),Z6931,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z3120 u128 128),Z7727,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z5384,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6494,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2226,Z7104,Z2226,Z2226⟩,Z3472⟩,⟨⟨Z663,(R (R (R (R Z5706 u56 56) u63 63) u100 100) u127 127),Z663,Z663⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z6732 u68 68),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u112 (R u104 Z2498 104) 112),Z7325,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3729⟩,⟨⟨(R u20 Z877 20),(R Z5978 u68 68),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1726,(R Z6819 u68 68),Z1726,Z1726⟩,⟨(R u126 Z2809 126),Z7522,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4499 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z928,Z6032,Z928,Z928⟩,⟨Z1788,(R Z6849 u68 68),Z1788,Z1788⟩,⟨(R (R Z2877 u103 103) u127 127),Z7578,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨Z285,(R Z5052 u60 60),Z285,Z285⟩,⟨Z1113,Z6318,Z1113,Z1113⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6974,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨Z3323,Z7773,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5472 u63 63) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1282,Z6572,Z1282,Z1282⟩,⟨(R u112 (R u76 Z2281 76) 112),(R Z7194 u75 75),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,Z3564⟩,⟨⟨Z704,(R Z5777 u60 60),Z704,Z704⟩,⟨(R u126 Z1535 126),(R (R Z6757 u68 68) u75 75),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7407,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4586 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z978 20),Z6112,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6884 u75 75),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u121 Z2953 121),Z7614,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5276 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z6374,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z7009,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,Z7850,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5550 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1338,Z6632,Z1338,Z1338⟩,⟨Z2345,(R Z7240 u75 75),Z2345,Z2345⟩,Z3620⟩,⟨⟨(R u71 Z746 71),(R (R Z5827 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6784 u68 68),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u116 Z2649 116),Z7457,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4707 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,(R Z6192 u75 75),Z1053,Z1053⟩,⟨(R Z1919 u103 103),(R Z6904 u75 75),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z3032 57),Z7693,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5312 u60 60) u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z6436,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2187,Z7074,Z2187,Z2187⟩,Z3443⟩,⟨⟨Z635,(R (R Z5670 u60 60) u100 100),Z635,Z635⟩,⟨(R Z1391 u75 75),(R Z6716 u68 68),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R Z2427 u63 63),(R Z7279 u75 75),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3675⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5871 u60 60) u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z6805 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2748,Z7504,Z2748,Z2748⟩,Z4218⟩⟩,⟨⟨⟨Z194,Z4958,Z194,Z194⟩,⟨Z1082,Z6256,Z1082,Z1082⟩,⟨Z1957,Z6938,Z1957,Z1957⟩,⟨(R u126 Z3197 126),Z7737,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5396 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1234 u84 84) u96 96),Z6504,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R Z2238 u75 75),Z7130,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3505⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5720,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6737 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z7349,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3738⟩,⟨⟨Z897,(R Z5988 u68 68),Z897,Z897⟩,⟨Z1744,(R Z6829 u68 68),Z1744,Z1744⟩,⟨(R u126 Z2816 126),Z7530,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4359 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4514,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,Z6048,Z958,Z958⟩,⟨Z1805,(R Z6856 u68 68),Z1805,Z1805⟩,⟨(R u116 (R u104 Z2916 104) 116),Z7587,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨Z293,Z5199,Z293,Z293⟩,⟨Z1118,Z6328,Z1118,Z1118⟩,⟨Z2083,Z6983,Z2083,Z2083⟩,⟨Z3341,Z7783,Z3341,Z3341⟩⟩,⟨⟨Z484,(R (R Z5498 u63 63) u127 127),Z484,Z484⟩,⟨(R Z1312 u58 58),Z6592,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2310,(R Z7204 u75 75),Z2310,Z2310⟩,Z3570⟩,⟨⟨(R u7 Z713 7),(R Z5784 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),(R Z6764 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2599 116),Z7416,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4603,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z987 20),Z6130,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1876,Z6888,Z1876,Z1876⟩,⟨(R u121 Z2957 121),Z7634,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5284 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z6400,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7033,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R u76 (R (R Z597 u68 68) u75 75) 76),Z5562,(R u76 (R (R Z597 u68 68) u75 75) 76),(R u76 (R (R Z597 u68 68) u75 75) 76)⟩,⟨Z1347,Z6644,Z1347,Z1347⟩,⟨(R u126 Z2382 126),(R Z7247 u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3645⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z5834 u63 63) u127 127),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u32 Z1614 32),(R Z6789 u68 68),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2665,Z7470,Z2665,Z2665⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4723 u56 56) u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1060,(R Z6202 u75 75),Z1060,Z1060⟩,⟨(R Z1923 u103 103),Z6918,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u121 Z3047 121),Z7705,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5339 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u20 Z1183 20),Z6452,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2196,Z7084,Z2196,Z2196⟩,Z3451⟩,⟨⟨Z647,(R (R Z5685 u60 60) u100 100),Z647,Z647⟩,⟨(R u32 Z1395 32),(R Z6720 u68 68),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2440,Z7299,Z2440,Z2440⟩,Z3708⟩,⟨⟨(R u65 Z849 65),(R Z5958 u68 68),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),(R Z6809 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2767,Z7512,Z2767,Z2767⟩,Z4239⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4976 u56 56),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6268,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 Z1963 104),Z6950,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z3205 126),Z7745,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z457,(R (R Z5411 u63 63) u127 127),Z457,Z457⟩,⟨(R u57 Z1244 57),Z6522,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,Z7145,Z2242,Z2242⟩,Z3517⟩,⟨⟨Z683,(R (R Z5731 u63 63) u127 127),Z683,Z683⟩,⟨Z1478,(R Z6741 u68 68),Z1478,Z1478⟩,⟨(R u121 Z2541 121),Z7359,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3754⟩,⟨⟨Z909,(R Z5998 u68 68),Z909,Z909⟩,⟨Z1757,(R Z6833 u68 68),Z1757,Z1757⟩,⟨Z2837,Z7542,Z2837,Z2837⟩,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4543 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z6068,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z6862 u68 68),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u57 Z2945 57),Z7591,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z297,(R (R Z5221 u63 63) u127 127),Z297,Z297⟩,⟨Z1124,Z6352,Z1124,Z1124⟩,⟨(R u121 Z2112 121),Z6988,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3355,Z7812,Z3355,Z3355⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5507 u56 56) u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1319,Z6606,Z1319,Z1319⟩,⟨Z2325,(R Z7211 u75 75),Z2325,Z2325⟩,Z3589⟩,⟨⟨(R u7 Z720 7),(R Z5794 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1555 32),(R Z6772 u68 68),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2632,Z7436,Z2632,Z2632⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4636,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z6148,Z1023,Z1023⟩,⟨Z1888,Z6892,Z1888,Z1888⟩,⟨(R u121 Z2961 121),Z7645,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5300 u56 56),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),Z6412,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z7055,Z2164,Z2164⟩,Z3415⟩,⟨⟨Z609,(R Z5578 u56 56),Z609,Z609⟩,⟨Z1369,Z6664,Z1369,Z1369⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7254 u75 75),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3658⟩,⟨⟨(R u112 (R u76 Z797 76) 112),(R Z5858 u60 60),(R u112 (R u76 Z797 76) 112),(R u112 (R u76 Z797 76) 112)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z6795 u68 68),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R u116 Z2703 116),Z7490,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4086⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4730 u60 60) u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R Z6218 u75 75),Z1070,Z1070⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6924,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3060 121),Z7714,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5371 u60 60),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u32 (R u20 Z1199 20) 32),Z6472,(R u32 (R u20 Z1199 20) 32),(R u32 (R u20 Z1199 20) 32)⟩,⟨Z2209,Z7092,Z2209,Z2209⟩,Z3458⟩,⟨⟨Z652,(R (R (R Z5697 u63 63) u100 100) u127 127),Z652,Z652⟩,⟨(R u76 Z1423 76),(R Z6725 u68 68),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u112 Z2487 112),Z7309,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3715⟩,⟨⟨(R u65 Z856 65),(R Z5968 u68 68),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z6814 u68 68),Z1712,Z1712⟩,⟨(R u126 Z2800 126),Z7516,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4284⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5011 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1104,Z6284,Z1104,Z1104⟩,⟨Z1975,Z6955,Z1975,Z1975⟩,⟨(R u126 Z3209 126),Z7751,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z5417 u60 60) u63 63) u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1268 121),Z6538,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),Z7155,(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,Z3524⟩,⟨⟨Z692,(R (R Z5746 u63 63) u127 127),Z692,Z692⟩,⟨Z1487,(R (R Z6748 u68 68) u75 75),Z1487,Z1487⟩,⟨(R u121 Z2548 121),Z7379,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩,⟨⟨(R Z913 u84 84),(R Z6006 u68 68),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1761 u100 100),(R Z6839 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2852,Z7548,Z2852,Z2852⟩,Z4392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4420 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z919 20),(R Z6020 u68 68),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1770,(R Z6845 u68 68),Z1770,Z1770⟩,⟨(R Z2874 u103 103),Z7563,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨Z270,(R (R Z5035 u63 63) u127 127),Z270,Z270⟩,⟨Z1109,Z6308,Z1109,Z1109⟩,⟨(R u7 Z1996 7),Z6967,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3320,Z7765,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z477 76),Z5455,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),Z6560,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z7185 u75 75),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,Z3533⟩,⟨⟨Z701,(R (R Z5760 u63 63) u127 127),Z701,Z701⟩,⟨Z1498,(R (R Z6754 u68 68) u75 75),Z1498,Z1498⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7401,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),Z6100,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1833,(R Z6870 u68 68),Z1833,Z1833⟩,⟨(R u121 Z2950 121),Z7605,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5267 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,Z6368,Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z6998,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3376,Z7831,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z584 76),Z5538,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1331,Z6620,Z1331,Z1331⟩,⟨Z2339,(R Z7223 u75 75),Z2339,Z2339⟩,Z3610⟩,⟨⟨(R u71 Z739 71),(R Z5812 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u96 96),(R Z6781 u68 68),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u116 Z2646 116),Z7446,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4683 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1047,(R Z6180 u75 75),Z1047,Z1047⟩,⟨Z1903,Z6898,Z1903,Z1903⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7689,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5309 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),Z6424,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2183,Z7068,Z2183,Z2183⟩,Z3428⟩,⟨⟨Z625,(R (R (R Z5586 u60 60) u63 63) u127 127),Z625,Z625⟩,⟨(R Z1388 u75 75),(R Z6713 u68 68),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2423 u48 48),(R Z7269 u75 75),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3670⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5867 u56 56) u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),(R Z6800 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2719,Z7497,Z2719,Z2719⟩,Z4191⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4934 u56 56),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1076,Z6244,Z1076,Z1076⟩,⟨(R u104 Z1953 104),Z6932,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7729,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5387 u56 56),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1231 u84 84),Z6496,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2232,Z7119,Z2232,Z2232⟩,Z3500⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R (R Z5707 u60 60) u63 63) u100 100) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1447,(R Z6733 u68 68),Z1447,Z1447⟩,⟨(R (R u112 Z2503 112) u128 128),Z7328,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,Z3732⟩,⟨⟨(R u20 Z879 20),(R Z5980 u68 68),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1729,(R Z6822 u68 68),Z1729,Z1729⟩,⟨(R u126 Z2812 126),Z7523,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4503 u56 56) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z932,(R Z6036 u75 75),Z932,Z932⟩,⟨Z1789,(R Z6850 u68 68),Z1789,Z1789⟩,⟨(R u116 (R u104 Z2910 104) 116),Z7581,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨Z287,(R (R Z5053 u63 63) u127 127),Z287,Z287⟩,⟨Z1114,Z6320,Z1114,Z1114⟩,⟨(R u104 Z2072 104),Z6975,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3324,Z7778,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5480 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1288,Z6576,Z1288,Z1288⟩,⟨(R u76 Z2284 76),(R Z7195 u75 75),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3566⟩,⟨⟨Z705,(R (R Z5778 u63 63) u127 127),Z705,Z705⟩,⟨(R u126 Z1536 126),(R (R Z6758 u68 68) u75 75),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u116 Z2590 116),Z7412,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4587 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z981 20),Z6116,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,⟨(R u121 Z2954 121),Z7619,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z317 7),Z5277,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z6376,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2131,Z7018,Z2131,Z2131⟩,Z3384⟩,⟨⟨(R u76 (R (R Z593 u68 68) u75 75) 76),(R Z5557 u60 60),(R u76 (R (R Z593 u68 68) u75 75) 76),(R u76 (R (R Z593 u68 68) u75 75) 76)⟩,⟨Z1339,Z6638,Z1339,Z1339⟩,⟨Z2346,(R Z7241 u75 75),Z2346,Z2346⟩,Z3632⟩,⟨⟨(R u71 Z751 71),Z5828,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6785 u68 68),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2655,Z7461,Z2655,Z2655⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4711 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,(R Z6194 u75 75),Z1054,Z1054⟩,⟨(R Z1920 u103 103),(R Z6906 u75 75),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u57 Z3033 57),Z7696,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5324 u56 56),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z6438,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2188,Z7075,Z2188,Z2188⟩,Z3445⟩,⟨⟨Z641,(R (R (R Z5671 u63 63) u100 100) u127 127),Z641,Z641⟩,⟨(R Z1392 u75 75),(R Z6717 u68 68),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u112 Z2428 112),(R Z7287 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3677⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5872 u56 56) u60 60) u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R Z6806 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2761,Z7505,Z2761,Z2761⟩,Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4962,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z6260,Z1088,Z1088⟩,⟨Z1960,Z6939,Z1960,Z1960⟩,⟨(R u126 Z3198 126),Z7738,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5405 u56 56),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z6508,Z1235,Z1235⟩,⟨(R Z2239 u75 75),Z7133,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3509⟩,⟨⟨Z679,(R Z5723 u60 60),Z679,Z679⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6738 u68 68),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),Z7353,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3739⟩,⟨⟨Z899,(R Z5990 u68 68),Z899,Z899⟩,⟨Z1746,(R Z6830 u68 68),Z1746,Z1746⟩,⟨(R u126 Z2818 126),Z7532,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4530,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,Z6052,Z961,Z961⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6857 u68 68),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u116 Z2917 116),Z7588,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z294,(R Z5205 u56 56),Z294,Z294⟩,⟨Z1119,Z6334,Z1119,Z1119⟩,⟨(R u57 Z2086 57),Z6984,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3351,Z7791,Z3351,Z3351⟩⟩,⟨⟨Z485,(R (R Z5502 u63 63) u127 127),Z485,Z485⟩,⟨(R (R Z1313 u30 30) u58 58),Z6600,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7205 u75 75),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3572⟩,⟨⟨(R u7 Z714 7),(R (R Z5785 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1547 u96 96),(R Z6765 u68 68),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u116 Z2602 116),Z7419,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3809⟩⟩,⟨⟨⟨Z35,(R Z4610 u56 56),Z35,Z35⟩,⟨(R (R u20 Z992 20) u52 52),Z6132,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1877,Z6889,Z1877,Z1877⟩,⟨(R u121 Z2958 121),Z7636,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z321 71),Z5287,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z6404,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7045 u75 75),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3390⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z5565 u63 63) u127 127),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1358,Z6652,Z1358,Z1358⟩,⟨(R u126 Z2384 126),(R Z7249 u75 75),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3647⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5836 u56 56) u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z6790 u68 68),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u116 Z2693 116),Z7471,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4726 u56 56) u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1062,(R Z6204 u75 75),Z1062,Z1062⟩,⟨Z1924,Z6919,Z1924,Z1924⟩,⟨(R u121 Z3048 121),Z7708,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5355 u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u32 Z1184 32),Z6460,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2198,Z7087,Z2198,Z2198⟩,Z3454⟩,⟨⟨Z649,(R (R (R Z5686 u63 63) u100 100) u127 127),Z649,Z649⟩,⟨(R u20 Z1396 20),(R Z6721 u68 68),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2453 u103 103) u127 127),Z7300,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3710⟩,⟨⟨(R u65 Z851 65),(R Z5960 u68 68),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R Z6810 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2769,Z7513,Z2769,Z2769⟩,(R Z4243 u56 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4978 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6272,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 Z1965 104),Z6951,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z3206 126),Z7747,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z459,(R Z5413 u60 60),Z459,Z459⟩,⟨(R u57 Z1245 57),Z6524,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2244,Z7148,Z2244,Z2244⟩,Z3519⟩,⟨⟨Z684,Z5739,Z684,Z684⟩,⟨Z1479,(R Z6744 u68 68),Z1479,Z1479⟩,⟨(R u121 Z2542 121),Z7363,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩,⟨⟨Z910,(R Z6000 u68 68),Z910,Z910⟩,⟨Z1758,(R Z6835 u68 68),Z1758,Z1758⟩,⟨(R Z2848 u56 56),Z7543,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4546 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),Z6074,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1817 u103 103),(R Z6863 u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 Z2946 57),Z7593,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z298,(R (R Z5234 u63 63) u127 127),Z298,Z298⟩,⟨Z1125,Z6356,Z1125,Z1125⟩,⟨(R u121 Z2115 121),Z6992,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,Z7819,Z3359,Z3359⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5508 u60 60) u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1322,Z6608,Z1322,Z1322⟩,⟨Z2330,(R Z7216 u75 75),Z2330,Z2330⟩,Z3591⟩,⟨⟨(R u7 Z722 7),(R (R Z5795 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 Z1558 32),(R Z6773 u68 68),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2637 u52 52),Z7437,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4639 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,Z6160,Z1025,Z1025⟩,⟨Z1893,Z6893,Z1893,Z1893⟩,⟨(R u121 Z2962 121),Z7656,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5302 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z6416,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,Z7060,Z2171,Z2171⟩,Z3422⟩,⟨⟨Z618,(R (R Z5580 u63 63) u127 127),Z618,Z618⟩,⟨Z1372,Z6672,Z1372,Z1372⟩,⟨(R u126 Z2391 126),(R Z7258 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3661⟩,⟨⟨(R u112 Z799 112),(R (R Z5859 u63 63) u127 127),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z6796 u68 68),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7491,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z4108⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4731 u60 60) u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R Z6224 u75 75),Z1072,Z1072⟩,⟨(R (R Z1949 u46 46) u54 54),Z6925,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z3069 u127 127),Z7715,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z387,(R (R Z5372 u63 63) u127 127),Z387,Z387⟩,⟨Z1212,Z6480,Z1212,Z1212⟩,⟨Z2217,Z7096,Z2217,Z2217⟩,Z3469⟩,⟨⟨Z653,(R (R (R Z5701 u63 63) u100 100) u127 127),Z653,Z653⟩,⟨Z1424,(R Z6727 u68 68),Z1424,Z1424⟩,⟨(R u112 (R u104 Z2489 104) 112),Z7313,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,Z3725⟩,⟨⟨Z859,(R Z5970 u68 68),Z859,Z859⟩,⟨Z1713,(R Z6815 u68 68),Z1713,Z1713⟩,⟨(R u126 Z2803 126),Z7518,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4291⟩⟩,⟨⟨⟨Z247,(R Z5019 u60 60),Z247,Z247⟩,⟨Z1105,Z6292,Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z6961,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7753,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),Z5427,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1270 121),Z6542,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2269 112),Z7160,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3525⟩,⟨⟨Z693,(R Z5748 u60 60),Z693,Z693⟩,⟨Z1490,(R (R Z6749 u68 68) u75 75),Z1490,Z1490⟩,⟨(R u121 Z2550 121),Z7384,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3776⟩,⟨⟨(R Z914 u84 84),(R Z6008 u68 68),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1762 u100 100),(R Z6840 u68 68),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2855,Z7549,Z2855,Z2855⟩,Z4399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31992 ok31992)
