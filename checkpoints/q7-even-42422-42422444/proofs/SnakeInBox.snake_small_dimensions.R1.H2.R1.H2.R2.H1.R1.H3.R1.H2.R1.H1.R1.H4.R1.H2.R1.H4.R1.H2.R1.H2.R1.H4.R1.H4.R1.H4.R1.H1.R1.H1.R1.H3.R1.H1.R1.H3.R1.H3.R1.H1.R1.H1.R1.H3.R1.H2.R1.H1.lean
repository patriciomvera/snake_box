import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s38827 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 738675007189975066) (lf 90117)) (node (lf 12416589991) (lf 8633977032190565351452) (lf 12416589991) (lf 12416589991)) (node (lf 97926681115943860034904068) (lf 125358553464916) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040911015) (lf 134706147819630) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017453136398098442) (lf 3506533) (lf 7674728331454972461094) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 9150666019036560490540) (lf 7449468971) (lf 7449468971)) (node (lf 1679437) (lf 1130500272620437512) (lf 1679437) (lf 1679437)) (node (lf 132507192090831) (lf 675614716802023432) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 29138736029701) (lf 12214255627) (lf 936859779073704010) (lf 29138736029701)) (node (lf 1387172460461588500) (lf 9150485880549023481910) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8265082710607389065360) (lf 16442392596) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007253) (lf 76971719688204) (lf 2007253) (lf 2007253))) (node (node (lf 15101075613) (lf 102264782405656) (lf 15101075613) (lf 15101075613)) (node (lf 1126004372998078618) (lf 8412724209487914467392) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 120410684874907) (lf 1130534359360454692) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162383) (lf 909818389160312852) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3547567) (lf 7453277323980437848090) (lf 1335443)) (node (lf 828759099600830600) (lf 8634112140179386712092) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172895966150788) (lf 128657491050586) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974501) (lf 1103503967650562116) (lf 1974501) (lf 1974501))) (node (node (lf 139275) (lf 3441009) (lf 909820589123387434) (lf 139275)) (node (lf 62126769446959) (lf 105565196386356) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306155323533) (lf 1130534357481406472) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317723467824) (lf 6494001586253917896712) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10268893331) (lf 1053962166686400523) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957911) (lf 123157516910646) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 909809595953266710) (lf 1728659) (lf 1728659)) (node (lf 17249018041) (lf 7453232280287582666764) (lf 17249018041) (lf 17249018041))) (node (node (lf 11208532131) (lf 9150503878454858579992) (lf 11208532131) (lf 11208532131)) (node (lf 864796144299327662) (lf 8634031099575349706824) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14967070927) (lf 1103503965637296166) (lf 14967070927) (lf 14967070927)) (node (lf 3293463) (lf 909834881834975252) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 7453277329477995986980) (lf 11074084997)) (node (lf 1053937981860438178) (lf 7527109346167288709164) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1646789) (lf 128658162139236) (lf 1646789) (lf 1646789)) (node (lf 1630361895557480490) (lf 134706147213400) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1140957193) (lf 3506553) (lf 8781560002974881234992) (lf 1140957193)) (node (lf 12953460909) (lf 8855392017465150701620) (lf 12953460909) (lf 12953460909)) (node (lf 14966989007) (lf 138001058463756) (lf 14966989007) (lf 14966989007)) (node (lf 974965) (lf 792708307113869320) (lf 974965) (lf 974965))) (node (node (lf 50031738740763) (lf 16643981319) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288719541) (lf 8633995063081749282874) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 138001058578458) (lf 1827027) (lf 1827027)) (node (lf 17248952513) (lf 7453340366678639755276) (lf 17248952513) (lf 17248952513))) (node (node (lf 11611185315) (lf 9150611964845915668504) (lf 11611185315) (lf 11611185315)) (node (lf 12953526449) (lf 128656283091016) (lf 12953526449) (lf 12953526449)) (node (lf 6778806339) (lf 134701583630378) (lf 6778806339) (lf 6778806339)) (node (lf 3309861) (lf 6272640665065582018582) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10268778629) (lf 3473755) (lf 7453277330577507614758) (lf 10268778629)) (node (lf 130303739125901) (lf 8412670155297269645356) (lf 130303739125901) (lf 130303739125901)) (node (lf 99740291179273090748661770) (lf 1103458883646619656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 792708304429285384) (lf 15906726061) (lf 15906726061))) (node (node (lf 1204243) (lf 1053928081825431563) (lf 1071971072872398928) (lf 1204243)) (node (lf 3959873587) (lf 9150639001836842729524) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298487312) (lf 134701180551188) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023651) (lf 8781559980984648679432) (lf 2023651) (lf 2023651))) (node (node (lf 156132597514260) (lf 9150359763266782461976) (lf 156132597514260) (lf 156132597514260)) (node (lf 16711688377) (lf 9150639005135377612858) (lf 16711688377) (lf 16711688377)) (node (lf 66526426767385) (lf 1103478676735262756) (lf 66526426767385) (lf 66526426767385)) (node (lf 3449251) (lf 936831191234035732) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 7527082315773431414812) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 126457528238156) (lf 1859779) (lf 1859779)) (node (lf 1603345245797105732) (lf 1103503966308384816) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3178801) (lf 792716003695263766) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286727) (lf 3211583) (lf 828753601236353050) (lf 286727)) (node (lf 1515687) (lf 9150503880653881835548) (lf 1515687) (lf 1515687)) (node (lf 117111747322053) (lf 9150639019429028773972) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 909831586185822270) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 3359083) (lf 909818390100131878) (lf 95118293082253)) (node (lf 11879702699) (lf 7527091336166825705524) (lf 11879702699) (lf 11879702699)) (node (lf 44535388872717) (lf 1130507969201946632) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994799) (lf 6272586614173472079880) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980732527781374738436) (lf 1053947873035026443) (lf 1071971067906162768) (lf 83418980732527781374738436)) (node (lf 134152768102564) (lf 9150503894947532996662) (lf 134152768102564) (lf 134152768102564)) (node (lf 8855446076609772716176) (lf 138004682096660) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7986798647) (lf 6272568601973985820684) (lf 7986798647) (lf 7986798647))) (node (node (lf 15101075601) (lf 9150449835259330035736) (lf 15101075601) (lf 15101075601)) (node (lf 1564735) (lf 126456722931776) (lf 1564735) (lf 1564735)) (node (lf 1126020317460381850) (lf 1130500274633703462) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293455) (lf 1071950177184858132) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3195205) (lf 936849887898239002) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 9150666010240467468316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503843529) (lf 125359358771296) (lf 15503843529) (lf 15503843529)) (node (lf 2040049) (lf 1130517869235929162) (lf 2040049) (lf 2040049))) (node (node (lf 647185) (lf 3359091) (lf 909828291610361904) (lf 647185)) (node (lf 62126769446929) (lf 8412616116499787612212) (lf 62126769446929) (lf 62126769446929)) (node (lf 1062963875027697804) (lf 1130485979237498892) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175194321) (lf 7674593206973476683784) (lf 16175194321) (lf 16175194321))) (node (node (lf 1253401) (lf 1053965465221333003) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 128655075131446) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369477) (lf 134700241453078) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056379) (lf 7231889365801174908940) (lf 2056379) (lf 2056379))) (node (node (lf 11476983971) (lf 8486457120597125791768) (lf 11476983971) (lf 11476983971)) (node (lf 105015844192430) (lf 8634058121173113978952) (lf 105015844192430) (lf 105015844192430)) (node (lf 1585320401457315920) (lf 1103478677137915946) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244315) (lf 114355115524116) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 7231979450987862016036) (lf 13221798021)) (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 1646729) (lf 9150639029324633423974) (lf 1646729) (lf 1646729)) (node (lf 131407411962059) (lf 5534653800828964536328) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 3375485) (lf 909831590682116158) (lf 5435957257)) (node (lf 132504104607917) (lf 8486484157588052852788) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040714443) (lf 1130514566540247052) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 936849886690279432) (lf 974931) (lf 974931))) (node (node (lf 85232590957988797898440714) (lf 7822122132363240767512) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526455) (lf 8412670162993851039802) (lf 12953526455) (lf 12953526455)) (node (lf 16577716375) (lf 909811794976522266) (lf 16577716375) (lf 16577716375)) (node (lf 3187075) (lf 909804096448970764) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565667) (lf 9150638986443679940632) (lf 125905692565667) (lf 125905692565667)) (node (lf 1597507) (lf 8634031101774372962380) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 134702523875376) (lf 15504023779) (lf 15504023779)) (node (lf 3260711) (lf 7674593214670058078230) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106507) (lf 3277151) (lf 855785095410728998) (lf 106507)) (node (lf 792728653582860428) (lf 116559775957036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410416455883) (lf 675614718748180488) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 936823494652624904) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 918828887084204043) (lf 7674728344649111994430) (lf 1812127763)) (node (lf 12148170915) (lf 136351522422836) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595533) (lf 138000118136852) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056371) (lf 1071931485487562760) (lf 2056371) (lf 2056371))) (node (node (lf 10537353356) (lf 8412526029114077249560) (lf 10537353356) (lf 10537353356)) (node (lf 34638576115755) (lf 7822320312737077985344) (lf 34638576115755) (lf 34638576115755)) (node (lf 103972048137830297449857048) (lf 1103486373316771876) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3178761) (lf 747682203089190932) (lf 3178761) (lf 3178761))) (node (node (lf 10847144912193109417990) (lf 9150395794262824747036) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336097181763) (lf 131955086458956) (lf 42336097181763) (lf 42336097181763)) (node (lf 15369789637) (lf 138001461477438) (lf 15369789637) (lf 15369789637)) (node (lf 3309873) (lf 101165136805910) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3326271) (lf 747682206444732442) (lf 548875)) (node (lf 1450149) (lf 8634031075386093895708) (lf 1450149) (lf 1450149)) (node (lf 125908377247941) (lf 136353669906516) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 1130517868430622782) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093893) (lf 3506539) (lf 7674638261661448142890) (lf 112710479093893)) (node (lf 11745452199) (lf 8633895980591412068404) (lf 11745452199) (lf 11745452199)) (node (lf 1495239061920055308) (lf 1103492968507588616) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1080995317913600174) (lf 7453178234893030866952) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 30238650343447) (lf 13690830859) (lf 30238650343447) (lf 30238650343447)) (node (lf 30239992635415) (lf 8486457137089800208438) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107586627) (lf 1130494776001740822) (lf 6107586627) (lf 6107586627)) (node (lf 16577781943) (lf 6125012663782550487052) (lf 16577781943) (lf 16577781943))) (node (node (lf 123158188490896) (lf 8265042148516679974936) (lf 123158188490896) (lf 123158188490896)) (node (lf 35738356211743) (lf 136352327729216) (lf 35738356211743) (lf 35738356211743)) (node (lf 1576312652513886286) (lf 1130507971215212582) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3227925) (lf 96762929217556) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 909811793030365210) (lf 4630585349)) (node (lf 129204361732267) (lf 9150395803058917769260) (lf 129204361732267) (lf 129204361732267)) (node (lf 1892559) (lf 128657893703776) (lf 1892559) (lf 1892559)) (node (lf 1925227) (lf 1130534361910591562) (lf 1925227) (lf 1925227))) (node (node (lf 647199) (lf 3506547) (lf 7453340386469849055280) (lf 647199)) (node (lf 11216124835161333678096) (lf 8043699249423435006004) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5436465227) (lf 1130493675819008012) (lf 5436465227) (lf 5436465227)) (node (lf 132507191877809) (lf 7453250292487068925960) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48929945329673) (lf 15301640203) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642742935) (lf 7379562422871689527354) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308436063486623812) (lf 1130534358420930582) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2105589) (lf 7453277316283856453644) (lf 2105589) (lf 2105589))) (node (node (lf 15235113123) (lf 116558433779736) (lf 15235113123) (lf 15235113123)) (node (lf 175926223028272) (lf 8634085142770878251080) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 855777395541000234) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375389) (lf 6272586621870053474326) (lf 3375389) (lf 3375389)))) (node (node (node (lf 319495) (lf 3490133) (lf 7453367401470543560740) (lf 319495)) (node (lf 26941055082509) (lf 7822320301741961707564) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399305) (lf 131957099724906) (lf 14027399305) (lf 14027399305)) (node (lf 9224444023324234498250) (lf 7231754255613330292744) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 11879456909) (lf 3473789) (lf 909834889216999492) (lf 11879456909)) (node (lf 16174686353) (lf 8486511179185817124916) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 1103503963892465676) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 7453340364479616499720) (lf 679987) (lf 679987))) (node (node (lf 120409073885339) (lf 9150287705672744402968) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622839) (lf 8634058113476532584506) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 134700509888538) (lf 66526963769429) (lf 66526963769429)) (node (lf 3252619) (lf 693636807732150292) (lf 3252619) (lf 3252619))) (node (node (lf 15369347237) (lf 136349643374616) (lf 15369347237) (lf 15369347237)) (node (lf 6644392003) (lf 119860458373196) (lf 6644392003) (lf 6644392003)) (node (lf 15772475619) (lf 1130511270421233712) (lf 15772475619) (lf 15772475619)) (node (lf 3195179) (lf 7231889371298733047830) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1155085) (lf 3408225) (lf 101166210547750) (lf 1155085)) (node (lf 1062946280693858444) (lf 9150593961442522431532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 129207314784459) (lf 1130488177992351752) (lf 129207314784459) (lf 129207314784459)) (node (lf 1957999) (lf 6051207670890045292552) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 1026915279751708683) (lf 909831584239665214) (lf 14161207443)) (node (lf 12282388627) (lf 102266795671606) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 16845832212) (lf 132505178579145) (lf 132505178579145)) (node (lf 9224480056518695862450) (lf 747674506507747340) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4228112407) (lf 98966247473176) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814629418) (lf 112163071557696) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 1103492970386636836) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293449) (lf 882790193923571732) (lf 3293449) (lf 3293449))) (node (node (lf 12282355879) (lf 8412553052910864777244) (lf 12282355879) (lf 12282355879)) (node (lf 55531042021443) (lf 8412724220483030745172) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074083391570215076) (lf 134703731900490) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424565) (lf 7674755344256643710998) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 7453250302382673575962) (lf 77978150488493595035746308)) (node (lf 12416589961) (lf 8634085118581622439964) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172896167502018) (lf 8634112174264247173210) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2040039) (lf 1130534361105285182) (lf 2040039) (lf 2040039))) (node (node (lf 918820095555379332) (lf 3285391) (lf 7231979454286396899370) (lf 918820095555379332)) (node (lf 16040452263) (lf 9150422829054728552500) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 134699301928968) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 7453223270889304653832) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256632912558071889926) (lf 1117009263874179083) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 65424633159703) (lf 119858981978166) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916739) (lf 134702523662358) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161204) (lf 7674539165976971395084) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2885984291) (lf 109961363914776) (lf 2885984291) (lf 2885984291)) (node (lf 106115691405495) (lf 9150503904843137646664) (lf 106115691405495) (lf 106115691405495)) (node (lf 1576312102422429726) (lf 1103496269055787046) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3162391) (lf 12348751892) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483200005) (lf 3293515) (lf 1071941381092212762) (lf 2483200005)) (node (lf 102816082649251) (lf 8043600165833586163756) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120437257) (lf 8634112179761805312100) (lf 44535120437257) (lf 44535120437257)) (node (lf 58830516477995) (lf 1103512764549021776) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695889) (lf 3408249) (lf 7674728336952530599984) (lf 1695889)) (node (lf 132503030849709) (lf 8265096207105371308084) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449731147) (lf 1130496974353940492) (lf 7449731147) (lf 7449731147)) (node (lf 17248952497) (lf 828759097586614280) (lf 17248952497) (lf 17248952497))) (node (node (lf 101165338640520) (lf 1080992560946429963) (lf 101165338640520) (lf 101165338640520)) (node (lf 9076653869361651925142) (lf 9150485882748046737466) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134154714497220) (lf 1130494776270176282) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249018097) (lf 909828289194442764) (lf 17249018097) (lf 17249018097))) (node (node (lf 55528894341157) (lf 8634085116382599184408) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744825) (lf 125357748158536) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668560) (lf 909820591069544490) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522845) (lf 8781343815899115896854) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205138888510980100) (lf 3277145) (lf 828755801064947750) (lf 9740205138888510980100)) (node (lf 1351106279510409228) (lf 109962706092076) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 50033081278531) (lf 137999045009434) (lf 50033081278531) (lf 50033081278531)) (node (lf 9224444022773874507946) (lf 8781280757807751200776) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14026940553) (lf 954846689523597323) (lf 936859785516154954) (lf 14026940553)) (node (lf 3691421747) (lf 9150611980239078457396) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 82471224000532) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 882780299661443080) (lf 2007267) (lf 2007267))) (node (node (lf 119859250954395) (lf 7379472332187444281368) (lf 119859250954395) (lf 119859250954395)) (node (lf 12416622745) (lf 9150611983537613340730) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865689) (lf 1103473179177041956) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 792716001010696212) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499013) (lf 8633850931400998748188) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161584323) (lf 8855464088253328293964) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 1103496269726875696) (lf 15772442787) (lf 15772442787)) (node (lf 3375405) (lf 8781415873493153955862) (lf 3375405) (lf 3375405)))) (node (node (node (lf 42334217805837) (lf 3375461) (lf 7453340380972290916390) (lf 42334217805837)) (node (lf 4228259887) (lf 8634112148975479734316) (lf 4228259887) (lf 4228259887)) (node (lf 1053955576194228418) (lf 1130494775062216712) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 13503521126143666798638) (lf 828744803935240200) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 29138736029715) (lf 864790088797028363) (lf 8781587032269226901566) (lf 29138736029715)) (node (lf 29140480991253) (lf 7822320307239519846454) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178579089) (lf 134703730999316) (lf 132505178579089) (lf 132505178579089)) (node (lf 958549) (lf 855760899175251980) (lf 958549) (lf 958549))) (node (node (lf 12953297049) (lf 7822257240352062128152) (lf 12953297049) (lf 12953297049)) (node (lf 105015911276699) (lf 9150539929242110165056) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224209946) (lf 134701180977188) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244301) (lf 909817289648668692) (lf 3244301) (lf 3244301))) (node (node (lf 11879637157) (lf 9150449837458353291292) (lf 11879637157) (lf 11879637157)) (node (lf 55531042086981) (lf 123159530176596) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012121219110) (lf 16443179096) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408183) (lf 1071939182068957206) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 8781388854094412939290) (lf 155653)) (node (lf 11879637129) (lf 9150485866255372320796) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289283) (lf 8634112170965712289876) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023655) (lf 138004682702958) (lf 2023655) (lf 2023655))) (node (node (lf 81000834017453136196747268) (lf 3539301) (lf 882796792335859750) (lf 81000834017453136196747268)) (node (lf 4228243495) (lf 131952938975276) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921925) (lf 134702523547656) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090799) (lf 8781325793804024987656) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801155093) (lf 12482723851) (lf 8781587038866296668234) (lf 46732801155093)) (node (lf 1098979476296319140) (lf 109963377180726) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8855378520966094717072) (lf 16845045780) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007221) (lf 999876089398591500) (lf 2007221) (lf 2007221))) (node (node (lf 12953264273) (lf 7379562404179991855128) (lf 12953264273) (lf 12953264273)) (node (lf 1126004372998013082) (lf 123158187999296) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1126021967331868874) (lf 1103475378334548006) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211535) (lf 91265370996756) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3457347) (lf 7674638252865355120666) (lf 1597587)) (node (lf 1400875) (lf 126454307012636) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167501956) (lf 131956025983066) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040037) (lf 1130525565414785092) (lf 2040037) (lf 2040037))) (node (node (lf 139271) (lf 3457393) (lf 936842186887659562) (lf 139271)) (node (lf 35737416605713) (lf 7822320306140008218676) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886822541) (lf 76973665845260) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194349) (lf 828753600028393480) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282175639) (lf 14630469639) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091751) (lf 9150611981338590085174) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 1130514567211335702) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284664) (lf 7674593209172499939340) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11476967587) (lf 112160387203096) (lf 11476967587) (lf 11476967587)) (node (lf 105565935583414) (lf 8855392028460266979400) (lf 105565935583414) (lf 105565935583414)) (node (lf 123160269373646) (lf 1130525563401519142) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326231) (lf 936859778536783892) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 882806693040783396) (lf 13221568645)) (node (lf 1053944579064430763) (lf 8043618180232095678508) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13490495625) (lf 9150666049822886068324) (lf 13490495625) (lf 13490495625)) (node (lf 131407546245323) (lf 138004682096728) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473613) (lf 3539321) (lf 936845485422542896) (lf 3288473613)) (node (lf 11879686289) (lf 9150539922645040398388) (lf 11879686289) (lf 11879686289)) (node (lf 16040730831) (lf 1130507969470382092) (lf 16040730831) (lf 16040730831)) (node (lf 958563) (lf 8781442887394336833544) (lf 958563) (lf 958563))) (node (node (lf 85231410240267290920763402) (lf 16643981323) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 9150503897146556252218) (lf 12416639157) (lf 12416639157)) (node (lf 1728663) (lf 1130507970409906202) (lf 1728663) (lf 1728663)) (node (lf 17248821441) (lf 855760900920426508) (lf 17248821441) (lf 17248821441))) (node (node (lf 12148056227) (lf 125354526933016) (lf 12148056227) (lf 12148056227)) (node (lf 17248559289) (lf 9150666034429723279432) (lf 17248559289) (lf 17248559289)) (node (lf 6778806307) (lf 138000118513706) (lf 6778806307) (lf 6778806307)) (node (lf 3162407) (lf 6494001593950499291158) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10268844169) (lf 3490139) (lf 7674638259462424887334) (lf 10268844169)) (node (lf 97318390243469) (lf 8634031084182186917932) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385855918090) (lf 1130480481410842632) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177957) (lf 101164196724744) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 10469212171) (lf 122058139484248) (lf 1543675923)) (node (lf 3959840803) (lf 128654940913716) (lf 3959840803) (lf 3959840803)) (node (lf 101553901350691461298454544) (lf 134701314785300) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023635) (lf 936823495189987336) (lf 2023635) (lf 2023635))) (node (node (lf 156132597514252) (lf 94568200896536) (lf 156132597514252) (lf 156132597514252)) (node (lf 16711622809) (lf 128655343566906) (lf 16711622809) (lf 16711622809)) (node (lf 12691792317210304249880) (lf 1130500274499485732) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3482023) (lf 82469277843476) (lf 3482023) (lf 3482023))) (node (node (lf 56628540203047) (lf 8412526031313100505116) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161633475) (lf 9150639015030982262860) (lf 14161633475) (lf 14161633475)) (node (lf 1603345245797105700) (lf 1130525564072607792) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3211569) (lf 882806692101259286) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548871) (lf 3244351) (lf 7231871359099246788634) (lf 548871)) (node (lf 1368201) (lf 112160655638556) (lf 1368201) (lf 1368201)) (node (lf 125907840344261) (lf 128657088397396) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 1103492972131467326) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 3391851) (lf 936839987864404006) (lf 112710479126669)) (node (lf 11879702695) (lf 7822239241346715402292) (lf 11879702695) (lf 11879702695)) (node (lf 1495239061920104516) (lf 1103489669972656136) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1080995317913796814) (lf 6493947543058389352456) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 83418980840614172431630340) (lf 12885426187) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 1130488178931875862) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 6493929530858903093260) (lf 2040055) (lf 2040055))) (node (node (lf 105563586494608) (lf 105563317338136) (lf 105563586494608) (lf 105563586494608)) (node (lf 35738356244535) (lf 9150639008433912496192) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956382669815962) (lf 101166210785318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326223) (lf 101166881308692) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3227973) (lf 7453340374375221149722) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 136349911810076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1892553) (lf 9150621011627589025888) (lf 1892553) (lf 1892553)) (node (lf 1974473) (lf 134703731114058) (lf 1974473) (lf 1974473))) (node (node (lf 253963) (lf 3391859) (lf 936849889374634032) (lf 253963)) (node (lf 11215908654132681342992) (lf 8633977045384704884788) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1062962225558880396) (lf 693631316280950796) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194289) (lf 747672310840082440) (lf 16175194289) (lf 16175194289))) (node (node (lf 13745439023113) (lf 15033171979) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 9150666024534118629430) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972369429) (lf 137998776336406) (lf 48933972369429) (lf 48933972369429)) (node (lf 3113076) (lf 7453250294686092181516) (lf 3113076) (lf 3113076))) (node (node (lf 12013854883) (lf 8634031073187070640152) (lf 12013854883) (lf 12013854883)) (node (lf 1581121) (lf 9150566955237920948296) (lf 1581121) (lf 1581121)) (node (lf 193520556818520) (lf 1130500274902138922) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277083) (lf 1071971067906097172) (lf 3277083) (lf 3277083)))) (node (node (node (lf 882795696314450053) (lf 3391829) (lf 7453340379872779288612) (lf 882795696314450053)) (node (lf 26941055131685) (lf 8855301941074556616748) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 128658296356966) (lf 14027399365) (lf 14027399365)) (node (lf 131407411962027) (lf 5682227753418909384712) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436219409) (lf 3391869) (lf 936853188446388286) (lf 5436219409)) (node (lf 132503030833297) (lf 8634058110177997701172) (lf 132503030833297) (lf 132503030833297)) (node (lf 1827023) (lf 1103496267310956556) (lf 1827023) (lf 1827023)) (node (lf 974899) (lf 101164197281800) (lf 974899) (lf 974899))) (node (node (lf 85232590957989897410068490) (lf 8412417942723020161048) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288719513) (lf 8634031091878768312378) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023575) (lf 1130514567479771162) (lf 2023575) (lf 2023575)) (node (lf 3195139) (lf 8191264172823892541452) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436579) (lf 128653061865496) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033730115) (lf 9150539935839179931724) (lf 5033730115) (lf 5033730115)) (node (lf 15772459235) (lf 138001058758704) (lf 15772459235) (lf 15772459235)) (node (lf 3309863) (lf 747680007421476886) (lf 3309863) (lf 3309863)))) (node (node (node (lf 221195) (lf 3293535) (lf 882806693175001126) (lf 221195)) (node (lf 1062946280693907620) (lf 8634058105779951190060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 129206509478091) (lf 1103464381204840456) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676909) (lf 74772696432648) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570256915) (lf 954857684640038923) (lf 882809986475393086) (lf 5570256915)) (node (lf 12148170899) (lf 8043618185729653817398) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573321) (lf 134701985955860) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 675616911396077580) (lf 1859795) (lf 1859795))) (node (node (lf 2080595991) (lf 8486313005409049673752) (lf 2080595991) (lf 2080595991)) (node (lf 34638576115739) (lf 109964048269376) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 1130507971080994852) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 765696601867108372) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120685952352403462) (lf 98966515908636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530236715075) (lf 136353133035596) (lf 55530236715075) (lf 55530236715075)) (node (lf 125909316706469) (lf 134703329247300) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326257) (lf 7453340372176197894166) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 8781397861293667696666) (lf 286739)) (node (lf 12416491657) (lf 9150539909450900865052) (lf 12416491657) (lf 12416491657)) (node (lf 117111747289221) (lf 9150593986731289870426) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712081639) (lf 134702925807678) (lf 16712081639) (lf 16712081639))) (node (node (lf 112711552835717) (lf 3162479) (lf 909828291207708714) (lf 112711552835717)) (node (lf 12819226795) (lf 100067638165556) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082885) (lf 1130514566271811592) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317645164718) (lf 7674539163777948139528) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 30238650327059) (lf 1008922871206674443) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638307581975) (lf 8634031089679745056822) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107586579) (lf 1130496975025029142) (lf 6107586579) (lf 6107586579)) (node (lf 2023607) (lf 6272586616372495335436) (lf 2023607) (lf 2023607))) (node (node (lf 123158188458128) (lf 8633977029991542095896) (lf 123158188458128) (lf 123158188458128)) (node (lf 96111964126363120197550110) (lf 7822338331533634011208) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393756454942) (lf 1103489671985922086) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277077) (lf 107764488110100) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 8191264180520473935898) (lf 1409392645)) (node (lf 102815948431523) (lf 98967589650476) (lf 102815948431523) (lf 102815948431523)) (node (lf 126457663258818) (lf 9150666047623862812768) (lf 126457663258818) (lf 126457663258818)) (node (lf 61030076801099) (lf 134704133767248) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647215) (lf 3539315) (lf 855780692129726512) (lf 647215)) (node (lf 11216124835161333661712) (lf 8265060178308352278580) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6376005711) (lf 1103473177566429196) (lf 6376005711) (lf 6376005711)) (node (lf 16175177937) (lf 7674611221371986198536) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268893321) (lf 1053968763756265479) (lf 10268893321) (lf 10268893321)) (node (lf 135802505322647) (lf 7527136375461634375738) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308436063486623764) (lf 1103472078994309146) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2105581) (lf 7674638245168773726220) (lf 2105581) (lf 2105581))) (node (node (lf 8338730055520019054755) (lf 8634058094784834912280) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 21475369008) (lf 9150593976835685220424) (lf 21475369008) (lf 21475369008)) (node (lf 15101321425) (lf 1130507971483648042) (lf 15101321425) (lf 15101321425)) (node (lf 3440925) (lf 6493947550754970746902) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3539285) (lf 7674755351953225105444) (lf 1122313)) (node (lf 1351106279510458404) (lf 8265042159511796252716) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1663051) (lf 136355146301546) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234498218) (lf 7453115184498247565320) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14026940557) (lf 3506557) (lf 936856486981271620) (lf 14026940557)) (node (lf 132504104607889) (lf 8634085131775761973300) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843434569) (lf 1130525561656688652) (lf 62127843434569) (lf 62127843434569)) (node (lf 13651122103079349665842) (lf 855758701897170952) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 120409073868947) (lf 85772107743256) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297241) (lf 8855419042361449857082) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287332377) (lf 137999044771866) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260675) (lf 738672804676943892) (lf 3260675) (lf 3260675))) (node (node (lf 12148056197) (lf 6641602571436743295004) (lf 12148056197) (lf 12148056197)) (node (lf 11880144581317376901187) (lf 8412724216084984234060) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 15504007363) (lf 909823889604427824) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 7453250300183650320406) (lf 3244331) (lf 3244331)))) (node (node (node (lf 24740152582149) (lf 3440993) (lf 999900283486847014) (lf 24740152582149)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 129207314800843) (lf 1103472077786349576) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 6124994647185017716744) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013756563) (lf 1053936877918584843) (lf 8191264200311683235902) (lf 12013756563)) (node (lf 12550824099) (lf 7379562420672666271798) (lf 12550824099) (lf 12550824099)) (node (lf 114912724066449) (lf 134702925594644) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007157) (lf 765688905285664780) (lf 2007157) (lf 2007157))) (node (node (lf 6375596055) (lf 7822239225953552613400) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814629402) (lf 8412670166292385923136) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 50033349713947) (lf 1130514568150859812) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326217) (lf 909811792090447892) (lf 3326217) (lf 3326217))) (node (node (lf 15503646887) (lf 8633913981795782049820) (lf 15503646887) (lf 15503646887)) (node (lf 46734412161093) (lf 8486511196778003169364) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 138002266783818) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 909809594007109654) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 7674611231267590848538) (lf 1204357)) (node (lf 1515697) (lf 123155772080156) (lf 1515697) (lf 1515697)) (node (lf 7822338331541218279556) (lf 126458467762266) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892553) (lf 1130514570298343492) (lf 1892553) (lf 1892553))) (node (node (lf 918828891648401540) (lf 3309935) (lf 7453340383171314171946) (lf 918828891648401540)) (node (lf 16040583343) (lf 102266661453876) (lf 16040583343) (lf 16040583343)) (node (lf 130305886871693) (lf 137997836812296) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317723713616) (lf 7674584199774221926408) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10256632915856673923078) (lf 14227767307) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11437512784544503578662) (lf 8486511180285328752694) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 138001058545686) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 8781343810401557757964) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2886000675) (lf 7822338305145354944536) (lf 2886000675) (lf 2886000675)) (node (lf 106115691405487) (lf 112163608428616) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321435) (lf 1130517866820010022) (lf 15101321435) (lf 15101321435)) (node (lf 3211543) (lf 130854232637460) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 828753601907441700) (lf 4630683653)) (node (lf 129205167055019) (lf 8264961094718503436332) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933166948361) (lf 8855473108646722584676) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098570) (lf 1130534362313244752) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695919) (lf 3424633) (lf 882802289893998640) (lf 1695919)) (node (lf 12953460911) (lf 8412670159695316156468) (lf 12953460911) (lf 12953460911)) (node (lf 7449862223) (lf 1103478675124649996) (lf 7449862223) (lf 7449862223)) (node (lf 16174948529) (lf 7231916385199915925512) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269787) (lf 15704342539) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 109963645616186) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16376307922) (lf 1130496975293464602) (lf 16376307922) (lf 16376307922)) (node (lf 17249018081) (lf 936849886958714892) (lf 17249018081) (lf 17249018081))) (node (node (lf 55528357404677) (lf 8855446045267516456984) (lf 55528357404677) (lf 55528357404677)) (node (lf 12953575601) (lf 9150620998433449492552) (lf 12953575601) (lf 12953575601)) (node (lf 1859683) (lf 1103492970789290026) (lf 1859683) (lf 1859683)) (node (lf 3178789) (lf 6125057705276382412822) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205143286557491204) (lf 3342681) (lf 7453250308979743342630) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 9150503889449974857772) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979639883) (lf 138001460928574) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177963) (lf 675614712372822024) (lf 16175177963) (lf 16175177963))) (node (node (lf 1450129) (lf 810733698323546123) (lf 111063023157322) (lf 1450129)) (node (lf 3959857203) (lf 125356405981236) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192777) (lf 134700240912404) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 7674755336560062316552) (lf 2007251) (lf 2007251))) (node (node (lf 119859250946194) (lf 7822194189957278826520) (lf 119859250946194) (lf 119859250946194)) (node (lf 16711622837) (lf 125356808634426) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769417) (lf 1130494776941264932) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326211) (lf 101165136265236) (lf 3326211) (lf 3326211))) (node (node (lf 125905692565637) (lf 9150359765465805717532) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235326147) (lf 9150611993433217990732) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 1130517867491098672) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457325) (lf 7231916392896497319958) (lf 3457325) (lf 3457325)))) (node (node (node (lf 80999653353768227677749252) (lf 3391845) (lf 855775194571587622) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 9150620983040286703660) (lf 7449485359) (lf 7449485359)) (node (lf 1053962173398221003) (lf 1103475376321282056) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 13503521126143398363182) (lf 7231799291609604079624) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 29139004465171) (lf 1080962874132037643) (lf 1071961172301512766) (lf 29139004465171)) (node (lf 1387172460461703204) (lf 8043681236124437119030) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123709085524113) (lf 138002265882644) (lf 123709085524113) (lf 123709085524113)) (node (lf 958517) (lf 882782497342128140) (lf 958517) (lf 958517))) (node (node (lf 15100780697) (lf 8043618169236979400728) (lf 15100780697) (lf 15100780697)) (node (lf 105015911211163) (lf 116561118134336) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 1103503965503078436) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260685) (lf 90165859352596) (lf 3260685) (lf 3260685))) (node (node (lf 12416508069) (lf 105563585773596) (lf 12416508069) (lf 12416508069)) (node (lf 97926090784102505085681668) (lf 8634103163766457532500) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 16845832280) (lf 1892579) (lf 1892579)) (node (lf 3522871) (lf 6125057707475405668378) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 6272640667264605274138) (lf 286725)) (node (lf 1450151) (lf 109961632350236) (lf 1450151) (lf 1450151)) (node (lf 125907840311491) (lf 9150621005030519259220) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892519) (lf 1103489673596534846) (lf 1892519) (lf 1892519))) (node (node (lf 95117487743109) (lf 3408231) (lf 8781532975879558823974) (lf 95117487743109)) (node (lf 7449468967) (lf 136350985551916) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921869) (lf 138001058430984) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192058031) (lf 6051225685288554807304) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 954868679756480523) (lf 999910174259609674) (lf 46732801187861)) (node (lf 134152768102578) (lf 7822338321638029361206) (lf 134152768102578) (lf 134152768102578)) (node (lf 8855446076609906966672) (lf 138003608223764) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147495) (lf 1071933684510261260) (lf 8121147495) (lf 8121147495))) (node (node (lf 15100747921) (lf 7822284261949826400280) (lf 15100747921) (lf 15100747921)) (node (lf 1126002723126591642) (lf 9150611986836148224064) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1126021967331868826) (lf 1130496976098770982) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244303) (lf 909820588183601172) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3490115) (lf 792718202718519322) (lf 1597603)) (node (lf 58827831877675) (lf 9150638988642703196188) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646787) (lf 136354072559706) (lf 1646787) (lf 1646787)) (node (lf 1876169) (lf 1103512763743715396) (lf 1876169) (lf 1876169))) (node (node (lf 253969) (lf 3482023) (lf 1071950177185234986) (lf 253969)) (node (lf 62126769446957) (lf 8043681235024925491252) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062963875027697860) (lf 134699569807372) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192107185) (lf 7231871349203642138632) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159251) (lf 14630469643) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091735) (lf 125356540198966) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698569875) (lf 1103496267982045206) (lf 14698569875) (lf 14698569875)) (node (lf 2056427) (lf 747674509863337996) (lf 2056427) (lf 2056427))) (node (node (lf 12013838499) (lf 8265096191712208519192) (lf 12013838499) (lf 12013838499)) (node (lf 105565935583406) (lf 9150539933640156676168) (lf 105565935583406) (lf 105565935583406)) (node (lf 1843297) (lf 1103512761730449446) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 111056580591636) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 909828290805055524) (lf 11074117765)) (node (lf 1053944578930204834) (lf 8633913990591875072044) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1712329) (lf 131956697071716) (lf 1712329) (lf 1712329)) (node (lf 131407546245291) (lf 1130534363252768862) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5435957261) (lf 3187075) (lf 1071953475720118320) (lf 5435957261)) (node (lf 16174686381) (lf 116560312827956) (lf 16174686381) (lf 16174686381)) (node (lf 1695947) (lf 1103489670241091596) (lf 1695947) (lf 1695947)) (node (lf 958547) (lf 882806691161735176) (lf 958547) (lf 958547))) (node (node (lf 85232590831888008332066826) (lf 6346382606463792283672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101717107974297) (lf 112162668904506) (lf 101717107974297) (lf 101717107974297)) (node (lf 2023647) (lf 1103489671180615706) (lf 2023647) (lf 2023647)) (node (lf 1157561459784024256) (lf 7453367388276404027404) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 15369281699) (lf 126454038577176) (lf 15369281699) (lf 15369281699)) (node (lf 17248559281) (lf 131954818023496) (lf 17248559281) (lf 17248559281)) (node (lf 7181492323) (lf 1130525563669954602) (lf 7181492323) (lf 7181492323)) (node (lf 3211559) (lf 828753600967917590) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490135177) (lf 3162463) (lf 792724799788285990) (lf 13490135177)) (node (lf 130304007577741) (lf 8855392013067104190508) (lf 130304007577741) (lf 130304007577741)) (node (lf 99740291233317385788735498) (lf 134699301371912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177933) (lf 882780298318872584) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 837764092583575559) (lf 130854232637528) (lf 1812111379)) (node (lf 12282405043) (lf 9150666023434607001652) (lf 12282405043) (lf 12282405043)) (node (lf 114912858317001) (lf 137999849668628) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023603) (lf 8781587002582412951560) (lf 2023603) (lf 2023603))) (node (node (lf 1279038238836817932) (lf 7379508360984463310872) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9150449853405433594008) (lf 131953878499386) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12691900403601361141784) (lf 134702523777060) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3547567) (lf 1071939182068416532) (lf 3547567) (lf 3547567))) (node (node (lf 10846928735012479320070) (lf 8486313007608072929308) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235375299) (lf 128656551526476) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 1103512762401538096) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244337) (lf 909828289865531414) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3277119) (lf 7453232287984164061210) (lf 155659)) (node (lf 12416589989) (lf 8412670146501176623132) (lf 12416589989) (lf 12416589989)) (node (lf 112713432342661) (lf 9150666041026793046100) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175128805) (lf 1130514569895690302) (lf 16175128805) (lf 16175128805))) (node (node (lf 112711552868493) (lf 3441003) (lf 1071947978161979430) (lf 112711552868493)) (node (lf 12819243183) (lf 8043600170231632674868) (lf 12819243183) (lf 12819243183)) (node (lf 1495239061920104460) (lf 1130511267736879112) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1080995317913796782) (lf 828747002958528520) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 83418980840616371656237060) (lf 13422362635) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638307680295) (lf 8265096208204882935862) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107603027) (lf 1103472078725873686) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 7453160222693544607756) (lf 16712130743) (lf 16712130743))) (node (node (lf 123155772539024) (lf 7527172385566955733016) (lf 123155772539024) (lf 123155772539024)) (node (lf 35738356244511) (lf 128655746220096) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 134702523793446) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 909823886718533652) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 8781532969282489057306) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 6862999537914772619308) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695939) (lf 126458870415456) (lf 1695939) (lf 1695939)) (node (lf 2040009) (lf 138002265997386) (lf 2040009) (lf 2040009))) (node (node (lf 253959) (lf 3424627) (lf 101166881636400) (lf 253959)) (node (lf 11216124835161333678124) (lf 9150485879449511854132) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1062963875027648652) (lf 1130488178260787212) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141303419363537) (lf 6494019600652427411464) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 48929945346069) (lf 1053967664244621323) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015642841255) (lf 131953610063926) (lf 105015642841255) (lf 105015642841255)) (node (lf 46734814781461) (lf 1130525562327777302) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105595) (lf 765688908372852748) (lf 2105595) (lf 2105595))) (node (node (lf 15235080355) (lf 8855392002071987912728) (lf 15235080355) (lf 15235080355)) (node (lf 175926223028272) (lf 119860189937736) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818512) (lf 134702523826218) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293467) (lf 130849266401300) (lf 3293467) (lf 3293467)))) (node (node (node (lf 73735) (lf 3424597) (lf 855774095059959844) (lf 73735)) (node (lf 26941055131661) (lf 9150449846254446313516) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 136354877866086) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411765419) (lf 6272523563778688778248) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9731940489) (lf 3416479) (lf 104465953390654) (lf 9731940489)) (node (lf 12953460881) (lf 9150566944242804670516) (lf 12953460881) (lf 12953460881)) (node (lf 1958095) (lf 1130517865075179532) (lf 1958095) (lf 1958095)) (node (lf 811091) (lf 999900281473581064) (lf 811091) (lf 811091))) (node (node (lf 102814874558611) (lf 8486204919017992585240) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184567) (lf 9150539925943575281722) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254830104726) (lf 1103496268250480666) (lf 135254830104726) (lf 135254830104726)) (node (lf 3219847) (lf 8781559983183671934988) (lf 3219847) (lf 3219847))) (node (node (lf 12148121765) (lf 9150666008041444212760) (lf 12148121765) (lf 12148121765)) (node (lf 5570601027) (lf 116561923440716) (lf 5570601027) (lf 5570601027)) (node (lf 15369789635) (lf 1130507971886301232) (lf 15369789635) (lf 15369789635)) (node (lf 3326247) (lf 8781397859094644441110) (lf 3326247) (lf 3326247)))) (node (node (node (lf 352267) (lf 3318163) (lf 909828290939273254) (lf 352267)) (node (lf 1062946280693907596) (lf 119858310889516) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 120410282221763) (lf 1130485978969063432) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906480301) (lf 1071931485487005704) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 981879282806915083) (lf 8781532989073698357310) (lf 10403111059)) (node (lf 12550856883) (lf 8633913996089433210934) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353743) (lf 138000520839188) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859763) (lf 693631310173995020) (lf 1859763) (lf 1859763))) (node (node (lf 4228112411) (lf 8633886957998994522136) (lf 4228112411) (lf 4228112411)) (node (lf 34638576050203) (lf 7822338327135587500096) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 1103489671851704356) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227913) (lf 792718200033984532) (lf 3227913) (lf 3227913))) (node (node (lf 11745419427) (lf 9150404801462079504412) (lf 11745419427) (lf 11745419427)) (node (lf 46734412128323) (lf 9150566961834990714964) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906676933) (lf 138001864130628) (lf 15906676933) (lf 15906676933)) (node (lf 3375413) (lf 7453367393773962166294) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 6494019610548032061466) (lf 548883)) (node (lf 1515685) (lf 116558702215196) (lf 1515685) (lf 1515685)) (node (lf 125907840311429) (lf 123159932829786) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175128777) (lf 138001460691006) (lf 16175128777) (lf 16175128777))) (node (node (lf 112711552966797) (lf 3244399) (lf 936849888971980842) (lf 112711552966797)) (node (lf 16040452267) (lf 8412553066105004310580) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323595) (lf 1103496267042521096) (lf 130306155323595) (lf 130306155323595)) (node (lf 1076488969238724782) (lf 693629115311538184) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84022336846697872777953286) (lf 1053958868151468043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65425170161703) (lf 9150539923744552026166) (lf 65425170161703) (lf 65425170161703)) (node (lf 1745107) (lf 792716005641420822) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 6493947545257412608012) (lf 2039929) (lf 2039929))) (node (node (lf 1335331) (lf 8855337958876459368472) (lf 1335331) (lf 1335331)) (node (lf 11732417495893935505438) (lf 8265060189303468556360) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 12913153249393756454942) (lf 1103492970520854566) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293461) (lf 111063023042580) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 8781559990880253329434) (lf 2483134469)) (node (lf 129204227498147) (lf 7379517379178834346028) (lf 129204227498147) (lf 129204227498147)) (node (lf 1646665) (lf 131956428636256) (lf 1646665) (lf 1646665)) (node (lf 61030076801067) (lf 138002668650576) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81605370723245044590002182) (lf 3252619) (lf 8781505959779352690736) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 9150503893848021368884) (lf 11879702701) (lf 11879702701)) (node (lf 7449747535) (lf 1130494775330652172) (lf 7449747535) (lf 7449747535)) (node (lf 132507057660081) (lf 765686709349597192) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416393367) (lf 15435874315) (lf 12416393367) (lf 12416393367)) (node (lf 7010591510958326464662) (lf 8633941019886220738618) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308434414017740820) (lf 1130493676758532122) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007277) (lf 792710506137124876) (lf 2007277) (lf 2007277))) (node (node (lf 1351717) (lf 9150566928849641881624) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 123158724870216) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821471) (lf 1103489672254357546) (lf 17248821471) (lf 17248821471)) (node (lf 3473693) (lf 7453178242589612261398) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9739988966106397196292) (lf 3178841) (lf 909817290588504100) (lf 9739988966106397196292)) (node (lf 1351106279510458380) (lf 8633977040986658373676) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 50033081294923) (lf 136355548954736) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224444023324234301610) (lf 7674476113383164837896) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187977) (lf 3539325) (lf 107764488273988) (lf 1187977)) (node (lf 8855301943827497320592) (lf 9150593965840568942644) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750395977) (lf 1103512759985618956) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023669) (lf 8781505937789120135176) (lf 2023669) (lf 2023669))) (node (node (lf 102265051635858) (lf 6641602569237720039448) (lf 102265051635858) (lf 102265051635858)) (node (lf 12953526453) (lf 119859250413626) (lf 12953526453) (lf 12953526453)) (node (lf 66526426865737) (lf 1130525562596212762) (lf 66526426865737) (lf 66526426865737)) (node (lf 3285391) (lf 747680004065902612) (lf 3285391) (lf 3285391))) (node (node (lf 15369412773) (lf 7822194192156302082076) (lf 15369412773) (lf 15369412773)) (node (lf 1614019) (lf 9150593979034708475980) (lf 1614019) (lf 1614019)) (node (lf 15504007331) (lf 1103492971191943216) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 7674611229068567592982) (lf 3260715) (lf 3260715)))) (node (node (node (lf 42334217707533) (lf 3490145) (lf 1071957877524906022) (lf 42334217707533)) (node (lf 3288719403) (lf 9150611975841031946284) (lf 3288719403) (lf 3288719403)) (node (lf 129207314768067) (lf 1130493675550572552) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897071) (lf 6272568599774962565128) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161240211) (lf 1080958476085461003) (lf 8781560010671462629438) (lf 14161240211)) (node (lf 12550824083) (lf 7527136373262611120182) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353741) (lf 138001460477972) (lf 132506252353741) (lf 132506252353741)) (node (lf 991349) (lf 792710503452540940) (lf 991349) (lf 991349))) (node (node (lf 6375858207) (lf 8855256894083166552088) (lf 6375858207) (lf 6375858207)) (node (lf 1414162721943142426) (lf 8634031095177303195712) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275530) (lf 1103496268921569316) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 84668301131796) (lf 3178765) (lf 3178765))) (node (node (lf 127005875298467) (lf 9150422815860589019164) (lf 127005875298467) (lf 127005875298467)) (node (lf 55530505183301) (lf 8634085149367948017748) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808365607) (lf 134704134553680) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522869) (lf 8781559988681230073878) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 765696604954247194) (lf 1335429)) (node (lf 1450121) (lf 9150611967044938924060) (lf 1450121) (lf 1450121)) (node (lf 8412634141899923931268) (lf 8855491117547673960538) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712081637) (lf 1103496271069052996) (lf 16712081637) (lf 16712081637))) (node (node (lf 918828892453732493) (lf 3342703) (lf 855777393594843178) (lf 918828892453732493)) (node (lf 8781505959783715651750) (lf 8633941016587685855284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 1130525561388253192) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317723713584) (lf 738665111585325064) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10256632915856606773254) (lf 1008926169741606923) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 8634085132875273601078) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794259) (lf 1130507970141470742) (lf 1794259) (lf 1794259)) (node (lf 206716307144792) (lf 7453223273088327909388) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 3422871587) (lf 8265060162915189489688) (lf 3422871587) (lf 3422871587)) (node (lf 106115691372719) (lf 8265096218100487585864) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195727) (lf 134701315194918) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 882809985133166612) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 7453232293481722200100) (lf 4630814725)) (node (lf 129205167022243) (lf 9150404810258172526636) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933703852041) (lf 126459138850916) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545429098538) (lf 134705073340504) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 13825851536) (lf 3449251) (lf 7674755358550294872112) (lf 13825851536)) (node (lf 16174686383) (lf 8486457135990288580660) (lf 16174686383) (lf 16174686383)) (node (lf 14027448523) (lf 1130500272888872972) (lf 14027448523) (lf 14027448523)) (node (lf 141303419117745) (lf 7453277314084833198088) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 32437673631771) (lf 16107044871) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651826838) (lf 7822338323837052616762) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134154714497220) (lf 1130500273828397082) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249018049) (lf 101164465717260) (lf 17249018049) (lf 17249018049))) (node (node (lf 10773132750418740527108) (lf 9150593950447406153752) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197744817) (lf 126457259802696) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040483) (lf 1130514568553513002) (lf 6913040483) (lf 6913040483)) (node (lf 3195173) (lf 7453223278585886048278) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205143287027277830) (lf 3359067) (lf 828759099599880230) (lf 9740205143287027277830)) (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979607107) (lf 138002266234954) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726117) (lf 693629111150739464) (lf 15906726117) (lf 15906726117))) (node (node (lf 1712273) (lf 864776894657298443) (lf 114361558040656) (lf 1712273)) (node (lf 3557187619) (lf 9150620987438333214772) (lf 3557187619) (lf 3557187619)) (node (lf 101553310987325458780586000) (lf 137998775795732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 909801897425715208) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 8264916047727113371672) (lf 1286173) (lf 1286173)) (node (lf 136901614280857) (lf 126456320278586) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332287234073) (lf 1103475378200330276) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 882787994900283412) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436549) (lf 94568469331996) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663171) (lf 125358016593996) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 134701986283568) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 7453277321781414592534) (lf 3506477) (lf 3506477)))) (node (node (node (lf 81000833945388945089052676) (lf 3424613) (lf 8781505954281794551846) (lf 81000833945388945089052676)) (node (lf 3154468903) (lf 9150638997438796218412) (lf 3154468903) (lf 3154468903)) (node (lf 1053962173263995074) (lf 1130496974085505032) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 13503516619794991923246) (lf 7453160220494521352200) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 29139004497941) (lf 12080021515) (lf 936856480538820676) (lf 29139004497941)) (node (lf 1387172460461703188) (lf 8265042165009354391606) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 132506252353681) (lf 134704133701652) (lf 132506252353681) (lf 132506252353681)) (node (lf 2040053) (lf 909804095509004300) (lf 2040053) (lf 2040053))) (node (node (lf 12953297041) (lf 8633913979596758794264) (lf 12953297041) (lf 12953297041)) (node (lf 102816351084699) (lf 8634058116775067467840) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 1130525563267301412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 1071946878649925652) (lf 3293453) (lf 3293453))) (node (node (lf 11208532105) (lf 7822320292945868685340) (lf 11208532105) (lf 11208532105)) (node (lf 97926681079912863791333380) (lf 8855464092651374805076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007335) (lf 134705074077790) (lf 15504007335) (lf 15504007335)) (node (lf 3359035) (lf 7453223280784909303834) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548869) (lf 3162431) (lf 6494001596149522546714) (lf 548869)) (node (lf 12416508041) (lf 7822338307344378200092) (lf 12416508041) (lf 12416508041)) (node (lf 125908377182403) (lf 126458065109076) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911075) (lf 1130511271360757822) (lf 16040911075) (lf 16040911075))) (node (node (lf 112709673787525) (lf 3457383) (lf 7674755353052736733222) (lf 112709673787525)) (node (lf 7449600047) (lf 7379517383576880857140) (lf 7449600047) (lf 7449600047)) (node (lf 42336231399437) (lf 1103486371437723656) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 6125012661583527231496) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 83417800140907063963435012) (lf 1026926274868150283) (lf 1071967769371279434) (lf 83417800140907063963435012)) (node (lf 134152566751396) (lf 8486421108292781178934) (lf 134152566751396) (lf 134152566751396)) (node (lf 8855446076609906933904) (lf 134706147213332) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121147447) (lf 6124994649384040972300) (lf 8121147447) (lf 8121147447))) (node (node (lf 15101075609) (lf 8633941001194523066392) (lf 15101075609) (lf 15101075609)) (node (lf 9224227823600260169882) (lf 125357211287616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126021967331803290) (lf 1103478676869480486) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3260687) (lf 93464394285076) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106663500726404) (lf 3178821) (lf 909828290133966874) (lf 106663500726404)) (node (lf 90067113590792198824411146) (lf 128653330300956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695945) (lf 9150612004428334268512) (lf 1695945) (lf 1695945)) (node (lf 16712081609) (lf 1130534361507938372) (lf 16712081609) (lf 16712081609))) (node (node (lf 385041) (lf 3539313) (lf 882806693846089776) (lf 385041)) (node (lf 62125695672337) (lf 8265042163909842763828) (lf 62125695672337) (lf 62125695672337)) (node (lf 936861435992506508) (lf 137998104690700) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248952559) (lf 7453232278088559411208) (lf 17248952559) (lf 17248952559))) (node (node (lf 100065759912082) (lf 1026943867054456843) (lf 100065759912082) (lf 100065759912082)) (node (lf 135802505339063) (lf 126456051843126) (lf 135802505339063) (lf 135802505339063)) (node (lf 1744981) (lf 1130517865746268182) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 828755799320117260) (lf 2056411) (lf 2056411))) (node (node (lf 15235063971) (lf 8412670144302153367576) (lf 15235063971) (lf 15235063971)) (node (lf 105565935550638) (lf 116561655005256) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690018385) (lf 1130534359494672422) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195163) (lf 1071967769371164692) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 101166076330020) (lf 13221601413)) (node (lf 1053944579064422562) (lf 9150422824656682041388) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14027399305) (lf 136354743648356) (lf 14027399305) (lf 14027399305)) (node (lf 130307900137643) (lf 630578715964833800) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288473609) (lf 3219847) (lf 882809992917844030) (lf 3288473609)) (node (lf 106114751766673) (lf 8265123228703135580212) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972619) (lf 909804098395127820) (lf 14966972619) (lf 14966972619)) (node (lf 974947) (lf 909828288926007304) (lf 974947) (lf 974947))) (node (node (lf 85232590957989897477251082) (lf 7379400274593406222360) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 136901614297269) (lf 8043735281518988918842) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826967) (lf 1130511268944838682) (lf 1826967) (lf 1826967)) (node (lf 3162371) (lf 7674755338759085572108) (lf 3162371) (lf 3162371))) (node (node (lf 99517413499043) (lf 8855491081263790243864) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027620231119024) (lf 136352864600136) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913024067) (lf 1130534359763107882) (lf 6913024067) (lf 6913024067)) (node (lf 3227943) (lf 7453232285785140805654) (lf 3227943) (lf 3227943)))) (node (node (node (lf 900803498022609028) (lf 3211615) (lf 8781442903887011250214) (lf 900803498022609028)) (node (lf 130303739076749) (lf 9150539918246993887276) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813212455107) (lf 137997836255240) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177901) (lf 909801896485748744) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570207763) (lf 864785690750451723) (lf 7453367415764194721854) (lf 5570207763)) (node (lf 12550840499) (lf 131953475846196) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573325) (lf 134701583253524) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056403) (lf 999873890375893000) (lf 2056403) (lf 2056403))) (node (node (lf 10537361549) (lf 7822230218754297856024) (lf 10537361549) (lf 10537361549)) (node (lf 1531963) (lf 136351925076026) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987383320) (lf 138001058660388) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3383707) (lf 738675003700232212) (lf 3383707) (lf 3383707))) (node (node (lf 10847144907794593103878) (lf 8633886960198017777692) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 9150666036628746534988) (lf 1613893) (lf 1613893)) (node (lf 1603345245796859940) (lf 1130534360165761072) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3260721) (lf 936849887629803542) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286731) (lf 3309887) (lf 7674593216869081333786) (lf 286731)) (node (lf 11879620745) (lf 8486457122796149047324) (lf 11879620745) (lf 11879620745)) (node (lf 117111478853765) (lf 131955623329876) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023753) (lf 1103496270666399806) (lf 15504023753) (lf 15504023753))) (node (node (lf 95118293049477) (lf 3457387) (lf 7453277332776530870314) (lf 95118293049477)) (node (lf 16040468655) (lf 8264961099116549947444) (lf 16040468655) (lf 16040468655)) (node (lf 1495237412451287052) (lf 909801899371872264) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8855513644349823500462) (lf 7231817306008113594376) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 1053954470104891403) (lf 1237015) (lf 1237015)) (node (lf 34638307680279) (lf 8412670160794827784246) (lf 34638307680279) (lf 34638307680279)) (node (lf 5704933443) (lf 1130493676490096662) (lf 5704933443) (lf 5704933443)) (node (lf 2023655) (lf 8781325796003048243212) (lf 2023655) (lf 2023655))) (node (node (lf 123158188490904) (lf 7822320290746845429784) (lf 123158188490904) (lf 123158188490904)) (node (lf 35738356211759) (lf 131954281152576) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034719) (lf 138001058676774) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195157) (lf 936845484885409812) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 7674755346455666966554) (lf 2483101701)) (node (lf 102816082665643) (lf 7822230229749414133804) (lf 102816082665643) (lf 102816082665643)) (node (lf 1892547) (lf 9150639026026098540640) (lf 1892547) (lf 1892547)) (node (lf 1117024664420122824) (lf 1130525565817438282) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 385055) (lf 3473779) (lf 7231979457584931782704) (lf 385055)) (node (lf 11216124826914795126800) (lf 109963242962996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1695823) (lf 1103472078054785036) (lf 1695823) (lf 1695823)) (node (lf 141303419363505) (lf 7231889363602151653384) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 48929945346057) (lf 1080989262411497483) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841239) (lf 136351656640566) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972254741) (lf 1071939182538899478) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 828759097855049740) (lf 2056429) (lf 2056429))) (node (node (lf 12013887651) (lf 9150539907251877609496) (lf 12013887651) (lf 12013887651)) (node (lf 21475369022) (lf 8412724213885960978504) (lf 21475369022) (lf 21475369022)) (node (lf 193520556769360) (lf 138001058709546) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326235) (lf 6125012669280108625942) (lf 3326235) (lf 3326235)))) (node (node (node (lf 188423) (lf 3473749) (lf 8781505953182282924068) (lf 188423)) (node (lf 24741897609229) (lf 105564659515436) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495625) (lf 9150666053121420951658) (lf 13490495625) (lf 13490495625)) (node (lf 129207851638955) (lf 6493884492663606050824) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187981) (lf 3441021) (lf 1071961177267748926) (lf 1187981)) (node (lf 16174817457) (lf 119858847760436) (lf 16174817457) (lf 16174817457)) (node (lf 16040845519) (lf 134699570364428) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 7231979435594699227144) (lf 811059) (lf 811059))) (node (node (lf 120407060603027) (lf 8633778871607937433624) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639129) (lf 116560715481146) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332425) (lf 1130517866014703642) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227907) (lf 1071933684510818316) (lf 3227907) (lf 3227907))) (node (node (lf 11611185285) (lf 131951596797976) (lf 11611185285) (lf 11611185285)) (node (lf 5570650179) (lf 9150566957436944203852) (lf 5570650179) (lf 5570650179)) (node (lf 15369789603) (lf 1103489672657010736) (lf 15369789603) (lf 15369789603)) (node (lf 3162411) (lf 6494019608349008805910) (lf 3162411) (lf 3162411)))) (node (node (node (lf 614411) (lf 3342687) (lf 936849888703545382) (lf 614411)) (node (lf 1062944631225090188) (lf 8634085127377715462188) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129206375243971) (lf 1103466580228128776) (lf 129206375243971) (lf 129206375243971)) (node (lf 8855504637150434525356) (lf 5682272789415183171592) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013723795) (lf 1008900880973791243) (lf 7674755366246876266558) (lf 12013723795)) (node (lf 12282388643) (lf 9150422830154240180278) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556937) (lf 16443179028) (lf 123709085556937) (lf 123709085556937)) (node (lf 1728691) (lf 738667307118788620) (lf 1728691) (lf 1728691))) (node (node (lf 6375596059) (lf 9150395792063801491480) (lf 6375596059) (lf 6375596059)) (node (lf 32439015923739) (lf 9150503900445091135552) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905947) (lf 909817292534661156) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 101165404733460) (lf 3260681) (lf 3260681))) (node (node (lf 12282290339) (lf 100066027552796) (lf 12282290339) (lf 12282290339)) (node (lf 55530505150531) (lf 119860995244116) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369543845) (lf 111063023394890) (lf 15369543845) (lf 15369543845)) (node (lf 3391797) (lf 8781532967083465801750) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548899) (lf 3408193) (lf 7231889373497756303386) (lf 548899)) (node (lf 1351817) (lf 119857237147676) (lf 1351817) (lf 1351817)) (node (lf 125908377182341) (lf 125358956118106) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974503) (lf 1130525565012131902) (lf 1974503) (lf 1974503))) (node (node (lf 774704907479523460) (lf 3260783) (lf 101166478983210) (lf 774704907479523460)) (node (lf 12819226791) (lf 8633913994989921583156) (lf 12819226791) (lf 12819226791)) (node (lf 114912724082829) (lf 1130517864806744072) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 8781343808202534502408) (lf 1974385) (lf 1974385))) (node (node (lf 10256524826167014998022) (lf 1117009263874179079) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 65425170161687) (lf 116560447045686) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698586323) (lf 1130500273559961622) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583256) (lf 7453178237092054122508) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2617548835) (lf 9150485864056349065240) (lf 2617548835) (lf 2617548835)) (node (lf 11732412989545260630046) (lf 8633995070778330677320) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1576312652513787934) (lf 1130514568285077542) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3326229) (lf 114361557975060) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 8781587012478017601562) (lf 4630618117)) (node (lf 129205167038635) (lf 7822239236948668891180) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852101) (lf 136354475212896) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 1130525566220091472) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 3375481) (lf 7453367408067613327408) (lf 1433745)) (node (lf 106114751783085) (lf 112162266251316) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989323) (lf 1103475376589717516) (lf 6375989323) (lf 6375989323)) (node (lf 17248952529) (lf 8781415865796572561416) (lf 17248952529) (lf 17248952529))) (node (node (lf 12416393353) (lf 1080992560946429959) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651925158) (lf 7822320309438543102010) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308436063486509076) (lf 1103473178505953306) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 140754267570412) (lf 882806691430170636) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 55528894275619) (lf 119856968712216) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575609) (lf 9150611991234194735176) (lf 12953575609) (lf 12953575609)) (node (lf 17248821457) (lf 1130511270018580522) (lf 17248821457) (lf 17248821457)) (node (lf 3490077) (lf 693636811892932630) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760533807327459983364) (lf 3227993) (lf 1071946878650351652) (lf 79791760533807327459983364)) (node (lf 1351104630041640972) (lf 9150485875051465343020) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 58829979623499) (lf 137998776573974) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224435015574619766954) (lf 630578720528236552) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 11879456905) (lf 3383707) (lf 999906881764573252) (lf 11879456905)) (node (lf 1466419) (lf 123157382692916) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 1130534357749841932) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056437) (lf 7453367386077380771848) (lf 2056437) (lf 2056437))) (node (node (lf 119857237680274) (lf 6862963498122637312024) (lf 119857237680274) (lf 119857237680274)) (node (lf 106115288703129) (lf 123157785346106) (lf 106115288703129) (lf 106115288703129)) (node (lf 48933972287513) (lf 1130534358689366042) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293443) (lf 765694402843820052) (lf 3293443) (lf 3293443))) (node (node (lf 15369281669) (lf 8043555121041219354652) (lf 15369281669) (lf 15369281669)) (node (lf 13624713411) (lf 123158993305676) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 1130514568956166192) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 765694405930991638) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42334217674757) (lf 3514795) (lf 7231979452087373643814) (lf 42334217674757)) (node (lf 3288719399) (lf 125355869110316) (lf 3288719399) (lf 3288719399)) (node (lf 981897982156300482) (lf 1103473177297993736) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 110620845065368920025317422) (lf 6493929528659879837704) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 945853788618670227) (lf 11543085067) (lf 936853182003937342) (lf 945853788618670227)) (node (lf 1482805) (lf 105565330604086) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 134703328296980) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 101164465160204) (lf 958565) (lf 958565))) (node (node (lf 10537345169) (lf 100065759117336) (lf 10537345169) (lf 10537345169)) (node (lf 105015911276715) (lf 8855392024062220468288) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558297154224275482) (lf 1130517866685792292) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 1071941381091704852) (lf 3195149) (lf 3195149))) (node (node (lf 1035927981531652258) (lf 102265050841116) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 55531042054213) (lf 9150593983432754987092) (lf 55531042054213) (lf 55531042054213)) (node (lf 65428391780391) (lf 138002669437008) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359031) (lf 936831191771381782) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 7231916395095520575514) (lf 1597573)) (node (lf 1515657) (lf 125354795368476) (lf 1515657) (lf 1515657)) (node (lf 8412670170696942895236) (lf 9150639022727563657306) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175112393) (lf 134703328460868) (lf 16175112393) (lf 16175112393))) (node (node (lf 918828892453707908) (lf 3408241) (lf 8781505956480817807402) (lf 918828892453707908)) (node (lf 1450033) (lf 9150449850652492824628) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 1103512759717183496) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792661942320) (lf 8781388844198808289288) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 100615582834835) (lf 1053962166686400519) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512780695877238806) (lf 9150593966940080570422) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728707) (lf 1103489670912180246) (lf 1728707) (lf 1728707)) (node (lf 17249018103) (lf 828753600296828940) (lf 17249018103) (lf 17249018103))) (node (node (lf 6644097059) (lf 8855355973274968883224) (lf 6644097059) (lf 6644097059)) (node (lf 105015911309487) (lf 8412670170690432434248) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321423) (lf 137999850078246) (lf 15101321423) (lf 15101321423)) (node (lf 3277079) (lf 909831583300042772) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 7453250307880231714852) (lf 9463472261)) (node (lf 837765199746654370) (lf 100067101294636) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14027399365) (lf 9150639028225121796196) (lf 14027399365) (lf 14027399365)) (node (lf 1630363545428901930) (lf 138003608223832) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1187857) (lf 3473785) (lf 909823887658270768) (lf 1187857)) (node (lf 132504104607919) (lf 8634031088580233429044) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712335) (lf 134702523580428) (lf 1712335) (lf 1712335)) (node (lf 9445818464107209818288) (lf 7674638242969750470664) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 50031738724379) (lf 16107044875) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 8043699252721969889338) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16376307908) (lf 134702523695130) (lf 16376307908) (lf 16376307908)) (node (lf 17248952545) (lf 7231979437793722482700) (lf 17248952545) (lf 17248952545))) (node (node (lf 10773348923200854310916) (lf 123155503644696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17248559295) (lf 9150639012831959007304) (lf 17248559295) (lf 17248559295)) (node (lf 7181475939) (lf 1130517867088445482) (lf 7181475939) (lf 7181475939)) (node (lf 3227941) (lf 738672808166719510) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9731907717) (lf 3440987) (lf 7231916401692590342182) (lf 9731907717)) (node (lf 95119232770189) (lf 8265096202707324796972) (lf 95119232770189) (lf 95119232770189)) (node (lf 99739700883462732043010058) (lf 138003608412254) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726093) (lf 765686706262409224) (lf 15906726093) (lf 15906726093))) (node (node (lf 14027202705) (lf 954848888546885643) (lf 999913478834339920) (lf 14027202705)) (node (lf 3557187603) (lf 126455917625396) (lf 3557187603) (lf 3557187603)) (node (lf 101553901283135817486237712) (lf 137999044263956) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056439) (lf 8191264170624869285896) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 8633850929201975492632) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 8855491099955487916090) (lf 12953526425) (lf 12953526425)) (node (lf 66526963769369) (lf 1130496975964553252) (lf 66526963769369) (lf 66526963769369)) (node (lf 3416479) (lf 909809593067159572) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113556504708) (lf 7379508363183486566428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 9150621000632472748108) (lf 1728707) (lf 1728707)) (node (lf 55531981545509) (lf 138000521166896) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522861) (lf 7674638250666331865110) (lf 3522861) (lf 3522861)))) (node (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 7453367402570055188518) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 128654404042796) (lf 4228243499) (lf 4228243499)) (node (lf 1053962173398212802) (lf 1103478674856214536) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192090855) (lf 7674521149379438624776) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46731190542357) (lf 837769590141796359) (lf 1071964470836396100) (lf 46731190542357)) (node (lf 11363716796102272647188) (lf 8633977046484216512566) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8855446076609906966728) (lf 138002668584980) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007269) (lf 936825693675880460) (lf 2007269) (lf 2007269))) (node (node (lf 15100780689) (lf 9150422813661565763608) (lf 15100780689) (lf 15100780689)) (node (lf 1126004372998078634) (lf 119859653066816) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245001371) (lf 1103512761596231716) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326221) (lf 101166210138132) (lf 3326221) (lf 3326221))) (node (node (lf 1368229) (lf 8412616103305648078876) (lf 1368229) (lf 1368229)) (node (lf 97926681115943859833552900) (lf 9150611997831264501844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1958119) (lf 138003608961118) (lf 1958119) (lf 1958119)) (node (lf 3391803) (lf 7674584209669826576410) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p38827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b412680c3001149163f4920323aa4872921c0e101d246dc69d5241a2ea352a91fc0550006045291ec0c3006a48ee03d82ab24731ddc91bc8c70fc548d625e80bca46722d43ce52318f3a489645a87848fd307fc91247598eb21fa2917d22f1aaa05cc685522f82d605bc696400984f61c9c39282ab23961f84004804f0e92344c3e79175045218dc691522d80d601b469d522b8196031c64b5225852e48640568729074a0ea41d583230662033c05e9215244a36bc68d8dcb1a820a040b5806b095e013c8e580cb097e37da914cd3d02d6345a913cd3b02d6344a912cdcb1ace092c6d75223906a1182910c8c50f31487e02a91c5816a47143b4521d841236ba90dc8990f55486639487250352091a8f2c30b0756483a056c0ad23f6379a056d1e5015a1cbc14f826b052647cc701521784ee014439480b523961e141d5875107461f1c18581e4a427275c1d5921186160e8a8ddd1bb0f85482e0b58114a3cb484c185920b015a098c6f392111942031c026825f1b8e09d439491e5074a0a5c6d38d0913ae00b43e187490ed20154701812b064a34c290ac16723ed484e39491e5074548461098e02a41f0aac8b881e4a41b23143e1520b815a48268fd9202a40f231c3d352038e5e1ca4392826d04e20a4c901520584e2480e0d18246a40302d48ffc7a723fb231c3c151fb8e5247e614683bb074902b60568e02a3ef1ca43938158815b02b48f951f58e921da402a51f38e520edc1d251ef816a1e143a8879d022d02b639491cf016e47546e380ad051a379c1258d81049a335c0228097052e369c18583251a62059c8f751f18f3e22643e451ef9aae03a40b580511a12084c650812b005a031c8f6c11500aa47ae3cc91bb918a1da23fdc8c70f1d02b639491e507461fec8f280ad23aa46ec6e351e9888e019a8f3c48108bd47961db8e02a37746ec69851e391ae22a28eac7290e4a47528efc49708f546ee8ef80e101d246ea8f0d1351c75477e027872907460e941858273052e04746d391dd8f42066c0f291db8eb21f2a3b3c7671111222e466888aa3b31f2c05a87590f11475e3948727239947561498242a3a744d472240ad815a355c0b58d311c0647463948325239f0edc1d140ad81560294394872702b205740b38d0919ae00cc03d87770e9a1f8c05780a50e5202b41d283ab07760aac6f349d783360792056c0af015a1ca439380bb052e0a3414991cf1b4e379c6e38e450336168c4eb83a3061607943e487550f3e47446ab815b01c203b46988d09023204b472151d182d61fec69849d7815e02ac0528727075647441558d570fc21d243e78181044e050409e89d6a3a31ca4393818102b1473e394872702e605bc6988d57239b03b40ad51cb8556472605a91c78fc247164628780a3871c9c39280cb05561f843a48781016a12c48df51c18e4e1c9425b91bfa2ea38c28dec729016e0ea2451c69d0ec71d8c45151bba36e355a8dcc1d522e546de394872702b546d637386df236710cc265854c8ff70c94701453985360e92204c701081214e23b2c7650ff5466e8cd87fc835b06ac0d686f08b5321c42d451b182460cea8d7c08b095946b61f384aca3571c1438b512d91721d7e3af88cb2259462e8c587fca35322e43f7c8cd0fdd468638191a0a34f0a7c1d651a185ca0c122d6c72b0b5a468446547678ece2326464872aa34b1c3437e873d069a1c8a438d19310e1468e0d38026902b1d9c40a519d8dfa46722bbc50d0aed21363b38815075d1fde46b87f686bb1bf4173835d06091d864268761119f233c39551a1919a21c28cfc701233b145429d47f18fe20ebc3b08818a337235c3f6519985fa456e395915b0fe1465e1d79195902e464e3af88cb0e55464637a8718915b22b4369518f917a213242ec85d11ae1ec2424c849231b235c42e518b91ae22da8c4c72907020e0c1798240a30f1ecc169c8bd0fe10afe16982bf017946163518736a307008401185daa30306c414a8240a2ff0a4c11f517d85220902289c50d0a260fec00c8827118a1d1a439c65f08e21292284c8bb117a21ca27fc4ff017214228bdc381070a068c8bcc293048145de2a3854101ed450e1ee9142a2eb13141ee847ea2e71c0c1aa8302a2e31f0c8b7c8c50fc10e163948384a2db02e42d14807918a201a8b5c0b9031945a63878432a2cf22643cf51658866458e2fd86030de145861738302a2bf1bdc2f3915d8e5621f48adc8bd119d069e0d281a70de1456638784c50865455e263847ea2ab0354099818aa2a7133c05e51518dc21bac2a6514f896213828a6c0d502660632432c8c510c9452e2d991498982141a8a3c7250e522d8a8a2c28f0d25450e2628476a28316dc39b45b18b621cda89fcc930ae2327289ec18b031a44ee3a18736a27312fc21f913787aa10ca898c4bf226144d62d984c10b4544ce25f84470865113606c844d00cd44c62238506a25f1cac1d688cb119a205a38dc7070abe1c6a896c6f50e5544ae2ba91298e562174893c8d7119144960d4823ea2471bd438c85e3224322e443dc8cd10f5447e39587db114a234288ec66d0e6d13ee22b857a89d713ac27d80bca23703d40ab51198dea1c1c38d51178a32146c01351158dea1c6c36582faa2270a94350511185c20e2c1b8510f83520a440fb510d854a094a38bc6f50e2d442e26b84db17a9) (ReplayFast.packedGroup 6 0x1fa4056872f0e5a1c9425c863724be34e402882ad0492092c1268d35195a085c0228c71018e22543ae86bf18a11d7622280d3097e44e4219809b1a8e0f2424080311aa6118421d883b00b21d743b9489584921c9434b8699054a353c5c6844501a612fc44a8506855b475c0cd805104f61ca439282290f9e1f443a4874d0fc21f144eb830b07460eac15682ab0d32031c6a78a7f18e2111448f525f815a35f43f4927124bd49e639380cb226a366a92fc63724be151c6d15271815a35f431b867d0bee17d493892790ae649f4893836f228d49f62a38c5ea24f1b4c3959127115149ee3c087cf016a050411652798e4e1c9461052778a8e38da93ac54719a5478e36991e310f149c60568d7d0c6e497e393872524bd46f68ae85e29afb475c916867d015a1d5413d87e90e521c9c3928d851a7601448ba85471afa36f46e284b902de15c405a87810f061e143a4874d0ea21f843d388350f8e46f493881e506160e8c1d582b124e719cc610527184921c9439391751b7a12e4397872d0026005c0cb814508ca117c6af815d0ce601e46118cb90d7e034c92cc045012d46f602884b904f602d43c1874d106a1e043a487e1242e0abc00b867308c919f68eb80ad0eaa09ec3f487270e4a45d42a3867d245236146e28d3b1b7a12ec0378d7d00a2151c6e2872902de46f405a91cb0f0a0eac3a883a30f8e0c2c0f44d7d817e032c06380c31b7e31f46be8cb8a37b151c6e2857102de01bc02891d7049246f405a80bf0196031c0618dbf18fa32e4930844724b546f6124806f00a21e0c3c2874d0ea21e9c41a87c703d2079c1858013002e46f40a2845f02ba120403c809d197148a639487250526090c9148449123f480c01f92588cfb151c8eb80ad0eaa09ec3f4867d244618dc9378d39123e368a937c06d00a2066c5d4924d84521f14912c8c70fa1247e05687e90eaa19f491186370972088c036827b0e5e1c9c392816f0ae2247c535826b042a085c91280b50f0a1d446c787c7175148960638c84a44701b42a387250e4e45d48eb8d4b1b2e38bc0b7819b0976485c05f80cb018e030c7148c93199235f60998933807e47a233ec06d0a8e1c94393917523ae09ec124824b049a24cc34b8699054a0a9c33e8d4b1b2e38bc0b78051175212ec8ec4c19a44a1f1a33ec7270e4a12e431b8c190cfa0144938891e8cfb12e431b8c190e4e1c94926867d0ea21f1c5d48d9b1a72356c06984bf0ae20114222850716fa22560c080968cfb225433e4c1980da334c6be8da31c6e011402880d301362ea4240849f0f8a388c3a683cb244524ce2a391d704f649bc25c86370cee22543a887c71266368c49bc051175124ce3938725126e185c4999273183124de3938725126e3074939cba924e315c469c526f849a092c124806d0a8e1c94393917523ae09ec6648d4b1b2e35cc71780511752011425d816f0f8a1f1c3a687510f4e1e1444a80b50cee032c1128e290e4a1c9c8ba91d71a96034c04b854702ba38bc0b7926d8286039467d526b87ea457a926c06d196a32b4669924d175149a605a807d24cf1e044628774a4cb011c04d52298e521c9414982432452480a92cc0cd24b1498e0618251055d498601f8096a4b7495492cc13300cd495601f8168a48b12f4922524d8f8e05bc3a8923d8f0a02d2914c7290e4a0a4c12183a904be0c9411051d1832a091a5d4c19b03cd1d563f480ad247a48a405f8755175200fc92c4ba99b12496c6d5819b23ae34f405f80a1050a01443938725190203246ed91d1226a08846f18045249a1d343e281e70be645d422291391bae374431b85711752494621d8ddea49b49343e88835097e49146eb86370ae208a423182490902026a922c7270e4a477a3aad229014a48f405687e91b120a140288d1724b636ac0cd9251190248549228d3d03ca03a43e487550f3e04540958ceca4a3087c6e55229a47a1fa46c480ad24aa496c6d5926124524942930c7270e4a475c69e91751bae18dc2a38de324bf15c4610525d8c5610ca92dc7290e4a1ba436f82930486097c1d283a9048e0d2400e80cf0676088492cc13324af112403352558e521c94035806d1a7a36ac8db829324a700841235251a49a0a1402880b50f0a1d443e3924500a21ca439281e513ae06546d5924f8526091a922c72906164912914d2152451491e0c085a2a47b48f4394924587460edc6e5523d8fd202b49228ddb1b12480c8ea8dab03360a14028830b03ca1f243aa879f0f8e1d443c287270dce1b7c91e9135248e1532926c7270e4a12e4925d1751bad491e65e80690e4e44d406e8de3097602d40608c81097e491c924c39d0179491e8eb816922a948f6393923d23ae34f40b791351bc549166c4920323aa36ac0cd828500a20c2c0f287c90eaa1e7c3e387510f0a32f403480c5096a02d491e91d71a7a05bc2a38de2a47b0c2c6c480511a2e48a48db80e119da04640968dde8fd302b439482970fd2480c9229247074a0ea41a483311b960eac052828100da1c9c660824d05561f843f187490e9a1f3c3bb923d226a037491780bd23ee12f40ae807b000a00cc114863719f548f6397872d0d7e2a0c34c8d2702d607fc6a78d7723ee057491e5247815a49143f4920323aa0a5c39491f3074a0ea41988dcb19820eac3938009095e12d425d80bd01ba06242d18e368013)) (q (ReplayFast.packedGroup 6 0x4b463928a7ea57b1c9495e838b17194af63928b289a8f086c6a352bb875a205640a87fc9a8f475c3928d47058229fa6a3c725171a1ba436f8339228e1c946f4838b16510b8e171914686d313d435f42e384921ba436f82e323aa0da46a391d710724aec19d8205257a36ac12781ff1ac54b1616d82fb8df60bea6a3cd4106d30b8c95f91f285c70b8c1b48d471a85316e16d82fa85c70da417187fd11ae1fb4124830b05c24b1441c92c31b66316c6c88de903f608046b5824b1b99316e185883904924b0c6d98c5b049e485466152cd9c1a12e470c52c38e4a1ca49664c5b9bd2316c6b582fb0426083464492c31b994b3e0d18244a587031c96091d71a3a33d4071812b23924ad496148398e5220e2962c30b06d21ca46a18839a57e0ea21b4c2490e5a1c94394838906d220e4185838b171a4b1469d8245048600840d482891a720f1c189835f024e342a962c72504921ca48eb92c5259b0914963c021236d4b166898313243a361241cc369071209243928729258e475c69d8839032a0912171d2c507120da41ba82e305c220e46a3d1d7258d20e612487270e5a1cbc39287291a760914121801d004a068c0d480b7017609cc144829508fe34d469c8d3d1aae352c128805103ca01bc25c8cad0f96026c4368481107211841e58d47093e353c35f869918a14b2e102833686d30da496582151a814b2e69a824b1a7a4b2610d8d4086d30da41c4872525960e2c5c692c9259a088c1e0921524be32f41278d62a59b4854660824f1acd4b2639692c9036a1c9c392872906c20d541af8c5315c6272c37a815905f606043fa8c311042230c38d52cba3ae0e2496352c984220f1a963c6e90dbe1c94594833904120cfa962c6d70dd21c941b982e105b62ca4571834306094b0e393872919ea041c0ae8158a58300b467a52bf85360a3400452bda42a32f295dd1d70dd21b7c394829f00120a6c8f983a9067648540ff925ea5731c9414d84c3256f1aa434852b58f1e231c3b552b38dea0b6c1b987fd11ae22dc38c52b19a7618dc6a5513fa27e31c2957c29f00124ab614d92ab8e4a133494d52a98e4a4a6a953c0dd254b130c05e52a3899e168a950c29f00120a6c3928729075207cc94fc4cd0d294a760669260a5371a5430b8690a5330c940935297826e0edc94ac0d503151d3616d874ca52702d48fe87d0a4ff23143e7525fa4be49fc65c52918e4e1c94947d1751b79485e14987290e4a090c1238249032a485a945c3ab05614a1e45a87c6a50b344c6748c7d24fb04ac08a5271818e030c6315227a44e35ca92fc251049a357a8e7c8b50ed94726028927ca3371c9c39284b923910ab6027928e80131fa4393872500124724393872522ea0ab23aac0cb01690ab615680091be50ab610a82ac8e9b0bec8cd83728e93235c3fe42ad80a21d3400482ad015a1d5413d87270e4a087c8ba8d231ae6324c0cb80c7005e489c8e782af0ce6079c3e187490ed20154923c12f1c59473e02887290fc21d243e181e50616473a913c249049647546de521387ae12b2658c0c7018648ac9228c628ea302ec23f474d80120ab439387250e9a45d4691474d8fd21b7c3928727015a1d5400487290ea20e8c18586e9055a0cec658804f22ea01b413d8d970336275c3e2874d0fa208a412582151ae532c644a8cb09ab70a4c1d24cb1a4be36f23a8c009076e22546f9400980120edc3a88d5b244e066c056863700a201bc3aa827b0e521c941d1830b13ae1f143a687d104520a8c5c64751815a489c31b92470012356c25c806f0eaa09ec3a8816b2426092c12682151a6a485465852138336014439482290f9e1f443a4874d0fc21f1490982aaa4870d3c1d147518336014413d87290e4a485c05a824b0f0a1d443e38ba913ae17dc185831107460d841aa8ae318a61bec17d91a90e31489e0568755055a01bc25c8d5b0012491c938928b250a4754921805104f61ca41db83a30616489c90a8cb904a24a1a913c06f244e4a3e05a8785251b1d443ce811ca517475405f80cb018e030c6df8c7d19720edc09b803f00ce026c944c4ef03254a168ea9289250a489a944d217032e4a1e10a8d5ea50b475467491f702ba014413d87290e4a0edc90a83a319720c2c019807b0eea1ddc3a4874d0f861f8c0f482af0ce629fa938c0090e5e49c4941c21504d549c615687e924bd491e00480ad055a1d543f4924724be344a923c72f0e4a088c31b82151a1e09ac938475d8fa248dc1574009855a346c3f482ad244602ec39486df0dd20cec1d1800902d605cc3938d41248e37fa004c7e9055a488c14987290dbe1ba419d83a3075602b425c87550e4e1b9c6d78009198248546a0875d250344d42a6475d815a1fa41569223052636bc31b8d5b097201bc3aa827b0e5e1cb435f8df701961a643ae527f849632c26adc7e91ab6363a93ec02d00a9491e92391f69ab702b43f48755055a497c6c286370e5e1c9410a826b1ab649c61258a7ea4bf0a4c9115229843e31e2911c7290dd21b7c8f9833b07510ab63f49229055947268ba8d969afb231c3bb491fa3920aba44ac7250e4e45d2156c0ad0fd20ab46be87550e4e1c948ba9223049635cc10a8df28ebb066c02887290e4e1c9460e8b5f24f605043a480b50fc21e14158875107561f1c1d1867d8616275a156cd7d23ae48b433e85f30eaa) (q (ReplayFast.packedGroup 6 0x2d943e9880b044e0a941ca5371a5560a6c9ae92ab053209cc2b7857102de1ac403587270e4a4dc48ba9372a6ef210c26f5373809a31747148d97019212cc0cd80b523b21e0c3c288c7116a1f443e3822d03ca171499a5371a5560a542b89290a53f037405e51f38e5e1c943948243048e02f40d193728d63050494f91f305361ac470b51f38d62385c8f98dfea6b71a5c15852b789861c9495b529fa6b64a7c14d935ca53f4a7c26492a8a53f4d6c2b88e0d053647cc6f946b180d61cbc392872906da3714970829504864dc41238da31c5e06540d18283253e1ac471b529f809a1c9406484b123b217cc94f537589f202f29b7c0cf01794d6e2b8814100d61cbc392872906da4d6c97082950486091c0ca81a326e24dbc358c4bf0d2202f4358937381a609c29b8c7290e4a0a5412380250e4e132423f536f809a1c947148d97099a032425982830d2a4db62f991d8a5a30134017819925a208b29b5cd1d1a464da618b9352a6cf1e2c05a536586da1c94394863716c54d8e69685711a454d8669884b91a454d7e9af827f05024d3c70c535fa5c236cc9a79314a6b34c549ac51bf8e4e1c948df535d8e4e1c9470b91750ae238329add2910ae237129accdb3050238629abc0b50f0223143b48058a6ab07849588d56a6a718dc232531584fe4c529a8d1cf10894d3e3929312862f09fc1b68015002e052c22e822c861f0c5c1879126a69b1e0405a534ba63209e46d95349a38e02d29a3c7270e4a12dc92051c7a38e0ac29a2c7270e4a12dc9a1d1751c194d069a08285050e36429a0cda70506386299fd1751c5d4cf63b488cca67715c42cc53398c6e308299bc7270e4a1ca41b68b55072e2d8c2b8856f0c6a365c62e9335862a0c3489353338c6e2d428ecd1d903cd4cc63388008919b10cc21a80589157233445586d2a65f1f2c43687a102394cb610d8dfea5ab22d496a532b8dbe1b9c2a653118e4e1ca4988838b16a94ca63938b7ea63f013498f532786da0e4a8e2d1cf0fc901768e2805ca64b1da44628799022d4c8e21d8e14a643013402e531f805e015298ecdc725e63602947c7270e4a01b4037928ea637013490f531984fe09d46e651f5809a47d298bc02d19c94c561438dc6a627180434a51ed809a48fc43687cb03ca004c00291eca47f01343b887a1247d470625d91c0983330640f453118e4e2c62987c899101947d68fa8780a61b37341898d16a6171ca414683a8a3fb006405a91fd0e954c263c48227260f21b43eb5305a60a355a979c1a325e54c161b68dc6901f05b4035880ea60722d44155301834609b297fc7250e52097412152fd851e1aac348480f8726050c407886d0f594bee93380b4a5f31e0c05a51ff86da02d48ff8142a5ef36ac1b68dcca5eb20641d952f38e4a1ca412d8244a5e30134060807b00ae4bbe8e78778a5db03a408a52eb86da089a974c729051a0e92973c06d044d4b96098812f19b94b8e1448246a5c31c9439489aa8fff23343ff52df91321f5296ec84710261dfa96dc22925b301ec96bc7d710da1df2131c0d104c64962508d1fb1a79206645d8818935706a4148824692db253c4b68abf01fe279a4a7c94f01fa040c508494f935604144a752d18fae006495ec86d0ead1c6638c88cb8e5622e446688caa54322643c3484d8d621a42284c5090b551d3637d874c8ffb21343fe48bb917a22ea6a3c7890169212e6a191d71a3920e68eb8d40871b233442542e385b60bf20f0c2e31a8e20e41c681e0a49b185c34a5219843e32221c6c38d23ae34740278dcd0e4e1c94394815b02b24854010802302ba330c67a8069018600cc03d87770eea231c46287830fc61f3c90c8247017609cc14a847f055e386470686990972384405a913502e6385a90cccc300d237346d982750452066c0cc8d911ad607ec6f4438da3ae1cb4397924d24324b441c683c7242a4a0e10a8270a4331ba436f872f067e0ce40f8921903f609ac968524d8dd21b7c39792d124b60cfc19c81f124324a820f0c8391a860784926925b87564af48a3516f8f9e45bc155524d8e5a351c41c8d4303c20e341e3835f06aa1b5c39286e715c6272c92d8cde871b1c94394838c83c307846a38d3d1072350c13c82e30dd21b7c18581f11a720cdc1a1834f249a088c62c9283228d2d7e34c8b5ea5071b5c39286e715c6272c16d83750ffa235c3f682fd24b7040c29d8c0aa49b014469d922d23a3066c92689d683c3351c17191d103c234e28e8d2190e5e4b4413581fb1a810e3695e8b3483c3351c41c872d03c20e341e3834906be1c945948d471072350c171872f0e4a1ca41898a7f1a16049c010824725050e368a3883925ae34e46a38d3d1a860b8c37486df257a0cdc1a7838d017e031c065818b032631c46a784eb24b50e3695e830b00a209e439292d9071a47443e587c310da23143c487e1055e1a5c96d893b01694b6e39284af017a1a4406e8d57096a353a8e8c0510e4a1ca48e852d980a21c9439482ab0fca22d43e391d193ae07948e88d3aa5af34e46a186e90dbe1c943948d0b067e0c4c95e8aec9073351c41c92af1a794b563e381e4a54307ec1354839a57e1ba436f91d7107247cc19d92a11b95351e1718d46a5970ed46a04d479a8e4afc392872914fe0b041d24d47a28e1ba436f8d471a864b4416092bd04364b2a969c21b066d) (ReplayFast.packedGroup 6 0x46d6265830e8ae70c3c3938573017e031c06080c9248e46d41b684cb26fe225489a9276a71b0c4c31b8aeca4ef132c1c4858d0dd21b7c39287291c5249dc9c48d9b067e0c4c3198aed0c6e38ea9bfc28b0179491e39391351bb546d639391351c6b33342fb8dbe8ae71c9c39291750ae5386639284b526fe46fa62ec43909b92d16393872508fe0f5c23d872f0516317470c80bc8ae715cc0b6830f0e4e2d142578e350a8e348c716812f248e4e2c71884b52369491e691827f25fe365a71ac30f0ae62d1439384af06da12e4258845b1c6a4e2c8f04e358e4e12bc2d183890b1a1c9c37486df0e4a1ca42a3833f24b62cd40c3913512fa4e240978e34968b15cc13f816d061e01ac02680b50f0a22d43ce8b4526ca151c69180e9248e045a5a2c57304fe01ac0b6804d016a1e1445a879d061e132c9c0938b1b3e2d1418a85471a454e2e392937ea70301349c080e9022e04bc7214b458e4e0c3c26585a30b4a15cc13f806b02da013405a8785116a1e743c188c70fa21e04462884306da163439287291b3e066c1168457062a4e049c3868b0d2e453c9c484f516894e2693b8d26a70f01349b653818a8e34c218ac16d00d60c529b8c04d000e016299ac4c1099e38ea2b9c7270e4a45d41878727270215cc25a84b9236b44d47144573a7020a1c0b6830f00d6013405a8785116a1e742b992e118af151c68980e9022e04bc6e14573a7020a1c035816d009a02d43c288b50f3a0c3c62f93871b3e15cc2a383151a4515ce187816d050e01ac02680b50f0a22d43ce8d9f0ae6315a6cfc04d0a8e34440748117025e367a62bc287009a02d43c288b50f8e1e743c088c50fc20e2437486df0e4a1ca42a3833f261a46d4122824905560abc92d867323b207a40ce831318ae4dc28dac785116a1f1c3c088c50ed2013401281950346079c0f285f3062646d4687843526694c36026930d1bbe345c097811aa70f0c3c144938589964e0e06d80bc98bf0a1c035816d1b0a151c62f5381861e4dec3938e31270212c48f053819b8e4b846d38389268205b40358547062a34c298ec785116a1f1c3c088c50ed2371c9708da707124d0402687250e524c741448197263e091c0f2812900420c2c18981271a614dee39284cf26f64dfe14c9312a6f7133c0b686b125fa151c4068d8526bb370c689932d825e4bfe18991eca5fb09e41418d88a28f133c0b6806b0a8e20346c28c5f862a344a406c725052a4a6a358c4cf0c671c9497e431581d20c4c156430f8e4e1c948ba830f062a031c9968de28bef0a2497f4315861e38bc18a8e170d620c3c0048729051a4dfc1d243158d620c3c722831525c24d946e24315861e368c3588e45097201ac0b6804d050e02d43c38899101a15cc62f85f7072e451c18a830d0c66449a2fbc06b02da0a1c1b585f726e14cd601780589c3303442564c5d897a2d9606f80bc815b02b470c430f8e4a1c9c8ba830e901700ac03f430f8ae24cd49ae857116ca36f499a8273016e1ac47188c5d0ade47040b7806b009a1c94394836d16c618d4405828b1bae031c05a8787113220344348397072a0eac6f9830f26c604d40c992d58b4a165a405c57116ca36f41b6933504e605bc3948d970336202c18993631be604d44c08e2d026233ea405c04d072e4b544054b65a66a09cc05b86b10ae247040b7806b009a0a4c97082891c1a365c6eb80c7016a1e0c3c388c711321e9c4068b65072e0e54185831307564d8c6f981350316049c0ae80e102852d9635891c100d605bc99a8273009a15c41448dd7018e02d43c088c50ed24b846cb82931c1a2d9462e856f06d64dc42f991391c3600c402c843b1c594dc605a8785116a1f1c8ec81e9033e4cde18a9126a66b2d9494f84bf16cb1ac42b8856f238205bc035804d1c52032499a8273016a1e1c44c880d16ca36f499b935da57e383299bc5711c5238c4396872f0e520db499b828b26b94cde2b893371c612d968e0806b02de38a4064804d04e602d43c4886d113638c462e872d0e5e1ca414992e1051238346cb86bf1bae1a645b2867b06d617de2fb85f5224d4d7635f8dd70d322d9299ec04d0e4a1ca497082471b2e00940ca81a3050a35cc05a802f0f02476446285f326794cd62b88e2901921ac471891c102de01ac0268729266a36f414080b50f0a1e1c45a88990f8e20349b8935d07520c2c9bd8d97064637ca9bdc04d13ad4dc62b88e311c521cb4397836d266e4dc410286bea6e31ca45b28699040a375a99bc16f05024cda99ac6b10ae238c48e0816f00d60134392872925c2091c6cb8021032a068c1428d73016a00bc3c08785118a22d43b487c700aa0794094830b024e0ea49b183131c191ac6393872522ea1ac2955d1cf0fa51ac69b886b100d638bc955933504e60a3c14c829b052a378c6d18e171b8a031c0cd816d26f6116c8a3537b89860134392937b23b14cd695b92aba6e238bc2b98c5f0d6201ac0268e37019212c4955827305320a6c14a8da31c2e37140cd816d016a1e0c3c288c7116a1f443e3822d13ae18e499a5171856245c44eb537f876a37fa9bec24924c94dc6955829b26e24d729bdc5f326e71aa43455371a6e24aac2b8816f0d6201ac393872522ea4dca9bcc0c7018232f29b9c29505320a3c13980bb009a36f46eb8d970d52066c39287290d1617cc0f387c7116a)))) (q (q (ReplayFast.packedGroup 6 0x1da409d87270e520c5a9a7cd1d1ad615cc26884290e5a1cbc35f805d273e35ac2b984d108521cb439786bf00ba1c9c9a78d6b268201ac02680b50f0223143b48573237e369c8cd8059087a390a8cdc06b009a02d43c188c7106a1e9c02e8029000e000c002802b08be05145a98cd709020574124809e9b6f1c9c39280ad1b661a648ba938096a701ac02680b50f0a22d43e3805d239607941859310862f46fc6e39305062e466c5a984d708bd15ce26884290e5a1cbc6b586bf00ba01ac02687270e4a37346f3937102da45d414392e11bae02d46c48785116a1e749868de31b6e15ca986c547261915ce0b6806b009a0a1c05a878910da226c3c3889910d21e0c46388350f0223143b4805d0b2a19ec26d84d90ae536de6108673184535ae9568d6b099a4e2a6b5cd6b1a3b05b40b58e150a8e34726b5d2f7099a0174035804d0e4e1c946db8d9122ea203413b8e0d1b6602d40cd8783270e231c34a868b0f4e20d405b8697123e0924126824b198635ac022809b012e12040ae8463044a051a6dbc05d0e4e1ca494d92f704f2133440693850bfe10d421c843307aa36da97bc42900ba1c9c39484cd101a4bda9cfc0ad27331a6499c538580d6013405a8785116a1f1c3c188c70f4e1e0446287e10ed201743928d851b664e7402c85f300060014345814b03ca1a5c1c582b0a703383431b8c1ca3370174035804d23354dc6393872925ef4bdc5aa534f8d32308a99cc72718452d969b68dcc968b02ec3928729048e090c0ca8249241d10a621492e105164ce42579371269e4e0405684b916ca2d129c0d1c100ba4e149994b45968a38a29b8c4af096a12c49c591bea6d74dac62f936d8e4e1ca494d536b897e36fa9b0c4cf098638da62bc04d18ad4cce39387250e523714722917506da4ccc7175339a67210a499ec28b27054ce68fd93390996385299cc42925c2133402e87270e4a4cf46d980ad22ea4ce4706533d88524b84266935900d6013405a8787113221a402e87270e52166494d84cb1b89466e0a5800300b138560b6816f1c2d10a68fd84289aef001402a4c19983202d23ddc27d13ad10a621487bb1c22037c02e87270e4a35dc42680ad22ea383405e828927312136392828f109935de21487bb18bf12fc70847bb8852017439386e90dbe1c943dd84af18be18cc8ba8547067e4d846bb919b1b870c4c58c4d778e4e478262fc7270e4a317c8e08e4509724cfa62fc4af0c651eee0b6806b009a1eec2658633268202d43c288b50f3a367c3dd8429099618cc9a087270b1a0c5489a93888f7705b4035804d08521eec3199341016a1e1c44c886900ba1c9c394929b18be38dc6e280df2661317e0b6805d0b311eee0b6842900ba01ac02687270e4a1ca405d84cd268202d43c088c50eea1da43dd84bf16aa0db46df8e3525e6091c121802b1aee0654124931f037a01ec07e8cfe8853370c62f842900d60134265863326823852966c8c71069317e62f8dc3895e12d42588633237d317e0b6842900ba01ac02687270e4a370c3199341016a1e0c3c288c7116a1e9c3e888350f3a4e046cf91750a8e0c549b592cd18bd4cc614480bc9b87132c2144573a6e2117a214c05d00d60134393872508524c742b98e171b2205bc8ba8e0d0c664d0405680b50f021e0c46288c70ed220d499883c9002e4dc421a8dc2a63b1c9c39284b309624cfa2b9c42900ba1c9c3948633268215cc5aa836d1b0a4b3614493828ae71c94393917500d605b402680b500ba1ca42b9931d25361e1c44c88690f06231c41a816d00ba01ac966531d886a01ac0b6804d0792005c6e1d36d086515ce393805d0e5215cc6e1929b86da2d526e1c7250e4e45d43c3889910d21e0c463883502da0174035931d253616542d38dc305124cf49cd845f09b2308a9cec04d016a1e04462876900b200148ec539b8e4a1ca412182cb859602f29c7c0db031910a602e806b009a1c9c39280bb095e10a470b816f22ea13347069341015a02d43c08783118a231c3ba88352662001c9c79399a67236ca9c7c7250e5217dc1218cc30492121403f5331a6a6117c6d984850bee330a966c4d10e4e1cbc94d859509aa117c5e892910bee12a294dce2f1b8a117c2fb848519a510a6026805d099a12bc035816d268202d43c3889910d210a421e816d095e166471f52478b32368a214c7250e4e01742b9924718422eb42148c1b0ce618ac61152478f06231c41a87a702da12bc05c805d00d646fc98e845f06da12042418485028e389c66b815d236b011c04c45738f0223143b49370861f330c2fb8db280bb0c3c2b9805d018e03249c991fb248d017639291b5259a017494d829726261fa2966d39b259a4cc402ec05d061e15cc9c752cda73619c42b987270e4a4e648ba92cca73746d42b980ad272e4a6a9afc72722694a6e1878573272601768da857300ba4e2c05684b526be1fa46e6827b25354d7e02e828b23f615cc8da805d271602b425a935f253501762b9805d015a12d49cc91fb00114e669a0929b861e15cc035804d1c2b151c68e8e1501d205ac09791ee80bb46d4392805d04e64a6a02ec573236a1c9c392939700ba45d42588e0ca72f1c949cac29b25350176187857300d601342a38d1d1c2a05ac097843d00b94e4e39391351c214e4619883a8a71f1c9c89a91fb1c2149de393872508fd) (q (ReplayFast.packedGroup 6 0x45d402984bf085138d625f8d4e9a6b02ec02e81e10e4e1c9439484c1266a131c6a78e2902b618dc01082471b7d32b6102805d0996051c5be9341019202ec39387250e5232b48eb815b00420384123917500a712bc02e81e1009a014c03680b50f0a22d43ce85730c6e365c6918c1d19f515ce0268d311a1230746d34053895e02ec02680530ae63614689806f062602d49189284995b032425780bb00ba078402687270e4a1ca46ab91752562352c97985f7048601bc69a8cad049202d4017848524ce01fa708c1711a62348c696c6371a253076189927c96fb0a3c26693828c6713343194b6585063612535c02d109b04ac02a48358986213218bc05d0e4e1c943948d43062e36ca2b9c05d0e4e1c943948d4b1b7a0c5e929815a828f05c40ba8d2d23ae355202ec317017e031c064805d028e376c004830f85364a920a3d1fb00bb0c5c063805d061e2d94187805d062e031c06080c9028e15cc05f87270e4a20d466180ad248a383431b84bf017a0ad415e82bb14d630745be88a78762207c41088a722253736453897b9042207c1d9483580ba4db4187c05d062e031c06080c90ae61c9c1878835227237442229251175920d63938317018e0c3c064805d018215cc9bc84bf017e111430b8503175a127c6ef843b1ba10c3e18b80c1061e081418b805d017e1ba436f8835017a0aec9698c56906b017418b80c70182032425f85738e4e1ca46ed8e11253638d20a3c3170192031c02e87270e5a1ca42b984c3109a20d46e6836d028e315c1e3835f12f6377c0988cec828f15cc261884d062e032406388351b9a0db402e80bf017a0a646c480a5014e01ac02686e90dbe0c2c19f833713ae0d2409a81470f9515ce18b84298192031c6ed821b1bed0c5e21483170ae600225a9c04d22e115ce2b983170e4a12bc9ca43178ae60c5c5a993451c85466e0ae818a96a74bdc5a9414790da062c3d6815d028d390e9c98e169c4f09345214c57a6224ca25a9c5730e4e2d4c8e08c571b6e12e489a87270e4a4cfa6dbc72723a5317e1a7833698af15cc18b87270e4a38ec25c91751c512d4e2b98b531b664a4425b937b1b892d4e257880c906b376c6d5829523e515ce21488350ae600225a2c04d168915ce41a8573062e1c94394829b07522d4c13a8c5718be130c34a81f30e4a20d414d83170e520ea42b98b5304ea315c62f84c30d221a5c1d283ab00d601349af8da302de4d2262fc30b00d6366c1988d2701d205ac1564c578ae62d4c13a88350e520a6c1d4830b074a0eac18b806b009a1c944eb87cb0f8621b446287890fc202d4158816f0d2e4d843484b53906a0a6c2b9831725721ca41d4830b074a0eac02687251b7e4b848ea82471b3609240ca8277241d20d62b9831708520174035804d0e4e1c949258b5325c24d2c05a8783118e1e9c3e8883518be315c9b68e11015a45d4706863726a6118c00a801709020514114815d049209346618d9f81a6027262bcc5f062e492c035804d0ae610a45a992e1269602d43c3889910d21e1445a879d1b66017462b85992665317e18b924b00d601342b9842916a64b849a580b50f06231c3d387250532367c6db8c5f1c2136de14c831700ba01ac1b6814b01ca4adc67f4d9f85324b843928dbf18bf130c9894b53862e492c02e806b009a1c9c3928db7268202d43c18785118e22d441a87c716a64bdc7088d91015a45d47068ba926a617cc1e591391c0d2d4e18b924b00d601346db9341016a1e0446287690ae610a402e87270e4a2d4c7088c5f1b2236cc8ba91f31c1a02dc6cf91391c0e00c499180589b3f02d43c188c7106a1c9439485f323b211140ca8017048a117c1248481123e1a5c2814b53862e492c035804d1b6e4d0405a8787113221a43c288b50f3a01745a98d9f248d2d4e18b924b00d601346db93410ae610a402e87270e4a1ca4939930d16a6479c05d85f31c4e30843398c23123e18ac1248433004a0912713c57300d6013405a8781118a1da48df919b22720164713843b1c854c366db83170852017414e936b253d49ce393872d0e5e1c946df86bf1c76479c9399338a3cf02d43c088c50fc21c943948c1923b20c2c0ca9311048a09241554b538ae61c94394824716a6090a6dbc317249610a40358725099a36dc98c91e725ee36440cd938726e54bde02e936ca3cf0c5c925806b009a10a46db9319016a1e1445a87c70f0223143f084cd0ae601743928d9b1c22066c4eb938706161a2c988935a9b6f13346db880d1b6536de6db8317249613342b98279101a4a446c29385086a1aa4035804d016a1e0c4638835099a017439286910d1602dc9c38503002e479a925c16d272638526dbc573062e1c943948d9b1b7e38441418295048e090c0b68b53832a09245a94573885215cc0048573062e10a495c8dda8ae710a402e806b009a37340b692f71bce0a1c05a87830f0a1e1c46388b511321e9c3e888350f3a21a42b98db725c24da46d54db79b9a05b402e8d89261a16646f1431780ba1c9c37486df0e4a1ca418b84af096a12c498e91bf1c324e5c8ba85471c1a365c9bd833f1a4635ae1b6831315d515ce393872524950c5e2148d6b00121344214872d0e5e35ac35f805d0ae64e646b5934f25c24d64035804d00ba1344214872d0e5e1afc2b98db702da02d43c188c7106a1f443d38781118a) (ReplayFast.packedGroup 6 0x368a039c36d0e4e1c9439488ff15d62bb422d86390c6e11740748da703360c5408e879f0f3a226445a87530faa1ea400c8227028600a4039824902ba025c66b4b4580a61c943948c7918da4e346504a6b8c664d542b9831700a631f46d98d851a2601440748313023a1e7c44c87c9041e357c508c19703c920e637486df067e014c393872918f231b4644913f1ad515ce2b9863310724d5244ac2bb0179212e15e80bc907308743f4c0530e4e1c943948c89192632841b6863716a2151c89f47858ae2014c39387292536322233ec787113221a433e85471b8919f66de8dc709724cec69d457380a631f410c8dae862f0c5c13f827d1b210c5e5b28db2815f0874644405d844e004c0cd814b1b2e15c46d1405380a647ec057805d0ae6014a057c053255e017402988390fd202bc14b91f70e520e941d4817d017a133c198867d1a2e05cc6f140af80a60174394829707520cc4970867d245e3074656405d80a61c9c39287290f0a01748eb815b004611fc05d922280bb1e1418b867d014a02bc029805d0e4e1c943948d391a7a212c69d8293074a0ea412383ab061600945a2847e90970c5c02e8d3d1a721e1402980090cfa029405780530e4a1ca414d84c9074a0ea434883ab06161a5c5a9478590960c5c029878500111e4e44c879290970c5c33e80a5015e014c02e804d0e4a1ca469c8d3d10964754149824704920e941d4819523c9212e02e867d014a02bc02987250e5232b469d829b074a0ea41d5830b16a61a5c26686908ae715cc3f4467d912a014c33e88390fd24ab40294839a3f6014a33ec0530dd21b7c33e883923ae2df4974930b076a0cea41cc0c700a60174508467d80a619f4139883923ae488a41cc72900a609cc1d2805d1a7209dc9658d3c8f0b014c8eb829b244519f6029867d257e475c91180528cfb0c5c02e8d3d1a9634e433e84b7096235549af8d4e8cfb01746a5806f00a6013439480b5242e1e146568d3b116a0a6c3e3867d07510c5e029805d0dd21b7c394828d074a0ea41da88390675014e3938725062e4d0c02e83171096350c67a812b00a62df496081e100de29ac6c892e11b6610a431b80ad16aa4c6c0b98e17183b133c9c54b55895e4e2a535c06f00ba0c5c4258d4319ea04ac8fb815d00a62df496091c90ed6231c3bb8a6b02e6385c9c992151986121403e4a6b80a60c5c02e884b1a861c9c394815b19ea04ac5be91c90ed223143cc80e1009a045a18bc7270e4a45d418b480d8d32137a2b9c4c927150c5e02e81e1062e15cc9708cad23ae384418b857325c232b4393805316fa475c98a804d101a348c67d8dbd005a04ac03691f5016a12bc70c91c11c5244d4717480d862e15cc9708cad0e4e014c5be91d7262a0134037880d016a12dc25c84b123c23912406c05d03c24b8431c804d0f0223143b4880d0c6e29ac674480d8f0223143b4804d14d634222b9c31700a60174393872d0e5e4d0440691d723ee15cc0b881471a2e34c469184cb0b4644d490a817b0d7e349c2548ca91a561a6424292e5133d15ce0298317268220345be91d719fe0c5c9a08053101a475c37486df067e2d542b984b7097212c46db8e3a8ae74b0c03787270e52056c0708b7d23ae013405a87810f0a231445a87690f3a15cc60e8c59262e34444268ce498b301bc02680b50f0a22d43e38781118a1f843ba824900ba078415791cb0ce64c448ec81e908ae00140cb831300fe343c12f8ca8983b013468b8ced183a36225aac7270e52056c07091d722e246fa406c05d1aae34f46a58d3900de12e44068171028e151c685480d818e013405a8781118a1da4063805d19be47240988d528c7334b46984317899a4e2c266805300ba1c9c31c91d723ee05749548295062e02ac0b88175028e345c66e8d13005a485489a8d2b19524e24972824d087a4bc218bc053099a18e48eb8b7d0e4e1ca40ad92a9052a038497e804d101a2d546c28d1119ca365c036812b022e1e643cf88c511321da43c3831701692d56266872700a618e4394815b00461c945aa925d0d152d562668727101a014c31c91d716fa1ca40ad92a9052a038497e804d0be64d745d4806d03361f2c9c3886d0ee21e8418b8d230626047218bc727096244d418b480d80a6133431c91d7265518e697e805d1a7a352c69c80c70c72151c6858d5302e24cb231cc05d101a34ec0cd81e10c7201bc69e80c718b2013439387250e52051c6aa934723b202d49c387850d1622d434b87c7123e275c1128709061a2d542b6912699ff365c6918cfb062604ac8f64b7da42a4de2214d319269636aa18bc4291b36349c67f812b2391014e02e81e10e4e1c945be8053015a0c5c31b9342862f014c18b82891b65014e029933d0e4e1c948ba8b7d2682014c02e81e1009a1c9c3948e3523ae47dc0ad938302ba008c0708289237e474c31b8d971a4633ec0cd8313005a04ac71681190f321e7c46288990f1a1f2408481eb0a5e17cc70d91dd888210ca8e9d1d71b7a344c0b89170a37f01346988dc71b4e05c418991dd0ae545c6393872902b603848eb805d03c2013403784b90c6e36146748d1302560c4c08a879f11321e1c05a80c11c87485465c4e358e4a1ca46568289048634d616180bc995b01749aa4053840a01746568d35028e02ec5be87270e4a1ca49a08e3523ae056c01080e1048e))) (q (ReplayFast.packedGroup 6 0x14c404831700ba01cc029845d0ae6089c2ca8c9d043e37fa2cac4b925fa05b437486df0ae22cfc62b833f026a087c03580530f0e033c0c5819302ba1694633859501ca21bc0a288130f5d1e1e3938923147249c405b80b503261e1c2d2889910d21652113c07300ba15cc18b845d0e4e1c9439486d7044e368c6e28b5506da18dc59a88e4844f01cc2b8936d167e089c6c246d780a631f489f936c88bb4bf40b680531942369c72280d500a247042b88b3f18ae04dc109830b1b02065c0c981e50b4a1f2c436886b0b250c5e03980530e5a0f1c18b821f19250c5e3968073078e0174029845d24521fa40288aeb043e014c89f8349062e04d439389b700a61b5c37487250e521b9c0938021048a319c29d825f17de0c1c0818ace95d712e42fb92fd02da01ac10f8053227e327493880b50f0e226443485988fd3014c10f8ca08cfb3604061825114d517de029821f190111763968073078e014c575822718f236142fb88e508ba4db2113c07300ba2bac59986e90dbe089c19f821f062d089e25c8227019e0174039829d0e4e1c9439480bd0cfa1fa41b6863716aa2cd622e8b508cfb014c63e84bf16a9089e028807315d6017497e816d00d6089c4728cb9018619f405a4b3380a61c9c39787291942371c9828e45042615c41358d811487092c5214aeb80a632046c48dab168e2d52535cda700a2472a524c0510e4a1ca405d9335048609248e14a4580a2079a51cc72f0e4a1ca490282429073165405a92a110d12026649821f1be5017639780730e4a017414a87290486091c0d18271019e1e9e26680bc8f0b04cc30d80668ae7014c2b98c80844f01cc11388e510722d1c53542278e5e09b437486df067e014c3938c7d1b5636146e28d130ae20c4c59f8a390426497a02ec07300a61c9c3978227192636f41b6878500ba133c2d19135195a09ac1098df280bb014c649803f06da365c0288dd725fa05b40358e2f00ba231c3c187a71c522024499c1371be5202606a91e88f4f032c25980b480bb014c64980d500d61e9c3e8805d049249840ae926c8f0b36f46eb872f0e5209b4664824d1491089e0398727044e44d406e8933168e23943c2803f08ba2d1459f445d807e2d1c1b680dd0e4e44d497e816d00d61cbc39485711b46014452288c70f0620245a080b516ca11741518aeb1bfd11761b680dd0e4e44d40b687250e522cd4993845708ba2ccc099928900cd2d9606e872d078e2d1609b91e896831c9c89a8e3f0dae1c9439486e708b611545a0849f1c4614f4682852f1695291603587a70fa22d9402e47858e4e44d40298785193923961b6807325fa05b403587270e5e1c94394826d16fa2d1412680c314862394522857108b6368c05a819b26112df602987270e5244fc7138c62968f0db406e8727226a014c39787290dce32046f18571167e04dc109826b1ac6290c1278cbd007e026c033844d081233b46e88ddf0a5e2d1a499c0dd0e4e44d497e816d00a631f46d58d851b8a014425b8571167e04dc499805318fa04dc39391351b8a03740358cb9018602d43c087830f0e231446388990eea1e9c4348b7d031a16942c94b7d818601ac0ae81450426000c92f807a95d72924520c21304d51e263c380b48ae72bac6f1422780e61c9c3978573044e36141b685f7099e168c3c48cad04d6084c6c747899b1236146cd872f0e5209b42548cb5090a093452045f78bee368a113c0730ae64bf40b6806b0e4e1cbc0288b55099e168c62c8b7d06da066c656824904d632a411382130fae21b43c48df70eab12c43aa4cad807e03543979261013605ec252844f889e019a654c72f04d6084c6e54b7da5fa36ac6df80cb16f9316626787270b4616942c692fd0e5e1c94394826d095231641b68ca91bb633341268a451486115c5204ca9896232b465e80cb062a49d46544cad89620db406a805102da01ac39480c5090a02d418a8a410f02093412788c51a2e358c42181330082137421a806698b34bf46d58cb91b7e030c5bec4b1228d2d5602892fd02da29ac5aa836d033617dc71b84b116f917de535803f01aa1cbc2b88b3f026e084c033826b0bee026a5bec0d500d6378c06580b50f06231c3d387d1044e2d96124926102ba3414072814296ab3714575c571043e2cfa535c7270e5e1ca413684a914d60db45a28aeb1bb638dc126857114852d16397826d0e4e1ca465e8cd30ae2290c92f8213167f1ba436f872d066e0f1c62b4aeb8e4e1ca42428a41167e09342b88de294d71c9c65c8dc51b7e15c42428bd08bef110c2524573a5fa05b4035805318f2325c63e8c8100a2032c258836d033602d43c188c70f4e1f441138249049a092c6318c75008a033c633809701ca05740a1431780a61c9c63c8c6d227e370a039d2c900a602bc03585730e5201cc3928289048609242fb92f302da23fc10e8053062e324a47fc0df0f3f12fc05e431780a6328425c8c7900a20c5a358c133024d18e606f8633898202f22b9c073099a1c94144939b0d210c5e0298c79192e31d46318283006a12140628147a5f601fa039c073028e34749aa4147862e350c3588146862f1ac470a4073a45a014c2b9863326aa29ac05786e90dbe0cfc394836d00e6365c691831315e101ce37486df067e0c5c1b68b4501ae01cc31c93651b4d18e618982191a3511762b893630626) (q (ReplayFast.packedGroup 6 0xeac109835504d22394126824b1e3923961558957145a030c07e8efc905704cc093801b01c2066c13c882b02ba1e0410f90268f0301b40b6836d0f02050a415c0d522aa453493080990e8619b452083c687fb09e482d900d02da0db41fe47e9a46e1f421fec06d0266049c010801b01c203bc7c083fd1e42030c126803302be4b6411543fd826603540338d9507fa45548a6926101321eae3a1911c87fb10d406a806d1b2a05740a187a90f5622d444c882b0faa08b41158017000a0664124903d0136084c240830503be177420583fd20fd0fa61f487e9101121ae82582132191202610f90c88fd320248109061211e3f74035816d06da03a4028828303360c4c3f4483b8756062a404c2790f3a202480c8fd302da0c4c41d9092909b19b4252483b81d2014499780510426284481f480984f220247da8313033601b402889d70f8e22d43e98229049620d67fe8213204d20260cd806d04f20db411687d3116a1f1c028827913ae087c10347cb82da014418992ec8f3b087c83643e987d241e4858902b1da23fac3ce812f21e11e767cf878781d205ac3bbc0c700a24c948e4445d80d61e1a1f4c3e908ba418482d8ea7201a3f1c036836d02da03a43bb814302ba013413c80cf0f321f4c45a879d10111e66036822d04560664124925920791dde063836d00da09e43d487ab116a22643b687d5045a0014026884d1f01134e3e5816d018e01341b6827925da1e644628769009a01b491f886d0fae35dc116445d850611741898fb51fba39f47e9806b06da066c11687d3116a1db40638f5f1fe604c48e4445d8506134c74890211f6a031c0b891ed02563dca1f4c3e90eee1174830905b1d4e40347e38f2104f201b41b6816d01d2093411587d3116a1e740268809822e1f2e097908888bb0c4c22e8fb48eef0fa43e583e900d605b4269906120b63a9c7e38f2104f20db402680e9049a1ddc11544d382da01ac028828309a6423c7ee836d033603a43f4c22d0eef4a343e944d38506014403584d306da066c11687d3116a1f1c4eb44d3850605b43bb8fd287d341e4858902b21363b447f58f4100a209dc035819b018e05ac074802b049a08a493787d30fa21f5c2f988b5118e21b43a7876d0f061f8c3be801900b202d4157807f07d2134c873913921dd1f2e80690211e2e4064028828300d209348e8478782961e062b9822c8eef3ac406391ed025e428236fc5a30a3a16222cac66104d915ce96f87aa88bb05b4035805105060c4c7ee8e7d1fa63c34063836d033600ac126822d0fa61f443eb88b5118e21b43b687830fc61df402c80b5055e01fc21a84af0d2e134c2408ff1085303742814207a0da0c4c7f24203902620ea0fed1fb00b9078627884a4828f1dd4057c8c50f4901761038df300ba081c6f4405d80ba4854037813b0dd21b7c8eb82070672078439680af078e080c62b845b08ae117497084291a36013c0b8857303fa497c6b38cf1198200e406181468ae702bc1038dca88bb017409d86e90dbe475c103833903c21cb405783c70e4e485439786e708ba15cc94084a8840f02bc02e91d700a616546498e0d1bae348c103821325fa013c6cb8d730626065c0f287cb10da1df490a91f7199205743aac0690186094401a807a8b2b087c2ca467d80324af43e5459580a63224101c06f23ee057490a91d700a61c9c6408c6d24e2318c6338279009e05c4019820300f61ddc46387830eaa02d464b84b7226a3272101c053049209349618c7c815f014c057820104063212057c05d23ae014c37486df067e02bc8eb813b03c24854393872902b6008433e8595043a17da2cac3c10432165233ec7250e524b8a2b9c57318ad117622e8d1a8bef014c642459598ae014c3978c79192631b463e831308ae18dc5858ca1106a12a22b9c457161511761898d8e80bb014c02e845d18e2081c6a0445d80ba014c2b9805d041617dc1b6859500ba4b84029845d0cfa1e040fd8c848f03014c64087270e5e1ca463a826b14851b5e19481268cfb014c60e913e88bb014c6408c930e4e1cb43978ca10dae44d435f845c8bef0174970921c8b2b01741018053040232122b9cc89040e37a2226c11f01ed0c5e949822c80bb01746a08053043e31c2113c0430899017602e8de900e7014c90c405d80d601cc029872702da4bf402e8227226a0c5c6498d971bae38c47148051096a032c34c80b50f0223143f088430b2a24cc06a818b032649542d285728b2b4a2c6eb431780ba01cc396872f0e4e089c89a86bf25fa05b403586e90dbe0c5c2ca85f70cfa0cdc59f878724b6363c6fb845700a2032c34c87550f022314421914f0b4a1e2e26585a28f0f2e3c34c8df68cfb01cc02e82270e4e44d418b85950bee12e4396872f0d7e4bf40b6806b00a619f463c92791b36035409b86990316064c92a85a500ce10d4271884710261e2c49e87548cfb01cc02e8727044e44d4396872f0d7e16542fb821f0e4e44d402986e90dbe325c34c8547067e31b41898b2c8bef17dc6e545958fd2380a2b9c067086a138a18bc72d0e4e44d497e816d00d60eac1e38317097217dc10f805318f248ac64b8051016a1a648e3445d80a61c943948c7d192e0db431b8b5e862f0eac393913500a632846f38da71c76035410984b10196360433e8a6b19ae092412592611b8e060452485a2844f) (ReplayFast.packedGroup 6 0x476246ac0511831234e38392b28a27144428948d180da4b42463c27716a523168ac854c8f0309fc3c048bd80da4baa45ac0c918b9166625d8598862b0a0c18a48b380d24bc2456c72922f5202e034880a914b09f4937489da44e017202cc04d00b10156026805480b7013402d4057809a015a2f2c6f70bc9050e035814283cb01440f2407f80d201fa041c069010508a60368228828b01ac0a2414b80d6052a03dc06900f51186037846083d701440f541e980a207a208ec04f0239045e02781168233013c08c411b809e046a08ac04f0229117e037845e88c701bc231407d80d201f2040c0690101226e26c848a85ff1bec17f42fd8df60bf2180c6fb060114de37c85368a6b1be429a45338df214ca116c06d0459119603784648e3b1bd438e45318df214c2115c06d0455052603581488bcf1bdc2f345e18dee17822f1c6f70bc5226609a86d6912722f4456487d917a21f23a7c8b50e9d215e45a88568f7f22d43df4791916a1e4243bc8c526991d1e4628746906723144494821918a20ca40fc821103d201641088048feb20843fa47df90421f7a3dcc8210f711d6e43b875a90eb21dc43a486390ee218a428c87710a1210643b88408f6f21dc3db43d3914a0f4a447c8a5111d221e4528886907f229441f487f914a21fa411c8d71045222646b88889027204c44e486f902621ba42dc81310b5211e40988469063204c418486d90da226a3e0c86d0f8121a644c886890b3226442c474b918e1d2a414c8c710511ef646387bc8e57235439548b191a61caa457c8d10e551b4e45986d2915322c43694825915e1b4a411c8a90da50f4e41183d28eb720941e940198eb600623abc75700311d4e3a980188e9f1d3c00c474b8e9600623a3c74700311eee02887ba927b03a4027920a85c71bec17140d981b244c2466c0dd22950c1e38183068ca71c9432943818e520e0229dc7010a75161639385848caf1c9432b45878e4e161a2c4c7270b11160e39385828be31bfc2f8453f8e0214fa29ec7010a79195639286548cb31c9432c46518e4a1942182c70306090c26381830886071c0c18147238dfa1c8a1c3c729070d0e0e394838286ff1ca41bf458b8e4e162a0fec45303f91f9638191608faf014c64d47d180a6324a3e7c05319191f1e0298c808f87014c63e47a580a631e23c7c05318cd0ff60298c7087d3014c64440b587d202d41fe90788f0745bc11443fda136066c815806b216209dc7cf83fd1e82030c126803302be4b6a1fec3fd026a43221fecf9f20562024768802d2162031c072909b033601ac13b80511c16049c010801b01e203bc3d5815d0b120ff4058816f21e6152487886f1026247243b4876b118a231c3e7927b0f1e08a44d981070492092c2e582f703be412a1fec3fd0edb04c487843fd805a031c072819b00d609dc0288e0923921da446287470f4a1f0c00c8143028a2ea44eb85c70a220dbc3849126816b0fa41fe87e5016a4084830908f1e6201ac0b6828306da066c11687d710da1eb449e90a903cf04d409340b5816a4064795905b1d623e140f3836b832e40fc10a909283cf2ccc0af80c700a205b4035802d01ca09e48e48769118a1d1c3d287c30032050c0a2851106d6079a05ac27900da02d47b9900d1d223c5c01680510336031c12682290fa61f4445a88c70eda1f1c3f18a4313ae0aac0948391024e008c51640b580da09e40b6836d129e066c11687d3116a02d40938129026a29aa05ac27900da0db40cd822d0fa2231c3c187d3116a1f1c3b6805102da008c070878112ae031c05a8ba9095e17cc59a802d11992cd62f984af1dfa00ac46649579cce057c729494f80da3c847c0824d01ca057c115857302851f961f487e5204241848478283033642a409a8127003603840778387129d1f961fe83e912ae40643f28eb095d7175c01347e58fca04d484947e59b76416c093801b01c21eac7c2815d0fca2bac599c13121412bae063816d00d647243b488c50f4a050c1c589768fcb049c7c2815d01c201c48508131005a031c0b6806b1b7209e48e487690ed61db446288c7116a1d1c3d287c30f1e1f940a181450212041c155836b0a1a079c0cb8c5b04ae29063f987db914a1f6a0f3c0511b7200640f281e70b8e4cda4abc06d04f20ff41f4895703362904094813514d622d43e9822d06da409a535c76d1d8e29267ca8a43818e4722520c19b04f2049c00d802301c203bc1c3894f1ee6290c5209026948705d42a3903294833a4401680c7033601b413c8a2d0452092c10a8ffc947312848a04a2d80a201b43e987d1116a231c3b687c70f0601645d480b5086a17cc2578432929f033c1b6878102ba026404b818d031619b43a187370e061c0436c8cf90cae253c54b495787fa0fa4753900d12ae284609a906c92af049c4ab8f80905700b4063804d00da0eac415818a92af00b4070801b06da05b4063804d1b2a01b43d5882b82ba050c3d488b50eda015409890888f57033c04c8097031a1eac0c543fd87fa20aa49ec06b01c2050c0af8f8c9057087c85443fd87d20ff441588e5843e424a415c19b00da09e406a8133024e038407783871056239478b8f7301860934019893384521f443eb88c710da1f8c3be82ab00f60eac8cd48e58266066c036827906da1e04116815d0fa2455446387e311ca3ce40af8f9491cb))))) (q (q (q (ReplayFast.packedGroup 6 0x10f404d849f1f451e0e4af80cf0336014413a806d03ca24dc38485f316a21da43b5927f0ff608a4116824906de025c0ae8b6501ca00b4083874702121bec96285c70f052d969108b7d1ebd2d460638a432642261c7d2843d22723e8a3d5c95f208a257c09a8f790f0e3ef21f8c3f10f562d424c3c0c7148601540188fa08f5701144af80530336014413a806d1bde37c43d58f9502ba261a5a8c3f1208a257e063827504962d421f8c0cf033609d41db818b02ba0fc44af8769241a49fc0f28c5704592cd61b383a292bf033c063805314864c8467c895f1f4610f47d243f18336014413a806d07e2092c7bc8d6f130f0394521802d0ed21dac906927f0e8e1fec0f28937045a171c08381090e120dbc3f6d2c50f07143c41187ec87e3031c0cd827516a208a47bc87d3239e290a151c79d016a0a8c1f880c31ca6087c79c43f1833601b41c483f11ca6323c4c343f18712087c10b8c6285f303941f842a3854602d417c87831cce3b1c09483b71dba04b44eb8e7c8f07033c094803f00ce032c3c142f9816a0a8c3ce838905f2323c73380e507e22cd474c49d7864a275a59ac2151d8d0fc60cd805104ea01b41258b350072229411487d30f7e4a1c3a781bf037a07942e382d90e120ebc40b887b11560f342f042f9819e04a401f9256854702d417c80c30546394c0618f3902d24a5a151c2f9019602fc3ce80b507e21f446488edb16ca01145bb82490546026c250849f0e6e0efc4af8ec7077e3b5c73381351cfa3b7429f8ba90a5e0c2c5ba89b30ca92dde05a879d07e22d940658edb014a02fc0cd827504521f4c9198ec719221f441db8e6701ca2ddc4afc95f2282064a5b2c19b04ea3a6412582290fa64a1c0f2830b1cce09d474c824b04521f5490d87d30f7e48cc0658edb19221f4405280e500723b1c0de82f716ca2dde09a81171cf92d961db80a5017e062c0c9836502ba18a431681431472140c44ec36701760e821f8c03f019602fc05a8b650492092c15182a70136227410983f0913b22747bc8d7120a6128424f90550e6e414429f83bf0a5e2ddc5ba86ad0ca92d963ce819b04ea08a43e99233014a2d9409981371f2a3f94072811696cb00fc06580bf00ce1e0e10f845121b10be63ce80b505f21e0a4c3c24d130d1e0e0cd82750f06394c1268229260e1df45b24b7d82d603a408b4b659ca6255c5be8e668f070e2463382131e7209340cd806d16ca1e0a633c16907124a5c631c19b16ca01b459a8783049a3c725bec03300f51d7613a875d04510be63ce80b516fa0be47634c5d87aa3166220841e85f3399c0728c8f019e066c028827500da0e241db82f90492092c74c8045012e026c0ae8c59026a05ec73e8edd02d62ea418c83110616317476d84a1093e3b5c29f89b3007614bc32a810916ea1e341d7920d0e8e205c49b85c7079a22aa62ec7d123de12bc25986df1dbd316e32f873698b332443e880cf0336014413a806d0326257c51c87371db616d476f816f09661e2491e921b250e050c0f28c5786ce484217cc3b701ca066c13a82290fa648cc17c81351cfa30660b5811685f3066c13a82290fa64a1c0f2830b244a1f8c15788a5191e32443e880cf0316064c0ae82f91d32257c8a089b31db61a6477042f9833609d43e9928703ca1c243df8791260e014403682f896fb30645be4c1da2ba17921f8c24b07e13066125821f07e12ea63dd91f112792e3e14d80bc96fb02d43ce819b00a209d403688a504521f4c98387910f7e4a1c0f2870916fa087c6f78f9501ca0be41f8c21720890be601c8757037a06fc08485c705f20fc42f0850f23c52df60cd806d0f060e240ae929716cb0ebc6f7919496bf0d9c1d583a096ab473c02a4b5387aa107a5a8c199005e2d1e11492ab00a92d1601a819900f62d0696b8228967f48cc08b4b3580da092c0cc878294d703740c649c7a55601624c3d1970f051e763ce80b514d641b21ecc3db07b21bc2133c04504ce128c04d495f808a099c4e3809b0cbe257c1528986938f0114133809b0cca197c4e34a6b86160c947e38f81043e3a9c063812b005a01548f5893c8f3b1e748364a2da0fe127c8434a118d3212d426f49b385360e9a3cec79d1d4e031c05a8f81142204d44d98fc694230edc4d98fc713af4a640778385074526ce01680e502d604ac02a894f8ed2488408b48e58fee1fb23ccc15f0f3120d613b876d818600d412889b289a703742804393908222c21b5d23302390cf63e49167023902d61c9805d016a0c2c19e84d30726017405a876d06d63ac2407c215207d0dae185836b101d20ae2838a390a05203e7c2827703ca476c3b88b3314863e1219fc713067d1db61c984d300ba1db405a48098e260cda3b6c30b10123b443dd91db0ee23e7c3b68a4290130c2c0cd82770f761f148ed92250ee208b41b68e911ee6290c09890308f3303943c044d38726017405a830b09a60cf68589021211e09fc1b6819b045a1f4c94381e4866b0cd4372833c89a723941c9827700ba02d4185819b0f761f14912822d0452092c404836d10690e4e806907920b641841b6827f02da253c83c905b20c2017405a830b0f3a3a9c80684d31f8e28447c0900d06da05b440780cf04fe062c3cc83ab0faa4c3c1c9480fa01a0394067816d04fe0db40ae882b101d1e0e13a8782936701a491d48d780a2) (ReplayFast.packedGroup 6 0x1da43b5920d1afa1fec3dd89370e123e7c057831487db09f403680510fa648948e7928725f201549908937095e00c401584350be644dc7a243b5816a32a41038219076a0fb23ccc65f0cad0fb613e806d00a23e7c01680550ed221dc25780bd051e43d42a384bb21e50ed613e819b00da01441b68cbd045a05743e9922504c6473c94392f9263e01549908937095e00c421a85f3226e414218ac0e502be1d1c0a2807d0212171c28883ed07a5086613e819b062a3fac1b68cbd045a05743e991cf263e01547de802b04310c5613e831523da0c4c86480e9191a0834825421984c63c32103cca9016a081c10c80db043a1e6473e8ec7076a32123cccec7076a05ac1468265051a334a132c27d033601b4028923d1a8e4a1c9838b76840f02d406d80b5040e08667488219204d081e65480b504ca066c66b82071da21e64733420784fa2ccc435827d03360db43c0822d01c21f4c943820719261ac266bc07102ba057c4ab8cd704fa066c1b6822d0fa64a1c103915507823e52103c219040e1eea132c2651952066c66e8ed10f0203947334cdd816a08641328ca92192066c3c080e51f29335e10c90c895db0b0494e426584ca0574654827d033601b40288aed19ae3b42576cca904fa066c0368051016a2bb47a08cd786da05b4116922525f2334e25780bc95db09f40cd929d049208a43e992330582455410c90c90f963f9218ac16d02d63faa132c15d195202d4147827d033601b40288cdf032209942d983151da23b8476f836d02da12ec18b4315816a0a3c0c885b322aa2bb47a08f4d1e963c3425d831484cb062c05a828f00da099466e8aed1da2335c7704aed856a4a72132c0b521de3b6c7a38cd306da455409b8265066a081c1c18aec99bf0adc1e08f39253a3b1a66ec06d1e823d3466bc36d02da12d418b4cd39db64a747a34ccd890201f235ac6bd0d6a1cda661c0c100560152660c5b3032132f665a876900aa000c0028780996b0db413f80af24fe32b4009822c87770eec1468c9c995b0db40b68142995341b4650c21b016932761d283a705da0e12576c65515d9326e34986910ba2195a204c51508110a8e34080bc816b02d415190a8992f17cc2194c9386161eea151c0b50546424a644c3d9083d31e62678c66904b0ccc19786f087a70f4c4124ba98536454a5bec5cb0cad2d4603d81070f221de2407c65b0cad0a8e05a82a3204d1dde88384bb220902d63bb80b5101e41825a2c0af02892cce1278b44901f423c8108f31043e3af47c6880f026242fa407cdd3101d24ce63c8106901f057c072802b0182066c035827d00a201543b4876b241a49fc3a387fb0f7624dc114822d0e12171c127836f0fd917ae2f586f08f3b122403e40b58f3a09dc3bb80b5101e406478b819b049a030c11487d3260e473c3be8b331d2200ac02a805910161d7409484d7126603748174b3384264a5c7fe815d1689203e3bb82a31e56087c758880f16663e124a7c41b083e19a4254480f843e3ac401580c300aa1dac6be8f8502be01ec128880e913b01543b487d1a4422df23bbc0b5043e1f443bb90611d7a40848478c891fba3e34095802d00d605ac5a880e904fa066c5d4830b113a253c02d489d876e375421a8c9302ba15cc44e882a9927325c0238c92905731d44154c97819e026424f8c93a17e10ec85b4c8f897e1402415c0cf105531d635b86b30e6d2d4606790bd019209f402880550ed231d443b4777843e02d45a8905b1d621ddc7c24c8d929e4c7a3bbd01901ca32247e9816b02561dda644c3b7190b04d44eb4b51819e2d42640c02508392d465a88c8098fb10f49904b5182521e740cd8275043e02d41c482a31d22257c09a8ffd1ee63ed45a88045005a290c07182490ed21dac04b927f0ff6057463e4c818f3a066c13a821f016a0e241518e91076e062c0ae8f7313ae00b47da812b01c6257c52187690ed649fc3fd8c7d845a1d340834c79a4421e323cec79d201931d625784b5017a0a6c8604c7190ee4dda636c52f0211319e14d869298c712bc7d184b5171e3e9a5bad15b05f51e1e08487930ea50fc632b85cb0bb2077a151c3f105461e7405a8787016e03745ba819b04ea319c79c824d18c649fc1144c67833609d41db8c5718c63bf40988f4898c71da43ba80c7049a00ac405807b0eba01640af84d71f452dd6063819b04ea2dd40638275076e315c3b48055264200ac7a3843d1e91315e0cd920d24fe2dde0f2822d06160d9c1d04b759e722d1e126802b168d1e1e1f882a30f3a2ddc0948b75025204d45a8824d1dfa1e1c7864b51833609d445282290be61f4c8e78b5096ef1e740cd82a3016a24cc1f88b771e7124ce063827500da0934015893296ef0edc0b4818a96eb066c13a8f391f2a093452192ab045129264a793208ae7050c2b9822c87e30a8c3ce80b507e229247ca813121b52d9602c91bb0f75292609483b713ae1eae3d5812b02623fca4c3d1cf00b11eae7af812f1f491e0e266913687e30fc43c187ab23b61dc452447ab87e21e0c3d5804512be033c0cd827503ca24dc38489869423031c21e8a10930f066c028827500da37bc7ca80e5148600b43b4876b0e8e49fc3fd85c7045208b4124836f012e05743f6c1070fda04223c1c7ab008a033c063819b04ea04d43c187c523b648943b8822914864c844c382491f4a)) (q (ReplayFast.packedGroup 6 0x3ee436980e5079e1d1a17ccd211f6a3fcc36980e50a560422103c1350dde1b942a684cb017a0a4c14b8273076e26cc09b812906ce0de417a82f305f23c1c05280cb018e39fc73a8e6f1ce6330453280e50336081a17cc2f305ea0de41bb83670dca1bbc09a854d099604dc09483b7071202f413982971e0e1f5401482f91fb239d47d88fc101ca086452181910b461da40ae856b015e052210ccfd70b4a16cc7ea843d0d3212d410c8f0e85f31bbc372854d0faa04a453282f88fab132c36e86e9004e0f7436f817b0b6a025c88e809885f31b94377854d09961bb43748029008a3b6c3e987d5239e486c7bc86df0b663c3c6348e6f1ce60be47384f7989963c24329849b0cc2196c8a1809d0ad6166c0ae85051e1e39bc07281489e1f290c02b8fc9087a3f2a76dc22d1c62066c7dd4a658dca1bbc2a684cb02521b7437486311e121b7c0bd85b50b661cdc29d8a65013202740148047008a09247878e7d1f7a3f1c0cc8eda9e1f01b47874a6580da128c3368665012e00a40228a651e1f18dc7418fcd1f723fbc0268a43033603941e58f0d8e961daa532cff51fe63ef47f88fed04961a642978a649e13132c1ee917508f2009c2cd809103213c1e7248f0f1e123c1c521819b0ed249fc11686310c6e3c348ba8f4d8b3605a40c84f4b876e0c2c7a3c0b7074d3d060198275049a3d0411587d3260e473c3be805500f6057c7374f41849a18c48ba8f411d0618dc73e4f41806601543b58d7d101601ec242815f1f6938ee7b18f571ec2396c21e8275049a00ac02b876924fe38ec9738f53033607ec7aa4f319de63c147768eff00da09d40b580e91e4312d476f4f1d8c6218dc8ba8f169dc338ec9738e85033607ec7434edf809e47ba76dca4325564b9a76bc69914220abc2408485049a450c80c4ed1a072407434c824d055d3916071815f167f05ac59f87a9028538fe02480269c77066412792e69c6f174c38886f09c6b0b1c336808d04d91fa613a82ab0fd24b9a718c2750332092c1144e2f890a094403f9239055d38b634c82b09c0713147014e2986f60a4c1d04e2786f645fa1a3c70d068e1c8a711c39905da0dfa70dc5bd0bc538661ad83049c2f0734181435786ae0c12708c6fb1191383614983a69c17196c39b4e0981a61412701c3dd086537fe3dc81649be71be44574def8b7e34242f08de990fa22326f3c7270e6d378e39c87369bbf1c2c3914ddb9a5a33d2211c6fb115d106620c801f0845375e45787630d413756069809a9ba7011c24c83d70835374616c8dcb8fea0bea6e3c6ed0be1371637c91289b87145c29d4dbf871a21ec2f086cd0a6136f628b853c9b7701a40368d3a9b730b9c1834db7812a36ce0a881688c7f2324444863e9b5f1c4c19c4dab83aa0c226d3c7430b71368e39f87369b3722bc44786409b2f10442f8480190020b4c1714d918e26048c19c4d89846e0e126c2c6f50e3136062e586509aef11c42c14d7387ce14f26b7c713024615326b5c85111821c5a6b3d18f0a65358e36883749abf22e438b4d57917614cc36487169aab1b1c2f04d538b9e17340134d4f8aa214c41f384ad09a216ba6a5c3930919350e0a88d418a3a1612165c2b90595206640c83ae9a7b05fc05e4d3b854a095269cc10502c934c611b86529a5b1ee43954d2b8df6349e46482db0e920dd2691d18d19c9347638087369a3708dc1bf4d1785b60dd2689c6f71191344614a8d0f83460902685c06f00d233e2684c06f00da33a2682c8bb111933fe465871699f70b041e34cf989b2123267ac06b00d2058a676c8bb0e2d33a62df864099cb14342bd4cdf80de12e443b4a2d887a10ec516908720fe034c8da4cdd88f6484c23f4cd78252015c21e8fb6998303746604cd3819203040638f328c6703743194cbd8ba21942654c03f013132862d08c938a3a160a646c0ed02a9321633684aa912703cc17381548e9b290c3b587fb005a143c07186f90df6042a08ac17106260452287c95f04fa066c026806d005a290c07187690ed61d1c906927f0ff61eec49b822d0e120c4418985c70e9a0dcc08588010a1e224a5a3c0c704fa066c5a34a2d887a10ec5164b7d8a3a166c2c14b778cba2df2599c15502b203d42c1475d849606643ae4aed8ed20162435caed22a91f2e01780588c13176457546078c0e18243784573841a3ef216ac28d05a90f7e1f083b587be1bc218bc06d04fe47fa05ac06d04fe0db418b40a7816a029c10d9092814f02d405383b487830c4c07187bb23e2045209ec8690b2d029e09e83c1016a029c064821b21b20a3447f420782ba15ca053c13d0782032405080a7017e32a405a820704363e54072802d0f9643221e2c3c50e6d1f2e0cd805106da08b43e991cf250e1d3c02d8937079210d42f98781897e10ca103c19b21de3e8c1b680e5045a1e043e9815d24661f2c7f8820721b10fb6449885f0ae90f0605a821d04363b1a09ec13d1942424a1ddc2e5060504f605a83bb027a02d41dac21b204d04f605a80db02790dbe02b8315a5de01f210cc773108e138a103c3c1026a062a09ec207195202d410c810f062a05b4704827d033601b40288f9f01ca00b402a87690ed6483493f87470ff61eec49b822d0b8e1c241b7813d0212143c369876506390c56654820704fa066c0368051076a0fb4116836d06de38247a0802b00aa) (q (ReplayFast.packedGroup 6 0x1dc43b98d7d0eb2211c03e815d0322169426e843d1da24092516c3b7074d22761f580c100561bb41db89b30996334c68a80711e9a257c81a9031087a015c3b887730eb2211c1d39019050203041468ed720411f5618581290dde1b9409a854d1e96069c1f586ed076e26cc2658cd31a2a01c47a6895f0a1f143c3ea47f9a5de01ea3eac9b3198240bc80d9037074e18dc14b828d201e2d1c811450f80e205a21f5c02b01822272103c0c1005633042d9850102ba33320d3c6e50dde04d42a684cb1e96334c18583b71a2a26cc09b8129040e0fac035816b01d2045c3cd9225240e143c9b78273166a15ac69087d514ca069c51680c71dbe12e422d8f891f5638c43fc8f7c945b132c9b7828d226a3e3a0d3c12909964dbc1398a65051a045c8b3876f0f46216c3d091db0f361fec0168a2d148644d40d390c31a9242e2532c0c909623b7a0d3c129034e011c1ea84cb26de0a341398cd314ca424402d8937086a325a516c02d09964dbc146829704e604a408b87a310b61e6c3fd9233009e334c4d98c631a9228b40238e7120ce12e491e80c920c61fe45324e71822e459c3b7874c945b417c51690849a9300b4297843b0212158c0ae85a50321318e832908d145b031c25c8ede8fab348437286ef026a0c2c1db854d09963d2c66983eb040e05ac0748129022e1e6c9038b350ad604dc68a850f07461bb44d984cb19a6257c9b7828d052e09cc09480e902d6045c8b3876f00d60d9c17a82f3167e069c3ea913502ba00a46a480c71dbe318c5218a2d2111352682090bd01924c7a516c0c7148628b402b4d2186160edc37786e5026a15344d984cb1e96334c37683eb040e05ac0748129022e1e6c9038b350ad6257c09b8d150a1e4dbc146829704e648949198d211d7a3ac4753819b07460d9c97381a704963a6259acb3502953486265936f051a0a5c139816b00d6013c669830b076e26cc09b8d211d423ab4761819b0c6e2cd41164d2189964dbc1398cd3076e26cc09b8d21247a032c89a8eb31dca18dc71882151d3534862658cd3136612e422d84b11dca3adc71887f91d3d31b601d8c6c99a70a4c05e450f825203a40b5806b0a1e057459a8b3e92bf45d48a1874f8cbe194a3a6c0c700a9143e08b91670ede26cc66083a704e60a5c146850f1dea3cd47998e4f005a032421e80568a1f045c8b3876f0a1e396472a80cb1e41143e6698f31005a290c02b8f25087a3c8a1f5c207076e1bbc37281350a9a3d2c09b820924220ddc1858d15136604a41f58f4d0a1e0a343b243eb85e60bd41bb83671a2a26cc26581290dda1b74374936f04e60a340d387d50052011c69783eb0e9a194c39b8f090b6a1b7a1f5c04f1cba3a2474a8e871d1e3a14071806d033614bc12592e70fa61e443df88570e9e04240df815d07d606442d285628e9b132c9b782730252031c3a686df0b4a05ec2d9895f00aa1da43b7877324fe21644238d2103364b9c124824b013a3ffc801900109022842690cf6b203a405c655c43b18d314bc2b1495fa00a404c8068ffb0c6e257a3a6c0c71a423c242cd8631032205743a68f6901c631a23a6cd490e9a32ac80b4d499ed6257c7b34cab818e01543b587fb01c61d346554d2f89964dbc139804f202a3a2c8038f6d204a407c036819b01c610ec02d876924fe1d1c11683cb0c623c248104787809e39747488e891d2a3a1c74780e300de066c01d852f07961e1a690c49b22850f4e063804f07a63dc47ba8f771ed63dcc7b4803108760f2c036819b00ae1da466f81130e8d0f4e06380e3005a31a4521876b0ff60f4c80b8cab821214bc80e43d3818e038c6348a430ed200b4027806d03361d341e98747206a0f2c8164c69805a40448058635887614bc634805687a701b401680e3009e18d431b900d1a9240c4521831903361da43b587470ff60424297852b07a5143e7898f151dda392c78d8cab1e223c742874d1586f20e8a3b2c30b074d081e18583b70dde1b9409a854d0996081c13387651e16336614683a68ecb3d2c37286ef026a1534265813702520edc185936f051a0a4c73b8fe1005a1d940648fdf198205740b38fb301ca1fe453280471fb610ec297805b18d34ad40844a659982059c2d986e914ca09ac6ea84970dbd2996250809b0cce14123fcccc102ce069e02286dd0dd21bbc37281a707460bd43ea4765826a04dc37286ef0a9a132c9b7828d1cee00b418583b705263f3c14b8fc304e604a416b838907460de47d986d381ca17d6036819b00a2345402a8769241a1d1c49b83c90b8e17cc3848433063a1fe422088ab079a3f6a133cf591dd60a349b7420786160edc37786e5026a15344d98f4b099604dc09486dd05ae1ba41c480bd04e60a5c14982071eaa3bac7ab8e5b1eca031c2fa8191074616d41bc87371ea2099c07545f586160edc4d98f6509961b9436e82d70dd21bbc1c481671ea203ac014802f00623d4c7ae81a707aa009c17a83a281d70154075876a84cf00bc0188f5304ce3d72075c06d0336014466c80550ed2483449b85f30e1217d418e87f9115603ac3a583c9079a10cc2208f5c840f0c2c7a583b7040e0e8a1e7c3d5008e128c04d866b08410be6016804d1486066c3b4876b24fe48343fd89370e120c743fc87650fde1ffc17c895f045a4b1408380e506e50be603686310b8a45d417c86371a5e) (ReplayFast.packedGroup 6 0x1d2040c1930e1616cc222854d0a3e1864219407781ba033c77f40758e161bf437883e10c5a4592005c3b706160e2437782d70dca1bb400583a306ce0ddc173837905ea0d940f38cd900ea02041e7818b032605742a684cb1366166c2d9895f042a08243168619074e10cc13983c902d201c4133821901d201dc59f81370f5a04bc7c38f831ef64c1c0cd824b25cd086606385b304323d847ab8f651ea63d7c34c82f98c6e1d7210cc06b01ca08643d581311fae3fe47df863711a1086601680c70b660134787889d04321da417c874703323eea133c38907a203241e98fcf04ce3f0c7f0802d01ca04c42fa43d381d22cfc09b812f1f210f467ef81371f1d0f3e1db8f46874300ac242807c850315c422f4207849a081a09bc0e502562cfa040c30b076e002c09b8080840f01ec96b92e6834f182c0fb413780ea0c2c1db86ef0dca002c1d182e706ca0bd40f38cd905e60de41bb8367043e1bb416b83890a9a132c4d9859b041218b430c895f074e10cc05b827307aa062c0ae8169026e3edc7a88fb11f663ebc09882f8826f04dc7ba8f6d025e0f4a09bc12b005a0f4c697407586160edc37786e500160e8c173836505ea079c66c837906ee087c37686dd0dd201d40418e4b1cde033c0c581931cba057439d87370a763a542a683cf025a26cc2cd820912be1e1a053c0b70325020e035821f0dda1b9437783b706ce0ddc17380830326063c05f80dd019e05747248e4f1c9a3954027816b00ee09d490d8789096a26cc72c4083876e0d9409d854d099626cc2cd85b3042a18b430c895f0cb20e9c21980b704e6007c1e483d5031614f40ae81690106069c0748b3f00ee04dc3d68481260e026c0538249025a397c7368e670c6e08aa0d3ce751cfe39ec7408e831cfa396c29784370c6e2e8209bc0e9167e01dc3d687af260e080c053812d1cbe39b47338e69096a03ae31b8460814f3ba474e8eb51dba18dc71840839cee3b0473080e9025a2cfa03ac00b0dda1b9436e86e90dde0edc185807100ea04ec04183a306ee0b9c4eb83650e76153426589b30b3616cc10d82150c5a188c314861912be196439b8269086619bc1ea84a681070c2c00583b701033d1c0c9407782d603a40a14075843e0edc03b80750326063c05b80bf01ba036c0ae83a106ce0ddc1bc82f505e63a247498e8b090a122412682751d223a3c77083d7260e009c3be802900f501d610f807480ef01d41db8193031e02dc05f80db02ba0e841b3837706f23a24745824d04ea020496b8ee080eb1bb437286ef076e0e8c1bb83791d12275c2a689b30b3616cc10d82151d2e257c7498e8b1d0a0a0474880c50d3200d4717400b8dda1b9437783b7061604dc09a854d09963d2c4d98d1519a6069c0388f4d12be03ac0058e911cba3a2474b8033050218dc03a8a2d052e0a347438e8b0336030c1268b4100fd01d62658481090a121c74982071d1d002e0948137026a1bbc372854d1e960c2c1db89b31a2a069c0388f4d0dda132c669895f01d6002c16b816b01d2045c3cd9225240e2cd403a80050066397c7368e67050218dc1f58077045101d60b580e9022e1e6c6be80710996334c18583b7136601d41e88e671d62255c722808306ce08941d08297014d0f460b580e9022e1e6c3fd8d7d259a0c2c1f58e4502be04241b3807d01061be41d080a901860a5c1468ead1d42093c112831908c20f443f643eb82d603a408b879b259a48940348e5f1cda0a0431b84b908c23b7c00b80c3045a39841b3828d074101d62658cd3090201d47338485090e39a473282078b6610fc280407581d205ac0348e4502be0d9c1d08273052e0a3403a8ead1d62030c22a8ede80eb045c3cd8d7d244a01a403a807b1dbe093422a8ebc80eb01d40618ebd1d42115c0cd82288017132c6698e7d1cb63a0c73a8e6f0066057c00591351cfd002e25c863705020314242807d0eea49fc410846108c6002c00b8cdf028208b2075c6ed0dca1bbc09a830b076e15344d984cb1e96334c68a81a700e23d344af8137025200ac06083eb0a1e081c07586d30ae612143ea80548ae700ac7ee8f5f1fe6057c21e88b3049e15ca3eac773108e1dac6be80c1005601f40ae815f03223d8c7b285a5087a12d426e46d3818200ac7eb8f571fa610f40af848506dd03ae060802b0dda0c2c4d9895f01d63f5c7ec8fd3087a12d434c848500ae4d4426f40eb89a2030418586ef0dca15344d984cb05ae0e2407582970da503ae1268275018200ac3ea8f6501d63d523eac0c10056057c3fc8f0e8da7134468a89b307420d9c7a08e3a840f0c2c7a581a707d6143c1db86ef0dca04d42a68d1500e23d341d380c100561bb418583b71366132c669895f026a04a416b838904e60a5c14682071eb23f0c3698fce840f04a43ea8cc102ba081c7af8fd305f23f1a44ecfd91eca0be47e647d59ec23f547e4815f05f1081e060802b025205741038b550ef1081e060802b099601f403d8487049a3f447ea843f040d143e37686e50dde04d41db854d1366132c6698d1500e23d344af81290a1e04d41db86ef0dca153468a8fb713663ee437684cb19a601c47a6895f1f6a03040158cd7090a1dcc5168847051a28447d943eb834e030401586e50dde04d42a684cb1e96334c18583b71a2a26cc09483eb0faa227424284b1145a09cc14680550ed6)))) (q (q (ReplayFast.packedGroup 6 0x1d9a12ac6fb00de01b431f806f00d201b488f82550d32352a474c8e90cd22442487d11f04a923a649886fb200a23a4330866d121d401603680690372400e12b90018fbe3ff637d872a91d31bec474865f1ff93ffe17683369ffb3fec479490f921e3fee3b38d089feb14bc0854ff187be1e02040c0810ca5086635082190e393fbe8dd80549fdb1bbc19d4feb85ce0e027f2c4c9052a19343474f0f83363c3a7f0c2b503bd3f7e1fc843e9fbb04144b2855512dd3f6e4a489470aaa2542554cbbd0ce62f024ffcaa9173e04144ff4fd9977a0fd45f04bdf980a0fe45ef47f980561fe27ebd1f102353f560cb828303c932a60668ca89fa717540134fd18e821afa7e7c38507513f362ff8f209f97167c69e4fc9835245f23fcc0c10ff201527b6c4c71ed93f1e07692989f0b197c2eb846f0ca11d3639f8f848d1b00b43a641a1834207da345c68b01761a327e1c23704d53f063de87c49f7f011c04b40e980d603a40b591fc889f010c2274f098e0a3c227dec2d9224d3c262de8f0923213eee0b380989f7314342984fb78f8a0792438c8710b5d3ed62bf81569f670c2c7144fb19b46140a7d7c1df04413eb607181168f7f370c20d476d84a2065c13b876d1f5a0eac3bc87bf250e1f540f282f706160d927d6c25100f53eae15283b29f4f05c47bd4fa580da066c3a54fa182ce055a7cfc03302be04227cac7910f51051e01d81469f231bac29e407f84a201fa005c3b700151e8e2c9886f0f453e3e0cb81e49f1b08948884f898336235a736c1b9060239b42f3493784fa24da7c3c251123d3e1633387369f071b2c17e4f818c22107a7bec717104622da7bdc28325fd3de68ad8e689eef1d047834f758fde0c027b9c02b243d3dc623886509edb15fc2d14f6b8cda02542564f4b832e3d2a284c5090e393da637c8e7a9ecf22e43f782fa9ecb06e42f34f638cca196c23c4f6185b23a3a7afc5bd0bc13d7621c812b1fc53d6633587369eaf040c29b41e3a63e1da40f188769eab47141574f5390520fea19ec33d03d53d4695a80549e9b115c2464dc79b8e0c0a7a5c27711ad3d061768380828f03140b7815f0ae21e740a381429e6b065c1428a449e6713744c3c98710893cc601f80cd00cd3c9600f80251e47445c29e4f21899a10ca45ec29727211eb605c80b70d291dee24c820787ae11da0a1c0e502be0512001c36d049a1dec0a180030026081a3bdc7ad24364c1c3bd88bd000a01ea78ec57102950e5e0ba8287072d081e13a82069e37033c0b380969e2b147c1f286f09e2315fc8a14f0f84fa07aa08ec17102393c2e2348ca0854f01bc31b819b11ae291445287cd054e204c33b4a0d90321c72275c4eb0b71278e04a866d0951218644788609297278c785894b02062832785c0fd020a269a4f1c96913c603fc55d4f09917221ec2f0485d90ba058a783c7290e6d3ba628a8ee58e261bc2770c70d1db70d4439142ff8d9e0bfa76bc3f71da316fc2f04e4f8d921b2c7274345868a4682761c3f50bc11fce3f9887f0bc61b1c367919123520bfa3f9c7f3117e0bfc36591909d7b153c1fb8dbe9d6f227c3504eb588e212aa758c5cb0462194a248c8af107e1242756c73308d612a2753c2eb060d226e1c9889a9d4319cc2e2863a9d3f19b404a826c9ccb1bec7324e9da0b241b431b9074914321f44504e9b8b7e178c6e5cdcb11053a6616982fa9d2f07341844e938e0e1c62748c6f50ab633fa747c7090b8a449a745c4d70d353a262de86f7224d3a1e43885aa9d0b0fe42f04e8390a214c2740c6630e6d39fe2a88e7d8dea39ee8c98e7791721c7259fc717167e22e273ac6f51ce7154467f4e718e0e448a737c5e31cdb21fc3f94e6985b20bf2733c6f50e5537fe6ff872a9ccb456c9624d578dea154445888cf10a2355a730c4570c75397e2a9850d0a6539762df82251cb7115c3204e598a1a154c0818e4f8a66214e17e87f510a5392e1b18dde9c9322bc3b1869a9c8b223c4014e3b915e38be43f85e09147228c4574d67911e18f26a4c5c90de134be3838d849a431d9c31e4d158b7e178a3a3c19b0e8d3416460911899af0b6c8cc4ccd8a3a1622472c02b00ae4bbc405431d8e0e0b8417e88e50639325e381873698c7359c46747618ec214c234fc69f16ab464c44f4b478dea33fa5a0c70b0e7a1c8a59fc6fb23252cd611288c90e920dc2532c7310e5a06be0d781b10de1290e37881b1070928b603682751a8d275e06f850492bf01440cb874692af0f548ee48d19a8211fa44ec06f096e21da3f6c28302ea48f23eac19703791ebe097811a8b2f169c2cb47aba1aa10e486e47879f2e10e47c9425b8512096c3aec1a3047d1b4e02080668beb315454283cf172115ce1fb915e8a1f179c22ad121232110fe2df85e480eb12142418efa8017002c1b2807507d7085418343d38dea0f464659118879f0a9489742679a0a18f210cc763117d020e40c911880eb0b9c1d1400b8316064c385873b07461c8c70680750dda002c1bc89d7043618b430c8e03136619640b4807112ee020c10c8b2881070de410f80831d2a39bc0968e5c80eb38341d1872903160e140a683a7017601d210cc7ab043204ac0988ff90c6e3f5a10cc219025e3d5c31b8f6484333e1c31b8fac826f3c040978eea8103196432f847680eb1c2c0c9873b0e46079c04085b90a82) (q (ReplayFast.packedGroup 6 0x1cfc7e146c391da1b0c362864110c215ea476c8c91b3646344764bb18aa215545d85035867240ce0768156a06303742834f799ef22c72817c5511cf53e0e8c988cf11720b4c7c19190a05b3c5423f502b8b7a38ea813c88b113e1a6a532c2c114c93ef62868fbca04b1c2c3784953820a040c4a95023804e0bd4810c5210de137a62df8de91dad21262868ce5109214c280fc3f7202f36fc45c5013819631c23d5c7ab1d95378e37e8de2a02313a42648fd086eb0dd404a816908d211b40a78095202209c4161933092fb040c4be50118346401a806c2c704e1401e0e780269bd337a4320437586ea35027fac673180d3c7616082709a4f01242564a27881a12b24f8c7f505f9200620a85eb83b617c21bac22308a604ec2f58a270e7627c41ba86fb100240346938ff49003088c40043759536114c111837515c5349e082872b1b361fd436782fc944f3c744f8872708a6088c09d8d270e6d20066058b631002289a514ca29020a30327fdc2d305f9349e37f86fb1ff63e9437d8d2716b53fee37d90129f8713d42dc4f1d8276088c22989f115c63c741ba8a9b8dea1be456143758e56366c40286cf06ea2a6a78ec13b08a6188c78e900698b30b247e849f188d211b40a982331f86009c27b808d202123c636783749003041440046bd882a12b22f5c8f108d23fec2f58c59202e27c435e84450a0d403e37c81051dd12a560e885f093e33164234901719a6114c09d8223201e26ac646813b04462a5480f86f90276088c7d289f1020a04ec54b501f8df204ec809cd2716c5200616d880106e92a5e6968160952b1be454b872b115e20144478a94952f1be454b872b100a0dd416b82e1067e2a4235ec6bd14c93ba68ad830098b308cc0a985eb08d211b4774901318b2141a80ec54f0aa22eda80cc54f0aa22efa809c5eb08d213cc7e14ee988d213e47e14c59a026009a35cc3f7087d17ae80e9019095a1604236872718b217ac80f8ee90d7217bc138501f8e620f14532c1d104e117ae3988a65048e0a24013827101e617aa4f8cd2713e1316680c8c58a03b08cc0a984ad08da407420a8026a03b12b4234846d203a08cc0a984ad08da1034013501d883e01246ff8fc2a02b136c4384ffba02a16043938ffaa033006c0aa5017816e091c01081549feb1bec7fa501591e211a4236815304663f0c01390112027037c0e78270a02312b40248dff858609c2478c46908da1264049808d0276088c4788dff201a2b12807d007201b1bec6938b4ea0170a549264ffb991a3fea803cabb157e3e7e37b8fa49bff054c4f9c233004d23c612f80710276088c4f985f111e23e7c6ff50058c461d126ffc6f91bfe3fd27cfc5f10362054c01348f18b7604ec11184530df2366c47849f380e227cc7cf500385a6463c29990018da20bf27fdc7370daa15327facd2713ed27ce37c813b0446114c7e18dff1a4e27cc7d289f09f8708bc05e4fa58b7e366a6ffc6f9020a37fa348c2950d213e7e37c807102761cac3dc816313d523c647889e69e671c1c5494f1d8df223243a4888915c62a5632086cf0b7e0dd454a4ee98e161d12758d193117238b688c8a929b77153c2a88aac9b030324799400384f2000a6a5c55f14190c5e0b68316816b05b405a4d0980763fd249cc51d1add24be0658e2c8fdb01443f645978966165a1e0c1710781231e06388c6925b19847e1492981ca3e7a03fc03500fd249e0288fa4924305bc78e491d8e023ba23eac02f0fa91e76062879c922b0a349c1478581aa1e122ccc1750b3122ce01588b29227198475849098532069a483c3551b55202e060880a91eb01ac392872700de490238dc6f50e3523ce173837e91df19746c048e98e76377a2bcc64b23010e4e148912484ab0e4c32d82550cba24bc47e866111ea06e42bc4647808a077a2bcc06900da400c47a448d8c2e49721c9c8fd04aa0e4c47484810df612342bc88fd04aa191c1c948ed8d9a15ea475c1510b0d239e0a888e18b0a1bbc1c2448d87261bec246439391d201bc034806d12720e4c331892d0372095c3ee8841091e0f9c1fc853f1229237e035806d1a2d23662678767852a02f2323c6fb00de01b430b89350b8a366a2bcc66f115e01bc036888f0c8217143088934891b19ac3338ffb125d0e4e49c866711e5095647e848d0726244c12a806b0af223a437d80691a161d9c0c088f111c10e4e47e86fb072623f4246857904aa23a46858767030223f4474848d0af21974034806f091e0954685876711ce061c330848103120274323894b07f2237c07e88d891cf01bc03488e9091e1f661f3853e8af309542c688e90df601ac037806911ce19843ec88af119220fc8c6848f0af20f9c1fc89211b7a2452473c8e704aa163447486fb00d601bc03490011b7623bc45788c9107e4634247857907ce0fe44768dbd11d5239e12a86fb1212198432e911f11cd123624688fc91e334b40b148e780d201b447388f1120d123612a891d0ece23a437d873300de01a4457883f091a13442dc491d91d2342c489c83f084523c60dc82568c8f01bc034806d1de6191c77e48ef8fb223c432e88f28fb319ac330892c8ecf23a4037806900da24a4330865d11de249c0dc82570fb21f748c68841091e0f9c1fc89130a7a01ac037850b0a2e15ec48e425591d2095431f8d0911ee19ac498463f8df6) (ReplayFast.packedGroup 6 0x48441bf522d836608e405e521981ba46ba0f0d189243212b20b1c16303c1462625584a502ce141c05d9188a4571c1c3828b26892301c424852298ab62aba913c5c50ce618f290ec6f51d6148662338506a42f48441c05215a422484e013814d22f1484617982f5004d483e0b480cf0325482e62782a514f9418683084aaa40b23248c684faa3ff1bec3658cfea3fb0f5c23c51fb8dfe1ca417985cf0de121c62ae8870a3eb1c4c7ff51f3898e168a8f7c6ff0cd23c1a8f5c24b0d393a663678e98a3d3443411190bd06fd0ec61cc8e230e260ec28f3c707167d47961c48f409baf13646eb51e3854a1a728f0c6fb232b46541d951dd8e0e2ca27b2c1b90a1e3d948ecc6cb1b952c760dc8a211639475e0dc8dd0a3a7199c7834d2d8df634b26b9c1b91ae5466637d9198a3a31bdc88f42ff85a60bfa8e4c1b91441471e7e4837e8827024420984aca2f30e148bc83809ff71bd47fd51c38dea0f4459251c18cca3dda8d3d1a7070546fe208853ea34f088c6cd519b919e21f42df8515225145c6376837e9ae7233c43e85e59ae617928a7c53d07ce11527fdcb3f119e1b2c7fd4be18e0a2f82894cd730bc1335e66b853ca0c7418c0b1512785da0e7c1bf4ed18e0e3b4262cc66718b143d61d3837e9da31bec38c445588aa3b42860c7050e313a0e1fb8ed711033a0c44050b18372457a5cbc3f907ee2e5a7bec3f90ec13de6024841e9ed30fcc2a78f678a1a1d82748c2d91ef939ce1fc8dbe9c9f07cc87a4d57a2e2213c2984d49819e025a0b1c16322e92b4607f897094430b6450cc6fb16e927c61118ce882c7058c332908890a7214c29b48bba182220229ac6f90a69208e386834d066d1b162de87052245187616c870910450dd62a88ad082c7422436289f10c3a27c437f8f7702c62dec4f8816306ea187c22988bb143128761c491a691771bec6058a6917f230445d3855b0e5622bc4678e91103e1fd444788bb0d8e0ecc320824b222928660b18ac48fdf22e43f782fb0d9e448a4f8c37502c6239a4f3c2cf078d239e562914f1815058e84486c502c61874844816311ce279c515860d1ce5239e234815111ce161437783811272334a4f3d0890d8a279c08290b093cf279c0b1861d15d1279e0b186ff1eee279c08289f11aae2e0a4f8c1630df20dd422989e7020a432472785550c3e2ec452991c10e560b5c4f849e782c61be446788bb15ae15448d5860d15bd27762c086f093b31c4c6a449b990fa3b5a3b0c6f90ec1058e50c816306ea27744dc8d4313ce276451281b914420fdc3138a0093bb28640b1837508a6287489389eb13ba06e47b349478206251a7b3c6f9210928766a18629143928660b190891ed21b146a18a189cff3d9c88c4a199cfe28627b4c16321121b142298f791ed2449e47382231f3d3da67b4855114353de66a18a1e949b18ac5574939811605a20b1d08906ea058c52689391ef13e9637c915a9ef3041437c89b922521ca46f18a7c93731ca46f18c3e927324e436290c9020a1be47bc43b19f920ec249cc1052192393c2ac86c5127226e2526c3752112058c08286f9233629347d288cf05a644940828e69147d3e9652681050df2233c1698e691649293608286f908a6449c7d288cf04460b4c71191bf224a18a452651bf85da47043148a84a24f041437c91bf0e561ee48e191272209470e3148b84a37f0bb422991bf23831be439587b9119e0b4c082830105fa1b3c6cd8223049e092c69c912f02760e241c351bf8c5229d2858c6f90e561ee48588160a3370dd484481630c2b041437c8f8287630d247ff416395c6058c30a83b0a0970e241bf46158e7e1ce430a484b85a2212a30ac6f9119e22ec5748ad70aa238b20b1c16307632b6c1d8862915d10ec61d886f9119e21f430a8ed7155d0ec61d88fc315ad0ec637c88cf1176154482541638e822a8437c845315b63e943958223103e1ee4470813b05da088c1bf83891466058c12683b09cdf39bc898518183720b6474d517d8e1245ee37b8718a2e321fc768516f8e0a46428b0c6fb22954566562914f8df629a4600914b83724212510c6f9119e21f42f285bd0c262882739c6f91446286c3828e72a28f154459f513f837244c616c82fa9fbf06e48928f690a5e10fa247c3f90df222c44678fa5108221f4247824f1fbd44a60dc8ee8a24f04ec0b0512583720c0288fc5bf1c75441e43e85e09ba33744395510585da0e641c050f58e223ffa879c045013143be14f826a9d0b16fc74245359162456c17e88510da214d2864c1051aad43064288536a17b0e241d650b7836a0bea858c13b1a8142a639f8f06a13712f426486bea12714940a98584a12312f423c437586ea4222800d0010a69423e0828e4f9c9e2cfa844c3dd098a11e2843c1d104d52a561eb8a94a0cf055c1c2437586ea11a4470815308da419a842c5bf23793d9e16c8f66a0ff0a6c35f5079812609b2833c2cb04d609b404981c1004d419625e8506a0c7370c8ba506188fe12f4256505f911a21f47684ad98dea1bdc56c505b8e02379a829c4130a790dd61ba91748ea300840118751048d414609d8d16a09746ac56f50458aa21c72820c40b1ed513ce27980bca07f12f494f503d8dfa1cec39b5039853e0eca81bd2f50e2d353e39f85b899af0f9c76848ed917223041c688751a9d218637d8cd68d8b))) (q (ReplayFast.packedGroup 6 0x3a1c12c8aa18dee2a0c6288e1922962b9a473c5530206400c467487182063ba212cc6f703c22acc5508871233e096453f8a69115e21fc76b862d14b109668cf835d0dee1c2c1528ed10e56232445787df0fea463443f88e71ed206e412c91311c3601c40b4813b19ca1a7c6258b2905da0d4c30291b08d3f114c15286f70e561f7c12c8071221a22bc43f843f0c6e0f9c5ba869e9ed32b8c76b862d155d3b467688ace90e32a8437b8ab31ed2386488989631466233c8c7887114b210245468a68a2272a847dcc6f7117d3da637b8f0b917e29b2550cb8d149e1bdc70c914b154138661738e188f1706d43c54ed18dee452c6104e8f8dee464a743c6651bc537362df863c9ad7373468a4ab382a235ac28e8ab29ad7054437e870b0a3a16242368a431ad64842521c729148645e272fc4531f3d38361a987229b9b1f7c4414d6b812205a2487c2a5121d359e37d81b91a0b233c169887d05f61b3c2f14c2f9b9a1a82453c2a5114d2dd626884a690e3136c4384aff915e16fc6b344f389ca13ca555c1b916e919be314866e94ab1be44dcc9b9119d27c657f8a5523ae2aaa424c45707f23ee4424884f0276223c4f88384954b1bdc842478b86b61f92245c78b0a990cfe26b848a83c3078419f82e702a222b47f5838505261f948bc83b7154a0e9a585c55d1749206e3b1881a87d70fac1824ad586860c12566c35906090cfe312833e937b131c23d433f8c460cfc17391b913792ac691b8b46937b188c4de919f159a2fe4566862315612b368cf8623067e2b545858c21159a2f92585c62316162f446128bad07e6156c615cf0b168d2c2e37c86231616304c6158bea96171be46158bc695ab2f346088ba709aa1bd42ad887107a226c41a28b1691470a94451469f854a1a7a553cac5154e2b545554aa78a9e2a9a56ac4570a1a2c2c5574acd9ed22f02564d189158f011c0b44ab9870a38341c0461f8ce6478a10cc1032331078631181e115d208648cf833f03c22a6c6a1858d15722b1210ccad703c3078419f86211a86163410c8c370df62b1a10cc33f1a8616340f0862104321bec8cf861f15731544743461f8df62f3455c8c0e84330cfc0a88219220a3b4459042198df6086430f81e1067e18846a1858d158f31545f58ab989b216b2552c51d0e2647ea30fc219186d1426263847884330cfc0f0919f1a86163410c861f154a2ae41c485090df629a45bd83cf181d2ae60a883810dde2ace8448588954b187c37d8b8314e630d445fc2a52329086619f8d430b1a078445f82190a1315442844219917e18845eb924b176a2e0c5398c3509ae086245fc6fb233e22fc31088af0ec62f345d38a6916f6303c26a9112917f467c5fc4887917e221c2fc4a8f89b2444a546c1031cbd2a2e16c919895130d3c8d8433f8c4a0cfa543c34b1b2114c68f38b20867f0784552919f1b760cfc5478a87156a2ab45618acd15c2143422b8530950f2a940f0919f067e2a3c6dd8a9b15162a1c1e88a8c950f2a6c5448ab307a22a1a559c50d07e614c47dc845710a234145484aa78a1a46bc2984a8987a22a22545caa5233e0cfc6dd8a9b119644645454a8f9b762acc5538a8f15aa2ae45648ac6954b0cfc0f08aa49827143422b8b0b8a9e14c61f984d50a62122c41f884e95930fcc3838ac884330a9410c4aa5a33e2a946098b0b184a2fac7b48bc6961715448f38b190aa2479c7b38b0b07e62c0a609d19f15622a92564cd6b1f712ac66098c36954b2fe4608925323ce2c5a19fd19f067e36ec0f08c2f15360bb439488b12326218c45c8ab1154a2b32558d23f027647d2552cab1154a0fcc8d587611d1e2b2291fcce5156e46be22b8ae2985f467c562433f83c230bc8cf8c110df60bb461b91af1f920cfc8fad179003a46260b480cf01350cfe458886305da04ec1bd9189179e2eac26a8871136a048c19f51af8df622c443182ed070a04ec612918999ca2fac22b8c52a08b388c7e49019873247d27b0c01d004a106a747c50b13b130be0f08c2f1d1d3c2e364876093b31bfc4ec4e8fa33e1bec5d38bf92326156c73b4c2f8df630ae8c98c1311724112609cbb5182a304c2aa8f6698272f5c1f98bb4977749644cb4b1f8aa215542ac899084cf099c8c8438d8e0e1c1458841e18c4a26f40f0817d0dfe19a47bb91ef071a147478585890a0e11b435e8bba871b26f40f091ef071a2c7c2028bbb877e48fa58fc6690dfe3ddc1c6817d248217c44569211163e45d48c44b1f873602f423391ae8d7b19a404886bc83c305440f0838d8cd2007c048841520c107860a889bd233e491492381e107ce102c30883b1163e36ec5628ae91c5a22e41c68fb9159d2c7e37d925b18222c7c612850d0ec249442a7901905b23a3c5dd4b1f8df62c7c6158c131ec230ba92dd25d249a496a92ed25524b748ac59f52598aa6155c5d9525597f2494e2ad8ba6a42b2fe42af89b083c31bfc3348f770be218940e2921502ce48640f05251963e153c580524d8aa2492e2aa8bb4a48f47bc1df89bca35f46bc255808b0f3d46be8d784a508ce02f2922c5cf0b9a4852920c6ed0b9e45e291fc38105e6485291dc70515bd48de3828c069827304c2868bf69b7736ec5568ad50a9e2b0a6ddd2371b76156c5515237954e155455c5231961a155457e49bda3de18843a24997937a265c2a789aea45f) (q (ReplayFast.packedGroup 6 0x2e2c60f850d232623247b38817231a0f9c1fb8bbf09de298c4568259060e058c9054577982224e437b81e10e5215dc39f8665192e30942868a6f11923d9c8c683e707ee058c52b4a6f927230442bb81e10cca1cfc3948c97184a143437b88c91ece45848c683e707ee058c5564577982215dc5374a89a2962b92537c939184915de286857694c704ec672845302ce129a424c1e1030207844748351127207843948a6309de21224f8c6f70ec20fdc4f848498b6618644244a638e52078439d870b0dfa16e42cf8ab9205a18640b38957094d218e1a888e890931c2c39d86fd1fe216e221fc3f7087d1a7e612884917d517960ff833a8aef2a145c886f718aa0a942988c251162464c431881704b204ec2bd869f036a06e41838ae88a6305441c08385052607840bf80bd08d2167447543d187ee2e621d8cc091efa2f8a12cd0bd0701094e27b84e70179078612981e11852467c0f083b105da0b9c12c825307a10ec68cf85310762096412981e107a215dc298c25904a6078429886ef05ce0bb429d83d08aeb1c1430b8c3c8a63467c12c825303c224e42ba83d10a621c4c56d8c01182e47fc59f8e590e0a270c5448c3c87a32b6c29883d08aeb2b5459287070dea33fc298c55118010f468f38b2484b3094c12c81e1188d094e2ba83d105ce094c5698a6f05da2c72129c25319ae0f42129c53104a615d41e882ed0bca15d453945e5951e2b32298c57507a20b9c56b425384a615d41e882ed0a62304c129457587a21bbc29d857507a20bb417382530bca154455f8b132392298a2f2c3d10aea094c2f282ed14fe06e473f8b288bcb0f44173857504a60bb45508a908aeb0f4417686ef0bca2a9c5558575147e1c1c8a74aa787a21bbc29d8aa698270f4417682e71825335e377853a98271bdc7584aab8bca2aac6098a6895572a9c1e88a4f85ae293a553c3d105ce17941768aa70aa22b12553caa71589293e37b8aaa8aeb16fc2ba45e584a60f4437786f7119e21f466b45758dee35ca1e8c57514e6293c28a85e507a135ae8ec85e2961b1c3c37885d38ba63f4a527c575149e30c2547c6f70372233c169887d151d2b368e48b0c949f15d41e882530dee2fe453988cf05a621f47ef4939927235aa1e8d19f07a2293c2ba8bf915ae156456689be87a3293c2ba8ad70dee0f4456a8b209b97100c29e4a4f8aea293a550c6f707a129761a489e78e82279a49cc1510a3a350c1c091790b1216841cf802508f224e405e443f9b9610fa2bad19f0ae9179637b81b9119e21f416982fb0d9e17923c5c389232d1c6e0e181d3004d15d612985750e3629743c583b1154229fc59491c915c52a862a886f50b7e2a848a5921c954329b428686f514662a8451f4a5d8aee15d23c5ce190ae91c6e2ba825303c2302c8ac8c0b06ae29744d88b170abe1c1c3c581b522e515d612986f5205e1c6a0b1c66509e2058c252858d08a615d2553c6f5115e21fc39587f5232622e471691e71fbe28fa38dc6f516f629a48c9872b11721fd438d8ac50372472488a916f162e157c60389b10e1e2a260f98a888e371bd48c988b9102e1c6c58b8713075e0e24553471b8e362b344d8425384b207841298c469c3305441c288ad22f23f240a883850362350c2d0817d2459094e12c825315093146574913f165d094e12c8c5304b2094c37b914b15d1293e12c8c3684a709641298c368d871994256425384a6163e173857786aa0c12129c25308b70b9c56a42578a3e38da129c259150a09646288b2f18a638647688feb11e604ec11182e70dee05744a08943172230944588a4f0d861cac457886308b61f7c43f85770b1e3c2c1c78307036a095c129843f018600dc9344f0b8dee3a42768c6f707123a468cb8b909c330b9c6b5c151157129761cc83410e262972628c259182106ee7cf85bf0dee2324444863d0972233c43e8ed72326227c1528c51121e447c35081bb018a1e741fc92dd09b933b637b912e98a335ac8864c138aa22f9637b8e7a96e321f467686c70bc52ace82f8dcc954f0d0c52e4aa18e0e3a42547c43f150714bc180478b8e2e448468a46278cca3c1a12cc62704b2078461446278c4e096461846278dee0964313878b2336297a3c5c6f7115e21fc76b878a8c4f189c12c8aa503722b5a52ec2ed238e3ffa3c5c62d14a5189e37b878b2109123e37b83ce84b309641aec361168109660f08ab304b20d745c38c171c322f74620848f188a189c5dc8c13233e3002247cadb0df6464c44f8a8f14ed0d761ae8c5104b20d7470c8b710dee22bc43f8a5d091e2a0c3138c4b14b2304c534448f96e209641ae8e190dee22bc43f8a5d08ae123c550862718962a9c5d381b907ea10fa52ecab717ca2fa452e81b90c4e10fc6258b9b1baf0fdc5e64c518c5231425b8cab31c322dc2625c6f72335293e22b848e86bb0964559835d149e312c37b8dd714ba29fc22b889b07ce0fe429f8a689baf1bdc1528ed11bae2f92768c6f722961bdc55b84571136123c1f3853f1589312e559835d16e33b445364a4f8dee2dc45278b7f171a115c44d848f07ce14fc5bd435d84b22acc7b4919d06ba0b9c37b8f0b117e297453f8963189629a27b4c35d05ce46745b88b7f171a262c5bd8c4b8aa6212212cc1e10e523a1c12c8c451c3209640f08b8714ee2b6c15291e096eb1be445f42598e52) (ReplayFast.packedGroup 6 0x18d28a5c3bf0e6d1a463268690a27f034c25e84970132007c23b51238b96194a890d0710626433288ac0c700b1444e3b78056a17b174469850a988a61942842c64d08f1412e0828e68a05f04148cc502d8e0a36126e8c6f51ba12bb637686e10675257e017895f15d940867868058a01b37340da822304d5400e04c82709fff08dc4794ff18cd63e442f84eb59a6208dc8b84d318cc234c233ec1970cfa3f52497c27b125d355e32d8d56990b025464248018cda20026cbc6691b2d01fe061807e9c1b197c75a4ad98df62b6262bc70d0e7638323b6c0c10ed9078e02881e284fb09f462b4fdd81fe3f727f5c4390062015a7efc7c90ede01540028a449fa701048d142c7a152078215bc2c7056e02f27e5c0ff18c53f2608282e29f7b0bac1824fb9a30e0b8a2f3c1b50bcd206640c91909efb0a3c9c14f6980ca2fd6091813897632ec45d0855b17e93d967cc8ecb02563fa2785c089201920d685690471e7a20d48384ee5824a46ca76dc12506752aae5488aaa819b033404d40038186000a768c1ef03652bf665080bc91c32bf44704a95882e2a52758c14f02d13a9e17683b4963b2c745c84e9b85da26021dac713076939fe3d686be9cb31a0c3294e2d8b36350270cd2af0f8d35ce2038f249aaf19fc3294d438e1e408267fcacd032533b60a681688d3f053c34f4c9d8a3a3b92628c289051e194a627c289047d1e7601b879c98270b9c1824bbf81da049a5ddc3d7004d2b4e2a88ad2973b11f42e683d70be1204633c881310212e2e164827096e349dc02e4b6387c611da22dc5cb08b52bf6918855b15f91fc63f882fa967f0e246d74a9b8df62a6a59bc29b0d292cb62658432955b2ab45424b1d96ce0e2c5974b1385ca3b92580c525029e2c042848588960316140a7802695fb2be457e855116012c2e54e830495f71c4454886f095c30e2c5b14ad587aa2a72569c55b166d2b3605b83a4957f42b4823824b212d2ab6629822516cd2aae3899020954f195c341823e9543294c2a88a50953b0ba41758026952b101c5414a9185de2a4252bca5714e2153c533445b88b6194a548c2f1004d2a3e260850095132a244c7855f17392a262ac855113210a9e14282a6932f2eec4cb8b0b17ed2a0e753830705d2009a540c7130a420bc43784a37a22e14ea431c8631467493492a49818e2646c24b1c123066923869288b1490c72f1c608854f186d1fce1c589808fb702e40c946ab82ee02f222dc5cb0cc2195c26481d104d61aac22d40b5833602d2307c4d50c1d1a7e29285848a6348ec8c8445b84d618448a2443f8b96198411b8653087e116c0a883830536327222dc45b0a61183e1f9854f21f9116e3308237012a0744137443f8b96198411b865308b614c437f843f046e172c33086570ca613241d880951d3e470413791450c1e17bc28384ac8a6308dc2e586610cae194c2648a9508ed116e1d8815111c22ea41c1443f8cc21c9489d43eb873602f21d8c089058e09b21b0c9b70aae2eb20b1c1e10302058a1a3c211060506ee1b088e882c707841d882ed087e058c39f866509ea16e41f58167070a45e411c8fca82c7467c0dd8a7f02c60ec40dd83471816116c57181b91eca14bc3f9445b981615641a289ca868f0ec40dd871303c20d1c2988c4e868f058c1d8871303760d1c22d869f05da1bdc152886315c206e445787db221a088c1bf8389225d218e29881e08d3f1bdc54e81b9119e457c1698a8288b71c4c0f08531181106ee1d881630d3e06ec53481e10ab205ec4b141bb83c2116c0dd817b150106ee2ac82ed03c216940ae8345139e15640dd898a88b7116c2df8ac50372448c3658e9a8d3f0ec40f0869f10c62a1234fc3b1068e1c4c37b81e10a622e447dc8a888a631cec76d443f85da14c21a3c1e1068e2a140f083470dee2e4445f8c54868f1cec1a343eb8952337423391568763467c34f83eb076210fc53f86f70b7e29a45198a3f14da1c1c7de43b187d61a7c0b181e102f628dc1d88a818ab22a3c4b84a6f94de15542ac895894df29442b0895a94c7298c2aa85591331298e5d38a4f8ac226c251bcc0b0ab2272a34fc3eb0d3e314c5278ae88d3f0784394903d14de298c1f58a7f0c5a1a7c37b89b914b11a7e5178a3705b21a7a531c1e10e5240f45318a6f8e7614fc24e86190b72167c4ab4a6387d6058c3168a6314de2b8c5e081b90ae529be3168a8f0dee26e45574a638762302a1f5c2e707d5293e5429181165d27c63838b2c9093088c424493982a216220b1d19f02c522b612887f89093114c320466f89da13f405e453396e2233a0b1cbe502c506ee0dd82a50446412c676443f909207821e8c3f907a1058e0b1843f03c2212417682e70dee19bc4568c250a1a22c44288533020605ec4e848ad8dee28c439587f518a119be5338ac323922c5221fc1e105da0b9c424843f0c5a19bc605443f83c20bb442482e705ae18b434f88ad087e14345278d5707ee296221fc43f14d922b6567850d1aae0fdc557469f958a3a6c0dc8a688cdf308428689f0887f06e421f81b914422bea1d8cac523022c5a0b1c1e102c619bc42488ad0d3e307c28683b08d3f058c33788ad03c2212434f48ad82c619bc60848498b36350a337c1e10e5219bc81e41639092058a2bbca8103722b920b1c16304b306040f041638dee078449c8c110aee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6e0cb871984ee2912342c1850daa1b6c3428135119a1532342c7010dfe106424083190e6a49f402380490952380c09481350d0a10f402d87690ed61dcc910920d1afa211c38c8d0d1f5a17fc10d80b11afe20346b047198c0a17cc2ff821b0e32361c79a8de48e3301fc5088cd48d0b17cc02686f31a4a35d466586050bfe086c07180690182366471c8dd900aa065c79a81bf1e190e3e2958185022a0c64094838f0dfe1bf46f5862f0be649f42ff8605008e01247008d8d197e359479a80c11fdd0e3e2958185022a0c6409486ff0dfa1c04381852f08762e945518b69173e016c5fa87690c5e2be43f7920d0be620640db838f148a18146c6452b822a0e342958c83191614bc63981850dfe1bf431785f3063204a438087350412086c63b8c7f00a209dc0cb8a450f8a1f246be88590d0a10dc64a871918c209c4128807f07ea298238cc4bf01a6140c24b8c9100de0f2c3a580e3026a31aa342c6ff0dfa18bc2ff8c9f18fe1c0439a870317462e945518b9f0ac61a642188dbf0b4a32542b2ca510a0e13fc04682708a570e346398185022a1bfc37e862f0be61c0420c84811906082410d8c7718fe09dc0cb8a450f8a35f403f8c61008e31721c6c21519050c6637f8701005200b401d8c5d19150c4624f91b4822b1a147b480650252151c09c81150a5e14ac1c68435005a016c3b4920d244249fc02686f30882111410482150436347c70e8d931ada373c0718fad1832046438c80c90622065c13b80ab1a8a0c647029021148a38a44d985c71b6a38944548e310c6e1d6a1c6c4411915045608a802d0e0210ac7b484350252045402d876f10b215941c682428e3305c47d6411580ca1a142a381391ed2061421a812918d611042228209042a086c0718c8b192a31dc6398c7f01961c643c9916710b2342408a8c190232159464388d318de206471487e918f51c66065819704ee1bfc38087030f921f9c0f28313190e26cc64f869917fa2b040dc82ae8d0b019421a81290daa1b6c2a681350d0a320c6fe8445005a016c6fa876f0b4e48ea342c52f0b3f11046f542bd81923faa121c6f30e31061694281870c564a140c281290dfe1b5439887010db64a342cf80bd057a1a142a68fc3024204d4099817b08320554716848d2286007c04c8cbf1a7e37c46f58c831b9200cc0af80c70485167e398859f09da16e2342d28525161bf462f92911cb24a4c342817b13fe28ac37e87010e062ba40828c1093ff1bfc38089ff14023004603917d162d28063818555020a2aba4ffc6ff0e021bcc38192970a5e15544ff911f14014a5e3808a149cb31b6439a8e58a5230af494287310e6a4a42949c731057a1cd435f85b325094a369459285030a1b74398873507020dfc946859f017a4cc4948c2950b661afa946c6d50e621c0c36d854d0b7204840bd879f02ae08ec831858298bf1b5436e81f118bd4a2e942818525160d3c36a86dd0db635bc8d8859f052e02f2945d28502f61b6436a86dd0e621cd438186db07460e9c55c837b057a0a6c32986bf0b6615348318b7d206520663838818a5131b6439a86510e0235946d68df11c02407431b8bb0830b0614942c62b2509407638186fd0e0236ec37f8a570372309e5ff901d184d4a062aa9280a50b1bf4380886297eb0d3c5fa4baf975e40745cf52818ab62fc293ec6ff0e022d4a275c59f09d549ee509810313d13da61a78f68a4f3040c4e642678b8a19cc133527586aa279a939c6f7119d49c61c59111075a088c877526f811209c22f1c29f0bc549b61f1857d08fd49a637b915c9b7f06e43f74d5f9b7e357a933c2330709320600e8c80a4c3031c98f525f81aa063292ec43921752aae55580269efb133c7be525b88e223aa16ec2dd05f948fe012801d245d355e91f931e819b00fc06649dd808a37522e0c5151add0e4639489dd070900462e88d56800f001c06480590ee21d6400884b5125e461c1c89196837f094400b80070f8a35f43de807f037e17041f78e3a87770d0c1dd52598cfe32f292ac295254d494e0608058a4a30a54123524da2220e2c95d524b805601ea923c1af047d2cce1bd8b32a48b15ac0ab5241835e45fa91fd1c5055548ee42c8562a46f00ac02b51fd897a47f2918c01b24611fa60cc824b0fd148c6011841ca43b065c522520b90621dfa8ffc661207947ee06a81929ffb1fd47fe51f587ae1422891c65d2245479e399826aa3c33cc411051d98cce09aa18dd2210635475e1af89e6a39311c42c44d6b8b0a162426383d707d6485a3f7c7ef0d8e35aa3f7c7ef23213d560638f5500b1471e25884dea38301240ef45338dee14ca18fc6eb0b0a16241f2850886370c6c18f8171022d46e63938de2a35f131c23b51a38dde1b942a6495da34625742a8895a94e3299c538855312c1468e2af855914bd219e2c98145240e219a450c69b114217828ced09b0d0219421a0c341234140361a083ba8bc716fc43f888f201a178a1b9c74906e5409e3938c968c77409c31d519b80922eea704c4971c112bfe37b8afe9eef199c7bb5103896e12cc25d9102a32b08ec11781e0901b032c4065187809a4d5a8c0c60512ad45ce06582af09be1fae42387eaa2c305cc7d6436f852202f2121c43b090e0dba0d8c243047e06c4328515981da3ed28a7c4bd092e367c04c801f008a24b423c4635805a) (ReplayFast.packedGroup 6 0x329425985451e05355e0938eea96bf09d41258d5716be4b9a6cbc699055d35fe77b81fb1ddd084e1098eee83d346ec0f44d6d83ca46ec9904d4587b238fa69fc0c900b10ca61948ef69a4b131c9364d1f86463bda68cc06d1f11343624991fc914b092c4524cd58afe45d265fc27700a2235c6a3891f032a066c43682491de619dc713917f0c620ddc8bc421384263bda64dceeb190f151c7814c719f8e3bda637ceeb026e4bfa62fcef11833082477b4c0583ce04d40768eed02da3be45fbc3b71e8e002a58fc21f1ded225e14384b50866151c2f98f031e0205d433d859710d2225a544c547091a3c0c28384bb02ea4b524d2c4411f99265e4cb8a89163e15842ad89a49713199c16283ee96bb2e245ae838b164d262e5928b8707162d6a2a2c5410a8a06b23f9c9770fe6262a538c27918e128be5bc89f9020a2a7a4eacb2f020a2a2a4aec95d14e1274e4a989b092ab152c3784945928a25544ea810313a5255607e80ff145d25164ad8945020a25525d1cba31f46121c77f4ba38912120c77e49878192261c5d14bf39af200646704bb180921082472c0c111c92e8e24191c6973f032421e84e326a2015a568c01918c9283e96e84de93d7011c93e49e587ae107a4a6c94d141e040c4f2495392a62b444f54b158dda192c7e74af981e60552569cb17169e0e2c5bd4ac1803a009420f4a658b8a3982500c58d0b8127fe152924c923344648c59110922f03f47fd48d38cd6299245bcc9b0ca922ae37d912e9153380c3c084a88fef199c6f147e788223e446cb47c984de4cc41384685804e054c90b45eb88d216742c145df8b96008c11b82f51a622ddc1c284c902a611da2cfc66b082e17aa2b7c237125a09bc06880988a57173c0e48d9687df073413542fd85be03ec17e43b38536194a18dc4c918cd0c66977880a84cf1bf4380870315ca49e46064243876e26ca0cfc0c9018e37620ced1c5056104560cb819d05f503e66ba86bb1ac1016e24c91b48033006402d852f01f2040c08a85550de6266430d90c11389045637e89d08203125c06984bd0a0503e637e870315d21c0c37f85550ab225940cf896880331c043818ac50dfa1c04121801904ce090c02d86fd0e021bcc07c40198486016c37e87010de6006407cc59f135d006637e82430e0204c407c81010aba157c5d28c0d0c36301400c84491905006637e86ff0e022ffc2de891712320c6412185a5022a016c3798735043e082410a8c7718e6065c0dc8a7104e2022404a816703262f2c63783b7069240ac46484d907de321c58a85ad1c92006430e856f10de166218cc2430b4a045402d86ff0dfa1c043798735053e0c6418d855d0abe2e945ff8c0d0c3630142de852b14e20b045bc83b3185e205c26884d910f62f2c2f08095235914ae0dc838fa2ba386a18dc05b04861bfc37e8701134e26bc2ad898f0c3626a414f8dbf22de256c46182c1103e0ecc4c243198dfe1bf438082c50632269c4d78dbf12b50c6637e870104cf15742af862b1749090e133870100b61bf45fb89a50ac22a2430d824317e5099e02d870104ce26c437e870118221c042b08ba684cf18ac08a86ff0dfa1c0430d8c0f1802301c18c8c110d8a36fc0da826714d10c660bf831884cf1c143808735056a09ac111823104ce302a0c2c2371c450456380831b030a045407e8a148637016c38087030dfe252c37e838f0a56259c297831a8b3f156c4c7861b218226a2295c05b071e1c0408289b084871c14121438f8e021c0c37f894b0dfa25244a88fdb0a5e186c784894c8637067c7ee43198e620a9e27580bc833f1c0c37e896f0c363c244b541858dfa1c0c2ac810301fe27a208ac7030e022b12073c205078d016e08a844501ce0d7c0328139086a04a42cf8c831bea14bc01d805b0ede21642b185a70a8e37f208ac0e706be061437f86d90e621bf439a811500c6018493e818701b218bc2ff8217043a10c41e3817919a609ac329929d095a4224944411586be05e409c81870306151c09086fd0dfe1b6439887350c5e18142ff85f3086210bc28380bd05760f1c66983eb0ca605544688dfd1b1a38046e48dad1a7e37c4881816f054d039e073811500c249f4073821f0dfa04540c280e700c601840cf86ff0c5e085c105821d1aca00e42f986d90dba37ac21b8df51b1a3724218842f01b2140c028819704ee120452287c523b635f403f8cbf092e37c45be806f07961d5c07080e301ca009c68c8d3f245a47320cfc0e7033e087c6f5419f81ce045436e86fd0e021bcc2978ba5043e082c4c08e9315f1039e094852b030a045418c838f0d0a067c2b2805b0ede21643b4920d069e1bfc37e87010de61cd4381862f0412085410d85f30f9214bc5d28aa316d22e7c57c85630e0e0b642d291910fde36fc45c88b71186177c52887ff11161fdc40f826b24e2088c569892d176237344558f3501ce0c6a3e4c5f31b2635b42ff87c92439159621d843d1c39067e08a852b071e1a140c281290dfe1bf40cf843b0c5e18142ff8215043617cc6c98e251ada373c79a91bb0d19067e094852b030a045418c805b0ede21643b4920d097e0e3c34286ff0dfa1c0439a862f0c0a17fc10a821b0be6067c6c98d870a5e2e8c5b48563054a16942b2419f8dfe1bf438087c9148a07a40cf81971ada14bc5d28e71173d1f2614282771bc9)) (q (ReplayFast.packedGroup 6 0x3bf477f817300de38e476f811d963e04dc7234119816a3bac0d380e1023212bc26584c5097e3c0c77e8eff02e601bc71c82ac8233381408e8ef51c3a008c16884330be602d40d381370232084e8b38fdf03d71814778411d83d63bfc01182d10866047406f88ff1c7e4cc46e641eb80460b4421985f3016a069c71c8f01163e391c18b8119026e10f477a87a122ce084c8ed876f1de2015c00281ea862f3c0405a811922ce04dc21e876f05150b4605a843505a2459c3b78b1f1c8e0c5c77882131dea04dc145ce1d2641084e6538ca5023a0a2c9bf88ff1cc2084c77f4317963e391c16891670ede1e848ed8435034e0dac18b8ef50152047218bc435034e0c5c02c436ba22a0c5e00281e485a32c7c7238119816a3bac07081370231047605a8eeb009e069c070802327060a2c14682891de23be4779817100da0dac91e8e391dfe111421985f3023a47c4787421389623c1477e860b12120b42101c31303c902d60d380e10046329c65280ed01de03c4776806b016a080c1098f05051e0a6c14a82991dea3be47798ef11c3a0db402885471e063c2477e8921096e4802109c0b504263bd4144828b1de63bc418b87c508ba17cc49b445d816a084c77a828b1de2014410180ed1dda01ac0d383171be24be471c8eff0176008c2228432862f03b477680b504263bd41468ef905123bcc1b6828b1de2066c10180bb034e03840119225240e08b40a586310c6e15ac23f8efc8427084c7788b1f1c8e01340768eed016a0a5c77c82911de60db470e80b701c237c418b812102ba20ec70e87e91afd084e70e8203016a02ec0768eed00d6008c2a38f030976117472382130be611962248432842738747a5821288bb080c0768eed00d6069c05a80bb01e203bc0118ca7194a099418ec43522c909969ce91870be600c4716420381da080c77640b581da3bb405a820382de321a05ac203017a01dc1328f0527063bd434c84b5017e02d477c85fd1de203b4776806b197e080c0768eed00d603bc0d380230be610cc8bb843512ae11142248f011e063bec77f88391c8d099605a8ef901da03c40778ca7194a0c7413286f1024a2c52132c20308ba1a4c34b8ca5194e03b407780f1016a3be418e82651dfa02f405f8eed034e038419983a9074e0d9c1d582bf1dea0ac43f1920712421524781445d994a329c07780f10c0d0996324864d04ca1bc218ec203016a3be407880ef194e32943038b3684cb0ccc7e742038bfa3bc460285991de6066c25780b51df201440768eed00d603c408781a701c2132c26284cd1e06162c77e8f0502de15c466f86371a8e4d9c68f876908ba09948ed82030f761194483862315960c7460f4c05963e391c06388968b3302d477c85991dee0c946024599898a03b4776806b034e12bc2fe8ef100a21e2490d84cd016a3be407080211dfa347c12383671242166268fcefd095e01ac0d3805126ce080c91e91cf0c6223bc23285710b33132c7814465895e008c00d846508c60f2c2408efb083a10d42218e4717ee4c8205ac599099a166407880ef194e329430380230b32347c73880ed1dda17f477880ef01e23c3434a8051194e329431885490de2192c05a4d1f8b3239c40768eed0bfa3bc401180ef01e23c34749921b071203840108ca7194a3c0c7c48efd12420db47798d1f0c9625527c4ceed1f12161423f4f8980a218c432680b5816a3bca786cca7194a151c78184b71dfa3c2646889549d27166473880ed1dda05b42fe8ef100a201ac0d38789095e02f464384b300ed39c605f8e39017a130c77f45998b3202fc71c80bd097e3bfa2cccf0501da3bb40b685fd1de2014403581a71ce237c43c4886901da3bb40b680230a8e3c0c78085990b2e15ac2b88eff1dfa1e0427991429ce31c3c2f98f0501da3bb40b683890bfa3bc407880ef034e00846538ca50de2174468f8ef31a3237c607780ed097645dc7814d1f8702091a2fec32901e203bc01081f7194a329c38785fd0de1069e1398df11e0a008473881a71ce2080477a82791a3d242601089090c922a026f8ce7104f637c2168c2d10d1d39c677882831df209dc77a89151de20a142668f0491a3132432488d097ef04a409b8ef7064a2fda421c175180a0c9477c4593886a169c2598e39108e21bc26e8481228611042b58efb1086164a724ce031c8e169c2598e3908823bec7f588430ed21dcc43288470b2622d4638c56b0902450a421c4350b4e38e40b9816f02ea3bac7768ef918e23fac3b988471c92131448a8ef50856210a638c12918e1210e26280310b4e12cc5cf86970d32319c7824839809a169c2598e3910ee210c45a8e490902450c2b588389cc312d447f8efe9cb312d4143923c9c9338e42688efd174612c426e4e3f851e4a9271cc0c91c0938b64ab8efa9c4f0c4c7ea4e25835e091a70ec0c71c09347e68f8ef89c0b2c7c723420184023bda6fec4b1079611826f8c2051de9225e77a87a784363bda33dc29b0f4d0cf67828699096a032c2f98273017610ac44b8eeb009e05c40098ef105223bcc516886d0cf5004e0b8804f06260cf491e82ad250e004c0f5433d801a003c19e4897885e225a6f1c6992025373678280bb016e12d425d84b91dfe3c0c77e842f08563c046e685d1002202042cd85069b9b10ac8ba919f0b36452430988629b6b46ec02c4545994e) (q (ReplayFast.packedGroup 6 0x3c0c7808b1f1c8e3bd40008ef1000a02fc156884500263bfc25985a709ba138c13f80750d323bec77e8f05002217fc003401381ba0012000c00100260ca40934013800a02dc6538ca50246150c2a581ad0c0a07da002c117000a132c14c8f02800b001477f8b1f1c8e225c60c8ef11c3a004c77c8cd31de6044c2f98937241a1da47808bf718f9044e0098ef9022e001477f8b1f1c8e225c60c8ef11c3a047477581731e063c0409b843d2642255c089411d80263be40028eff062e306477888971c3a2c7c72385471e023c0c5fb843d0b4e39241568efd108a137413f80748027004c08bc0051dfe0c5c44b8c191de209dc58f8e471c3a000408e8ef3022e3bec01884390022461c3b4806f001e483477e81e5098a0c2c6698ef906263bdc0f38eea822f047477980051dfe0c5c44b8c191de209dc58f8e471c3a01341ea8117247a01bc77e84c519a602f477c8295067a01bc77e84c512ad045e08e8ef3000a3bfc44b8117028210cc66980bd1df20a5419e4141912e306477882771c3a2c7c723804d062e131477e806f26ce21bc2658f03000a3bfc2cb8f00823b001477f8317112e30647788277163e391c70e804d00da3464516923d0be621b48e780111df60f5408b8e031e423bf478286370d3219e208bcb1f1c8e225c60c8ef1086a0ab2008c031087234fa002c1a7097e2c7c723889718323bc470e8005063a334c77981170be644e477d8031002220dc8e7928700aa04443dd4011888a12fc08b85f308660f240088efd1e0a001418e8cd31de618dc18b8ca7194a11842408503191e1acc8a0411780223bf478284bf088a001418e8cd31de618dc60c8ef103360c5c44b8277000224dc3e287cd244a4b34409822d0cee0d9c34b85030902118c2b58141022d00160088efd00de12fc18b889718323bc413b8e1d04263464002811c8427225c60c8ef104ee38740088efd00de2c7c7238317097e09942f982131e01001618b889718323bc413b8b1f1c8e3874026800111ae2354002830b0626487c08d8eea863b3be4009c17102ea326a008c31d0be610ac78280111df20c5c44b8e1d18323bc413b80131dd6150c1ee84bf163e391c6538ca522ca0c8c7ef886915110c8e0008129024e0c8477b4011897e2c7c723889718323bc46698ef3088a380c2f98011126e3bec90680310ed2445421d8f00862f0c5c77f832306d63c1425c8efd063b11147014317863a3c0c44b8c191de209dc70e8b1f1c8e0c5c13e8ef9096a2ea4782436b86463c1425c8efd246a12bc44b8c191de209dc70e8b1f1c8e0c5c13e8ef919a63732191c31d1e06225c60c8ef104ee387458f8e47062e09f45d48ef8863b225c60c8ef104ee387458f8e47062e09f477c84b3097612dc77f8f051dfa0a6c91a43178a8e3c0c25984bb062e3bfa088c30b000204a40888d56862f069c78242d18d4e4612008c2910022343214ccef7108605cc775429188960a2e249850284031f043b841fb805e36d208dc129024d04661008f01087a132c0268ef50a8e3bac09b828b239e046c08c80bc823738e414b829105323be47798f0502e201b472c411985a2000477a8ef7023204a436b81368233000408c88991dd504663b4927f03f63be4910817102320c2c08d4119817e02dc08c81f70a8a01da0fdc0b703f63bbc05f832303ee443c0ca8b5f1de50b466bf802f017e0162156c2771c3a00048e7928726420dac09481370616049a13fc3d51c3a138c34c89a51e09044e77d8031087a11744c38efd000f1dcc42387710eb21da4910843d04ee38742628e0312ae3bec2c98f030a8e3bac13e8ef908ba0ac41d5800702261d943d74113816205ac18b8eec800f00c43b4920d0ed610f413b8e1d009a328c149829b1de63c1403687bb096a21dc0038113124d09f6775817118dd084e21d91391df507ae2e585f0834f1e9c77a8ef71e02037470e86a9098649541098ef30ed249fc0f58ef10532069a109cb1f1c8e130c0008ca7194a084c9908059026e00a4018802f03ce3bec777832b0642112c2f7919f1911084e21d8efb0bfe255a0f5c001241a24dc3dd85f30616079c77583131df20a6c1db868f0c6209f20d3c60106de07fc3478ef31dde18c471841a187aa269208cc04d221e06847798eef00da09fc017921e822f056c77640e181be38fa05ac57f2269000600081eb163e391c00085f302320c2c05a8eeb0046329c652831301c23be477b80a502e605ac0888f031dda132c1db80f301ea38a47798937241a1da418e932081c3069c07080010be602d4775811906263be408b80010c0617ec08c830b0046006c0108ca7194a408c1d44117851a0a4c77a8ef31c3a3462070ce05016a04dc05480b1000217cc05a8eeb034e03841098116823b3be46698ef28003008c15684330002111477f400180460ab42198435016a3bac2688e3900023c0c08e8e47026e0b44058817102d63be477689151dea110477d8feb0ee6211c22e84df09023c445d1445d8d2e1a6463c8f04862f00c471c898709be3bf42408f1085a3008c15680b5023a391c09b8e39086610d477580e11491047601182ad08c9000671c8023055a10cc05a8eeb02e612cc00084491c8d000601182ad086610d405a8eeb034e038408e81171dbe459c0009112823b02d408e42ad816a3bac0d380e1095e132c26284bf1e06) (ReplayFast.packedGroup 6 0x30c7cb80331fce038c03d87790f22041c09690dc8d1b04340d2c0451a9104361848217060a0bac184815d18263e5c17b8ec9009a00b40868fe7055a038c083878d0f261dbc02a868d014242ac12d81f9212a41bc3a3871a821b3e5c0168305061246840ae82f7034a2efc0b381291e7643746c88bf70ed61fec08690d300922b520d2c30505d6468408d8c131f2e40a4072806b005a013418282eb061206940ae82f7020e1e346da80c1018e3cec855804503f2096c013906f212a1d1e1e487469b6b3e5c17b802d02ba40a40728f51020d364621d8d910092434a6c8c43b15aa434a6bfc3432341357e37785190a361c6c1834d578952351e7df84a49a8302543369060834f07440d34d0d8b7a3b0a226c2f10899170628a853d1a1a1702350c4d90d4134fe091834f1b5d347e03f923924c5346637a8f829a1b0f545964d05888214fa2e4c5c9034d32fe2648476994f15642b089fc93a70e94146907e92a7254c4e98a1501fa2b12652c6ed0dd6328e09280f6993b27bc0828b16993701242f78c5c991311147e64c7d8382401a4fdcc7d13f5058609f80fd1f72058216fcd2d05bd25be4b7927b01fe03f4561496f935e2544082896e990f0b7c6084c7d871627ba10cc2db0431228628e88a094172f5c50590c917992286450858291a308848878268914314746a08c8d11890c3e06e830e8fc31f84450433985e20ce21f2c3e511a1080e1418202852312f41484c6f81a6453a406c4b51019318e32d919c9597008456541638bba058a001c16d0005317e2418dfc983f19b48134c1986b23a5a602c72523fd2fde060923697470b248ec4b8b8056494a5afc13323f52c7e25e8e088d2313243484b15825a4582589c66717152c0632d92588623034c1884aa78cb62a9a074c04f01d12b2e00d8b0095131c0c5894a498e4e3272520c63120c528b633290108f471e8c7d647678ca2195c26687669353033c8da414382863e5449449a5819e3eea4c3c36311d125ae126924a92af013c0b88d46929b011c1eb849908390a2e25e828a926f030c7c343bd877a1cda493c57f22ad248614a864d1a1d1b8e3718fec92131bd4457919310fe22e48c886c72251239e1fc85511abd235e37a88cf168e21f43638ec28ceb405c38e42a1854219d434e48d58c4610623b0c6671a391b36457876110fe1b342f048a190da078244bc66d06fa41e490848778dfe3a02087c10f0a9921c6207853c8b57154c2d541f583ea06ca437c6f91f9521b63368f0690d31bfc7ac48439d1e205a41dc7011b451ef633582c1210d09fe3a0827e85bf04140b041bf989a31543398c52837b19a42368405095503ee034804d01823dca01ac19700a2094401a80690f8a06fc6be87bd0e961d540de82df01f6466241ccafd08e602f2411c6570ca2206614a86929027036c0c9480f847a06ca3f4c29703ed1f8e37c8c628fc3197c78347cd87320bb46c841eb8cba07aa3e0c03707f6482c03e47af8df634123d3c1170dd647223d0c6fb10e11dd637d88e68d5f182440746a58d5e1a9439b40138972004a3b2c0b703151cf64a6873d01fe04144b5473d935203f455e46d7819e0272347c047191119fe3a18f068cfb0354669467787162daa086c52f021919262228c8e8c17039431a4281896e0a02301c04502d118060f789808bfb089491345fb846e177c21f906686e318f472283708bcf1cfc230436b8e1e07cc8d8896302463a6c37786e90dba1bb42a68acd099610bc05e8afb051a01841b58220810302ec14782890101166632b826f09921dea2cbc65f1ee1164e012823f048a0a547c2458b8bb2045a2a4ceb9215610e4853454586b20c2223fc661046e09ba232c6651b450ce61cc910501da0d2419c446387162062230c7251c15117633f90bc85471a0c151436f8d92318a1b5c04102710cf60e683ba865319b413841d983b236e2191c4bd23bd0c7626380bc862f1ccc1e342ad9fce3e5c0958ec885333d9414c8f5b026239e214cc12f025a398a13fc2c9078d039e39e80e7104509f6333866d0a0509962de88a084871dd43b487e11016494c26b82ae8427290417d41e38e5206b695f83a4834f19ac2f841418e82325a09bc791021104761f385e68233198411b8656822f11c43cc4113a43203748cd84a88223197c33681e081d71ccc25284ab01a6025a055c6ed0dc20cda03bc0e3062619f203ac4971baa007c8484013879603aa007c68b0d26132432b4007932e3e62002c65f1979000662f8ef7000209dc10d8ef48003000400280bf163e391c003801300ee12d40078f051de209f477b82431df1004e003830b00263bc405880011dd6001405f8b1f1c8e04dc8f64013800a01dc007cb1f1c8e12cc25a8f031e0a182c08c400798be001c77b83b7163e391c03a8eef032e001405f80b7000e02ac3b4920d03ca0c2c007927f0f4e3bd45af8ef3148a000477580131c52078c0b58eec801f01d4777819701561da490681e51dee001c00280bf163e391c026811110ee0edc00740ab80ea3bbc58f8e47005e000400280bf026e015203ac2151ded003e036806b001e3bcc7768fb303c9004e0008eeb000a02fc58f8e4700da01ac0558ef31dda3ecc8f6400798be00047758ef902e2001405f8b1f1c8e3dec58f8e47026e000600280db1e022c7c7238005000210f403b40018a8e)))) (q (q (ReplayFast.packedGroup 6 0x230e87e90bb0d3243fa3e1cfc114891c461fb83f513350496308861702490eee69788e0875b0fdc1fa8b3c86870244025425780d224da08ec11d1c090496092834104ae049609289f11b0907762aa8561135904960ee82e503e60d0c4c081dd0c360b94388834303e60cdc1c48257201a3d440da8125075a1bd45a385330d9629dc5ad8b3518810eb62b089c3154a272a092cf51201a4b3c5e08a591676049411282170f85095e1728711068607cc19b81e3077604961728711068607cc19d8703024a095c38d41dd8c362cc47e188c31632061c8cf8f89123229fc0ee83f716522bc451f8f6707592c662aa8a7fa33e3e245a78c0b14d22c5c11289ff030e2dea461c61b1662467c7df43ad844a2c647168de883bb1c1c38b88b91186077440f8a7f075a2e320eec7ff10f63b5c0ee4fbf9f7e293e2aa8a4e9f87186c598919f14663efe5a386c90e0e477458b8e8316493eee2ad8561137d372e0e9830895c3372c4f7d05315390eb61528ae1075921be5a386c90e0e25dc58b886f13dd3ee68ee8d849c730d64585440f881e28da0eecc0b169e2dec7c68a68839738e429e81dd039523ce479919501793e0e00e81c120052dce3338f8317452c3e5a48b0f17f629847c68b729f67301c2ac89c4963730042a88c28957b301c2a88c2c86eb0dd455e4b1196361544588491992322c923a3c74706093eb618481d316153eae2c68c929f472c842a88b169f2b3e0c1354b87819e09b20e5c1cb222d15160ea854492332e1c6208a7716b6089448c4bd987e62f627c4c35918253e1e2b08555134d075e2908ee481ef047c07b41c583ae07140134aab880a2aaa540c6ff0e4a172c5404ee58e263b927c1d0f304d93dee05c81909ee70b1411b8e9e94bb0e6452e41b1836219527b8c23304d53d9619b847d873e02f2206c47d081a024c830468f894a1a3c2544f5b89da02f21b5c34f06d53d661768399206a441207bc14f01ed3d461cc83491c9d279627a8e2913c63dac02489e4961b147c58649f793ee43727a5c3eb245d2316462842f1c053cee16091e11e393ce65e38b319a5e2c0a579c559174d1a1e3438689017919de79c8af31e7219dc5984f3996760e2c58141af835e091271dc6f71c753cde0f8829c9cb31d843808e5890bb21742bd4f2f86be33ea484c51512113c5e2af8e7c9a6b0ad469a4f0f816e06420c5c0b903150cb619682209e1b3c34787848509063cda787d0d109123ce2786cf3b21b2121c8694f0982b605a2782d0391c51251e5df920e912b25944a342cd859a2252781c2110d7d3c0607e8d1892cb041407f89649dff18246984efb97862e645db8efb17653bf6381846091cf3dac81f8c8491030fe447386c70d9222042f04efb89b243f277cc5591de921be2ac886e9def14bc8cc469d8cda025413745e38ec6178c34e4ef59ce639da322c6450e6d3bce1fc8dcc9de3034c281487388e2196c43984f91a920a8c11d86549aef47240a98d7708e2196c1bd86af0caa2ea427c8eef810e12a2776c23722e20462775c4170a793ae675c837b23911b7e26786de9d73197c23881170caa174463c4b339aee496c3758b329ccf207c7334b3388e2045c5998586976f2e941e88bb69d371824378481b9f56206c8f14e9381121d4a740c6610e6d03863308753046e038432a4e79804208cc0ad4e718c4a1082731c1b524d2386a730c6651a3938e671c83069cb311840f041418cca0502724ccd7060d391e9068769222939162b584769c7f08546dc4e398dde14f2717c66b1a3938b62298b7c9c5302541944e1d9f4a39a2705c5bd1c5d38268908fe89c0b14f43778304910f16f44434df1847a0e126f1c2371b120e0c37682ed136634c26e6c6f720550d5e66b83569b6b194432b8295248d364605d83a89a9313a49ba484d9952213494e4cdf827e34aa638cc711e76032c7974c71818603148554b5180d201bc78b4af98afa131c5b14a538dee1be45ff43b5876a2aaa4fdc5250a46009a4fbd0e50d3242b2271c4b50d32138a49ec119099234c2499c5cb034d224e33085d9046a194a1dcc3b915991d4e11b85948627132484240f78a4a03da101c17106263f5c101474786f22be2346c9fb13ed154e5969150878315542a88a52855b36ec51088e084b706e4732420f8a3a15320cdc4b51bc5046e6088553186d04361d192111571041e2ce858680073e5c0868c13041e323481482f723420c2418282eb000642ac131825b03f23cec84a906f0066057c0cd8051020e0f2438d410781ca01ac3a987930236041a001c309039a468418282eb041e000c865812702521b9437783091f2e04346098c8d2052039417b8df51bee1a349208f3b212a00cc0af80c3049a2d42001c30505d60c248d08f97021a304c1078c8d2052039417b827902da3a5c3468f3b0066057c0618003212a0e4c3ae906f052a014409390e10252041c3c68791015e337c3bc814521b231c403e420f841e0c240e6868c841f0c240e68f971fce304c3a390ab04b607e484a906f041e47e41e090ca841f083c15647479f2e3cec0198fe7021a304c17b829f0e8e068c1c9875d22fe41bc05b90cb0626224c814815f126604a46a4818d0e860f1a499c0e3126624f2449c10d11260c123a3cf3b1f2e043460982f7212a1d1c0af902902aa03cc1824d4982524a541564747849a) (q (ReplayFast.packedGroup 6 0xc240e98b0b068114ce0ce861712fe2f621a0c6170386380c553419d861207540da819d06821aca1ddcba117e22f6c530434186aa067458e830903aa3ce44bf83a30282335c20c84ff0c1e43dc8748bf1184d06761aa830903aa3ce40da897f07460504092853319ae13fc20c83bb21d643dc2c7834109b6067266bc1d3038639243cc8b0b8bae2c2a3ccc65f0f32368c32845339316218c2994c5b955a427a5edc3f307ee2f6a5f8c3f507ee2f2a5ecd22b07762d1a59acb8d119e21f46298ed7188d29d65ac8b3514e92e365f88a669377442c4dd458f91ae2cf45e641418612074c2c7814092c313bc32f84ac8b1f277c18241418282304c74b8bd9060a1b942c787238e761c8a2c7c3550612075418281d3153a0b5c0e1858f1d4a0a645c689608b1f07542c74637a1e2427431b90fa97e3302459a8b4c960b1c9462d49c98b7a178468683f7075a2c141c58b6c93832c740df90ce92ff335c1824961824a1fcc4b0897f1382272437b8b3497b30d540c74bd39caa3b4a216c3dd085a10bc4114b4185ce2a742c98b4097931bdc8de4b9988663c8470180bb03612e362eb8c1307ba2a9a5adcb3117312a9e32d8aa70ca12d063768985153927be11f800e86ab0d540018309060a074c4ef498588de1e62483c559137d1fa63398c3c8f0f046c4e8474788e6328238dc3f918191ace6298aa5188d1796915919080070d54001454984d209c43308e248007000c0a0c2170611000e0018355201a1524001835505ca1c4c38183df1f59000e001818106aa050437483030a931cb410889ee8283241c0a04347885e1a2a0a0c1410c520d1a1abcefd03c10d1e1aa8003028205e43818f39060a467c4cb835718ea1eaa0a0c35502823eb21a0cbd917f906765f883f317a505065a0858e80070d540a08743000627bc00183550dd20d1a001c34106aa0c141aa81410e8e0c240e981cd0e86062438185e508ca43cc0c38ea5078e1a5c47483ab0dde1b941738a9d0fd226141d48f39233e0f5414d86b3053215240ce8a6f000639422f2c5e502820d5418282eb06aa23a40ea871b0b1f10bc317414186aa17dc1aa8b410281051e2378b768283163c0a083551682051a3a3c2110bcb0d541844147828e163e2c789070c5d163e1aa83c18612074c49b8304828f18a4167814686af372c56a414786aa163c0a3900d05ca048c2f241478e820d542c78357078e304c1d48d910536134c35f866308320d542c78c130e820f1c0c18d9109a60ea414d86bf1e72196c1498b73013a09cc3a383570d2e0eac0948d5f0272151c844814716b60ac20a3c3c11cae3b8c7738edd1db23a540a38e6a8a93371c5e443c19ca20f02001cb5b000615243c382771eba0ac22c7c3410b1d179638985e48b1f1d041aa83c7171a163c1d44ea59f7a049a6afcd5f1d4a10ec21e90b89d4b3afc21b8eba9abf357c7604e55a1ee10e48754e519caa10dc7578ebb049a39426a1c7250ba22c366a18b0d004d395675f8e55049a3aca537ca6f1cb3299c2ab89609767008c20f4b9989fe3bea4ddcbc3173213645d9441d9cc210724cacf35148a09dc8624991932a263426c8990933f0ea418b499d933e26ec26b899c8fd349d40e186170fd11fae3f584e0933f135426d899e9c9311bc71c4e2da0e204bc7e24e198cc23c726e3cdc71d5210ec8404dc7887a10dc752460fa2162f9c606860f1865080610087d4801f003c3294da3852a08fa575ca6b15d6003a535c6090ca51ace359914114d5357e92e90c297c7097c1c2419d859e1a5c1d5819c97933aac841843921152eee81d8f1f049e4162158c0c70562471402a4ba198120fcc5f14b8d816e06325b4c669080a371a5adc02d00560002554caa9178927be70c83c68807100c4f74b49832e00d438c48bb81fe22ea530cb49044a298245dc3f711763b5a142c4d517cd06768728ecb215a41c479e8285018e06746614b5181ba141259ec3f70d9b1be43664b298e4e21a258ccd53152224722e9ce370ba62bea1b7c36f168d2bc64678d8510fa3552092c1251f712b2e2779040824b0494549c611109348ac6c2412590923614092922a909334bc8cf8acb1cfa2a4c58b852f1a3114ae0a8831e88231f9c208852b03b63c8a22ac5bf08aa212468a4ae1859649bc05e484b90961afa207c025058a31f43338f70838f14fc20781c71c9127be4f7830495974744592411d823a0c22550cf6b1776278a52fcc03179234345d049df884a2a724b2c2c50cce297a1f7c22307dd22564b2889513bd2a563b2936e909306d41f3884894ff1c0c6d14a779abe14f20e5c1d50395297e1358271221e47824f7c6ef13dd295e3948e589103154444044e38196138a4b5c0c112d5072e54a81ca94a713d436149cb80462b2a3b6c06b16a1166637a8a52869b1bec86042438b32194a073c34d01cd044e062824280ef014403b408b8116044a360c02b0ed90dbe360836e833709ec0cd486782de219a305c1310c1515be330856e930b4754920461d8df618723cfc0dd0f3d18d6098863488b7198422d43c18782295a424c69d109232124c1c73f23a50f0655083c10ab6297a19ec33d0ab215544c1433d930a15845b44125824a306419e4937885e2a7215ac271056a09ba48cc69d1c520ad615a824691c31bbc570433d824a0cf430d8b311cfa36142b0870712ed) (ReplayFast.packedGroup 6 0x39cc1fb88c317d10c1630780ad21f907567018b99004a26e20cec125150a04946298b6717223e34597411d8d1a2b4c08e819c83a7074c4c583f715a5074e05681d31f0e21ba0e9c71107ea0eb41fb856103a6118c5b641d39612283457a41cba0ca12aa08ec0ff0fe5027e60981cb0c560d5404f811d0e06072c2f3812511d22c741d1817b0e7e074c332846509ea379c02e83e91f5a119c7988cdc83a70d5408e88e90612075479c87030396179c0928b1d233e0e8c20c80ad218d072e609811d11d20f040e5868b06aa04941d189c083970c1408e88e907821bb47d6801f13be18bc32e842c83870bac5a0897e823b0474173809f1f5a385c0f085d70396070c32d83dd0ca1070e08e809f05ce385c0f08fad0bae1ca438181d3038508fe05d83a683a7147c81241c3823a1f940ea872905ce027c0e181d31f5a385c0f085d70a521c0c58641cb839618b40e5811d013e0b9c70b81e105ce1ca41aa87030c561d144d9864506fd072e1aa89b3013e04740e586290c32298426688f28397027c08e82e71c2e1f940ea81cb0d4e0d5a0e5c5ff0c5d04767d681cb068e027c31486170c42109411f8125023a0dcc1f384030b320f46623902b18990dce0e5811d0cca027c2128355068e18ac11f812507a218843148f3907461c0c7028c4718220fdc7038c7507ba129208ec09f039610941a3862b047e04941e886210c523ce430b854508320c1456482d70276311c5b3811d06e621e22a2c1251c0a16646238bf120564744624423f803e008c0128f850cb626e45358475047d109630b8964847f08fc05b809b1e110f461aa86210c5618a479c8617163a2d744c581250cb6175c32883d71c0a1ae4569901f2355072e1ea842507a2027c01283471f0a15142178355024a0e8c0e5862d1f0a06fc2c98c5a8397027c702842507a200941a38f850a8a164c21783550746072c31188a10cee311461488af17721d8c26d85730d3519de1a383d11f0a10bc7028309036a297a212c3d1068e3e142178355024a2c74311867707ce109233bc355068e0f447c28125163a18b433b8623131610bc7028ad307ee10922a2c1cd123110964c586f720562d721e8c4251d2e0d1c58383d5085e1514012824506aa0e8c1a381cb0c4638144e488a109fe0c240da82170e560f444028bb918522c3c2a78bd28a8b0f8447786510c5e1ccc6ef41cb86aa04941d18b1d0c5e06fc0e58545132e43ea1a3c3550746027c583805d0d2a3eb41ea8aa9068e199464b86ad09491a567d68b07004a0f541f08e0516162a9c314802524a22e241aa8425024a2c74012925107aa007c26683a30c423ce405690e7213210bc3d68695191e026c14790e91e7e42bc242824d14b52a9e5808aa712cb073460c862b12c92c2e5858b5b0bfe1a2a5adc3e1160e13341aa842f14c2208c3998e4b03252c2e1a383d516162c8e0ea81ea961717fc2944b0787ba3eb2554cc851f5a29f62eb859313090e2e5ab8b8307162c82530c0b701721a4a4dcc5d7154d25fe0ad918891431bdc530487d975e4a046134851981e3fd460541419a5e3e8a04fc1411f12027a359c41916b514de76a90ed087243e2299c4cd0d2514a6212862e860721f47af409f9d2e027a0cec98b163a2b4c35c83f70a6e213c428887f1182355438b40ad97e22f6c5ff409f833a18a4310819d015a0d541d181411b961c0c04f846509ea1acc3328e390e4e0174092846719ba2c7494e83e8813f0d546e5897f033a22843158f390832027c2cc83a3155204942998b1d17e23cfc2948bf11c0e1c0c18190490dde0b5c37281af171a426412789b914f92aa6056819d11471c0c2f348a18c2e0672299c125163a14ca0cec1411b96067445081d516d238e2450c141015a0674359897f114223a44514a5f954a457c5e48bc107ee16f460148a386aa04942cc81bf150a31544518b90914318641aa8141033a297c092897f0b322c742998125061206d45528c528b37166c4504a5f9b9639242e8830903861e620cecdab015a23a40ce8c470b1f34bc5924529836a0f4637b88cf154a457c43e8b9714bd06760ce897f07a218b418481b50dee233c43e915f1792386c36386cf17be2d1c2c7852907f22aa47448bdf1a5e2c1a554cbe117be1c2458443d1815a23a4317819d8c3625fc30c8f39061206d40ce8aa90aaa0f448af4aa9962e34bc60846b9963a15542c7cd2f162d06762c78bf122bd02b60ce8629033a18b431180ad177225fc0ce86230d7202b462283551316186434583a306124b3c5308c290e562014587854f21f615ce3f48c40815b1ae40ce83550c5a186434583a30dee22bc3b185730cee2aa405681b5161502b605687030606296482786ef0dca06bc5e291eb213d15ce4bf819d0dee233c43e8619061206d470d8573180d298637c8db114c22fea585caa51781272633b898b16ba49a44e446b9833a1ae40a04a758dee233c43e915f1c363f6235cce4b0e161ccc7d687250e06175c28f83dd1b6906764bf8355061206d40ea8599033a049458e8533119e21f468a8c52833b06740a086b399ae0c22299cb59164630fc1708a74833b0c244bf819d03aa06d4299861b0b32311c467887d22be386c5ef4533833a0eee30d8848833b0c240ea81b512fe3ce4299819d0b32314c4678c4710fa1ae46084341a1d60eec84e419d833a))) (q (ReplayFast.packedGroup 6 0x3622307c119127a11da2f5c02315050ade7768eb509920ada2cdc661046e34c4343800e8107020c6c245738e82295a182c8b9232236fc79942d587f20fd45d341ad8e82118204fc2bf07d60f1a004c6110c4a027c2f5857315261c5431087450c6e0c1430780090cd638bc5948b9d035a0172004ca930ae617ac04f8637060a183c310868b0a7e166c701805d00122b3416a460f8c1e0782182c3050c6f027c5198e7c8c1f0bb47f88417146e173c1198ed0813f467c73e809f02f617aa19fce8b067e19c485445eba33e17aa2fac1ef101d17ae01a8d850e0a288c56f8615180d179e05d83a48bb70bb469f45738c4a15ca2cdc515080e3b9420b8407163116660c388628ae7467c73e871510c639f40c38a628a8b006c78441f585de07d2245c5150e26048c24545378732493a294c179132d0c162e581eb082e2a4c2038a910609147e160800889af15445eb448f93522c4a06bc0d704e1119e233855b1a5e28d2233cd2f147511960c482a2885b327468c44259e663612201cbb509ae2f5a121c23704850c6618c8cc287df15bc023847e87d3154448343d38e7e379a1e0cbcb00f2299a1d6c1730f450e2e3928e9a86e708d4121437188d602f21adc66715c1012e0258e7c86b31bac32843558ce634821a3cf15095502b60568bb686871bdc60e43058e4a2472175c1ef03e227ba174c71b17cd0b865338bcb00f2284a154cc8107b2176a100c6530caa175c23b41dd933a26420e3c29d0179070e1518652833b009c23a86ae813f40b47d940359afe00d2041c6c7179101ce2678822809736143828707162100d601a862106aa027c182804b06b62c744c580350c2e071a025c04b06aa0c141d18035013e020c33380728107020c01a804b0e7e0d5418283a3013e0d6c5b38c47150a01cc77e8665155a06746298beb1006223c6748e5d08a62df4612407380e629fa041c0350096228c092404b86aa027c1ad83050096049458e8035010607741118b891559020e1aa809f06b6012c0928b908097027c1ad8355060a0d640258b1d0fe63c5c1c5404b810600d40258b8904460d541828b8316ae070c5904083813e0d6c1828083006a012c5c4822306aa2e440eecb67165e070e3fe91108107027c1ad835506b2020c2ad81c31e71020e0ee80831a9625da0eec3d315ed07363158996809700d4315804a838f48ac8bd404b806a196c182804b03a9070e31580348097185c01ac09f06b6012c0928c5506aa027c1ad804b024a071c58e8035038606fc5b38c5305d62cbc62682e10b8a19ac1b8821b07dd071e0e3809f06b6012c09281c3037e206c1a18a84838f0d540258125013e0d6c5c841c38c2200d2025c0350c4a184459185cb0cba012a01ac09f06b6071c0928c5506aa027c1ad81c7024a0ba458e83a3038606fc3458035086a0bdc0ee8249039a413c5c8821b0412087c85a907d1daa0aa4017820100b1077609281dc85d30d5404f835b0386071c1748343839a36e2174c12518aa0ba437b812518a631345428b9116aa187a0e3c03506aa027c1ad8305068e0d0c0e381dd98aa2c7462381dd15090d1e1828355013e0d6c2cc8347039a19841a18b6717222cbc8c9872b102e20149384347813e0d6c2cc830506aa0d0c58e85f48687070c4244341934626c444089be860b38fc04f42eb824a2a145b38c5517222cbc55689fe85d3049462341dd891e2e420e1c61b006b027c1ad80350c5d012e70187830ca100d604f821f006a070c0e6809f0096086c71481d3a33e10620e1c04b060a00d404f8355043608541048db9060e467c37286e90dde0e8c3818419038606bc17586ef15aa011c784817f0bd602f42ff829c83870bac17486ed0f3211c40e1404b86aa027c1ad804b039a36e479c83a3006a0c1c1248a770be60bdc10d82091c52077409281d283bb073404f821b0cc209c4047893683a72c740568ecf209241dc85787d5032e09dc3e1404b806a0d54025812514ee027c1ac835b0e06086c10a82091b720c1c1d18f39163a1bbc37486e5035e077426889d103a60d0454e85f3209a42cc83d909d0bfe0f7431b88a486830d0c1a0404b806a29dc04f835906b60d5410d821503ba12fc183804b168210a2025c04b01223bc20eecdb9060e3ce42ff8937009602441d181dd163a02b45e990e9087a3b3a0eecd5f0746077435c83471ced07765e9853703ba0cf45378699114d074e72c8557181a229c5bc411d8126009a01ac09f0412085410d830506aa0d6c1ac919f1b723ce41d1811d006a10642ff81d3024a02b47ce90eb1d9e04c44e841d39b720c1c0e98661197a450c23a859a83a710646dc8f39023a0e8c0e9893721d63b3c025843d1b3e43a201acdb9060e0b5c01a83730cda09c4049893686e73ce408e81250b322cd201ac6ed0dca1bbc2f987030cbe00d41388093153a17fc7c240358cbe0e8c79c811d07d236d479c811d0b320e8c01a8a4f06e500d683d90b3209a09dc0cb8a45006a3d0c24b894d17a50dce5378357139a0f3c4c443578aae3042182c09f043e0c120e1c1c3008e3c22182c09f06b60d541ac821b042a082418283571b72265c3eb87450e060e8c79c818f02ba325c5828125163a41ec859904d1da61b047a184a109462f4a1abc8e1060d0c1604f835b06b213fc8cf899708321acc73e8304868f0e8c5e98ad31316) (q (ReplayFast.packedGroup 6 0x298a402d1910e0a2ef23c3c1db0392009a1f4c3e90f0d200e06790f28fff09dc7c745d38e52174a3fecec71d9a15c474641df834600d40ef44fb8b7e13ec883885e8fb31b741c245e38ce6178a3eac6fb1dd11c1e258848311691ba60988cc284df08c413746b397720b545cd469380362eca33fc4c30d2519a616081d11c5117a637b86b283eb08cc0fa459fa6de09c2178c6ff080a10542f48a91004e0ed48fb82f08a8b1bac2cf91168a6f2e1c7ca43398a6e0744312866b0582234c04983391e76151411086011aa619a219cc8d301261ef437f871303de07c433f8339048e354c1768a491eb119fe37f87250b9624cc4008aaa8a8b1c4c38345378cd61d0c16087bd11a633ec0c48f83236a24cc29b43398f7a0ce412342f185e2151233ec5cb0faa07aa334c66900c2009c20282170be10bae3868722838b1bfc334867f0302172c54086e905d629f43ec81c505de06cc16682210cfa20223f9c5c51a411f966a484a88fb329f401381c5082a07aa3ebc4c50ecd1f567b089ee8f87352436147ad880a105454847a38df21bec55d47a198a22baa3ccca67020a276a3c1c1b90f41072e0e584fe8e9f352451684a683870bb416286670ea6362411b80890e9e070a161c2ed1a3636241cf874f0b360b0c749474f8bae05343048c7d011e11fa38dc6170c5629740eac65b03a91c1e1788eda81cf0bb41cc80e68363196c05e82a3213606c2374c65f017211ac2738d5681ef0bc407b46dfa49e258a360c2ed1a35154e2eb85528d732fac1fc8c108d6b0b546eb4285937630cc1428bc2881f103c01346b3a3a2457c8158ae3037229e2357c6f70d5e40ac53d46af8dee42c48158adc85ff06e437b82fe8c030bbc30045f585da17d22e9c2ed0ba51ab6343874e8abf1ad425444918e4a12422a2c5211945143e119923e89df1c9474044e5811e1512231d24f13560cda1b9c1ff13562e8a19ec6ef076907060488d2682830504092865f0e4a10b41b981c1085a0dcc04a8e7d02820c14092842509ca13bc598833d0aaa15844b9840908c625e2272c9e308d61392212c14102f610b2209c091144d0dce01a842483831c048a08f6b13c6104c2388a37038217641b944e59a7a34d41188e9e87e3077c0d183f089af05341c2407380e61942204c753042211fa0a0d19f028239f21f5c4d70dd60faa182c03506090fa61f4921485ff233c17f8bc88683197c23584c309490c168cf85dd085a0d04356830509ca05e4336809505823c7474f81b50446102445c887b1a2a47740b4813b0abe465447383e70a1d102638e91910e0e10222afc87b0ffe34545718f751a2e25f45a544e582fa19b404a82c11e3a3a7c11880bd08d632144f184e5254e3e147bc42b7856e1d4a26bc47112710dc632f874f0ca246541b843eb8e4a11c42cb925b02a21b7a182c42d02f21ab438a8be5060a25721d8c3b107d50d063568be5233e135c21681790682157c77c8bf88d5b0604216440996423e8c2ad840916051a9611b868d0e4a3ad468d83830d4a225a34ac23721e910962128d2f1b7e28fa344c47102323bb437586448c2b08dc68d893d1c6a0faa2e0c237217a1a2487a458f98b209fc3408189171d15d664091c088cf00d48cf800908ce287c600861515b5119e484803508ce122c2ba8ab71a3204145e6457593c2281c68c852f1cf9123e68d8a1d1259119e01a8467091e10b2248c5d115f5123e2458d1907ce14fc24582d51ed2254a233c6f52326122c45c83f50a62186c557442d89160f9c29f842d08cd122e37a8af0885b3614383842c88cf00d4799917a8807196c14981c286df16f4356434d86de0024201834d1852287c233855f0ab6270c5dc80090b1e11042474467801200d456d8bdd18521bd448b89c308ce311426c8d2f164a28042d444678aea2d1a201ce7d06de1a542018bd70ab6186c5cd44038d2a186c357846706de39f41a680350dea17042458c35176a100c1fa91d11862124470c45c19f7617042af89988d5f1a5430d836f1cfa1a54357834d006a1acc35c848b8ab6122a35cca73176a06e493546b3a4522b5a357c0351f7617042af861b13311a5634a8467069a002438a86af0c5e019428a88711ed20b041af88d103060262357c6b31cfa1abc2ad834d1a0a29d40dc8a588d670d3401a86f515be1f6481546af86de40b461646ad83722f2234ac36f1cfa00d42e0855f205a27122e0ca1b15ae3c044df448b9662370c245448f9b7a122a233c48f06de39f42e086950abe156c31584670372185c53a46959b7e29ca2e0c03515ae156c526448f869a123c29f4467869a0dbc23389590c2e17021a6c34d06de002458d8695069a002450f908f18011a561a6803500122b6a1a6c36f0d5a1a5438a88630c360d3455e44d789ae2f32356c69506de282c356861b1dea2ac2356c2d51856235c5d34695806a0dbc34a43758c360dd234acad7158a220455b45d59c062df22acc69922e50dbe8cf8187006a00242ea894b1a322aec4b4855906dd17562ea803512a634622eac03512e22b1477c8ab683af008c0eb41f58baa07d2346c5d7130910363928db48227007c20640778056044a01cc03900ed19de1648b728c8b35dc75c8b32860b3a3c18246378cc224b423f8f0b011e0adc1f5893d0dda18240a68d888adf15bc1f7801b003e36f430786ed02ae) (ReplayFast.packedGroup 6 0x10c7c0453980d23dfc008802b01c605cc76f827301790c567bf815f01ca1da43b580af1afa05147bf815f005605bc0b6907320d2131c6698915062914963e8878c89e715c40a244518902121420d80471e3d10a615e93510e0d101625f840486db10ec83843198c222d4a18ad05912d64172020c04120dd0c4e5fb80c1062909d634b86bb0d52417483a827b24c5090674e8992844f0af424183cb1ea61daa0efd03b00223a8c35d905d025b094418c401184ea00448378129044e41ac0968f7f0a7e090401586d3207641c403388e9097e007c29785b703be3c7c6c68d8f091a0874214905d223a09445378a5084830044228906e825b3dfc008906f0252089c838812d1f8a453429f8b5f03be05a45df91a5088e265a008c01103bf04a413a84491e6101de015844e802300448358f7f025200ac22780771d4504c60628a0f00f901067518037887a41c2008cf1f018a04a40158489002210d421c8ea3042e019c10e903b003e4174128807f1f9a1df483a875904f6365a008cf1f0082077c7518489006e04a409880111b021dac2d28d7d0f3a05749c741df80823a8c82e8f1f0a4a12243bc8837108a202c03f880d0492093481d907520b2068c4908295048241b43188dfc80833c7c0ef801f008240ec2448449043a417403f877f108e20347e6907483bf04a40159256826312d425990751efa41ca05fc4890f8101de0989070805702fc06a8ea300560db40ef906b00ee02e405b938320ba0354751907109e603748378bf711ca1da43b9824904a209344108847207641645088d0f20ea18c43268c5f20d9077e03b80b9016e4e0c82e80d51d4613cc18981df11c90db62a38e2c80ef02e401580b72706417406a8ea309e603748378481090a1224836906b23ea18c403b9075096a09ec34c831317ee1da441986788627035413acea320e204c47bf4077890200ac06e906f090a41b4244906b07ae07b480491f50c6202e405b938320ba035475183130c86416413a824d06da08ac93f807686db36346c7836706da41a48a585388057037483790730056169c83841df84920944126903b20b201240ef43138902122418983d720d5077e2f781de8a4b473c5c5402b805602fe0678f1e805703748379073096613cc05f80b9016e03549c18ea320ba00ac02c8d810ee61224423906b09c6068483a44f381ba41bc838843d01aa3a8a275c1df20b1116e1ee8c88880b11148b241bd812a383420284710e4e19b42cb88930caa1bac37686d90dc208c40de8d450a91104e0b3920e881b05a41119050881705446f14405829e14948e443eb87d6078207ec895131e27f407e8aa2873b062c3b280bc872f088c1aac5c506a90e4e0958318856b28a457242898a3e078a0dec9e30c72160a0d3c1a7037a188437f8b050cd240120dec1a70dfe2c1439280950cd6450422d8ead046234f20d3c66b037a05dc0d386bd03a202540b484a90d3a38a499884691cf20ad40a68aa0834f069c1c9869d1c520a2447f4393812a17bc3c38eb11a81069e20285cd034d06f604a866b0dfe0e4c1cb80250046007c0de8aa122821ca478443978726025433586ff072e139c8a0920916e10e5e0e883970042025433583930d7a2b2c33482b50c2248440a681d715710e5e04a866b09520e4c35e839708d21e1c013869d1cf205a21cbc17f0cd61bfc66e8de70b6a1a7c3c387c88727188433487db0726025437f86230e8a1f8488e8b2924ee008c784439393c603744f18c850816141a0a3c43f028d0d36229889a86730764173814d19da2f8c2f543378df6465a177c733011237fa166c22f04d90aee33684f308262a820cec15303390a9e37c872a850f1bec69086cf233108162c684b70eed07b62bf91ae835707b40d590f483e71bdc3d141c58e0a221c8b741b181ca15c44334185815606148fc8185073a0d240558181233e06c40f985cb0cba18943088339001e07143ae867c83e706141ce8189017a10c41a48743030a0e740d88189017a23a4275862e836306141ce83490362163c0c48f5a836302ac0c2839d0e8606240d8418586921d0c0c283c7098a0b320c2c713069223a43a18cfb031202ac38d81850dde1b7437682ef081a197418b82bb189e196415386870c5d06161a4874319f61c6c38988e9031202ac19b81f303e20e4c5bb82a70c5d02ae1a48205015606043898b7d1eb102ae0558e2301ce29747a88205047605f405e84cd11de109c31740ab85da297410283491ea20e642e08317030a0a1c1a683970ca207fc055428787320bb452e8f51050e0e5e5308a8703190a1e0738035040a441409d88ef15b222c43db919f072d061610283491ea22974711823b030a200432882870c6612a40678614900319fc53086158cbe355a2e0c2ed07322a1c9c743e98f3228c21cbca2b190e2ba2143c6eb0dc2160c7ac42058b82441417683970e863db47118a5d0d22193c1a4823b0732039c1b387250c6208140bc903f123a0fa418590e513ee438c14390cc840b0d2410245c185da0d241cc8daf072e1cc4711864f05da44145249032872f0d241cc83c7040b081480c4287850e12ec408839687df05f405e431b80e6160a0a3c5cb10021bfc34482371a6204640a3922f24220c6c6c486150b82446c24842438cd6172c21f823703d6090c08b83ee901f0d4472748098a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x5c80480e500ee3c7c838801118da05740588ea3057a41bc24b8c6f0b66330415f8504816300fc94e8ca9045e11b49088384814700ac18e80810ad60d9c7bf80172012039403b8f1f20e200440a58149016205ac0b6815d1f8a41a45d4828d073641d482e8c6f22aa06448378ea30b4a1a645cf408180560c748ba86311efe41c403b8f1f098e1dec835852f0076304c1b3801720120394008802b04e608ec82c808102121e3493f8cb501f608ac8348195033209245d4903b2246191a040c0771e3e00ac0ae80810132007c8d74081802e01dc78f815d08de028c3769211010200fc0228220814708ec1c38d89051a069494e8220802f01dc78f9071005602d483780a320e6131c2bf80bd0ef609cc8358437002e05747da81590036008c0798099012e249c68d848104922ea4146907520ba12d42ac4017816a41bc83880771e3e028c83984c70afe1dec83584371efe14bc01d802b017a00440608fc501c631b43c6879724fe20c48a18cd509020fec00b80fb02ce056207dc63104e60d9c11d822d20b10306051907300ee3c7c0b39158814701dc78f8167014601dc78f8453016a41bc02a90711efe0044654849920d614fc297843713fa01944a440a380ee3c7c22980b520de015401f90710b4e12cc7bf8011005605746548481093241ac01d852f086e028c26e884524664c0c42b8b1507f610042b48fc5079210b42628c8d0a962a447b240a3816a41bc83880771e3e057422980551952126483584371efe00ec240929d0b4e12cc09d801101460284065905d040e09741318fc520b240ec0cc83ad0a26217202acea30192015205ac0771e3e114c0158d8d1b1e12f424b80b520e603040ae8ca90132367c7518055003e031c23c905d0cc20f148a08190818303046e18d8f1b1a00ac03b8f1f016a41cc24b84bd20e2114c7bf80fb195202646cf831121e63a8c02a801f20d6119c06384790a5e284c82e8661207a1fdc4eb40fb80ee059c78f40c180ee3c7c0b3913e816b125c2bf81ed0646008c00f85d702b6026c3308d310b624a8a03bc45300ee050c839802b063a131c751907107ba0304804857f19aa02d400a815d02ae05648ac801b047604e47a5839c81830f740608f7f02be182c18a828b20d501de8388f7f002200ac6c683dd07ae41ac297820f088e44cc03b80fb02623f1410890090a4a24a2108d1750ba240fc10886ad0476056a107c3d7098a01c47bf8d8d20de00540ae815f2012081c7e2820f052241cc7888cd50afe25842d14291818a12cc29c420f87ba13148b482111f6a083c0ab421187ba13148b48e030042006c07a80f30a9a350c66a4207a2b245546d3914c826304cc8388f7f002200ac6c68d8f1c06019c2a180430c22186429e906b132e14bc4c789a7086e1c448378495228103ee7bf90711b1e36340158077092641ac297849507ba13148b48e0300e2147407d820f0262074e8a0850682873a8c060805482633dfc838906b0a5e467c52986130c1a265c43e8d6f02822e9421d81331d4503ee2b58f7f0022151c2bf8fc5201205ac0a1407787ba13148a180770a0501f60158d8d088a125c8a183dd098a040403bc5011ec60f4a02ad07120da3dfc751802d00220154837843d0b4e015c3b78859026201dc634906a80ef41c402a906f0b4e3a8c21e84b300223dfc01680570ee6211c26e8481040e15ac751907120de10f47bf8011005a015c3b488650b4e12cc2c84055a0e23a8c02a80770056192203bc4bd1efe00b4008802b1b1a363c24084970926125478f906b0876015c189876902ba057c403922120122c5405e81911f8a09cc1d5914b191a41a41b38175072901562d290711efe3a8c016801100aa1dbc42c8077195641aa03bc04100560a42020cea3008240ec008802b0d2e1aec27a86a920ba41d4063827b24c21dc43ac9263055e4df478f40418bde112c0e98d8d1b1e12748a0403382ea03ea00ac07d20ba01dc75180150066012400885ef008222cc124824d09d501f61088033806601de7bf807d01c63f1403b8014806700cc75180110ff100ce2a48ea31efe41bc062803300e200440158bbb266201543b58d7d074204c6262906c80fb3dfc019801120de0054838807d051613847518bf70ed61fec08485270ede21641898131088212045e281370832136402480090acd138600a807d07af010c2218e030633467c18c413787ae1efc8a140bf8b4e158a03ed06f018a3dfc019801120da121403e87790f22042400a80111efe00cc837907120da121405f8ea30086149c03883d50886253a05fc43d06250056837906b002a10dc8384015a0de41ac0088f7f20e21e743bc8791018a14bc6368015017d04c683780c51efe00cc0089071026241ac21b852f0f3a02fc3bc8015026d04c6838869720de03147bf803307aa165c8368485096201f4098877f086a211c27086170b4e2cb4839459787aa41c434b906f1efe00cc008828b0b2e41cc2d384b302622e7c2408ea32286010c22187be8b2f0a2c1ea83151d46110c2c7c6171c050c567bf803300222fdc1898481228607b42b58315201101de09980768a933a8c81d8011115a417220dd19f0836011c24c83d71ce1106e8cf8dd2851710d41eb8e030056152420d906f051618340e9441b89a210d4020919f0086106a2a4c4351c060f5c2498041233e) (q (ReplayFast.packedGroup 6 0x21dc60f86891cc201f474381b5010208bc12f87e481030b1436e866504da0dfc0468ba90d7e13d427884e908fa020204bc73100121cfc04b808d012a1d040c84081855a04946238c11167a2f1a004c07d0cca1c9c2bf84690012020404d873681031b741628381070a334c04684f90101026e162800908da199463e827123ce024c4f940099b6e11c403e8d2508da11a42bf86650042006c17a8685070a334c165822f011a09c43e18009003600843428741021a1cfc226818e8013006c39388770c56002203ec07d2126160c36d8523012e024c20740978cca1c9c254855f059a3522040c66504da09c43618233233501f6344803520c5015e11782ba80ab1a1c85e404f92de0002020c581223500fe2e581190392076c2ef8475004d00ee117839b070500de09d91e480570254206869c802f031c718802f138d005630484028023023c1364009883a3de2002c0050012110483540099efe41c4297801100763a8c00b906d000a00b421a8227088a41ba002c03b1d460014835836d000a41ac01d801720da3dfc008802b20e214fc297898f0272152c0048481090e3c7c00a8483191e41ba00ac4810e4605ec5d2880308cd002600880050a7e3dfc83590710a5e263c01d81390242005c836800920e612dc1e58ea3005a0fec413883110421dcc22f828117ee15ac8048fa11e3d0026002906b00763a8c7bf80110a8e150409c90710a7a14bc21d898e800b0014004803f20de005c83683d500763a8c838843d002a41cc2d38b95233e114200ac03f20de00ec7519071087a00141ea801720da00442a385410272263429d8450800b00ec751803f20de032400b906d034241d425c83d51efe00b4008802b090241c421e80570ee6211c40684dd20ba169c839854709962cb409c9331000a0902004c009007e005c7bf8b7d233e00dc78f84a9002a17b40ae815f0d26055c80440378012169401f906f002e41b40d0907509723dfc6c68d8f094600dc0ae873702ce16d480481b120e500de2d2803b1d4600dc03e4009807e41bc1ea801720da467c4748451193610640048bea807f00ec01584bf007e323c0208502807f363c6c6802b007e3c7c25f8481093a467c64d81d30076077a01fc49f008e00fa01dc03b088600ac021806702663f147bf80e3002e41b4027906f096201bc00881a1042e087483a903b20ba09ec06586991dbe0be40b9817120b241cc83484cb19a500ee2248f7f20d600ec00b906d0796013c837848320e214bc21b83fb105a1e4c008853f131e2e4c09984a71f8a038c02a8c6c809f111c027913900860c62027d071088e005c7bf801120d614bc040804f1f8a04cc8a68f310a7e2df478f89492066057c804404fa0e241ac22384bf1b1a363c10b903b009e20ac78f404f9efe038c027801720da0f2c01d806f01361d5c3a587590f36025a04dc01720da0f2c2438f7f0a5e00ec05183ff01c600440db810b0f1a026c3ca40a39efe20bc413809b8eb2488404bcb1520e609d44664081802e111c25f802b1b1a363c040817b191e0364332882b0955020629f8f7f20e241ac2978447002e41b4008802b00ce3cc4369898f003e3c7c1848781090e259c30c8611133626bc4d38c851b7e29ba03ec01720da3dfc008802d019210a402b906b0ee6211c26e8481090a26a478f407786f6493a02dc5b3151d01560ae884c807f12fc01f8fb1191d00fe250827d1ba9005e03b8f1f00aa00fc00b906b0932110c09b401780fa05741ee84c5002e402402d907302de3dfc07280771e3e41c4008852f18da1e343cb80af10b605142b58477092e41bc21b80be80fb01dc78f8055007e016c83990711efe00440158099092e1264837906b086e169c29785630b4e12cc21b803f005602642408f7f10aa215c9108845162a13747e280cb10d6417202ac05b20e601dc78f845300aa01f202dc0771e3e00ac6c68d8f00b6126c04b80950136020489e409b80b601dc78f8097012a126424b849b002e40241ee906b20e241bc21b848100d600ac6c68d8f227a04cc7e2804f02d6112410e8fcd20ba066c83a409780ee3c7c02d84990a7e41ac0158f7f002e40240728481092e41bc04d809702ba00448388c6d0f261dbc15e8ea3007610dc297879710620fec1e6878d015e16342298d8b225611240a2813102d63f1204dcf7f20e214bc01d8437002200fc0228ea320760af43b588290ff6100468481b912b602062a3813880b7131c7bf80172012039403b8f1f20e20044015808120d6016c04e809b019a057400f8ea318da182c23b878d014a15ac5a2405b810241ac03b8f1f002200ac124805b003e00fc02285091d4640ec318831d04e608c482c819904521f4c8e782bd00fb01f4837405b810241ac57c805b098e3dfc00b900901ca01dc78f9071002200ac6c68d8f01320574636878d015e028c23d89cb063e15ac0a280a502d605b431a8fc520d23a8c41286b081471984318815d201200ac6c684ef063a08c482c8cb520d22ea41df865314d632941d1408180ee106c78f405b802e01dc78f90711efe00ac040857d0162016c297906b0932499402380a2816302042be801700ee3c7c7bf802b005200ec835849924ca028e8fa8d6b1bc5016e7bf80172012039403b8f1f002200ac05187a9239e1e44058810920d6057402d40b180560c7404084c71efe) (ReplayFast.packedGroup 6 0x4fe034806d018223d49618e42818300d4060410781420034034806d1c9a3cb431a8f2881fb18a447d40eb8ea246da060c255207902d66e28ce4813f198411b83b0813b0d744a1408784aa416a040c06b00da34aa033c6eb0a36145c28c81990c1e1394013405f8692050a021cdbf09160f9c29f80350e2a361473e870506ea36ea00fccfd19d61a64683401d8d52007401a8007059e05f430b82090c92352414e85930f01007616787410e52078400e801f0c5605f406084d318c61b6463a401f8d5200760f0865b059e1d0435f86830d020fba003c62b0c5204a400e801f0c4229743948741008645ac92f80071cc2017c91881270531017e792848c808718ac314804300be188452e82cf0e820eac0ae85730fc2019c20c899721aa1eac05683051771017e3a080dd097e027a00fc01d13ce0e6c314866f025200743948a5d0312060431085a5059e1d041d586970c56007c33286670d4602748cf8c71016210647c58f971f3600047c9892f096a12243f5401f8c4220ec35f80b101690076167801d00be007c04384ed09ea13f4040827f19a619da043c65b0e82119435f4081803a18ac30b81d4803f007431586290e82007a003c0b1000d017e314805e80cf18ac10b820b132e3cc441a405f8c561d0400e8181003f04a40218460803b0b3c1d586970c5218843158617003a007c185805f0302279c0338529053242b4765832f06620ccc0028221118e425c0d1846280cf279c2fb82cf0e820674730853f0aea0cb40cd405fa33e04a4314862b0c2e0074310805f000e019c7cc80810532175464680871ede04fc5ac8b39169a03ac5b040679f321584579405f803a185c31586210c520b3c094896f0e7a03f44b6894b0e0a158438b88b910f634540da822113560dcc55f8944803f04a43148621003e017c38080b119dd017e3108129003a185c14c85f7024e460c29080ef12a9007e0948629003a17dc315818100860a644f381810c2e18ac31082cf0e82007c3338373223a3cec6c88b3709a63c0a021c701132e37e200fc1270042006c45e8fae803b0074315812901aa019c00f848c803b04a4314801d042e18ac798820b059e0eac05c844f008605740c0853f132e20d2021c0b900ce006c05d8f31059e1d3c3a0925f02aa13b4021909b020e3c340b04043859e267a00ec62b042e185c0ef801b003e010c00e82cf01763cc43a78f312266380c7868ca11e12058200ec2170c563cc458982cf03be0074122805f041607b492481c683db185c59b89e682c3119c0b041df81aa019a0edc66506d1072e04a81cb1ed5037e06f84ff0cda072a0e9c667059214da0dbd30104e1066601286610bb208d40cc41b1804e4844933419d8e821d820cdc7130e020aa448e41998ca632fc32b40d79e62035c033416182c228220c6c50f03c1062e6778cf10e6d05ce20c841f008e0ca20b0c9a1156a2f3c0b08b4282e3040c29a400b864a002a052c0a502ce062a0b5c4db1d7a3ada0afc03506c9056e2ae855717f105660da835a8297155433a40c5818a0e820a4c66104dd050e0559044826f17442a941318bb217d202dc0dd00b504961a78600821b0d2c3e6410b832e2652084c02f263503ee0d389e481d7155c45d40d981b22ee2071c02f1c8e1ffa06cc6230df62f1c30888cb100903461a48cfa819b1d8c41f887f1d860fd42dd833e81930ae416640c18fc21b641b840bf858244141cc8349062e0f1c78e874302ce033c3e6818c807f00fc12140b599de0b42058c96f085a252a052c1671529028e2bb8c42813728c453383e90a69025e0828534810302046538fda810f26d45f68557175502064a88a030aae284a03ec5cd0be100260048035010e025c040801d05da45e403e857f20c501f603e809b0cca1adc2524087813621ca040c07d00121cfc1f5809b0cca025c04380810d6e355a040c07d0e7e025c00480a3006a0fac3109063003e249c39c8a9b0e8200748bc82d708a602941c48383044604946238f9f010102960928e90810f02dc04387c2812f00d404d800900fa1cfc1f5809701d5028e6de809ba33e01f4052809b047a028c02389fb0c8a1a143538f84814b01f433280a5016201f400486210e7200d41f387310e4e185c315841f07b602d47538124816b1abc62340b1808e1adc25440a5806a002403e86210e722a6c1f3846d012e418c00e892722f20bb4092861707a1028e3328471013612a411d8d48812f01f43a087310012418c28e847108da249c9088a430e262ae203ec62100fa025c04dc66508e21e9c2c58655033a1a0c1518d491ddd025e03e80970146049404d40a38c2e199400480a5014613a427c86bb0d5211f479b8d488147199425480a31aad02960a887d9058d026e30b80970012199404d84a90146355c78386db1271028e0688e7e8137025c27a84d10c521c9c3328c9715b218ac04d8fab186e218c2d4409b8e4e398204bc66500fa1c9c64b90630afe1f643134081944a2b8c8178c0880fb1c9c332807d08e20024040873708d21b748bc82391a921994805884a81031c9c2bf87370e06418a03ec6650e4e1cdc332807d095212ac30b913880fb1b6c2c4837b127201f427a84f90322475c0c6407d8db624e40048665019e355a004c66500fa025c162800904e209ac046822f11b2352435f40098012199439380970e6e))) (q (ReplayFast.packedGroup 6 0x218c30d8abc819b4644382871d030e3ecc2158a628197467c60340a181423eda006c00d0211030600689568073003401c40bf801a461a05ac00d12bd02a600687ec814300343a5409d801a1e22043c00d123d020600691ca808b01146fc4077837239ba033c0670a7901d601588151e0901a6109910c808701a461280430c5a2eb2034c043175a186c8168c1a808701dc611806900ea309401a8acf0df6010c4c39015182901de03a8629184901a60348c2500eb010c73e4069936e467c3118c17006a2b3c0218bef07ee3d5c30c884f1c16306a021c043182e01a43118c24808710d4021836100e9010e0218069184a315c60a854f00e901a62aa8074808701a41ae8b7f008601d68cf8bee80d31094612404380ee01a4612804317a20fe40a5862b175901a631480768087149c38a8043006a01d2021c0770cca020460a80430aa229b438e809511da1b240349147159d01a600680770cca02040218a6d182a02541d581410aa21c7447686c9117221ec445845518421c9428588c110ea120434b85270bba248c77e834505ca2a244db85d70b5e16ac0348a0d206e032c2598175086a29c2040c0770a4e00d45678dbf14da18ac16280fa80ef00d403b8c250a4e2b3c03a8dbf0fde29b40da848b1cce0fe47828bd080ef18b403b8035159d01de6118bad07ee457c0da81b914da020403b8bd114aa308433080cd1be5020604b8a1680ef19b434e8e2904460a7c0b58c15180a40f461081fd1bd101d65f78a17159e041468c8c2480a7014c12782511b51014e6ae824d1ac1011600c8cee805312dc043809d0052011410d8080808b014c25b824908b6436c71590bf00ea01dc7a4813524aa42841259055008a27740d28f1b094228e439b83c3241d01de1248251049a415468890a080eb12dc22d90bf24aa09245bb90a1049a092c7a49055008a277432f803507e100a604e8087096e12ec054858d0eee390403a90e500a601dc05081e711320c2c01440a187ba03c42024029865642342a180530de20e2c2e8864f0052380c852843516c901d625d8087013a163425b8777049201d405090a51e9e093c1269057218a083487240a1897639042c684b70eee092402983dd22ea150c2c2854b035e0df40298404813b12ec7fc84b71fe6116c043c4b31fee014c25b84b30976092486e9109220238cc2a1854b010e3ea404e84351c0601dc303409d896638cc25b91010976442402980a90b1a00b403b86f10af20f9485180ed177e22641858b652115021e259813521b9020622d90da80ef0c8407781e680df3404632812f19b501a604a866d060e3de425688e70b6e029a006c00d00d222e48c88705126a1c748cf891b0aaa186c486406d848606d417d82d7082200fe01f85fa80d7074405f40698ebe003601a806900d6467c006406b813a01a401a8d2d11f101a6034806f11ed01a6050806900da01ac69d87dd0f6e33d2035c035128603f405086fb1bb50036006809d00d601a446e88f91a722412037c00d11c601dc035806f00d2249442e850d233e246a03bc0770102028467a87b305a6412c6e1891a8103028437d808112860274037806900da240c4858901010e1ce439d893f125633d43da87b7107e207467c83af12220e24344880f12760d5449a408781420bdc035808705be246a050c00d11c5020600680a1006a020446d40a199ea1ec43a488df00ef00d447e400d9286027403b803512160034314806900da23dc47e893f0df6243a006c06f018201a405a800d0142331c0b088c8818302840068925228605540d38d131261028605a800d01420384035806900da0304789823722e9030605080b501be0dec74f8cd90182204a06fc50f029a02d400680a10e523a1c07081a70222037c05b80bb232a23cc34e8e9f23363f8414781cb1d6a044a06fc14d016a003405080e10222037c55081c108fe45d206fc14d05761ca474380e10dfa1f8424980df1d3e1d4c1be8d410e3e3c52070c1a70222321425483e701c224ec6f78930818301a403683531e4d0286394800d0fee066a006c0b51b6600340d380b5014219b439387f700de01a40368471037a12a479582950c3219fa050c06f00da24c47cf893a801b1c9c3fb80b51256003449f89110eda01ac03480c109b211cc5a88f18801b1c9c3fb892b01d6041c2bf806900de01b405a8f2b04622bf411a87470dfa13bc0a7815d00020bbc35591fb1ca600347a2804907aa009a006c0a1001a01bc03486351e91041e28e870b029e467c39387f7016a1bf40ae8069192611d40ce88390332052411889131fa62ec40838000833b324c23a86fd09de053c63e82ee83331984037806900da1a1c0cc8f2b0c960c6a0ccc66108e61a448a2826c816b059c47a81990e72199c3b091b900d601bc49280b51235066604a8199033724fc035806f125624944888d0b233e20f4691891a8333059c4958199127e02540cd84d91221066e37e806b00da406c1308de70e4240a20cccb1f1999058649281558e924634035806f00da15ec6b189028287182408c413f8112023c04a840b029a08dc4968055033218243d040eb922224fc060c93b00de01a467c883d11121d24035806d0c8223c44814077827e3014060806f00d201b4394872711ea01dc65c80eb199101de47a92c70e4e1ca404a928f00ee091c02e80bb08f5) (q (ReplayFast.packedGroup 6 0x5bc27940538dfe1bf43808703129625bc0e2873c8097053c0cf80590ee21d643b4804d0dfe1bf4380870304ee014c0258caf19c201ec4a5896f0d8a1cf203dc0cf241a02bc0ae81671a66039403d8d5d052a3f948a98d711af605bc44e407b8dfa1eec656830b1ad20edc0af404b84ee48340a7819f0dfa038c3ad830b02be0eac1558249049601ec0c087010dfe1bf40258149188d01ee37f86fd0e021cd438180b10002339c06786d71fca351a029c27700b21dc43ac876b1afa1bf402980e301860c2c1d5815e80a71bfc37e87010e063384029815d1296020c4b7405380e201ec06280531fca35c2069c0d3029e004c085819f00fe019c06680a30de6045430d8101005e01647aa877104f21d648cb82b2805f00b40178ce082031bfc37e8703049205540b58c430aee04020b5c70315ce1bfc6df8c4482ab1bf43818ae70dfe35640dc8c43205a30ea08ac21501a5040637e870315ce1bfc6218101022a44540b9876900ee48342e18718822b00b40188e6c82031bfc37e8c430e062b9c2de8e1b00ee220c59587f5069e099c18040d38dfa1c0c573814f0026042c0cf807f00ce033405186ff044206d430d800504ee034c09493210ed21dc49068759055e092408a8c43189a04042de819500ee35b208acdd103ca03ec8d4811481a71c0c57387310e021cd4069818a8217066c63240d3939e040c607407f819a028c37f86fd0de610d403f8c7701a6322c0858c730c5e17cc5a489eb18c1042e03f838c81a7004c03f8c95086e326203fc01300fe034c2b28e3281a701fc21a86ff0e02106400980a31b320334379873507aa27ac7bc88a9199635d42f98b4880ff10d406680a30dfe1c0421c807f1b2610644f58c9b034212046598d591b4a09ec34c8d1e80ff10e403f8215033101fe066843d086a1bfc37e862f1af217cc21e8439086a1d6c3e28d7d1c3e1bfc3808419090201fc4f58cce819b053c67580191bb903060518013029e32546cc8dd91aea067c0fd875a8147004c05182091be9028e10481ff029e004c0ce819f0c0a1bfc37e862f086a028c8878dc91aca36b406080171c0202ce318868a81471bcc06686ff0dfa18bc21a8d650f961dcc423802f029e37240f781f10db21cd462680d3001e028c05986991c02133440c40b38dfe1bf43808c0d0166310a051c6ff0db21bf439a8703049227bc055810b054a028a085c6ff0dfa1c0c0d18b8481673d540598ef309bd040637e86ff18861c0439a87032382191c6f584ad05d1034e37e8154818300bc37e87030d322b9c13d86ff0e023d5488a81b90ee6310c5fe884713e239d42714053829e014c65d8caf049632da054c0dd19a5004e22280a902d6053c37f86fd0de618bc2f980c118fe31cc0858c8b097e17fc3028c9f18ee1d6c5a487c518c24b3406981010a063244240801319a631ea085cc731932053c63f86ff0e021cd420c849f090209c463080df00fe139c27b8779250e02f43ad829718ed03060b58bf30dfe1bf40a7862f0be618142ff80a9021603044f58019037a33aa060c06701521bfc37e862f0be617fc302810b087607046c9875b241a1da4060410b897e053c3798ddd1c8236740858b490f8a333c96680d3020227ac2818e2b1c3e12040098cd31b8106761048c82815305ac5f9819d0dfe111403386050bfe12fc2f987010de602a40d285030832034c0d781c1829e31fc21d8dce834b019c0ce85f3029e069463f8de51b0e10ec79a8dcf241a127c3b48cbb0dd233aa0d2c19d0be6069400c81bc835f06bc21d8c77169231820dec6f319c62d2400041af8de6364c5a48cc4834b019c4f581a51b2610ec63b41a58be6065c38c920d0ed22b44060c6fd0e0249842b083568153053c0ce84450bfe18142f986f3193237747098e411b3a031c13c8f3516924a1c8ed8ccf020238ac25c80a9018238f42a38d2881bf019c38080df2039068e0dc8a9e833b1bf437f84450c5d066e00c8c9882d708540b581999bd61c0464d417384ee07a488a416b99061114033843b1bf105867d38cf282ab1a2c0df8e00829f086c02241498dfa1c0c542836f15d103666208673188901d661c87e91875019e0b08bbd006a2abc06c8035155e1bec0338bc102e605ac0a488af0c52178c5e2406782e605545dc814f16d6066403382ed00ea210c247407582aa398c5dc4067829e2dac01a8aaf02aa2ee437b817316760b6c1c78dcd036a0f9c0cd807500ce1aca0cdc035155e2814817853f174d06665818035155e0b643848155177237347448a8b07ce14b4285853d174d05ce0aa8bb902e60dbc52c4173806a2aba0b8c10301dd05ae01a8aaf02d605c46b38a5882e319b45cd87330292467c7258999174e0b540b8416b82aa2ee20b0c619029105563118148829f0d740a4414b8112023c36082ed08fa362449e814d0c1105265e38b3101c22f1a04fc09f0ba224f2097c2230fe5030e06182510555044e1798df081bf155406f410996b206e454c40cd91960332083cf7902e503f61ec834681f703342f24009801247cc83140f18dde2ae2077d1990da21f8a03ec40700f903ae2a281c903e9038689680cda33e033206fc55b17f103368c887050d961b1c38e80cd180e03842aa8bbd01be189461e40cd819a1c7430d836b14c5038601a853081bf3bdc71d40cd819a1c748c887050e2a) (ReplayFast.packedGroup 6 0x47a057c05103020b2433384ed09fa334c7ca40518e82199c057805100b102be3158003015e037c4cb87410cce06746818058815f0b243a086671e5e042c08686bf053602bc1d4410d8e823cbc333830f0389042e33387411e5e060c92482c9021613a433d86be8217199c0c18a5d02f20b240e9810d0c92042a0e3c41921a9037e06f81c2838b0a2402c41c38c42047c6258044838318846b38044837f18440d64045808a311a07ec04501f903be02280ee8213011408441bd808a0b820dbc04513a1013e022804e8137011404d41af808a0ad20d6c0451899069602283c08347011435c41a1808a1e620cfc045050902b602280ac833b01144b7419b808a06fa0ccc045163906560228a2e831701144a04175808a2f2a0b9c045161105be0228ab482db01145b7416b808a2f520b1c045158505860228a6682bf01145c8415d808a31520adc04517d5055e0228b6682ab011461b414f808a30420a4c045148d05160228aee828301145a6413d808a28f209cc04513f104d602289f4825b0114515412b808a27a2092c04513d9047e0228c528057233c46482d30e9200aa08dc04502c647bc6234119808a2cba08bc045150904560228ae882270dec6ad40d98d3e010a03ac0d900e9038628b8042808b03841dd8044821f070c16140b18cc208c4341820080a71c94029893d02322d8c08c8237016103962c3804281071c9404180e4814714ac051410d93560d3c09286de80cb01941a7811f0271042e1518fd080af053404a866d1d3e06dc02b4107843e1e3a080c5830085035e09280c0810324542cf405d87e6019a028c179020e1cbc160826b25c209c4047872d0e4a014406b8101078e18ac14992230a3e1e143454051820e1cbc160826b25c209c40478e2904921f1c2fb87a500a209dc393872507560edc4d2805d07fa11ec4de8cb11c2a0202083c2170bee04063938725076e45d402e4081895e0202017c3f7005d03ae176872901d6276207ec101021a03f44ea8c10820300d457440fd82f228aa077cae90a4e040c08d80ee81f719b404e402ba58a06d4015400b801603f207cc00b0ba503a600586a481cb002c24840e3801613ba06fc00b0359034e005868e819b002c8b140c780162c12062c00b1305030e005874c8183002c1da40bf80161f8205ac00b077902ce0058d448163002c1c840af80163dda051c00b14910276005913a8123002c783408780160f7a041c00b1c6d01fe00583c480f7002c63a406f80160f6202dc00b22810166005873680a7002c378404d80161bac19e403f85da00fa022c0450dea184446580fa80971ad4033404580960114026814108321bd44048e7a809b1094022404b921201168cf806723861554600403182961d4a016c55d00cd00a604884a880431bdc4678e990685005e1fb8016803f0fdc033401d801621b200cc5d9004208f4089811702ad004e2e58f910b9a173c20b92128017011410f800a801b10dc033400b801618ac009400b801a019c00e8013029e1cc439a800b00521afa005c00b00b60034033801d0e02002c26080190876053c67b8ceb093e44dc64d91810be606f45f9401d95a2003664c800b029e1bfc380800d1bba387c20c89eb07aa151c2408ccf1ef234a4680802d1af100360a78ddd0026163c0058067087238cc00985471a521aa4720827b00621a5c00683ab056204ac037400d8016019c21c8e33002600343548e411c5612e41e583e70e6a12ac06385471a5209ec0188df9042a08246bc8d9d032e03a466081671aa1003602d800b80b2012c0298067008a042c00f80130dfe1c0400685a509ea13f420c80830d52031c02686d50db6390413d84bb0a9a04d40058e1302ea04f404e400d80b2004c00f810b00a601ec35480450146390413d804b097e01fc1ee820500461b54063804d0d2e1c0438186db0a9a08546bc81352532384c6808175010e095c00689530492333c00e84128147019c041c43b003233da03fc617086501ee02c8053003e004c34b814f0dfe1c0420c849f07aa12047bc810717e6037c6678d1f04e61e7a02cc05300ce007c2688013029e1bfc3808ddd038210641ea8c9b01f213d408380de809738f40a78de100a6019c085801f00261bfc380843b1c42106424f8c9b090213d4668804b1af5014e222801e8097056c096402d84a20e4a00fc02d003e3262016c01f1c66004c00b814f00261cc439a86bf003e10e40d08e1e803f1b5436d810f003e004c64a8731029e1cd435f862b00ce00a60d08564803f1cc42dc801f18d6320c09a80130dfa1c040e6401f802610f400bc62b00cd004e0228017026a0d7c1a7812901a6053c009810b033e0334051801f003238cc6ce8d290d3239047d389b31c25007e0a7819f19c6007c66d89b302c1005e009801719fa033400980a3002e366413b8045029e042c0cf807f0dfe1bf438086f30e0600b402c87690ee20854057920d0eb235d406080e306161c240af80b107560edc0ae82ab0186383c6658e27061a059c6a680e502da02d405f81450032171c22c80290a220fb2017c61b00cd005e03f80670c3603340698699008a053c009810b00fe028c10a802f002e007c00c8e40802f053c0cf80590ed635f43b480af0096338c6ac805302ba1d5465980cf02ce34dc072807b1b0602cc00b407b852a3f948a98d951b42)))) (q (q (ReplayFast.packedGroup 6 0xe140d68223011222340d183028093467c024405185da0ddc66c8268809303841c48009030200ec02286f700f60144004803b0302011437b83f9009101ee01d8055008a01ec17683851b12088c08f85bf20be022203dc009030205ec03d8ab90dca0bd4093854c8113396c0ad407b8dde0024394803b070a030c0bf8cd3084e10c4317405582ea00240c0807b02fe043402a847d01e2052a03dc383070208bc3778d3d021a010a02ac0090302031c6f19088801300ec02286f7016200240ad8055002a117408f85bf00f6115c8d3813b023e467c092920480f7015401d804501fe039202ac00902b6055401d80450dee057402a807b01ee467c0a581a3069901ee004815d02aa01ec08f815b08ae00ec022815b0dee226c8cf81a280f701540588661046e36241c182d705ce0e2404f807b022a057c0da90ef1155015605880b3046e174402a893d011234d42ca40b381fe04ec004803b008a047c03fd19f00af056c0a781a302dd002605a8009017e1d14070814d0cda02c439483bf02fa01fc0c68e9f1c52015c1be81cb0e1e02ca058c0b101fe03440ad80e1812a05a2068c0b101fe06b401d8045090203940ae80e901fa047c0cd80d104ca114c07081a281cb00541c18381044608dc377811f1cbe052a058c0e5023e03f405880151a363ad416b86810d06056403d40fd8076011405a815b0cc206b42de81550e52057407480fd113e21ec2f08e1b034606d468e86370e8903f611b806f0cc21a6c3508671053e00460088efe816b08dc3308729012a02fc0048e9f0e8a02d415b40e5835a055401d804501ca056c33680bf00121d140ae80350bc60454427919f029e03f454681b681cb00ec022845701a200548cf8155035a16f40a7850d006a04543ba8e11036e18742ed811881a318c402281ad0b7a0574074819b0c7500ee308803b0c4200d408a843f023e069c05ec1ad033603940ad403b8c4200ec39480d110d216d43a2403b821203fc068803b02fa042c05e412b8c22066a092c50d029d04260df843f0c4217cc0cd811f0b8a06040d387bd11a618941118071033e18f4448815b10823d32074c15d09b2055206cc18321b1034607f80c901b2010c37583e301a1039631f8a6481a319ac0d88787158e17c2064c0ff01c9002600e80950e72005406480e9031a002419c81d91a922a82004c01d0e7200540748009012a032433687e4818f025407f8168815b02e43eb4079869202b2027c1bb006a04540dd81c50376013c06881b703560d24003807903361a2c7cd407980be00d40d587d510c205243088108809f1d0c063919f01a206040dd81250dae061401a81ab009e04540d28e1d027a01e40b94125837600d409580d10356072409a805f024907260d5886081a306ec01a81150e86072406883991ffa00d408a81ab05c6055a0e4c1bb039107367348118838b071408c41c9823200d40dd8115038b06ac545412595160492056c0ad233106ae0dd8189030200d40d4c115020a04b20c4d19f029d060e86f857120510386070814a82ef03dc080417581ee010a0b7c50d09f5019e21c806682db10ec033416b8aae019a0b2c4db00cd054e21e806682a3153c03340438b0a010a0a5c589008505162398042827311d4021410d8b3a010a085c5a10085041e0a9804281ff054402140fb8a46010a07bc51d0085037e0d480de809b1b9c0264007806a001a064c6670191037e0f781aa81bb18440224037952e00dc8cb40cf81fe0d140db40c5806a0452058c0151ffd02be57f8044815b0b6c16c8144815343cc2b740a38032024c24c8f2281031354033407b94320452037c2f509ad016e54d838905da0e14395912f02761ee409c819502c901468cb8b7a8093465c0b64031a3a2047a00ac2c5009200c400a80032485012601880150006012405480dd0326078c06140498e7e0ee40c94031802a199c9418049073e00c4310936f0296025408f919f084e011405691d08093000c00a83a7052608548ec4031818a000c3338048802b188400a803100a2000c1d28d5b1d3e3c3a00ac667000600c40288015074a356c0088f0e802b0144022800300620e8c67f83a51ab62b342f38f0f23b206d4552811f002a03dc058403180a2000c333803100933c3c0c88f7b019e02043a981b5023e1884552804480630e24001866700620a4c06491d91826059c0da838505ae04543f8815e8063016c02880030cce00c40db81930fb6033c04087530cce09b41bb80031e8e00d4310919f015e01ec02480a322d9012639490630e263c34024806f084101ee0ba816f0eea05aa018c0030d5608fc018805100b6304c0bb86210d5602bc03d811f233e037c26588eb0086109c0228067015a106486990d11d8a435c21e856d08ae3a0c0ba40df863a2902057cf730012278a03dc051000647ec355823f05da082c4c0405b80b61ca403d405b80b617dc03d405b8006356c02d405180060144062873f0153199c4e9405180a213b4054805b842e4762028c6670bee016c3338003018a1cfc4e940038e820b2402880af01f613d40ed8003240602345d48d4e8007014405780fb0302037c315800304fe061c0ce8106815f014406f862b0c42199c0568419015e09fc04e821f0f9d02be028818905921d0433380af0d7e19c4310862b01be02b40288181008a3e541118ab308ca) (q (ReplayFast.packedGroup 6 0x6dc017802b004239940da81eb0f5a10542e5872501ad00ae0158045006200de0dc811680633994005402b806a2a6c015800a805f00d454d800b005e00ae0158114805f047c01a800b004e045c112811505b600bc0af807f00d100be08f81ad0bfa222c44f861f02bd002e0058156804f005c0ae400b80a2002a010c02100120002010c15f03320cdc0624017802e00840a781550c5618840a886cd008900860a78035022a3e9400b8021012e0b8c096810302f606da010c621008a005c0108057005e009c0a4402f8c42011439f80e30061009e31080268043005c01a8097004204d40dc80150135009e8588044802718840094017829e188400b8044804703dc0218101191a231200dc39703590046008800903c100667a880e70006388c055819b023e088c03580ae802b003c00a81c3006a00ec0a7815f001204b401e80450dee00dc0678058802b003c00a80091d6a1a0415182cb008e1d4a007c02f001e1d4c23f820d005e003c3a98237004e449c23f801901b6166c0fc8aec803300bc007847f004e0bb46c4800901da073c00d400f805e009c11b86c10cc2002403880192342003c049808501523e5414f805a801f0024017802705da362411b91270d82198401e8729003603d4041800f0dc22694046847d08d6195426180a50a760194069401b85da362411b91270cc218240a1800f0082020a00cc02f004e0bb46c48237224e198400480190036008c083803f013202e4026403f805e198401386c1046e023423e846b099a195200cc237001200fc00c868d023900fe00482ed046e1b04193866100a61824042821b1f29009e004802f007e00d408a812d004e053a023c23706fe0bd41c1805f1dd900fe11b8661007e1bb417a865700920e0c204804700bf021492281392421012611b803f0dda198432b8f470812011e05180a8807f08dc33086951a3602dc66c829b1f2a1d4c0518654805f467c0ae803d023e011437b802f035a22bc6e685e30cda068a017c035007a011437b8009119e463c1698115029e01640179000807b031401e85270c42012201ec009025a188401f811f008e053c37d9193119222240ae88cf05a6227c442830b020a40bc807809705fa0b7436786cb036a00f41f385c902be062c0d6819b1d4217e415083cb0141011e17b803b8076053a01fc2f70c42051c01f80468093053c01a81150092057408f815f05ee1bec2118047111e0bb407581ad244e088c3c5837e80931bec8ad806c808f062401dc009022a04b4013c10500750006000802700220962013d19f0002012402b800b0cc605740a78b7502bd000600080c505ee467c01381a1038206ba013c117000203140ae8621004d000602f811700f60bb406286fb05ee022404780c50faa045c03d82ed018a1ca48cf81b5037204c402285cb03d603041f382f1008e14d40de8000811f017c08b807b05da1a5c06282f70df6047c46782d301124494022812b0df61f548c9889f23d60a1a044d19f033a0654091834f167e0f3a02fc05f00f501fe0dc80dc80fb0d7c027407b818a1bec46782d3039a03148cf82f700b306a40a740558f5e011201dca8b0231009e17f80448027096c022401180ae1974005c7290016004404e803a80230044005814f0df201240af88bf02b9004631080568017015c00881b50012004c2f884170fce462401a81150e52002402b8011036a01f400985f1082e1f9c005814d00aa078404e811f004e484431086fb0c2206b40cd80df025e06ca009c6ed0025004601a8057237e015c004872900b20274008800b0e5202740f085cb029a14547758d7300a9016602b8621009204540af815d0df62884395811905da0a9440f87df23d1015e01a8115008a359c0244055804e08f4535865709923912028c7330012197c08d404d9c8a22da024c009022d00ee0628035153600ec0a7800901221d143108045022e06e43c1872b036e1fd4898802102323da400f403b806a053c077801d82f206da005c0ff0015004600880090e5201640f083bf07021bb405640118012078400883ee80171ca402c800b003a00ec3778381070a0a4c69e403b8b6a010a00ec10d02e9002e394805900120784008800b028a03240a584cf06b100468ca838507061bb41d9400b87de1d1400481e1091a03ec09c814a801300240c0801d029a0124089800b023e043c3308cd913660042005c01d00120604024811301fe04ec01d80450016336474f807e80170074024837900120604089814d0e521c4c026866d012a1a740058c7c809b467c01d8045003a03fc09d80568093467c0248d1b06fe088c117803b008a002400e80ff024a047c09d86f7240a16fc37b8d9b08a6056c12989e28093007407f812500760114939803b05ce045400e837d05ae03fc09d80450dee0b4c024811f05f648140da869d02b50126169800905ce045416b801d03021ca406190b70cc204fc23f401d80121ca400e83831e820e0417a817b024e05a413080590b6a468a00ec009009201342da801c809b00240248051030201543778385157208cc026405580120124028803b008a06046f1811f0b7e015403d833900de0454111863f011101460c0808f0c0601440bf8ab9099611f203dc7290012030c01d81811bc6015402281b1233e01ec55c82e7022a10bc05e811e80f7047c2df82ed01f2) (ReplayFast.packedGroup 5 0xcd4176805a8093006400780110056014401182211d96022c03381c6804b003c0018021206200240348019000e467c027802503ee017c0244025804a10ca027c01d002e05940a889ac80930124704804f137e05944ba40498092008a027c04f0531015605c8025000e10ca029c053003e0152005c00b032101a600580a680030bac0004065801608fa031c00b1ef5017e005894680b7002c1d240599c96000202bc98700010156005898a80a7002c569405180162d7a027c00b23f5013662b80008093002c7a3404780161f6a022cee10001010e6ef800080831c34000403f8e16000201ec00b16f500ee00583a2806f002c5c040318016292a017c363000100ae00588128047002c0c94009800218b40008619000243740118df7233e380c0158ec902da434c89b84cb0e1605dc06c802d0a4204840798008805b00046ef8733248a059c25488d480570004701919f0046377c314873300c60184311802b18ba14cc86990e1004e19443048121026d00ae0008e03004602ec21991370c46392c1f090d30e661d9c34590e1004f01d400f88508047000400580231d9223a48fd40238002002c00390dd02da434c89b80b911d2064a010c8e9000100760b5802d17f1005e8cf80010c462fe4614801f000218646e68c2c802b00540088c00802b00d4000801717f223a41a8801717f22b1458b8001130e005200dc3510001005e0058001002e2dec2d286f7006a2b1400c8e4b0c5a18640b28c07185e1ebc14f82a5036a29a48f3822306aa302c11b8b4f0b5a337c2c680228033002c0c74017800218a4607401585b2254c8cc4013803e214a008c6230001003e316800080170d740004009810e03348d940078c320002001c6290003467c062800702ae000c17b80590df61cac3fa800b000200640e6400780060bdc02c88608007000c0048157001605e40db8219029d000e0058003030e013a001c0070df6000c458887502aa05940a781510b5d001e3128055006e0112001c00b02ba000c00780070022031400a81610026050200ac0c5002e001c00581030039001e01a800b000e005400bc035022a05740058003000201e4003401586be0672007c00700fa002a003c15d0016001c0db862b0c4200542cc800e802b05740058003006a01140b18d6702c1003e0ae862b0c42011400f86cc8017002c0a7800f018a1be439587f5025a3f240ab400f802e003c000400b804e002c0af8017029e056c00a8b75022d005600a81571be621fc01a8115043239940db81b500420a7c00d811f01c605ec3a2401b8df23a14022866b0c22006c135402182be25ec153400b806a0454005814f0432))) (q (ReplayFast.packedGroup 4 0x660058011001e467c349804709a2054c00c806118b9006626284cb02ee00b43fe400580160084023812900c601948cf80bb001e004400390d5219a2b0420c81f7000a0a0c02c8733003204cc765801d098a00a45a9401d801e467c0088419001612bc00188cd093e438c0198f3c8033467c7f48203032e326c823400b801e000c00580212061002e01180190252003c00380030012007406a80610266087410b820b000a00948238dfb1fd2065c219803f00ae016404382030e66468c8668c79001500960048021004a1ccc0214025801e0034003801d003204cc030802b0006001c345800f1e420f74012813700e500ae007800d000e00741058005042e087400c813300c2035401180110016467c62e84331f26431c7f19043079200e2012c00f0022001c8cf8c5d086637b401f91a3010d002e01d8cd3001601bc1358a6b03c1008e00c800f0022001c0018035008a013439990310012007406a8051043a085c10583350dc62bb41c48cd318ce14ec329826b03e6465c01e8023001a05442f48036804727dc55f80308033003c0038003233e00fc010804320621ccc004802503ae0064105801d803a3b2c033913721a900760068153226e3b1200cc069001e013c011805500a200ac11080230032003c0018049003a022c0ee404f8676) (q (ReplayFast.packedGroup 3 0x2c5a00bd19f002230040068001001e00168cf800514d238a40258dcc802b467c007800b002225c456d8ac502d6007c8cf86cd1589000610d8000801b0854000400b805e0002004c01b0001001600a8a148007007c6e64001801602ec0018001008e2fd4020820b00a2013a001c00b0176001c001800507ce0034345867f06820064004400d801612fc002800b0042018c032919f001e004400380030012003400c8e03002d0066007919f0042001400c801100962f7200cc05d01022fe200bc3e7094a044432f8053004e43ea002c0210016003c0028019003a132c86b85a7002d00660058021000a006400ec4bf0011) (ReplayFast.packedGroup 2 0xf006a004400380030002032a001c009001600540008c3d164e2714081816b05b2004a000c017001a000400780150006467c00a8011180205c400d40038012000c8cf85bd0032001200bc00f002a005c0b580030037004400589c2802f467c0088009180216f400b801980ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38827 : (runProg 6 (evenMask 217) (s38827,get4 s38827 0) p38827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [57] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h69 h74 h79 h80 h84 h94 h99 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s38827 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R Z7316 u108 108),(R u1 Z4 1)⟩,⟨(R u84 Z1001 84),Z4998,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1738,(R (R Z5778 u63 63) u127 127),Z1738,Z1738⟩,⟨(R u116 Z2646 116),(R Z6566 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z271,Z3782,Z7607,Z271⟩,⟨(R u7 Z1145 7),Z5310,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1924,Z5988,Z1924,Z1924⟩,⟨Z2854,(R Z6760 u108 108),Z2854,Z2854⟩⟩,⟨⟨Z454,(R (R Z4367 u63 63) u127 127),(R Z7833 u108 108),Z454⟩,⟨(R (R Z1314 u28 28) u30 30),Z5452,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2078,(R (R Z6154 u74 74) u108 108),Z2078,Z2078⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6897 u74 74) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4825 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1496 u94 94),Z5632,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2339,Z6400,Z2339,Z2339⟩,⟨Z3382,(R Z7101 u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7347,(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),Z5047,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1763,(R (R Z5834 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6618,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3828,(R Z7674 u108 108),(R u7 Z302 7)⟩,⟨Z1191,(R (R Z5351 u63 63) u127 127),Z1191,Z1191⟩,⟨Z1966,Z6028,Z1966,Z1966⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6807,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),Z4635,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1370,(R (R Z5493 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6209,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u116 Z3115 116),Z6965,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u65 Z840 65),Z4857,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1600 u79 79),Z5668,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u107 Z2438 107),Z6438,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3428,(R Z7146 u74 74),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,Z7516,(R u65 Z64 65)⟩,⟨(R Z1072 u69 69),Z5224,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u116 (R u99 Z1847 99) 116),(R (R Z5859 u63 63) u127 127),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6698 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z3863,Z7722,(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),Z5379,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2012 71),(R Z6064 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2933 57),(R Z6835 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z615,(R (R Z4729 u63 63) u127 127),Z615,Z615⟩,⟨Z1421,Z5538,Z1421,Z1421⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z6256 u28 28),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u126 Z3305 126),Z7003,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u84 Z891 84),Z4892,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u80 Z1649 80),(R (R Z5704 u63 63) u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2515 57),(R Z6478 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3495,Z7215,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3738,Z7582,(R u84 Z181 84)⟩,⟨Z1112,Z5271,Z1112,Z1112⟩,⟨Z1894,Z5954,Z1894,Z1894⟩,⟨(R u126 Z2807 126),(R Z6737 u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z387,Z4107,(R Z7762 u28 28),Z387⟩,⟨(R u57 Z1248 57),Z5413,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2054,(R Z6114 u74 74),Z2054,Z2054⟩,⟨(R u121 Z2955 121),Z6873,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4782,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u84 Z1438 84),Z5582,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2262,Z6358,Z2262,Z2262⟩,⟨Z3333,(R Z7048 u74 74),Z3333,Z3333⟩⟩,⟨⟨Z917,Z4941,Z917,Z917⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5746 u63 63) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6522,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3545,(R Z7244 u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3608,(R Z7322 u28 28),(R u1 Z10 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5010,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1749,Z5784,Z1749,Z1749⟩,⟨(R u99 Z2656 99),Z6577,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z287,Z3801,(R Z7619 u108 108),Z287⟩,⟨(R u71 Z1158 71),Z5316,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1937,Z5996,Z1937,Z1937⟩,⟨Z2864,Z6767,Z2864,Z2864⟩⟩,⟨⟨Z462,Z4455,(R Z7845 u108 108),Z462⟩,⟨(R (R Z1340 u74 74) u94 94),Z5462,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2082,(R Z6168 u74 74),Z2082,Z2082⟩,⟨(R u57 Z3033 57),Z6905,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 Z804 80),Z4836,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1553,(R (R Z5646 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2346 u110 110),Z6408,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3388,(R Z7117 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3633,(R Z7357 u28 28),Z35⟩,⟨Z1046,Z5054,Z1046,Z1046⟩,⟨(R u99 Z1797 99),(R (R Z5842 u63 63) u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6656,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3833,(R Z7691 u28 28),(R u7 Z306 7)⟩,⟨Z1202,Z5357,Z1202,Z1202⟩,⟨(R Z1974 u110 110),Z6036,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u116 Z2910 116),Z6813,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z546,Z4659,Z546,Z546⟩,⟨Z1375,(R (R Z5505 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2138,(R Z6218 u108 108),Z2138,Z2138⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6974,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4863,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5683,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6450,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3445,(R (R Z7163 u74 74) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,Z7531,(R u65 Z71 65)⟩,⟨Z1076,(R (R Z5234 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5864,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2757,Z6714,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),Z3873,(R Z7735 u28 28),(R u7 Z341 7)⟩,⟨Z1223,Z5392,Z1223,Z1223⟩,⟨(R u71 Z2019 71),Z6080,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),(R Z6843 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z624,Z4741,Z624,Z624⟩,⟨(R u84 Z1425 84),Z5545,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2234 107),Z6269,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3318,(R Z7023 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z897,Z4899,Z897,Z897⟩,⟨Z1659,Z5713,Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z6494 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3503,Z7222,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3754,(R Z7588 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1123 u94 94),(R (R Z5276 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1899,Z5961,Z1899,Z1899⟩,⟨(R u126 Z2815 126),(R Z6743 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4211,Z7771,(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R (R Z5417 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2059,(R Z6124 u74 74),Z2059,Z2059⟩,⟨(R u121 Z2960 121),(R Z6880 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4793,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1458,Z5588,Z1458,Z1458⟩,⟨Z2268,Z6366,Z2268,Z2268⟩,⟨Z3351,(R Z7055 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R Z942 u20 20),Z4950,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1713,(R (R Z5751 u63 63) u127 127),Z1713,Z1713⟩,⟨(R u116 Z2589 116),(R Z6536 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3550,(R (R Z7253 u28 28) u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3612,(R Z7328 u108 108),(R u1 Z14 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5017,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1755,(R (R Z5788 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6584,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z291,Z3808,Z7638,Z291⟩,⟨(R u71 Z1167 71),Z5323,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6006,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2875 u127 127),Z6773,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z499,(R (R Z4551 u63 63) u127 127),Z499,Z499⟩,⟨Z1355,Z5468,Z1355,Z1355⟩,⟨(R u57 Z2100 57),Z6184,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3059 121),Z6919,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),Z4842,(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1559,(R (R Z5652 u63 63) u127 127),Z1559,Z1559⟩,⟨(R (R Z2422 u43 43) u63 63),Z6416,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3415,(R (R Z7124 u74 74) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R Z7384 u108 108),(R u1 Z39 1)⟩,⟨Z1053,Z5206,Z1053,Z1053⟩,⟨(R u107 (R u99 Z1808 99) 107),(R (R Z5849 u63 63) u127 127),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2719,Z6672,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z315 7),Z3840,Z7699,(R u7 Z315 7)⟩,⟨(R Z1207 u20 20),Z5365,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1981 7),Z6048,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2914,Z6823,Z2914,Z2914⟩⟩,⟨⟨Z561,(R (R Z4691 u63 63) u127 127),Z561,Z561⟩,⟨Z1384,Z5509,Z1384,Z1384⟩,⟨(R Z2157 u46 46),Z6232,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3200 126),Z6986,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4867 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5689,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2488,Z6457,Z2488,Z2488⟩,⟨Z3451,Z7176,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,Z7540,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5248,Z1088,Z1088⟩,⟨(R u116 Z1863 116),(R (R Z5870 u63 63) u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2766,Z6723,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z363 71),Z3877,(R Z7742 u28 28),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),Z5398,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2030,Z6090,Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z6850,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z635,Z4749,Z635,Z635⟩,⟨(R u84 Z1429 84),Z5562,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2254,(R Z6278 u108 108),Z2254,Z2254⟩,⟨Z3322,(R Z7037 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z4903 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1678 1),(R (R Z5731 u63 63) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2544 121),Z6504,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3519,Z7230,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z247,Z3759,(R (R Z7593 u28 28) u108 108),Z247⟩,⟨(R Z1128 u94 94),Z5296,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1905,Z5968,Z1905,Z1905⟩,⟨Z2825,Z6750,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),Z4231,(R Z7783 u108 108),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z5430 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2068,(R (R Z6132 u28 28) u74 74),Z2068,Z2068⟩,⟨(R u121 Z2964 121),(R Z6888 u74 74),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4798 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5607 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,Z6378,Z2310,Z2310⟩,⟨Z3357,(R Z7060 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u84 Z948 84),Z4973,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1720,Z5768,Z1720,Z1720⟩,⟨Z2611,(R Z6546 u28 28),Z2611,Z2611⟩,⟨Z3566,Z7278,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,Z7337,(R u1 Z18 1)⟩,⟨(R u84 Z1013 84),Z5038,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1759,Z5828,Z1759,Z1759⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6600,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3823,Z7652,(R Z295 u69 69)⟩,⟨(R u71 Z1174 71),Z5338,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1957,(R Z6014 u108 108),Z1957,Z1957⟩,⟨Z2888,Z6800,Z2888,Z2888⟩⟩,⟨⟨(R Z517 u43 43),Z4583,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1361,(R (R Z5487 u63 63) u127 127),Z1361,Z1361⟩,⟨(R u121 Z2117 121),(R Z6194 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6927,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4848 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1580,Z5661,Z1580,Z1580⟩,⟨(R (R Z2427 u43 43) u63 63),Z6430,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3422,(R (R (R Z7133 u28 28) u74 74) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R Z7394 u108 108),(R u1 Z43 1)⟩,⟨Z1060,Z5214,Z1060,Z1060⟩,⟨Z1831,Z5853,Z1831,Z1831⟩,⟨Z2738,Z6686,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z322 71),Z3859,Z7707,(R u71 Z322 71)⟩,⟨Z1212,Z5375,Z1212,Z1212⟩,⟨(R u7 Z1993 7),Z6056,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2922 116),(R Z6829 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4711,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1390,Z5530,Z1390,Z1390⟩,⟨(R (R Z2183 u108 108) u110 110),Z6244,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u126 Z3301 126),(R Z6995 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z882,Z4885,Z882,Z882⟩,⟨Z1639,(R (R Z5697 u63 63) u127 127),Z1639,Z1639⟩,⟨(R (R Z2501 u108 108) u110 110),Z6469,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3458,Z7187,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3729,(R Z7568 u28 28),(R Z164 u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5257 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1882,Z5890,Z1882,Z1882⟩,⟨Z2771,Z6730,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z367 71),Z4011,(R Z7754 u28 28),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),Z5406,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2044,(R Z6101 u74 74),Z2044,Z2044⟩,⟨(R u121 Z2951 121),(R Z6859 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4772,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u84 Z1434 84),Z5575,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2258,Z6350,Z2258,Z2258⟩,⟨Z3326,(R Z7042 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z907,Z4933,Z907,Z907⟩,⟨(R u65 Z1694 65),Z5740,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z6514,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3527,Z7237,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z267,Z3775,Z7599,Z267⟩,⟨(R u7 Z1137 7),Z5303,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1920 u69 69),Z5980,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2849 u63 63),(R Z6754 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z443,Z4263,Z7790,Z443⟩,⟨Z1296,Z5444,Z1296,Z1296⟩,⟨Z2072,(R Z6146 u74 74),Z2072,Z2072⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6892 u74 74),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 Z796 80),Z4816,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1485,Z5615,Z1485,Z1485⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6386 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3375,(R Z7089 u74 74),Z3375,Z3375⟩⟩,⟨⟨(R u84 Z997 84),Z4989,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1729,(R (R Z5773 u63 63) u127 127),Z1729,Z1729⟩,⟨(R Z2635 u52 52),(R (R Z6554 u28 28) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3574,(R Z7289 u108 108),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,Z7319,(R u1 Z5 1)⟩,⟨(R u84 Z1002 84),Z5000,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1743,Z5779,Z1743,Z1743⟩,⟨(R u116 (R u99 Z2647 99) 116),(R Z6568 u28 28),(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩⟩,⟨⟨Z272,Z3783,(R Z7608 u108 108),Z272⟩,⟨(R u7 Z1146 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1925,(R Z5990 u28 28),Z1925,Z1925⟩,⟨Z2855,Z6763,Z2855,Z2855⟩⟩,⟨⟨Z456,(R (R Z4419 u63 63) u127 127),Z7836,Z456⟩,⟨(R Z1336 u94 94),(R (R Z5453 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2079,(R (R Z6156 u74 74) u108 108),Z2079,Z2079⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6898 u74 74),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u80 Z801 80),Z4826,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1497 u94 94),(R (R Z5637 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2342 u110 110),Z6402,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3384,(R (R Z7103 u74 74) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3627,Z7348,(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5050 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1764,(R (R Z5836 u63 63) u127 127),Z1764,Z1764⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6620,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z303 7),Z3829,(R Z7678 u108 108),(R u7 Z303 7)⟩,⟨Z1196,Z5353,Z1196,Z1196⟩,⟨Z1969,(R Z6029 u74 74),Z1969,Z1969⟩,⟨(R u116 Z2905 116),(R Z6808 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4645 u63 63) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1372,Z5497,Z1372,Z1372⟩,⟨(R u121 Z2126 121),Z6212,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3120 u108 108),Z6966,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4858 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5669,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6440,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3430,(R Z7158 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R Z7523 u28 28),(R u65 Z65 65)⟩,⟨(R Z1073 u69 69),Z5227,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u99 Z1848 99),Z5860,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2748,(R Z6700 u108 108),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z337 7),Z3864,(R Z7723 u108 108),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),Z5380,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2013 71),Z6068,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2935 57),Z6838,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z620,(R (R Z4731 u63 63) u127 127),Z620,Z620⟩,⟨(R u84 Z1422 84),Z5540,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6260,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R u126 Z3306 126),(R Z7005 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4893 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u80 Z1651 80),Z5705,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u57 Z2516 57),(R Z6480 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3498,Z7216,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3739,Z7583,(R u84 Z184 84)⟩,⟨Z1114,Z5273,Z1114,Z1114⟩,⟨Z1895,Z5956,Z1895,Z1895⟩,⟨(R u126 Z2809 126),(R (R Z6738 u28 28) u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4119 u63 63) u127 127),(R (R Z7763 u28 28) u108 108),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),(R (R Z5414 u63 63) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2055,(R Z6118 u74 74),Z2055,Z2055⟩,⟨(R u121 Z2956 121),(R Z6874 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4783 u63 63) u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u84 Z1440 84),(R (R Z5583 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2264 u43 43),Z6360,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3335,(R (R Z7049 u74 74) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z935,Z4946,Z935,Z935⟩,⟨(R u65 Z1703 65),Z5748,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6524,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3546,(R Z7249 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3609,Z7324,(R u1 Z11 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5011 u63 63) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1750,(R (R Z5785 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u99 Z2658 99),Z6578,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z288,Z3803,(R Z7623 u108 108),Z288⟩,⟨(R u71 Z1161 71),Z5317,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5998,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2872 u127 127),Z6768,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z464,(R (R Z4467 u63 63) u127 127),Z464,Z464⟩,⟨Z1341,(R (R Z5463 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2083,Z6172,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6906,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R (R Z4837 u63 63) u127 127),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨Z1554,Z5648,Z1554,Z1554⟩,⟨Z2347,(R Z6409 u28 28),Z2347,Z2347⟩,⟨Z3390,(R (R Z7118 u28 28) u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7364,(R u1 Z36 1)⟩,⟨Z1047,(R (R Z5056 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u107 (R u99 Z1799 99) 107),Z5845,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6658 u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3835,(R Z7692 u28 28),(R u7 Z308 7)⟩,⟨(R Z1203 u20 20),Z5359,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1975 u110 110),Z6037,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u116 Z2911 116),(R Z6814 u108 108),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z548,(R (R Z4671 u63 63) u127 127),Z548,Z548⟩,⟨Z1377,Z5506,Z1377,Z1377⟩,⟨Z2140,(R Z6220 u108 108),Z2140,Z2140⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6976,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4864,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1606,Z5685,Z1606,Z1606⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6452,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3446,(R Z7166 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3708,Z7533,(R Z87 u74 74)⟩,⟨Z1077,Z5244,Z1077,Z1077⟩,⟨(R u116 Z1856 116),(R (R Z5865 u63 63) u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2758,Z6715,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z344 7),Z3874,(R Z7736 u28 28),(R u7 Z344 7)⟩,⟨Z1224,Z5393,Z1224,Z1224⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6082,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z2941 57),(R (R Z6844 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z625,Z4745,Z625,Z625⟩,⟨Z1426,Z5547,Z1426,Z1426⟩,⟨(R u107 (R u99 Z2235 99) 107),Z6272,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨Z3319,Z7024,Z3319,Z3319⟩⟩,⟨⟨Z899,(R (R Z4900 u63 63) u127 127),Z899,Z899⟩,⟨(R u1 Z1666 1),Z5715,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2538 121),(R Z6496 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3505,(R Z7223 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3755,(R Z7589 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1124 u94 94),Z5288,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1900,Z5962,Z1900,Z1900⟩,⟨(R u126 Z2816 126),(R (R Z6744 u74 74) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4215,(R Z7772 u108 108),(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),Z5423,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2061,(R Z6126 u74 74),Z2061,Z2061⟩,⟨(R u121 Z2961 121),(R Z6884 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4794,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1459,(R (R Z5597 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2295,Z6368,Z2295,Z2295⟩,⟨Z3352,(R Z7056 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z943,(R (R Z4951 u63 63) u127 127),Z943,Z943⟩,⟨Z1715,(R (R Z5752 u63 63) u127 127),Z1715,Z1715⟩,⟨Z2596,(R Z6538 u28 28),Z2596,Z2596⟩,⟨Z3551,Z7259,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7331,(R u1 Z15 1)⟩,⟨(R u84 Z1010 84),Z5019,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1756,Z5821,Z1756,Z1756⟩,⟨(R u116 Z2697 116),(R Z6586 u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z292,Z3818,(R Z7646 u28 28),Z292⟩,⟨(R u71 Z1169 71),(R (R Z5326 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1951,Z6008,Z1951,Z1951⟩,⟨(R Z2876 u127 127),Z6774,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z505,Z4563,Z505,Z505⟩,⟨Z1358,Z5469,Z1358,Z1358⟩,⟨(R u57 Z2102 57),Z6188,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6920,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z4845,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨Z1574,Z5653,Z1574,Z1574⟩,⟨(R Z2423 u43 43),Z6418,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3417,(R (R Z7129 u28 28) u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,Z7385,(R u1 Z40 1)⟩,⟨Z1054,(R (R Z5207 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5850,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2731,(R Z6674 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z316 7),Z3841,(R Z7701 u108 108),(R u7 Z316 7)⟩,⟨(R Z1208 u20 20),Z5366,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1986 7),Z6050,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2916 116),Z6824,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u80 Z577 80),Z4693,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1386,Z5510,Z1386,Z1386⟩,⟨(R Z2159 u46 46),Z6238,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3201 126),Z6987,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z859,Z4879,Z859,Z859⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5691,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u80 Z2489 80),Z6460,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3454,Z7177,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3715,Z7552,Z141⟩,⟨(R (R Z1098 u30 30) u54 54),Z5251,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1871,(R (R Z5871 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2767,Z6725,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z364 71),Z3878,(R Z7743 u28 28),(R u71 Z364 71)⟩,⟨Z1228,Z5399,Z1228,Z1228⟩,⟨Z2036,Z6092,Z2036,Z2036⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6852 u108 108),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z644,(R (R Z4750 u63 63) u127 127),Z644,Z644⟩,⟨Z1430,Z5563,Z1430,Z1430⟩,⟨Z2255,(R Z6280 u108 108),Z2255,Z2255⟩,⟨Z3323,(R Z7039 u74 74),Z3323,Z3323⟩⟩,⟨⟨(R u84 Z904 84),Z4921,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1680 u35 35),Z5732,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u121 Z2547 121),Z6509,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,Z7232,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z259,Z3760,(R Z7594 u28 28),Z259⟩,⟨Z1129,(R (R Z5297 u63 63) u127 127),Z1129,Z1129⟩,⟨Z1911,Z5974,Z1911,Z1911⟩,⟨Z2826,Z6751,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z430 65),Z4239,Z7784,(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5431,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2069,(R Z6134 u74 74),Z2069,Z2069⟩,⟨Z2965,(R Z6889 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z723 7),Z4803,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5611,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2313,Z6380,Z2313,Z2313⟩,⟨Z3359,(R Z7062 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u84 Z952 84),Z4975,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1723,Z5769,Z1723,Z1723⟩,⟨Z2613,(R Z6548 u28 28),Z2613,Z2613⟩,⟨Z3568,(R Z7279 u108 108),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,Z7338,(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5041 u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1760,(R (R Z5831 u63 63) u127 127),Z1760,Z1760⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6608,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3824,Z7654,(R Z296 u69 69)⟩,⟨(R u71 Z1175 71),(R (R Z5339 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1960,(R Z6016 u108 108),Z1960,Z1960⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6801,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4587 u63 63) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1363 u28 28),Z5489,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),(R Z6196 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6931,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4849,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1581,(R (R Z5662 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u107 Z2428 107),Z6432,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3424,(R (R Z7136 u28 28) u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R Z7491 u28 28),(R u1 Z44 1)⟩,⟨Z1064,Z5215,Z1064,Z1064⟩,⟨Z1833,Z5854,Z1833,Z1833⟩,⟨(R (R Z2740 u54 54) u61 61),Z6688,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z3860,(R Z7708 u108 108),(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),Z5376,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1997 7),Z6058,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z2923 116),Z6831,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z599,(R (R Z4719 u63 63) u127 127),Z599,Z599⟩,⟨Z1391,(R (R Z5531 u63 63) u127 127),Z1391,Z1391⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),Z6248,(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨(R u126 Z3302 126),(R Z6996 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z883,Z4886,Z883,Z883⟩,⟨(R u80 Z1640 80),Z5700,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2507,Z6470,Z2507,Z2507⟩,⟨Z3488,Z7202,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3732,Z7572,(R Z165 u20 20)⟩,⟨Z1103,Z5266,Z1103,Z1103⟩,⟨Z1885,Z5918,Z1885,Z1885⟩,⟨(R u126 Z2800 126),(R Z6731 u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4059,(R (R Z7755 u28 28) u108 108),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1242 57),(R (R Z5407 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2047,(R Z6102 u74 74),Z2047,Z2047⟩,⟨(R u121 Z2952 121),Z6869,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4774,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u84 Z1435 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2259,Z6352,Z2259,Z2259⟩,⟨Z3327,(R (R Z7043 u28 28) u74 74),Z3327,Z3327⟩⟩,⟨⟨Z909,Z4935,Z909,Z909⟩,⟨(R u65 Z1695 65),Z5741,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,Z6516,Z2556,Z2556⟩,⟨Z3531,Z7240,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z268,Z3776,(R Z7601 u108 108),Z268⟩,⟨(R u7 Z1139 7),Z5305,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1921 u69 69),Z5982,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2850 u63 63),Z6756,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z446,Z4303,(R Z7793 u108 108),Z446⟩,⟨(R (R Z1310 u28 28) u30 30),Z5446,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2074,(R Z6148 u74 74),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6893 u74 74),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 Z797 80),Z4818,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1487,(R (R Z5616 u63 63) u127 127),Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),Z6390,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3376,(R (R Z7091 u74 74) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u84 Z998 84),(R (R Z4990 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1734,Z5775,Z1734,Z1734⟩,⟨(R u116 (R u99 Z2642 99) 116),(R (R Z6556 u28 28) u108 108),(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,⟨Z3579,Z7307,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,Z7320,(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5001 u63 63) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1744,Z5781,Z1744,Z1744⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6570,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩⟩,⟨⟨Z285,Z3786,Z7611,Z285⟩,⟨(R u7 Z1148 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1928,(R Z5992 u28 28),Z1928,Z1928⟩,⟨Z2858,Z6765,Z2858,Z2858⟩⟩,⟨⟨Z459,Z4431,(R Z7837 u108 108),Z459⟩,⟨(R (R Z1337 u74 74) u94 94),Z5454,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2080,(R Z6160 u74 74),Z2080,Z2080⟩,⟨(R u57 Z3020 57),(R Z6900 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z802 80),Z4828,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1498 u94 94),Z5641,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2344 u110 110),Z6404,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3385,(R Z7112 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3629,(R Z7349 u108 108),(R u65 Z33 65)⟩,⟨Z1032,Z5052,Z1032,Z1032⟩,⟨(R u107 (R u99 Z1793 99) 107),(R (R Z5837 u63 63) u127 127),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6626,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3830,(R Z7684 u108 108),(R u7 Z304 7)⟩,⟨Z1197,Z5355,Z1197,Z1197⟩,⟨(R Z1971 u110 110),(R Z6030 u74 74),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2908,Z6810,Z2908,Z2908⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4647 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1373,(R (R Z5498 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u121 Z2128 121),Z6214,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6967 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4861,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1603 u79 79) u127 127),Z5670,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2454,Z6446,Z2454,Z2454⟩,⟨Z3441,(R (R Z7159 u74 74) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R Z7525 u28 28),(R u65 Z67 65)⟩,⟨(R Z1074 u69 69),Z5231,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u116 (R u99 Z1850 99) 116),(R (R Z5861 u63 63) u127 127),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨Z2749,Z6708,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z338 7),Z3866,(R Z7729 u108 108),(R u7 Z338 7)⟩,⟨(R u84 Z1221 84),(R (R Z5381 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6070,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2936 57),(R Z6840 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z621,Z4734,Z621,Z621⟩,⟨Z1423,(R (R Z5541 u63 63) u127 127),Z1423,Z1423⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6262,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R Z3315 u127 127),Z7010,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z4897 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u80 Z1652 80),(R (R Z5706 u63 63) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u57 Z2518 57),Z6484,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3500,(R Z7217 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3750,(R Z7584 u108 108),(R u84 Z187 84)⟩,⟨Z1118,Z5274,Z1118,Z1118⟩,⟨Z1897,(R Z5958 u74 74),Z1897,Z1897⟩,⟨(R u126 Z2812 126),(R Z6740 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4197,(R (R Z7765 u28 28) u108 108),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),Z5415,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2057,(R Z6120 u74 74),Z2057,Z2057⟩,⟨(R u121 Z2957 121),Z6877,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4787,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1443,(R (R Z5585 u63 63) u127 127),Z1443,Z1443⟩,⟨(R Z2266 u43 43),(R Z6362 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3339,(R Z7052 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R Z938 u20 20),Z4947,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1704 65),(R (R Z5749 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2585 u54 54),Z6530,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3547,(R Z7251 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3610,Z7326,(R u1 Z12 1)⟩,⟨(R u84 Z1007 84),Z5015,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1751,Z5786,Z1751,Z1751⟩,⟨(R u116 Z2693 116),Z6580,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z289,Z3805,(R Z7629 u108 108),Z289⟩,⟨(R u71 Z1163 71),Z5319,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6000,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2873 u127 127),(R Z6769 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z466,(R (R Z4511 u63 63) u127 127),Z466,Z466⟩,⟨Z1352,Z5466,Z1352,Z1352⟩,⟨(R u57 Z2089 57),Z6178,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),Z6911,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z4838,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1556,(R (R Z5649 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2401,(R Z6410 u28 28),Z2401,Z2401⟩,⟨Z3412,(R Z7122 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z7376,(R u1 Z37 1)⟩,⟨Z1049,Z5194,Z1049,Z1049⟩,⟨(R u107 (R u99 Z1802 99) 107),(R (R Z5846 u63 63) u127 127),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6660 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u7 Z311 7),Z3837,(R (R Z7693 u28 28) u108 108),(R u7 Z311 7)⟩,⟨(R Z1204 u20 20),Z5361,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z1976 u110 110),Z6040,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2912,Z6818,Z2912,Z2912⟩⟩,⟨⟨Z550,Z4679,Z550,Z550⟩,⟨Z1378,(R (R Z5507 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2145,Z6224,Z2145,Z2145⟩,⟨(R u126 Z3195 126),(R Z6978 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z853 65),Z4865,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5686 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6454 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3447,(R (R Z7169 u74 74) u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R Z7535 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z5245,Z1079,Z1079⟩,⟨Z1857,(R (R Z5868 u63 63) u127 127),Z1857,Z1857⟩,⟨Z2761,Z6719,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z361 71),Z3875,(R (R Z7737 u28 28) u108 108),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),Z5395,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6084,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2945 57),(R Z6845 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z631,Z4746,Z631,Z631⟩,⟨Z1427,Z5549,Z1427,Z1427⟩,⟨(R (R u107 Z2238 107) u108 108),Z6274,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3320,Z7026,Z3320,Z3320⟩⟩,⟨⟨(R u84 Z901 84),Z4901,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1668 1),(R (R Z5716 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2541 121),Z6500,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3506,Z7226,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,(R Z7591 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5291 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1902,Z5964,Z1902,Z1902⟩,⟨(R u126 Z2818 126),(R Z6747 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4223,Z7775,(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),Z5427,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2064,(R Z6128 u74 74),Z2064,Z2064⟩,⟨(R u121 Z2962 121),(R Z6885 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4795,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1461,Z5598,Z1461,Z1461⟩,⟨Z2306,Z6370,Z2306,Z2306⟩,⟨Z3353,(R Z7057 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u84 Z944 84),Z4964,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1717,Z5766,Z1717,Z1717⟩,⟨(R u116 Z2598 116),(R Z6540 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3563,Z7266,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,Z7332,(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5020 u63 63) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1757,(R (R Z5822 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u116 Z2698 116),(R Z6588 u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z293,Z3821,(R Z7647 u28 28),Z293⟩,⟨(R u71 Z1171 71),Z5334,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1953,Z6010,Z1953,Z1953⟩,⟨(R Z2877 u127 127),(R Z6775 u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z514,Z4575,Z514,Z514⟩,⟨Z1359,Z5471,Z1359,Z1359⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6189,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3071,Z6921,Z3071,Z3071⟩⟩,⟨⟨Z811,Z4846,Z811,Z811⟩,⟨(R Z1577 u63 63),Z5656,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2425 u63 63),Z6426,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3418,(R (R Z7131 u28 28) u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,Z7387,(R u1 Z41 1)⟩,⟨Z1056,Z5210,Z1056,Z1056⟩,⟨Z1818,(R (R Z5851 u63 63) u127 127),Z1818,Z1818⟩,⟨Z2732,(R Z6676 u108 108),Z2732,Z2732⟩⟩,⟨⟨(R u7 Z317 7),Z3854,Z7704,(R u7 Z317 7)⟩,⟨(R u84 Z1209 84),Z5371,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1987 7),Z6052,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2920,(R Z6825 u108 108),Z2920,Z2920⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4707 u63 63) u127 127),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1388,Z5517,Z1388,Z1388⟩,⟨(R Z2161 u46 46),Z6240,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3204 126),(R Z6988 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z864,Z4881,Z864,Z864⟩,⟨Z1637,(R (R Z5692 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u80 Z2490 80),Z6462,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3455,Z7182,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3725,(R Z7553 u108 108),(R Z162 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5254,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1873,(R (R Z5872 u63 63) u127 127),Z1873,Z1873⟩,⟨Z2769,Z6726,Z2769,Z2769⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3879,(R (R Z7744 u28 28) u108 108),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1232,Z5401,Z1232,Z1232⟩,⟨Z2041,Z6098,Z2041,Z2041⟩,⟨(R u121 Z2949 121),Z6855,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4768,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u84 Z1431 84),(R (R Z5565 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2256,Z6284,Z2256,Z2256⟩,⟨Z3324,(R Z7040 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u84 Z905 84),Z4927,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5736,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2548 121),Z6510,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3522,Z7233,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z263,Z3762,(R Z7596 u28 28),Z263⟩,⟨(R u7 Z1132 7),Z5301,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1914,Z5976,Z1914,Z1914⟩,⟨Z2832,Z6752,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z431 65),Z4243,Z7786,(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z5432,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2070,(R Z6136 u74 74),Z2070,Z2070⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6890 u74 74),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4810,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5613,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6382,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,(R (R Z7064 u74 74) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z958,Z4977,Z958,Z958⟩,⟨Z1724,Z5770,Z1724,Z1724⟩,⟨Z2626,(R Z6550 u28 28),Z2626,Z2626⟩,⟨Z3570,Z7282,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R Z7339 u108 108),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5045,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1761,Z5832,Z1761,Z1761⟩,⟨(R u116 Z2703 116),Z6610,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3825,(R Z7656 u108 108),(R Z297 u69 69)⟩,⟨Z1177,Z5348,Z1177,Z1177⟩,⟨Z1962,Z6020,Z1962,Z1962⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6802 u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4623,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1364 u28 28),Z5490,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6200,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6953,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z825 1),Z4852,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1584,Z5665,Z1584,Z1584⟩,⟨Z2429,(R Z6434 u108 108),Z2429,Z2429⟩,⟨Z3425,(R Z7137 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,Z7495,(R u1 Z45 1)⟩,⟨Z1067,Z5220,Z1067,Z1067⟩,⟨Z1836,(R (R Z5856 u63 63) u127 127),Z1836,Z1836⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6690 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z3861,Z7718,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u84 Z1215 84),Z5377,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2007 71),Z6060,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2924,Z6833,Z2924,Z2924⟩⟩,⟨⟨Z602,(R (R Z4725 u63 63) u127 127),Z602,Z602⟩,⟨Z1392,Z5532,Z1392,Z1392⟩,⟨(R (R Z2187 u74 74) u110 110),Z6252,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u126 Z3303 126),(R (R Z6997 u28 28) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z885 u20 20),Z4887,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1641,(R (R Z5701 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u57 Z2509 57),Z6472,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3489,Z7209,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3733,(R Z7578 u28 28),(R Z166 u20 20)⟩,⟨Z1105,(R (R Z5267 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1888,Z5930,Z1888,Z1888⟩,⟨(R u126 Z2803 126),(R Z6732 u74 74),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4071,(R (R Z7759 u28 28) u108 108),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1244 57),Z5410,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2052,(R Z6104 u74 74),Z2052,Z2052⟩,⟨(R u121 Z2953 121),(R Z6870 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z652,Z4777,Z652,Z652⟩,⟨Z1436,(R (R Z5580 u63 63) u127 127),Z1436,Z1436⟩,⟨Z2260,Z6354,Z2260,Z2260⟩,⟨Z3328,(R Z7045 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z910,(R (R Z4936 u63 63) u127 127),Z910,Z910⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5742 u63 63) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2560,(R Z6518 u108 108),Z2560,Z2560⟩,⟨Z3533,Z7242,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z269,Z3778,Z7604,Z269⟩,⟨(R u7 Z1141 7),Z5308,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1922 u69 69),Z5984,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2851 u63 63),Z6758,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z452,(R (R Z4311 u63 63) u127 127),(R Z7808 u108 108),Z452⟩,⟨(R (R Z1311 u28 28) u30 30),Z5447,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2076,(R Z6150 u74 74),Z2076,Z2076⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6895 u74 74),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u80 Z798 80),Z4822,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1490,Z5628,Z1490,Z1490⟩,⟨Z2332,Z6392,Z2332,Z2332⟩,⟨Z3378,(R Z7094 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R u84 Z999 84),Z4992,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1735,Z5776,Z1735,Z1735⟩,⟨(R u116 Z2643 116),(R Z6558 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3589,Z7314,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3606,Z7321,(R u1 Z7 1)⟩,⟨(R u84 Z1004 84),Z5002,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1746,(R (R Z5782 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u99 Z2651 99),Z6572,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z286,Z3789,Z7618,Z286⟩,⟨(R u7 Z1149 7),Z5315,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1931,Z5994,Z1931,Z1931⟩,⟨Z2863,Z6766,Z2863,Z2863⟩⟩,⟨⟨Z461,Z4447,(R Z7839 u108 108),Z461⟩,⟨(R (R Z1339 u74 74) u94 94),Z5459,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2081,(R Z6166 u74 74),Z2081,Z2081⟩,⟨(R u57 Z3022 57),Z6904,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 Z803 80),Z4834,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1499,(R (R Z5642 u63 63) u127 127),Z1499,Z1499⟩,⟨(R Z2345 u110 110),Z6406,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3386,(R (R Z7114 u74 74) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3632,(R Z7356 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1044,(R (R Z5053 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5841,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u116 Z2709 116),Z6628,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3832,(R Z7689 u28 28),(R u7 Z305 7)⟩,⟨Z1198,Z5356,Z1198,Z1198⟩,⟨(R Z1972 u110 110),(R Z6032 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u116 Z2909 116),Z6812,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4651,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1374,(R (R Z5502 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2136,Z6216,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4862,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5671 u63 63) u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2459,Z6448,Z2459,Z2459⟩,⟨Z3443,(R Z7162 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,(R (R Z7527 u28 28) u108 108),(R u65 Z68 65)⟩,⟨(R Z1075 u69 69),Z5233,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u99 Z1851 99),(R (R Z5862 u63 63) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2755,(R Z6713 u74 74),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z340 7),Z3868,(R Z7733 u28 28),(R u7 Z340 7)⟩,⟨Z1222,Z5390,Z1222,Z1222⟩,⟨(R u71 Z2018 71),Z6077,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2939 57),(R Z6842 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z623,Z4739,Z623,Z623⟩,⟨Z1424,Z5543,Z1424,Z1424⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6264,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3317,Z7022,Z3317,Z3317⟩⟩,⟨⟨Z895,Z4898,Z895,Z895⟩,⟨(R Z1654 u94 94),(R (R Z5707 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2521 57),Z6492,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3501,Z7221,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3752,Z7587,(R Z189 u67 67)⟩,⟨Z1121,Z5275,Z1121,Z1121⟩,⟨Z1898,(R Z5960 u74 74),Z1898,Z1898⟩,⟨(R u126 Z2813 126),(R Z6742 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4203,Z7770,(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),(R (R Z5416 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2058,(R Z6122 u74 74),Z2058,Z2058⟩,⟨(R u121 Z2959 121),(R Z6878 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 Z680 80),Z4789,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1447,(R (R Z5586 u63 63) u127 127),Z1447,Z1447⟩,⟨(R Z2267 u43 43),(R Z6364 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3341,(R Z7054 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R Z940 u20 20),Z4948,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1712,Z5750,Z1712,Z1712⟩,⟨(R (R Z2586 u52 52) u54 54),Z6532,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3548,(R Z7252 u28 28),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3611,Z7327,(R u1 Z13 1)⟩,⟨(R u84 Z1008 84),Z5016,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1753,(R (R Z5787 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u116 Z2695 116),Z6582,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z290,Z3806,Z7637,Z290⟩,⟨(R u71 Z1165 71),Z5320,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6005,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2874,Z6771,Z2874,Z2874⟩⟩,⟨⟨Z493,Z4539,Z493,Z493⟩,⟨Z1353,Z5467,Z1353,Z1353⟩,⟨(R u57 Z2091 57),Z6180,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6916,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z4839,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨Z1558,(R (R Z5651 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2405,(R Z6412 u28 28),Z2405,Z2405⟩,⟨Z3413,(R Z7123 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z7383,(R u1 Z38 1)⟩,⟨Z1051,Z5198,Z1051,Z1051⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5848,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u116 Z2713 116),Z6664,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3839,Z7697,(R u7 Z314 7)⟩,⟨(R Z1205 u20 20),(R (R Z5362 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1977,Z6046,Z1977,Z1977⟩,⟨Z2913,Z6821,Z2913,Z2913⟩⟩,⟨⟨Z555,Z4683,Z555,Z555⟩,⟨Z1379,(R (R Z5508 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2151,Z6229,Z2151,Z2151⟩,⟨(R u126 Z3197 126),(R Z6982 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4866,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5687,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6456 u28 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3449,Z7175,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3712,Z7538,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z5246 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u116 Z1860 116),Z5869,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2764,Z6720,Z2764,Z2764⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3876,(R Z7740 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1226 84),(R (R Z5396 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2023 71),(R Z6086 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z6848,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z632,Z4747,Z632,Z632⟩,⟨(R u84 Z1428 84),(R (R Z5550 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2253,Z6276,Z2253,Z2253⟩,⟨Z3321,(R Z7033 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4902 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1677 1),Z5730,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2542 121),Z6502,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3517,Z7227,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,(R Z7592 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1127 u94 94),Z5294,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1903,Z5966,Z1903,Z1903⟩,⟨Z2821,Z6748,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z427 65),Z4227,Z7782,(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),Z5429,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2067,(R (R Z6130 u28 28) u74 74),Z2067,Z2067⟩,⟨(R u121 Z2963 121),(R Z6887 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4797,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1464,Z5606,Z1464,Z1464⟩,⟨Z2308,Z6377,Z2308,Z2308⟩,⟨Z3355,(R (R Z7058 u28 28) u74 74),Z3355,Z3355⟩⟩,⟨⟨(R u84 Z945 84),(R (R Z4965 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1718,(R (R Z5767 u63 63) u127 127),Z1718,Z1718⟩,⟨(R u116 Z2602 116),(R Z6545 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3564,Z7271,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,Z7335,(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5035 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1758,(R (R Z5827 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6592,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R Z294 u69 69),Z3822,(R (R Z7648 u28 28) u108 108),(R Z294 u69 69)⟩,⟨(R u71 Z1172 71),Z5336,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1954,Z6012,Z1954,Z1954⟩,⟨Z2878,Z6778,Z2878,Z2878⟩⟩,⟨⟨(R Z515 u43 43),Z4581,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1360,(R (R Z5472 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u121 Z2115 121),Z6192,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6926,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4847,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1579 u63 63),Z5659,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6428,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3420,(R (R Z7132 u28 28) u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,Z7391,(R u1 Z42 1)⟩,⟨Z1058,Z5212,Z1058,Z1058⟩,⟨Z1829,(R (R Z5852 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2735,Z6680,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),Z3858,Z7706,(R u71 Z321 71)⟩,⟨Z1210,(R (R Z5372 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u7 Z1992 7),Z6054,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2921 116),Z6828,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u80 Z589 80),Z4709,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1389,Z5522,Z1389,Z1389⟩,⟨(R Z2162 u46 46),Z6242,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z6993 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z873,(R (R Z4882 u63 63) u127 127),Z873,Z873⟩,⟨(R u80 Z1638 80),Z5696,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2500 80),Z6464,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3456,(R Z7184 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z163,Z3727,(R Z7563 u108 108),Z163⟩,⟨(R (R Z1101 u30 30) u54 54),Z5256,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1879,Z5886,Z1879,Z1879⟩,⟨Z2770,(R Z6727 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R u71 Z366 71),Z3881,(R Z7745 u28 28),(R u71 Z366 71)⟩,⟨Z1235,(R (R Z5402 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2042,Z6100,Z2042,Z2042⟩,⟨(R u121 Z2950 121),Z6857,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4770,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1432,(R (R Z5571 u63 63) u127 127),Z1432,Z1432⟩,⟨Z2257,Z6292,Z2257,Z2257⟩,⟨Z3325,(R Z7041 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z906 84),Z4929,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1692 65),(R (R Z5737 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z6512,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,(R Z7234 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z266,Z3763,Z7597,Z266⟩,⟨(R u7 Z1135 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1919 u69 69),Z5978,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2848,Z6753,Z2848,Z2848⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4251 u63 63) u127 127),(R Z7787 u108 108),(R Z436 u74 74)⟩,⟨Z1288,(R (R Z5442 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2071,(R Z6138 u74 74),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6891 u28 28) u74 74),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 Z795 80),(R (R Z4812 u63 63) u127 127),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1484,Z5614,Z1484,Z1484⟩,⟨(R (R Z2318 u46 46) u61 61),Z6384,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,(R Z7067 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z4978 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1726,Z5772,Z1726,Z1726⟩,⟨Z2631,(R Z6552 u28 28),Z2631,Z2631⟩,⟨Z3572,(R Z7283 u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z7345,(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5046 u63 63) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1762,Z5833,Z1762,Z1762⟩,⟨(R u116 Z2704 116),(R Z6614 u108 108),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3827,Z7659,(R Z298 u69 69)⟩,⟨Z1182,Z5350,Z1182,Z1182⟩,⟨Z1963,Z6026,Z1963,Z1963⟩,⟨(R (R Z2902 u54 54) u64 64),Z6805,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z522,Z4633,Z522,Z522⟩,⟨(R Z1365 u28 28),Z5492,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6202,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u116 Z3102 116),(R Z6961 u28 28),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u1 Z827 1),Z4856,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1590,Z5666,Z1590,Z1590⟩,⟨(R u107 Z2432 107),(R Z6436 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3427,(R Z7139 u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,Z7506,(R u65 Z62 65)⟩,⟨(R Z1070 u69 69),(R (R Z5221 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u99 Z1845 99),Z5858,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6692 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z3862,(R Z7719 u108 108),Z334⟩,⟨Z1217,Z5378,Z1217,Z1217⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6062 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2928,Z6834,Z2928,Z2928⟩⟩,⟨⟨Z609,(R (R Z4727 u63 63) u127 127),Z609,Z609⟩,⟨Z1393,Z5534,Z1393,Z1393⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z6254 u28 28),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨(R u126 Z3304 126),Z7001,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4888 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u80 Z1642 80),Z5703,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u57 Z2512 57),Z6476,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3491,(R Z7211 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3737,Z7580,(R u84 Z179 84)⟩,⟨Z1108,Z5270,Z1108,Z1108⟩,⟨Z1893,Z5942,Z1893,Z1893⟩,⟨(R u126 Z2806 126),(R Z6736 u74 74),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4083,(R Z7760 u28 28),(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),(R (R Z5411 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2053,(R Z6108 u74 74),Z2053,Z2053⟩,⟨(R u121 Z2954 121),Z6871,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z657,Z4780,Z657,Z657⟩,⟨(R u84 Z1437 84),Z5581,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2261,Z6356,Z2261,Z2261⟩,⟨Z3331,(R Z7047 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z915,Z4940,Z915,Z915⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5745,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2570,(R Z6520 u108 108),Z2570,Z2570⟩,⟨Z3534,Z7243,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z270,Z3780,Z7606,Z270⟩,⟨(R u7 Z1143 7),(R (R Z5309 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1923 u69 69),Z5986,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2852,Z6759,Z2852,Z2852⟩⟩,⟨⟨Z453,Z4313,(R Z7814 u108 108),Z453⟩,⟨(R Z1312 u28 28),Z5450,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2077,(R Z6152 u74 74),Z2077,Z2077⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6896 u74 74),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 Z799 80),Z4824,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1495 u94 94),(R (R Z5631 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2336,Z6398,Z2336,Z2336⟩,⟨Z3380,(R (R Z7097 u28 28) u74 74),Z3380,Z3380⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z4996,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1737,Z5777,Z1737,Z1737⟩,⟨(R u116 (R u99 Z2645 99) 116),(R Z6560 u28 28),(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,⟨Z3591,Z7315,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38827 ok38827)
