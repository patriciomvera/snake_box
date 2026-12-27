import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s26225 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954863182198292534) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 1130496975025029142) (lf 125905692565667) (lf 125905692565667)) (lf 1035941177349128326) (lf 3285391)) (node (node (lf 106507) (lf 868410) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 138001461477438) (lf 95119232770189) (lf 95119232770189)) (lf 14698569923) (lf 3195211)) (node (node (lf 29139004497941) (lf 16643866696) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 7453232280287582666764) (lf 1499191) (lf 1499191)) (lf 65428391780391) (lf 9329164346)) (node (node (lf 711654513434574986) (lf 1080989263351119972) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581121) (lf 8781505953182282924068) (lf 1581121) (lf 1581121)) (lf 1974449) (lf 1117019161894895644))) (node (node (node (lf 1597573) (lf 1116998272918487094) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 1130507970409906202) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 981897982156300426) (lf 3260687)) (node (node (lf 95118293049477) (lf 1026926274868215872) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 1130514570298343492) (lf 16040452263) (lf 16040452263)) (lf 1745049) (lf 83572212318232)) (node (node (lf 117110136348821) (lf 126458065109076) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 7453376395475658784780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2040039) (lf 15435874315)) (node (node (lf 1302559) (lf 1130494775062216712) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 855785095679164458) (lf 1597507) (lf 1597507)) (lf 2056419) (lf 136350985044012))) (node (node (node (lf 1409392645) (lf 1117019163639726134) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 1130525563267301412) (lf 11879620745) (lf 11879620745)) (lf 1695823) (lf 3195173)) (node (node (lf 1433739) (lf 1117019164310814784) (lf 1433739) (lf 1433739)) (node (lf 16174686383) (lf 828753600028393480) (lf 16174686383) (lf 16174686383)) (lf 1826911) (lf 94566456066059)) (node (node (lf 6715326495144419672198) (lf 16644784218) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136902151184565) (lf 7453223278585886048278) (lf 136902151184565) (lf 136902151184565)) (lf 16175177901) (lf 9060728938)) (node (node (lf 10671595673) (lf 1130488178260787212) (lf 10671595673) (lf 10671595673)) (node (lf 1613893) (lf 1071957878195994672) (lf 1613893) (lf 1613893)) (lf 2023655) (lf 16644407340))) (node (node (node (lf 73735) (lf 125351037042746) (lf 73735) (lf 73735)) (node (lf 10994736881380184383498) (lf 1130512369530224682) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 16040845519) (lf 3309873)) (node (node (lf 3422773267) (lf 116556688949320) (lf 3422773267) (lf 3422773267)) (node (lf 12148170899) (lf 6272559594774731063308) (lf 12148170899) (lf 12148170899)) (lf 15504007331) (lf 136351656796214)) (node (node (lf 12416393365) (lf 15301853284) (lf 12416393365) (lf 12416393365)) (node (lf 35738356211743) (lf 6494019610548032061466) (lf 35738356211743) (lf 35738356211743)) (lf 131957436235950) (lf 83571340017688)) (node (node (lf 11476967587) (lf 1130485979774369812) (lf 11476967587) (lf 11476967587)) (node (lf 954875284410613892) (lf 8191264200311683235902) (lf 954875284410613892) (lf 954875284410613892)) (lf 69826438225983) (lf 1026919677798449204)))) (node (node (node (node (lf 548871) (lf 1035927976698921014) (lf 548871) (lf 548871)) (node (lf 15369347237) (lf 1130507970141470742) (lf 15369347237) (lf 15369347237)) (lf 50032947060803) (lf 3211529)) (node (node (lf 1155211) (lf 136354743484474) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907620) (lf 134703731900490) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 5704810516) (lf 3342667)) (node (node (lf 83417800140907063963435012) (lf 16644030536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65425170161703) (lf 7453250294686092181516) (lf 65425170161703) (lf 65425170161703)) (lf 15504007367) (lf 112157300195339)) (node (node (lf 981871590588432522) (lf 126452293779558) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362584112) (lf 7453250308979743342630) (lf 4362584112) (lf 4362584112)) (lf 811091) (lf 136349911859228))) (node (node (node (lf 1597575) (lf 100064014434358) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1130514567479771162) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 42336231399437) (lf 3195157)) (node (node (lf 774704907278172292) (lf 105561572573248) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605713) (lf 1130514570432561222) (lf 35737416605713) (lf 35737416605713)) (lf 52232909905995) (lf 85765799510027)) (node (node (lf 7822230218758660702340) (lf 8855464092651374805076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 7453178241490100633620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2040049) (lf 2031627)) (node (node (lf 4228112407) (lf 138001058430984) (lf 4228112407) (lf 4228112407)) (node (lf 5570650179) (lf 999900283755282474) (lf 5570650179) (lf 5570650179)) (lf 1859763) (lf 1116998272247398444))) (node (node (node (lf 4630814725) (lf 1117024661197946934) (lf 4630814725) (lf 4630814725)) (node (lf 1351817) (lf 134702523793446) (lf 1351817) (lf 1351817)) (lf 6375989319) (lf 3227943)) (node (node (lf 1695879) (lf 105561572851776) (lf 1695879) (lf 1695879)) (node (lf 16174817457) (lf 828759097586614280) (lf 16174817457) (lf 16174817457)) (lf 12913288357382577569822) (lf 98963160465419)) (node (node (lf 1677885448) (lf 1035947768177016922) (lf 1677885448) (lf 1677885448)) (node (lf 16711688377) (lf 7453277321781414592534) (lf 16711688377) (lf 16711688377)) (lf 1080994217999302828) (lf 16644030475)) (node (node (lf 10604478616) (lf 1103478675124649996) (lf 10604478616) (lf 10604478616)) (node (lf 46734412161093) (lf 909831590682116158) (lf 46734412161093) (lf 46734412161093)) (lf 17249018041) (lf 1035922480751755308))) (node (node (node (lf 1122439) (lf 112157300195386) (lf 1122439) (lf 1122439)) (node (lf 94569476931722) (lf 134702523875376) (lf 94569476931722) (lf 94569476931722)) (lf 16107815116) (lf 3277119)) (node (node (lf 12013707411) (lf 868424) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 7231790286609372577804) (lf 1482805) (lf 1482805)) (lf 55531914428452) (lf 119856096297018)) (node (node (lf 1269787) (lf 15436071014) (lf 1269787) (lf 1269787)) (node (lf 11732417495893935570974) (lf 891813891624452122) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 925806) (lf 131951596797976)) (node (node (lf 12013854883) (lf 1130500273425743892) (lf 12013854883) (lf 12013854883)) (lf 1026937276964839556) (lf 69826371108926) (lf 1117004869854134324)))) (node (node (node (node (lf 286739) (lf 100064014319670) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 1130514567211335702) (lf 125905692565637) (lf 125905692565637)) (lf 99739700883462732043010058) (lf 3326217)) (node (node (lf 1155085) (lf 136354877718586) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 134706147819630) (lf 11879702699) (lf 11879702699)) (lf 1827015) (lf 3318163)) (node (node (lf 99516339626131) (lf 1117012568046256204) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091735) (lf 855785093665898508) (lf 105015777091735) (lf 105015777091735)) (lf 16577781959) (lf 1035947770123173978)) (node (node (lf 1946370060) (lf 16644030570) (lf 1946370060) (lf 1946370060)) (node (lf 141300197744825) (lf 882806693175001126) (lf 141300197744825) (lf 141300197744825)) (lf 2023669) (lf 819749695013699628))) (node (node (node (lf 1597587) (lf 981884782781349942) (lf 1597587) (lf 1597587)) (node (lf 1368229) (lf 1130496975964553252) (lf 1368229) (lf 1368229)) (lf 15906480331) (lf 3277079)) (node (node (lf 7527046286980775231620) (lf 954868682575216704) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369129474381414416) (lf 1130534361910591562) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 50033282596890) (lf 94561892663303)) (node (node (lf 30238650343447) (lf 1035944470984310868) (lf 30238650343447) (lf 30238650343447)) (node (lf 136901614297269) (lf 7453250299084138692628) (lf 136901614297269) (lf 136901614297269)) (lf 61030076604459) (lf 136354743484427)) (node (node (lf 1302679) (lf 1130512367248523272) (lf 1302679) (lf 1302679)) (node (lf 13624713411) (lf 7453367404769078444074) (lf 13624713411) (lf 13624713411)) (lf 2007269) (lf 94566456295468))) (node (node (node (lf 13221568645) (lf 954868679756480570) (lf 13221568645) (lf 13221568645)) (node (lf 1515657) (lf 1130512369261789222) (lf 1515657) (lf 1515657)) (lf 1695943) (lf 3162411)) (node (node (lf 927837191354269830) (lf 112157300195400) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 3959857203) (lf 891813890416492552) (lf 3959857203) (lf 3959857203)) (lf 7181475939) (lf 98964502642699)) (node (node (lf 10268893321) (lf 1080983764853407834) (lf 10268893321) (lf 10268893321)) (node (lf 32439015923739) (lf 7453340372176197894166) (lf 32439015923739) (lf 32439015923739)) (lf 69826572574823) (lf 981868287690752024)) (node (node (lf 1335331) (lf 1130507969470382092) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 909835988728627270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2056429) (lf 136350985601068))) (node (node (node (lf 1122313) (lf 116556688949306) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 1130511270421233712) (lf 26941055131661) (lf 26941055131661)) (lf 6107586627) (lf 3342661)) (node (node (lf 14161207443) (lf 125351439925320) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 8781316788803793485836) (lf 101716973740181) (lf 101716973740181)) (lf 15906676933) (lf 7114014731)) (node (node (lf 32437673615379) (lf 16644964464) (lf 32437673615379) (lf 32437673615379)) (node (lf 106115691372719) (lf 8191264180520473935898) (lf 106115691372719) (lf 106115691372719)) (lf 16175194349) (lf 1116987276057215004)) (node (node (lf 1351717) (lf 1103489670777962516) (lf 1351717) (lf 1351717)) (lf 56630151028807) (lf 141303889133760) (lf 131953475846196)))) (node (node (node (node (lf 1106053) (lf 105565330604086) (lf 1106053) (lf 1106053)) (node (lf 56628540137507) (lf 1130494776270176282) (lf 56628540137507) (lf 56628540137507)) (lf 113813212455107) (lf 3293453)) (node (node (lf 81000833945388945089052676) (lf 8456585274) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 1130514569895690302) (lf 11745452199) (lf 11745452199)) (lf 2023575) (lf 3342703)) (node (node (lf 117108525703317) (lf 136353133084748) (lf 117108525703317) (lf 117108525703317)) (node (lf 100617327796375) (lf 7453340366678639755276) (lf 100617327796375) (lf 100617327796375)) (lf 135805189808295) (lf 119856096428122)) (node (node (lf 10537361549) (lf 1130485978969063432) (lf 10537361549) (lf 10537361549)) (node (lf 12953526449) (lf 1071957877524906022) (lf 12953526449) (lf 12953526449)) (lf 2007219) (lf 94562832302124))) (node (node (node (lf 872488965) (lf 12214845494) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 1130507971080994852) (lf 12416508041) (lf 12416508041)) (lf 15906480325) (lf 3244315)) (node (node (lf 253963) (lf 1117018064799170624) (lf 253963) (lf 253963)) (node (lf 11879702701) (lf 7453151213295266594824) (lf 11879702701) (lf 11879702701)) (lf 1126021967331868826) (lf 1035922481624170540)) (node (node (lf 10256632915856606773254) (lf 1117024663211212884) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622839) (lf 7453340371076686266388) (lf 16711622839) (lf 16711622839)) (lf 60480320782378) (lf 126452293746699)) (node (node (lf 12819095707) (lf 1130534357481406472) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 855785096081817648) (lf 14161600707) (lf 14161600707)) (lf 8523800631) (lf 981879283881033772))) (node (node (node (lf 11074183301) (lf 105560230330426) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 1130500274902138922) (lf 58827831877675) (lf 58827831877675)) (lf 14966972619) (lf 3309867)) (node (node (lf 1204243) (lf 1026937269984591944) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 5534689831825006821388) (lf 3959840803) (lf 3959840803)) (lf 15504023779) (lf 864791188308672523)) (node (node (lf 10268876937) (lf 126459138850916) (lf 10268876937) (lf 10268876937)) (node (lf 32438948806682) (lf 6493992588950267789338) (lf 32438948806682) (lf 32438948806682)) (lf 69826438324303) (lf 1035911484024619032)) (node (node (lf 2886000675) (lf 1103492968776024076) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 1071978769453793374) (lf 125908377247941) (lf 125908377247941)) (lf 140754267570412) (lf 136351521914932))) (node (node (node (lf 9740205138888510980100) (lf 119853881704506) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26391299309580) (lf 1130514568956166192) (lf 26391299309580) (lf 26391299309580)) (lf 14295916691) (lf 3260743)) (node (node (lf 1220629) (lf 126450951569480) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 7305604284502109274124) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 61029808365639) (lf 16643473419)) (node (node (lf 85232590831888008332066826) (lf 1117019166726733924) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935550622) (lf 7453277329477995986980) (lf 105565935550622) (lf 105565935550622)) (lf 1974509) (lf 16644276252)) (node (node (lf 10773348923200854310916) (lf 1130534358286712852) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12027736546106405347334) (lf 3219847) (lf 98964503085108))))) (node (node (node (node (node (lf 286725) (lf 981884780365168694) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 1130500273559961622) (lf 125906229436579) (lf 125906229436579)) (lf 40136939708425) (lf 3293443)) (node (node (lf 221195) (lf 16107044922) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 134703329247300) (lf 97318390243469) (lf 97318390243469)) (lf 1744981) (lf 3244363)) (node (node (lf 29138736029701) (lf 8456585288) (lf 29138736029701) (lf 29138736029701)) (node (lf 34638307680295) (lf 828755799320117260) (lf 34638307680295) (lf 34638307680295)) (lf 61029808136231) (lf 105561572507659)) (node (node (lf 8043492070650799079562) (lf 136354743697508) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362584112) (lf 7453367401470543560740) (lf 4362584112) (lf 4362584112)) (lf 17248952497) (lf 1035913684658733084))) (node (node (node (lf 1138823) (lf 1035927976699035702) (lf 1138823) (lf 1138823)) (node (lf 12282290339) (lf 1103489671180615706) (lf 12282290339) (lf 12282290339)) (lf 981896882577490058) (lf 3293455)) (node (node (lf 112710479093893) (lf 105560230395968) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 1130525565414785092) (lf 16040583343) (lf 16040583343)) (lf 2039961) (lf 10201653272)) (node (node (lf 117110136283269) (lf 131955623329876) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 8191246158425383026700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16712081637) (lf 868363)) (node (node (lf 2080595991) (lf 1130496974085505032) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 882806693443436586) (lf 4765294659) (lf 4765294659)) (lf 2056403) (lf 94566456180780))) (node (node (node (lf 2483134469) (lf 1035927978309894198) (lf 2483134469) (lf 2483134469)) (node (lf 1450149) (lf 1130534359360454692) (lf 1450149) (lf 1450149)) (lf 5302214727) (lf 3227941)) (node (node (lf 1695883) (lf 1035933475868033088) (lf 1695883) (lf 1695883)) (node (lf 12953460909) (lf 7453232278088559411208) (lf 12953460909) (lf 12953460909)) (lf 69825364451407) (lf 94567329153068)) (node (node (lf 1253401) (lf 8855464095949909688410) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 828753600967917590) (lf 12416622745) (lf 12416622745)) (lf 15906676941) (lf 136355548889099)) (node (node (lf 12953313437) (lf 1130493675819008012) (lf 12953313437) (lf 12953313437)) (node (lf 42336097181763) (lf 7453340386469849055280) (lf 42336097181763) (lf 42336097181763)) (lf 16577781943) (lf 8855464070661142249516))) (node (node (node (lf 188423) (lf 126450682888250) (lf 188423) (lf 188423)) (node (lf 10994736881380117200906) (lf 1130514568553513002) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 16174932173) (lf 3162431)) (node (node (lf 5570256915) (lf 1080983764853276744) (lf 5570256915) (lf 5570256915)) (node (lf 12282388643) (lf 6493920523659648335884) (lf 12282388643) (lf 12282388643)) (lf 1035953273856082082) (lf 100064014286859)) (node (node (lf 12416393353) (lf 15435907174) (lf 12416393353) (lf 12416393353)) (node (lf 69823350956087) (lf 828755800259641370) (lf 69823350956087) (lf 69823350956087)) (lf 131957436039342) (lf 8412697165899917639704)) (node (node (lf 12013838499) (lf 1130488178797658132) (lf 12013838499) (lf 12013838499)) (lf 1026932878448541828) (lf 69826908110942) (lf 1035926877187407924)))) (node (node (node (node (lf 155659) (lf 100062672142390) (lf 155659) (lf 155659)) (node (lf 12148056197) (lf 1103489670912180246) (lf 12148056197) (lf 12148056197)) (lf 58829979623499) (lf 3227913)) (node (node (lf 1269899) (lf 125352782102586) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 138002266783818) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14295802005) (lf 3211615)) (node (node (lf 83418980732527781374738436) (lf 954875278302806092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65425170161687) (lf 8191120057635816423436) (lf 65425170161687) (lf 65425170161687)) (lf 15504007335) (lf 1080976068271767563)) (node (node (lf 1286173) (lf 1117024664419172454) (lf 1286173) (lf 1286173)) (node (lf 532528) (lf 828759099599880230) (lf 532528) (lf 532528)) (lf 811059) (lf 810742495758942252))) (node (node (node (lf 1204363) (lf 116560447045686) (lf 1204363) (lf 1204363)) (node (lf 11879637157) (lf 1130525562596212762) (lf 11879637157) (lf 11879637157)) (lf 5167988804) (lf 3162391)) (node (node (lf 918820095354028164) (lf 1117004870659440704) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 62126769446957) (lf 1130525565549002822) (lf 62126769446957) (lf 62126769446957)) (lf 52232909905947) (lf 864776894657298443)) (node (node (lf 7822230220957683957892) (lf 1035944469642133588) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 7453223277486374420500) (lf 106115288719541) (lf 106115288719541)) (lf 136355549855972) (lf 1032203)) (node (node (lf 6375596055) (lf 1130507969201946632) (lf 6375596055) (lf 6375596055)) (node (lf 6644392003) (lf 1071957877793341482) (lf 6644392003) (lf 6644392003)) (lf 1728691) (lf 954857684640268332))) (node (node (node (lf 9463472261) (lf 1080963974583681078) (lf 9463472261) (lf 9463472261)) (node (lf 12416589961) (lf 138001058676774) (lf 12416589961) (lf 12416589961)) (lf 7449731143) (lf 3260711)) (node (node (lf 1433759) (lf 1117024661869035584) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 7453277314084833198088) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 122610177917086) (lf 1080962874132037643)) (node (node (lf 10268893333) (lf 8855473103149164445786) (lf 10268893333) (lf 10268893333)) (node (lf 9150449853405433594008) (lf 855785094336987158) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1957999) (lf 16644137086)) (node (node (lf 12886196380) (lf 1130500272888872972) (lf 12886196380) (lf 12886196380)) (node (lf 55530505183301) (lf 1071961177267748926) (lf 55530505183301) (lf 55530505183301)) (lf 2039993) (lf 136350985437228))) (node (node (node (lf 1237127) (lf 136353132675130) (lf 1237127) (lf 1237127)) (node (lf 95668988559498) (lf 138001058758704) (lf 95668988559498) (lf 95668988559498)) (lf 1966286) (lf 3309887)) (node (node (lf 14161191059) (lf 2031688) (lf 14161191059) (lf 14161191059)) (node (lf 3557179428) (lf 7305577262904345001996) (lf 3557179428) (lf 3557179428)) (lf 6778552356) (lf 1138746)) (node (node (lf 32437673631771) (lf 16107044970) (lf 32437673631771) (lf 32437673631771)) (node (lf 11732696719620923932702) (lf 909828290133966874) (lf 11732696719620923932702) (lf 11732696719620923932702)) (lf 7584202800) (lf 16644243480)) (node (node (lf 15235080355) (lf 134702523645972) (lf 15235080355) (lf 15235080355)) (lf 1630279) (lf 17249018097) (lf 116560312827956)))) (node (node (node (node (lf 548883) (lf 864791188845625398) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 1130525562327777302) (lf 125906229436549) (lf 125906229436549)) (lf 99740291179273090748661770) (lf 3178765)) (node (node (lf 24740152582149) (lf 126452293746746) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879702695) (lf 138004682702958) (lf 11879702695) (lf 11879702695)) (lf 1826967) (lf 3211631)) (node (node (lf 117108525670547) (lf 13691240524) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 891813890684928012) (lf 101717107859607) (lf 101717107859607)) (lf 15503777959) (lf 1035947770391609434)) (node (node (lf 15944663597068) (lf 136355549003888) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953575601) (lf 891813892429758502) (lf 12953575601) (lf 12953575601)) (lf 2056437) (lf 819749697295401004))) (node (node (node (lf 1597603) (lf 125356540198966) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 1130500274499485732) (lf 12416589991) (lf 12416589991)) (lf 13758980237) (lf 3293463)) (node (node (lf 139275) (lf 981890278997311552) (lf 139275) (lf 139275)) (node (lf 1369155862660481040) (lf 1130534363252768862) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 122610245001371) (lf 94561892663307)) (node (node (lf 84022336846697872777953286) (lf 1080980466318524500) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526455) (lf 7453277320681902964756) (lf 12953526455) (lf 12953526455)) (lf 58830516477995) (lf 125352782102539)) (node (node (lf 1564831) (lf 1103492968507588616) (lf 1564831) (lf 1564831)) (node (lf 14161584323) (lf 7453376411968333201450) (lf 14161584323) (lf 14161584323)) (lf 2007253) (lf 116559775957036))) (node (node (node (lf 10000375941) (lf 981890277923356730) (lf 10000375941) (lf 10000375941)) (node (lf 828759099600830600) (lf 1130514568285077542) (lf 828759099600830600) (lf 828759099600830600)) (lf 1827023) (lf 3195179)) (node (node (lf 1140957193) (lf 1080976068271767624) (lf 1140957193) (lf 1140957193)) (node (lf 3557187619) (lf 909828288926007304) (lf 3557187619) (lf 3557187619)) (lf 6778806339) (lf 100059450884103)) (node (node (lf 12416393367) (lf 136354072445018) (lf 12416393367) (lf 12416393367)) (node (lf 34088820293674) (lf 8191264178321450680342) (lf 34088820293674) (lf 34088820293674)) (lf 69826572574799) (lf 83569997725720)) (node (node (lf 2617548835) (lf 1103489670241091596) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1071965575314260038) (lf 117111747289283) (lf 117111747289283)) (lf 2105589) (lf 819754095341912116))) (node (node (node (lf 40133852274697) (lf 14630469690) (lf 40133852274697) (lf 40133852274697)) (node (lf 24741897609229) (lf 1103490772168654896) (lf 24741897609229) (lf 24741897609229)) (lf 1745107) (lf 3162439)) (node (node (lf 12013756563) (lf 1080989262411497544) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 7453160222693544607756) (lf 99517816152213) (lf 99517816152213)) (lf 15369543845) (lf 9329000506)) (node (node (lf 50031738740763) (lf 16107159664) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 828753601907441700) (lf 106115691372703) (lf 106115691372703)) (lf 17248952559) (lf 136349911302172)) (node (node (lf 29140078338083) (lf 1130512368053829652) (lf 29140078338083) (lf 29140078338083)) (lf 56630151012419) (lf 3162371) (lf 16644472884)))) (node (node (node (node (lf 1138821) (lf 8412580088802280210486) (lf 1138821) (lf 1138821)) (node (lf 1324087979878400006) (lf 1130496975293464602) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 120410282221763) (lf 3162383)) (node (node (lf 81000834017446539126980612) (lf 136355548889146) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 1130525565012131902) (lf 12819226795) (lf 12819226795)) (lf 14966907031) (lf 3252619)) (node (node (lf 99516071190661) (lf 8412697198885266473044) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 8781505939988143390732) (lf 105015642742935) (lf 105015642742935)) (lf 9076870067985174806694) (lf 136354072715354)) (node (node (lf 86322065875085) (lf 1130488177992351752) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248559289) (lf 7453340380972290916390) (lf 17248559289) (lf 17248559289)) (lf 2056439) (lf 981879282807029804))) (node (node (node (lf 1409359877) (lf 8855464076158700388406) (lf 1409359877) (lf 1409359877)) (node (lf 1515687) (lf 1103489671851704356) (lf 1515687) (lf 1515687)) (lf 13758931085) (lf 3277083)) (node (node (lf 647199) (lf 1026926276613275712) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 7453160220494521352200) (lf 106114751783085) (lf 106114751783085)) (lf 1126021967331803290) (lf 94565113888779)) (node (node (lf 12282175639) (lf 1080980467258097748) (lf 12282175639) (lf 12282175639)) (node (lf 136901614297241) (lf 7453376399873705295892) (lf 136901614297241) (lf 136901614297241)) (lf 58830449360938) (lf 131948912394247)) (node (node (lf 14966579355) (lf 1103463281961631756) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 882806693846089776) (lf 15235342531) (lf 15235342531)) (lf 7986798647) (lf 981879285223211052))) (node (node (node (lf 13221666949) (lf 136352327270458) (lf 13221666949) (lf 13221666949)) (node (lf 58827831861283) (lf 138001058709546) (lf 58827831861283) (lf 58827831861283)) (lf 16040714443) (lf 3178801)) (node (node (lf 1543675923) (lf 1035944469373550664) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 5682263784414951669772) (lf 3959840787) (lf 3959840787)) (lf 15369789635) (lf 954863185889493046)) (node (node (lf 12416393365) (lf 15301689444) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 7453223280784909303834) (lf 1564735) (lf 1564735)) (lf 13503521126143666995278) (lf 83569997840408)) (node (node (lf 6644097059) (lf 1130514566540247052) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289221) (lf 7453367415764194721854) (lf 117111747289221) (lf 117111747289221)) (lf 69826975227999) (lf 864790089333997620))) (node (node (node (lf 9740205143286557491204) (lf 119855223881786) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741830492172) (lf 1130525564072607792) (lf 24741830492172) (lf 24741830492172)) (lf 1794259) (lf 3293511)) (node (node (lf 15944596496403) (lf 1080990361923141704) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002839869819446395028) (lf 7453178237092054122508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 61029808365607) (lf 16644137018)) (node (node (lf 85232590957989897477251082) (lf 1080989262411546724) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935485086) (lf 855785095276511268) (lf 105565935485086) (lf 105565935485086)) (lf 16175177905) (lf 1117018062383251484)) (node (node (lf 11611185315) (lf 1130488178931875862) (lf 11611185315) (lf 11611185315)) (lf 12027736546106338197510) (lf 3227907) (lf 1117024661063729204))))) (node (node (node (node (node (lf 548869) (lf 12214288438) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 134702523662358) (lf 12148121765) (lf 12148121765)) (lf 4899520520) (lf 3318163)) (node (node (lf 352267) (lf 2031674) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 134703463465030) (lf 130304007577741) (lf 130304007577741)) (lf 5704925252) (lf 3260747)) (node (node (lf 46732801155093) (lf 136355548889160) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680279) (lf 7010528436916257636364) (lf 34638307680279) (lf 34638307680279)) (lf 531485236082262086) (lf 1105992)) (node (node (lf 981871590655615114) (lf 1080990361923174502) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4362584112) (lf 7453376408669798318116) (lf 4362584112) (lf 4362584112)) (lf 974947) (lf 136349911695388))) (node (node (node (lf 1204359) (lf 1080963973643829302) (lf 1204359) (lf 1204359)) (node (lf 12282355879) (lf 1130511268944838682) (lf 12282355879) (lf 12282355879)) (lf 981897982089117834) (lf 3326223)) (node (node (lf 112711552835717) (lf 1080969471201968192) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 1103512763743715396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 16644735128) (lf 136349643497496)) (node (node (lf 6641530511650192507012) (lf 16644735060) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076626847213796245654) (lf 7231799298206673846292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1974501) (lf 16107044875)) (node (node (lf 4228112411) (lf 1130500272620437512) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 891813892698193962) (lf 5033730115) (lf 5033730115)) (lf 2056371) (lf 864785691287486508))) (node (node (node (lf 4630618117) (lf 136351656525878) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 1130496976098770982) (lf 12416491657) (lf 12416491657)) (lf 6375989323) (lf 3162407)) (node (node (lf 1302663) (lf 1080969471202246720) (lf 1302663) (lf 1302663)) (node (lf 16174686381) (lf 828755799051681800) (lf 16174686381) (lf 16174686381)) (lf 69825364451359) (lf 864790088797028363)) (node (node (lf 13745439023113) (lf 1117018066544001114) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 7453232285785140805654) (lf 16711622837) (lf 16711622837)) (lf 15906676909) (lf 136355549110384)) (node (node (lf 12953297049) (lf 1130494775330652172) (lf 12953297049) (lf 12953297049)) (node (lf 46734412128323) (lf 882809992917844030) (lf 46734412128323) (lf 46734412128323)) (lf 2023607) (lf 1117018063456993324))) (node (node (node (lf 319495) (lf 131948912115770) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 1130525563669954602) (lf 783720904639398026) (lf 783720904639398026)) (lf 1687756) (lf 3211583)) (node (node (lf 10134659219) (lf 136354072313928) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 828743704692031500) (lf 12282388627) (lf 12282388627)) (lf 6778798148) (lf 105557411708939)) (node (node (lf 1253513) (lf 131956831289446) (lf 1253513) (lf 1253513)) (node (lf 69823350956063) (lf 7453250302382673575962) (lf 69823350956063) (lf 69823350956063)) (lf 131407076245678) (lf 981868290106933272)) (node (node (lf 15235063971) (lf 1130494775867523092) (lf 15235063971) (lf 15235063971)) (lf 1026937276495052932) (lf 69826908110910) (lf 1080962874132201524)))) (node (node (node (node (lf 286731) (lf 1080963973643714614) (lf 286731) (lf 286731)) (node (lf 15369412773) (lf 1130511268676403222) (lf 15369412773) (lf 15369412773)) (lf 58829979639883) (lf 3260681)) (node (node (lf 1400971) (lf 126450951569466) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 134705074077790) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1098995421161226388) (lf 3244383)) (node (node (lf 86321931657363) (lf 8855392030659290234956) (lf 86321931657363) (lf 86321931657363)) (node (lf 531458844581576726) (lf 8781415867995595816972) (lf 531458844581576726) (lf 531458844581576726)) (lf 16040911047) (lf 112158642372619)) (node (node (lf 15944730714125) (lf 136354877915238) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 7453277330577507614758) (lf 106115691389105) (lf 106115691389105)) (lf 679987) (lf 1116991675177533484))) (node (node (node (lf 1597579) (lf 954863185017077814) (lf 1597579) (lf 1597579)) (node (lf 12416508069) (lf 1130534358689366042) (lf 12416508069) (lf 12416508069)) (lf 5167988748) (lf 3211543)) (node (node (lf 918828891447050372) (lf 116561118134336) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695672337) (lf 1130534361642156102) (lf 62125695672337) (lf 62125695672337)) (lf 52232909840411) (lf 136349911965724)) (node (node (lf 7822230220957885309060) (lf 8855473099850629562452) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639157) (lf 828753600833699860) (lf 12416639157) (lf 12416639157)) (lf 61030076801099) (lf 125351439925259)) (node (node (lf 6375858207) (lf 1103489669972656136) (lf 6375858207) (lf 6375858207)) (node (lf 3615931174303144902723) (lf 7453340383171314171946) (lf 3615931174303144902723) (lf 3615931174303144902723)) (lf 9224480056518695862450) (lf 1035922479140896812))) (node (node (node (lf 10000343173) (lf 136351656689718) (lf 10000343173) (lf 10000343173)) (node (lf 1515697) (lf 1130507971215212582) (lf 1515697) (lf 1515697)) (lf 7449862223) (lf 3309863)) (node (node (lf 1695903) (lf 1080969472141819968) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 855785093397463048) (lf 1466419) (lf 1466419)) (lf 1859683) (lf 136351521865739)) (node (node (lf 101715094462613) (lf 1117019166055645274) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576115739) (lf 882806692101259286) (lf 34638576115739) (lf 34638576115739)) (lf 62129856929895) (lf 1116987275788779544)) (node (node (lf 12886196376) (lf 134702523580428) (lf 12886196376) (lf 12886196376)) (node (lf 55531042054213) (lf 909834889216999492) (lf 55531042054213) (lf 55531042054213)) (lf 2056411) (lf 94566456573996))) (node (node (node (lf 1368199) (lf 14227767354) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 1130507971886301232) (lf 1417261) (lf 1417261)) (lf 1966284) (lf 3350935)) (node (node (lf 10403111059) (lf 1032264) (lf 10403111059) (lf 10403111059)) (node (lf 3557179412) (lf 7453151215494289850380) (lf 3557179412) (lf 3557179412)) (lf 15369789637) (lf 125351036928011)) (node (node (lf 50029725442067) (lf 2031722) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732696719620923899934) (lf 7453340374375221149722) (lf 11732696719620923899934) (lf 11732696719620923899934)) (lf 7584202800) (lf 10201579544)) (node (node (lf 12013887651) (lf 138001058529300) (lf 12013887651) (lf 12013887651)) (lf 43435608825923) (lf 17249018049) (lf 8412697181293080428596)))) (node (node (node (node (lf 548899) (lf 7822284278442500816950) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 1130534358420930582) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 99740291233317385855918090) (lf 3195149)) (node (node (lf 42334217805837) (lf 131948912394298) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 1130511271360757822) (lf 12819243183) (lf 12819243183)) (lf 2023623) (lf 3244399)) (node (node (lf 117110136283283) (lf 1117018065604477004) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015642841255) (lf 909828289194442764) (lf 105015642841255) (lf 105015642841255)) (lf 127008828350631) (lf 119853881704455)) (node (node (lf 1946320908) (lf 1130480481410842632) (lf 1946320908) (lf 1946320908)) (node (lf 141300197744817) (lf 909828290939273254) (lf 141300197744817) (lf 141300197744817)) (lf 2007267) (lf 1116992774689177644))) (node (node (node (lf 7158066364012550996100) (lf 12214681654) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637129) (lf 134702523777060) (lf 11879637129) (lf 11879637129)) (lf 112713566560397) (lf 3162395)) (node (node (lf 253969) (lf 981890280339488832) (lf 253969) (lf 253969)) (node (lf 11216124835161333661712) (lf 5460866824533992112136) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 120410684874907) (lf 94562832187399)) (node (node (lf 10256524826167014998022) (lf 136353669791828) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136902151184567) (lf 855785094202769428) (lf 136902151184567) (lf 136902151184567)) (lf 60480320979018) (lf 126450951569415)) (node (node (lf 1826975) (lf 1130514566271811592) (lf 1826975) (lf 1826975)) (node (lf 15235326147) (lf 8191264189316566958122) (lf 15235326147) (lf 15235326147)) (lf 2007221) (lf 1117009267363840044))) (node (node (node (lf 11074117765) (lf 1026926274868150330) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1130525563401519142) (lf 1400875) (lf 1400875)) (lf 1958095) (lf 3244331)) (node (node (lf 3288473613) (lf 136353132675144) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 1071957875511640072) (lf 3557187603) (lf 3557187603)) (lf 7181492323) (lf 100059450884107)) (node (node (lf 1253527) (lf 119855224012890) (lf 1253527) (lf 1253527)) (node (lf 34088820293658) (lf 8781559988681230073878) (lf 34088820293658) (lf 34088820293658)) (lf 69826438324327) (lf 864774696171208728)) (node (node (lf 2885984291) (lf 1103490769752735756) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 999910180299456586) (lf 125907840311491) (lf 125907840311491)) (lf 2105581) (lf 1116992775226048564))) (node (node (node (lf 9739988966106397196292) (lf 1026940568519524410) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 1130512369932877872) (lf 26941055082509) (lf 26941055082509)) (lf 14698586323) (lf 3211591)) (node (node (lf 14161240211) (lf 136354743484488) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 6051225687487578062860) (lf 101716973625493) (lf 101716973625493)) (lf 9003074083391570215076) (lf 131948912001035)) (node (node (lf 50031738707987) (lf 2031742) (lf 50031738707987) (lf 50031738707987)) (node (lf 864796144030826654) (lf 7453232293481722200100) (lf 864796144030826654) (lf 864796144030826654)) (lf 1974511) (lf 1116998271173656604)) (node (node (lf 55528894341157) (lf 1130514567077117972) (lf 55528894341157) (lf 55528894341157)) (lf 12027628456416746422278) (lf 3187075) (lf 12080627764)))) (node (node (node (node (lf 1204357) (lf 8486367065097252634678) (lf 1204357) (lf 1204357)) (node (lf 1324114368157466630) (lf 1130500273828397082) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 8043708269824413548682) (lf 3211535)) (node (node (lf 81000834017453136398098442) (lf 131949851967546) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 1130534361105285182) (lf 16040452267) (lf 16040452267)) (lf 1108007568218308758) (lf 3187075)) (node (node (lf 99516339626117) (lf 981901275455766612) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322647) (lf 7453367388276404027404) (lf 135802505322647) (lf 135802505322647)) (lf 1892581) (lf 119855828156506)) (node (node (lf 10537312397) (lf 1103472077786349576) (lf 10537312397) (lf 10537312397)) (node (lf 17248559281) (lf 8191264187117543702566) (lf 17248559281) (lf 17248559281)) (lf 2023651) (lf 1035922479140782124))) (node (node (node (lf 2483101701) (lf 1117018064128081974) (lf 2483101701) (lf 2483101701)) (node (lf 1368201) (lf 1103490771363348516) (lf 1368201) (lf 1368201)) (lf 15906480269) (lf 3293467)) (node (node (lf 9961593097067841011718) (lf 1035933474525855808) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 132503030849709) (lf 7453178234893030866952) (lf 132503030849709) (lf 132503030849709)) (lf 1126020317460381850) (lf 94567328989228)) (node (node (lf 12282159251) (lf 136353669955668) (lf 12282159251) (lf 12282159251)) (node (lf 12953526453) (lf 8191264177221939052564) (lf 12953526453) (lf 12953526453)) (lf 16175177957) (lf 16643866635)) (node (node (lf 12819095703) (lf 1130484879725854732) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 891813893100847152) (lf 15235375299) (lf 15235375299)) (lf 2040055) (lf 125355869110316))) (node (node (node (lf 13221798021) (lf 119852807815226) (lf 13221798021) (lf 13221798021)) (node (lf 10994520700901422022666) (lf 1130507971483648042) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 14966972615) (lf 3211569)) (node (node (lf 1812111379) (lf 116555346772040) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 6051198665889813790732) (lf 12282405043) (lf 12282405043)) (lf 15369789603) (lf 981884783653765174)) (node (node (lf 1253525) (lf 131956697071716) (lf 1253525) (lf 1253525)) (node (lf 35738356244535) (lf 828753601236353050) (lf 35738356244535) (lf 35738356244535)) (lf 132507192058031) (lf 1080947480969412632)) (node (node (lf 3422904355) (lf 1130525561656688652) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182341) (lf 8781532989073698357310) (lf 125908377182341) (lf 125908377182341)) (lf 69826975227967) (lf 864790091615698996))) (node (node (node (lf 9740205143287027277830) (lf 15301640250) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390292645) (lf 1130534360165761072) (lf 97318390292645) (lf 97318390292645)) (lf 1728707) (lf 3342663)) (node (node (lf 29138736029715) (lf 126452293746760) (lf 29138736029715) (lf 29138736029715)) (node (lf 1098977826827436180) (lf 7453223273088327909388) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 56631493189671) (lf 9060728890)) (node (node (lf 85232590957989897410068490) (lf 136354743533668) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144030826654) (lf 909828290805055524) (lf 864796144030826654) (lf 864796144030826654)) (lf 16175177905) (lf 1035913683316555804)) (node (node (lf 12148056227) (lf 1130493676490096662) (lf 12148056227) (lf 12148056227)) (lf 13893165251) (lf 3252619) (lf 136351522471988))))) (node (node (node (node (node (lf 286727) (lf 1026920777309962294) (lf 286727) (lf 286727)) (node (lf 11611185285) (lf 138001058545686) (lf 11611185285) (lf 11611185285)) (lf 1663051) (lf 3178761)) (node (node (lf 614411) (lf 1080989262411497530) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 138001998348358) (lf 792728653582860428) (lf 792728653582860428)) (lf 5704925204) (lf 3293515)) (node (node (lf 46732801187861) (lf 131949851967560) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 7231889365801174908940) (lf 34638307581975) (lf 34638307581975)) (lf 531485236082262054) (lf 1026932871938015243)) (node (node (lf 981870491076804746) (lf 136354877751398) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 532542) (lf 828755801064947750) (lf 532542) (lf 532542)) (lf 974899) (lf 1117024659453116444))) (node (node (node (lf 1335431) (lf 136351656247350) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 1130512368456482842) (lf 15503646887) (lf 15503646887)) (lf 1679437) (lf 3178773)) (node (node (lf 112711552966797) (lf 136352327336000) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 1130534361507938372) (lf 1450033) (lf 1450033)) (lf 1794139) (lf 819740903416971292)) (node (node (lf 7822122132367603810436) (lf 14228111444) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651826838) (lf 7453160227091591118868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2040037) (lf 2031751)) (node (node (lf 6375596059) (lf 134702523547656) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 909828291207708714) (lf 5033746499) (lf 5033746499)) (lf 1859795) (lf 864785693569187884))) (node (node (node (lf 2483200005) (lf 100064014712886) (lf 2483200005) (lf 2483200005)) (node (lf 1515685) (lf 1130500274633703462) (lf 1515685) (lf 1515685)) (lf 7449731147) (lf 3211559)) (node (node (lf 1433735) (lf 136352327614528) (lf 1433735) (lf 1433735)) (node (lf 132504104607917) (lf 7453250292487068925960) (lf 132504104607917) (lf 132504104607917)) (lf 1576312102422429726) (lf 1026919677798285323)) (node (node (lf 1677901844) (lf 1026940570264436826) (lf 1677901844) (lf 1677901844)) (node (lf 12953526425) (lf 7453250300183650320406) (lf 12953526425) (lf 12953526425)) (lf 15906480301) (lf 131949851967499)) (node (node (lf 105563720745112) (lf 1130496974353940492) (lf 105563720745112) (lf 105563720745112)) (node (lf 55530505150531) (lf 891817192172601406) (lf 55530505150531) (lf 55530505150531)) (lf 2105593) (lf 1035922479409578028))) (node (node (node (lf 581639) (lf 8456306746) (lf 581639) (lf 581639)) (node (lf 95669055742090) (lf 1130534359763107882) (lf 95669055742090) (lf 95669055742090)) (lf 16107815116) (lf 3244351)) (node (node (lf 10403094675) (lf 119855223881800) (lf 10403094675) (lf 10403094675)) (node (lf 819754100241744018) (lf 7010429357724455305228) (lf 819754100241744018) (lf 819754100241744018)) (lf 6778798116) (lf 119855827861562)) (node (node (lf 1515673) (lf 16644882534) (lf 1515673) (lf 1515673)) (node (lf 69823216705591) (lf 7453277323980437848090) (lf 69823216705591) (lf 69823216705591)) (lf 1974385) (lf 126454038577176)) (node (node (lf 11476983971) (lf 1130496974890811412) (lf 11476983971) (lf 11476983971)) (lf 8412670172895966150788) (lf 69826907979838) (lf 98964502806580)))) (node (node (node (node (lf 548875) (lf 136351656132662) (lf 548875) (lf 548875)) (node (lf 15369281669) (lf 1130512368188047382) (lf 15369281669) (lf 15369281669)) (lf 58829979607107) (lf 3293449)) (node (node (lf 1663115) (lf 1080990361923141690) (lf 1663115) (lf 1663115)) (node (lf 1062946280693858444) (lf 138003608961118) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1728711) (lf 3277151)) (node (node (lf 99516071190675) (lf 1117009269511323724) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091751) (lf 7453277316283856453644) (lf 105015777091751) (lf 105015777091751)) (lf 16040911015) (lf 14630469643)) (node (node (lf 1946370068) (lf 136355548889194) (lf 1946370068) (lf 1946370068)) (node (lf 12953575609) (lf 855785095410728998) (lf 12953575609) (lf 12953575609)) (lf 64877763379250) (lf 819749694074175532))) (node (node (node (lf 1335443) (lf 1117012566569861174) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 1130494776941264932) (lf 11208532105) (lf 11208532105)) (lf 13758980293) (lf 3227927)) (node (node (lf 918828892453707914) (lf 1117009268706017344) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 62126769446929) (lf 1130525565817438282) (lf 62126769446929) (lf 62126769446929)) (lf 50033349713947) (lf 85770362912779)) (node (node (lf 1237015) (lf 1117019165652992084) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 7453232284685629177876) (lf 101717107974297) (lf 101717107974297)) (lf 61030076801067) (lf 1080989262411497483)) (node (node (lf 1302683) (lf 1130511267736879112) (lf 1302683) (lf 1302683)) (node (lf 13356277955) (lf 8781505956480817807402) (lf 13356277955) (lf 13356277955)) (lf 2040053) (lf 1080958476085690412))) (node (node (node (lf 11074084997) (lf 105557948629050) (lf 11074084997) (lf 11074084997)) (node (lf 1450121) (lf 1130511269750145062) (lf 1450121) (lf 1450121)) (lf 1695947) (lf 3326247)) (node (node (lf 1695919) (lf 136352327778368) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 882806691161735176) (lf 3691421747) (lf 3691421747)) (lf 6913040483) (lf 136351522578484)) (node (node (lf 10268893333) (lf 1035947769519194202) (lf 10268893333) (lf 10268893333)) (node (lf 34638576050203) (lf 909828289865531414) (lf 34638576050203) (lf 34638576050203)) (lf 69826572574827) (lf 83567716024344)) (node (node (lf 12886179992) (lf 138001058463756) (lf 12886179992) (lf 12886179992)) (node (lf 55531042086981) (lf 1071964475802632260) (lf 55531042086981) (lf 55531042086981)) (lf 2105595) (lf 1117024660526858284))) (node (node (node (lf 1630343) (lf 136353669611578) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 1103489672657010736) (lf 26941055131685) (lf 26941055131685)) (lf 6107603027) (lf 3178821)) (node (node (lf 12013723795) (lf 1035953265466703944) (lf 12013723795) (lf 12013723795)) (node (lf 3557064724) (lf 8191020978444014092300) (lf 3557064724) (lf 3557064724)) (lf 15369789605) (lf 9060565050)) (node (node (lf 50031738724379) (lf 1032298) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732696719070832541726) (lf 7453376403172240179226) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 925744) (lf 8486276978811053899804)) (node (node (lf 15235113123) (lf 1130507970007253012) (lf 15235113123) (lf 15235113123)) (lf 56629748359235) (lf 17248952513) (lf 12080463924)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043645207327418089526) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1130493676758532122) (lf 1368103) (lf 1368103)) (lf 99740291233317385788735498) (lf 3244301)) (node (node (lf 80999653353768227677749252) (lf 16643866682) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 1130512370872401982) (lf 16040468655) (lf 16040468655)) (lf 1630359) (lf 3285391)) (node (node (lf 99516339658901) (lf 1035940071595622476) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642841239) (lf 1071957875780075532) (lf 105015642841239) (lf 105015642841239)) (lf 131407143297191) (lf 119855827992666)) (node (node (lf 10537361557) (lf 1130484879457419272) (lf 10537361557) (lf 10537361557)) (node (lf 17248559295) (lf 999900283486847014) (lf 17248559295) (lf 17248559295)) (lf 2007251) (lf 819749698637578284))) (node (node (node (lf 1089541) (lf 16644489270) (lf 1089541) (lf 1089541)) (node (lf 1450151) (lf 138001058660388) (lf 1450151) (lf 1450151)) (lf 130305886871693) (lf 3195163)) (node (node (lf 647185) (lf 16644571200) (lf 647185) (lf 647185)) (node (lf 1369155863667154960) (lf 7453115184498247565320) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 1126021967331868874) (lf 981879282806915079)) (node (node (lf 10256632912558071889926) (lf 116556689129556) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416639129) (lf 909828289731313684) (lf 12416639129) (lf 12416639129)) (lf 60480320978986) (lf 126452897923174)) (node (node (lf 10671579287) (lf 1130525561388253192) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 8781559999676346351658) (lf 13624729795) (lf 13624729795)) (lf 8523800679) (lf 8486484153190006341676))) (node (node (node (lf 13221601413) (lf 1035933474257109050) (lf 13221601413) (lf 13221601413)) (node (lf 58826892337187) (lf 1130534359494672422) (lf 58826892337187) (lf 58826892337187)) (lf 13893198023) (lf 3260715)) (node (node (lf 3288473609) (lf 112158642372680) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 7453340364479616499720) (lf 3959873587) (lf 3959873587)) (lf 6913024067) (lf 100064886734902)) (node (node (lf 10268893321) (lf 1080983765792981082) (lf 10268893321) (lf 10268893321)) (node (lf 34088820228122) (lf 6272631660065350516762) (lf 34088820228122) (lf 34088820228122)) (lf 61030076833871) (lf 1026904284635660312)) (node (node (lf 3422855203) (lf 1130512367516958732) (lf 3422855203) (lf 3422855203)) (node (lf 125908377182403) (lf 1071967774337515594) (lf 125908377182403) (lf 125908377182403)) (lf 2007277) (lf 98963160514612))) (node (node (node (lf 79791760533807327459983364) (lf 1035947767908483130) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26391299309604) (lf 1103492971191943216) (lf 26391299309604) (lf 26391299309604)) (lf 14295916739) (lf 3227975)) (node (node (lf 7748434236364146507923) (lf 125352782102600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 6272586616372495335436) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1892455) (lf 16643473415)) (node (node (lf 85231410240267290920763402) (lf 1035953265735155812) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935550638) (lf 7453250307880231714852) (lf 105565935550638) (lf 105565935550638)) (lf 16175194289) (lf 1117004868243521564)) (node (node (lf 10773132750418740527108) (lf 1130525562193559572) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 98531217785703672605851654) (lf 3195139) (lf 136351522308148)))) (node (node (node (node (lf 1335429) (lf 864791191127326774) (lf 1335429) (lf 1335429)) (node (lf 1324114369164140550) (lf 138001058578458) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 927853687049044106) (lf 3244303)) (node (node (lf 81000834017453136196747268) (lf 16644030522) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819226791) (lf 1103490773510832196) (lf 12819226791) (lf 12819226791)) (lf 2040021) (lf 3219847)) (node (node (lf 117108525670533) (lf 125358553464916) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 8781532961585907662860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1974503) (lf 119856096591962)) (node (node (lf 86321998758028) (lf 1130493675550572552) (lf 86321998758028) (lf 86321998758028)) (node (lf 1153027620231119024) (lf 7453277332776530870314) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 2023603) (lf 94565114003500))) (node (node (node (lf 4630585349) (lf 1026920779055136822) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 1130514568150859812) (lf 12416589989) (lf 12416589989)) (lf 1062962225558880396) (lf 3178789)) (node (node (lf 1302667) (lf 8855473088855513284672) (lf 1302667) (lf 1302667)) (node (lf 12953460911) (lf 7453223270889304653832) (lf 12953460911) (lf 12953460911)) (lf 9224371956382669815962) (lf 136350985707564)) (node (node (lf 12282224791) (lf 126458467762266) (lf 12282224791) (lf 12282224791)) (node (lf 106115288703129) (lf 7453178242589612261398) (lf 106115288703129) (lf 106115288703129)) (lf 16175177933) (lf 16644137066)) (node (node (lf 14966841503) (lf 1130485979237498892) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 909828291610361904) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16712130743) (lf 131952938975276))) (node (node (node (lf 1105927) (lf 589882) (lf 1105927) (lf 1105927)) (node (lf 10994736873683535806474) (lf 1130511270018580522) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 16040714439) (lf 3244337)) (node (node (lf 1812127763) (lf 1080980466318344264) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 6124985642184786214924) (lf 12148170915) (lf 12148170915)) (lf 15504007363) (lf 100064618692662)) (node (node (lf 10268876937) (lf 16644866148) (lf 10268876937) (lf 10268876937)) (node (lf 69823350956091) (lf 7453232287984164061210) (lf 69823350956091) (lf 69823350956091)) (lf 131957436235982) (lf 136349642981400)) (node (node (lf 6644129827) (lf 1130534357749841932) (lf 6644129827) (lf 6644129827)) (node (lf 1026937276964839618) (lf 7453376422963449479230) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 69826975096895) (lf 1116998272784269364))) (node (node (node (lf 83572078723204) (lf 15435874362) (lf 83572078723204) (lf 83572078723204)) (node (lf 97318390292621) (lf 134702926594110) (lf 97318390292621) (lf 97318390292621)) (lf 1728659) (lf 3162443)) (node (node (lf 29139004465171) (lf 131948912394312) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098979476296204436) (lf 828753600296828940) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 65428391780423) (lf 8456192011)) (node (node (lf 120407060603027) (lf 1117024664284954724) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015575691422) (lf 7453340379872779288612) (lf 105015575691422) (lf 105015575691422)) (lf 2105585) (lf 8855473069064303984668)) (node (node (lf 15369281699) (lf 1130494776001740822) (lf 15369281699) (lf 15369281699)) (lf 15503777987) (lf 3260675) (lf 100060390441014))))))
set_option maxRecDepth 524288 in
private def p26225 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x273c13886b90562196c32e85f50bf2194430a8bf3198603446468197089e062c04b80030082097c29889f48d8702e466b80f71936317414f806d0366321c1bd837f0636089c53589cf070209c466d844101a21ae636186bd0aaa1ae266dc08504e203540034cd9984e2aaa66bc0f71936317465a4cd58b9a11345f98a6499a7036406f8c7b143533465138c271451333e03a800102650ad615a80bc999b1854665c69f0cb9332604788cd889e0342462c69b0c5d22fe46688c50aaa22fa663c62f198b1a6c30f40f7846203da15ac623056a198630286609987330451581ab13f533060d181a7142532e600283f6800f17341588c4d0cb6001c03180670bea28045078651184e097c2988a109963020c0428a1a81ef0a7c0448caf00da17442d285a3051232c40d9837b06fe0e04187831b01a232ac65d80f71972281c5358a1f0346020c22080890b4616840318c4d01ae26a4025844f08a202b460a843b077d32fe50e81a3140532f650d81a3140132e65358cb9146d32ee044819d188d32e61378a5a996f1a743154c8380c6320a624c075017a31243034cb58476296a659c6970c7532c614f822303660dfa657c1e704d532a627b83fa994f0e34652c30f06ed30f61808381194502e605c8c9114f902e661e80b90ba20a9c144829b190e2a4a64fc065017a313430f83810bfa0ddc3248301043530f60d98c3c98cf31541c0830106ed316e2e68c4d188a316a61ecc670286327c6558a2d19520c0465289b900c202e41408a67194e17d4315864518aa295c18d8a15187a32b60d18132994f319c0a18ca9193e02e41418a7d194a26e406b806104da16942cd86070cb601d465382b100760e044fc837b02b60a7c1924c6799520c0464f80b9050629f465289b901ae01841408a6718ce0dec0e3829f033a295c4fc8c55007619142fa860700ea2a4c0a28311142932ae0cc8c8c9953319c1bb4ca780c2050c0a58075007627e2652c2451525328e1588c1f0435328634e8644993f02e46488c9a993b1a7c31b4c9b8ba20a2c147808d053632660f0826a992f1a743394c95817a324e31b86858d3e1872004c1790c6e18ec2fc86010c3a1a1405e8009082132460d98c8f852a0e4c1bd40b981722a4a646c5cd1917022c0c24c418b4a166c035806d064a310205cc0b9190d32262fa860700e9321e0d98c85871e0dea641c0df190302f430f8c7f8bfa31f6317813498f706e461c40b981723142632c0e5028102e60608c5d14ce02e414a8a7d04de290c13889df00aa02a414f8a5706020c4450a8199033a3192638c6310d2e192a632ca2d01be068c03289f9048a26e40a2803b01ae317e09980750d6f18ac34e860686f31a7c31440b983661adc1bb837903661adc05c8c5d18ca299a35bc38118ba299c2e68c5f0d6e02e40428c71052a29f45f98ab3188a313406a80d713be26e4639c04b181131b6213841098cf0e3c5494c6598da285262fcc5d18be299a62ec08d18b9317e2e68c5b010a317c1c08c6518ce02e46228c7306fe0c0418d8a5700ca076410d86490bfa187c05e839300d629f406a80d713be26e463cc04b18ef054403f4c73988a173406080cf053e0a546278a5714fa28b40328c4d095a03546398ab098eb10cc2104c5f98be3192639c4210866277a636cc6d187b036406f8c3c98cb31945598c6f8b9a2fca609c08f1825319650a806318ce02e42e68c4518ca021c2568a2d0116062462e80d914ce31b41c08c6f18e30dfc1998a9298df022c2e6818501720a5453e8c4d01aa06644ef4c6d80c60ddc1bd8301053e04e452b8c6b8c66076410d8c698c0a1932632c4c10b9a168c2cd8c6498cf17342d1859b037e06f40dc8ab3145a12b4632cab118c7309c24e4c618c9a02f4302862298bf0de41bb4c4f8b9a313a62ec29b04cd316e5f98ab2817302e451681a3142a2a4c62cc31118a30e3c1bb40b9834202e405a85cd011606140cb818b033227e44ef8041012e18542fc865d034202d4628837b07020e4c1588a7c98af022c6274c5583b2086a628c1a10b9a03040678c5118a7132c5594c518b9a06ac0d38a15145a313e0768188989b0ac4625c0bd0cb6312634e861a988f014c0544c458b9a11242228c43955a309c5584c41818a031c1bf4c3f891604a261ecc39145930ee2db85e49873173461bc08b03110de61888a9286ef0de4065837683d70a8c2b280cd06f507a60f481eb0b5930d609d8324831f05bc0c74c338b6a0b7417c4c3181f20bb22b8c5710bb130be017803109c530b614c82649857007401883e098530bcc0748124984f023c22b83b7084930962da833d05ed308e0a580e5024930861598c1f8c8a307634e865a8cc71a743314c1b819a07220acc06902b201fa60cc679182f1a5c31845118802142628485110b59305606180c9006907960f181e50b59304e22c84249823172c0b384a4981f06c40a881c6981b11840684c0b836205440e44c0980d2301e0b2807e980b129c5f98bfa980705742524c0182962ffe072812697fb114c2354bfb936a12b44db441d811e0ec420e4bf988a22fde03783af08012fd6228846a97e706d45f8c45309952fbe034807e883b10bc227841c97db084c101803497d7168c2cb85d897d3151c2ec447988ee11e401a456f855615ba5f3c2d706ba0d4a5f2c1e7053208a25f1c2ab04ed) (q (ReplayFast.packedGroup 6 0x69c0ec844d193e035c06a89b518f2276a03fc04b00fd0ab6156856717e913166628648855b126c62782ad088e14c42ad86950bfa19242628a550aa7019435c44c58b9a154c28f8735098a25222a9c5cd0e762544262c6b9095a2862156c27104de09b4042849b0b9a309c4ed8a53147e2abc03286b900aa113432386490bf217f431b86950ab6096404485cd184e313c51480a90936062c55781a702ee037465d89f484b706f462780b90c0203dc2d0859b0a361e0c605808904b609b413782ad0efa149436184c50a6209645548a3f10c6015412480ad136a10ec2018aa0898b34140428cef11f2156c4bb86930d2a17e42fe86810c921ae45288a53074e104c1e584ea855b09bc136808519de173444782ad04b226244a485530d861dfc05e8173098a1e765f98a2a8eff02240428cef0c3a187c2fc85fd0d02192435c8a5114a628bc1d3841300aa31d23becce71309096e6058783010a03dc67781bd189e02e412d8a1903b21ae432385f90ca6097c29886c314511dbe2a7894e84b717443c1825504b60a240f882091816021407b8cef0b36168428d81bd189e02e430086c31a0a1e743be8a5303b21ae432385f90ca6097c12e87c70efe34243b747c78b9a153c4a7824902e626d406b8c9e8efb173429888f9111a25244bb816f09d61df41e580a7122d1e762e882550512159c29482490ede14c44c3476f94a626d435c80d71841096e6058783010a03dc2cd85a10a3606f46278601017217343db879d0f8e1f2412d85310ab21b0c5298a2902e605bc64f876f01ae34246024c0b837a180405c85cd181633b4226844b17e62aaa605cc4f01ae03544ca8d09181533b664d878301ee166c2d0851b0c0202e40428cef037a313c2e68bf319fe09c46888cec99ff02144e289c113ba33fc35c4ced8b9a1edc3ce87c70f92153c676478381ee33bc2cd85a10a3606f462780b90c0217343c18cf9148a286c53089a30896035c68189c71a0e100c52f841d14c62fcc6888d0114ca12b43894d11837a313c0358155039a07241b88c65033d343e30d869d0c25340e687878301ee33e44d18a610112340c2018a5f0876015c0564d0f8c021e0c07b8cf91346035c05c8a61089629146778c9b0112340c2018a5f08763404067846499f3023414d826719f2326a3c1c06b0f06023414d826b003e31da3c1c0f719de166c2d0851b037a313c05c86010ba232c45228a1b14c2112c684878304920a2451881d3043a19142fa865b1a16271c686c0d504ea0aca685c089009602a23c1c5d10b9a09241448a3103a6087432485fd0c3e223c685877d0a9e1e0a685c16b02de02f415687b6911f224c2a7888c8eff17344a5888f02de1dfa684c06b18ee012c026819e9a0f00e465c8079043a181c00a85f50ce60fda361c44f0d853416223844b155132e6322864d0bea1814303867b1971340e07b8cf9011233bc05c8601148a29844d1844b01ae340406786c314c60e9c1fb86730cf617d430286070c9a01e4001821c9a0306f46278a1b196201ac1bf80d10602114c10f8a6519ff19240d38cfd8bfa33ee30f80bc99f302240de829b04ce0dfc140831104a533de05e861b0c3e17d42fe86070cee32e665c807899eb1a6c33b4cf38536296a676c1bd189e0dec1bf838106020adc32d85f50c36191405e821f19d933c632686910cf533be032806714a133b60b98a1899d7087466fc1d104d532fe62c8a8e8d73076410e460181ee02e435c8cbf0c0201ac63c8cde99cb140c6704cdf948e06f46768a5903b2313c50e80b300ca173462c8bf304a629ec02a8cdf0bf2191c10e8503092e29d266fc08919ca194c3408cdf0d8629e429884ad04be10541368c75884e02b2361c0890b9a31d2300ccbf016a1ae407b8a4700ca280c0d98ced14b2076467589a519561b0c50e821b01be192c30086310266050c0a28a6b13d20e3c0ce81c699d709445354ce784b2223a670c3a707f532fe0d986b9011203dc52380b919d633b452c8cef018e033c6708cbf19cd33860ec8ce500ca17346278a1d19e2087427b850314ea309c6708a79017a14c430e85f90d02126c53d84ad082e0e842004cf1989e287467280650c9217f430f80bd034e335c53d4cef81ee291c05c86b919da29640ec808919d6339403285cd0b4a16842cd837b06fe0ccc1808c41064a086c0688c4f0c9228742fe861f017a069c53d845d08b2146c53a8a790a0614c44468173129133b604485a50b360a6c133828106f60dfc1358333003e009c1928c7704a533ae0418085143a296461c829b19d300bc1354ce799ca019405e861f0bfa19243618065043631540e88a59053609aa361c3010d8532fe6558cbe99c3313c50e81a7093629ea35cc6b90d870ddc1c78a6a8d7303dc05c81b3148e326c62e8a5903b20194180821b0c9217f430f86470bf21a042d2859b0d86338435c4ce58b9a111c2258ce394f2309c53a4ce1989e28740358c9b18ba29644e580810b9a2fcc53d844d017a034c4d28cdf19c20dc4068801b181133860a881cc99bf1134227845114f229d429883a7095a105a361c5cd0d86313c50e81a719bb2fcc53d4c4f8116313a66bc5cd09950fe628183f88d8706842d2859b0d730c9419b8333039903de05c829f01ee326c66b86c303420dec1bf83330636089c5358381034202d4042806d0b9a) (ReplayFast.packedGroup 6 0x29824e1c69b0c91261650089e7134625de0a281328f8f035c06a89948eff09d41388a308d271a6c305460580ca1dfa300c53114a5131e5298c2714a10aa60318c74808b03dc05c85cd0c020114154860514a627fc3e3808f184e018c528844b0d2625dc5228085098e0ddc1808c87019e10940188c7b1432068c06f8c748d2717346138a51089627fc2d2859b064a0ddc0d982ad0702033c14d8693148a336c3dd4605808a02e430080f70b9a16942cd8065111e31041928377055a0304067829b130a309c212802100620e841d88c7b1386283c5068a010896140c35c864d0c0a19ec1fb8403180e26624e1c5cd184e0e0452d8a87143e112c0d18cdb0d86273a4c2c88f05522a2a4bbc08f0b9a0a6c1358033084a033464248bf83660732447cc050bf306cc2fac38f0399131e2fa82a9008a03dc2fc84c68bfb03341bf45f98b4a166c1c7832519e6173461385a30b360dfc0df849c898f131c53145f585520e3c54580f7008a0e3c15680cf01820e0405c86010b9a10940188c7b0b9a309c12a86c317e6330c2fa85571556113466d45f584aa112c66d89ce8aaf17340478c27084210cc4eb42a9911e0e3c2fa8557130a076405c8531111e0194043860106ee0c0419c8c550c8e17e4329825f0552231a2fac0b9130a14c44bb888f0aae111c04386010bfa06840d185f504de09c41238a171956270a45ec8bd117e154446445f583b2019412f86510ca617d42fc865b0c8e319c1584c05868e0cdc1bb45fd80ca02f430d861f0bea17f432d86490d723154180837707020d2415b85511321261605c8601008a021c2238557111e25dc4c28c21180a3174669806503660e3c1bb830118f232ac4e38275181531e60438cbd18eb02f430f8c4b8bfa18bc09c4c2198ba035c06a89a3138e01a40b1807e980b31746108c051979308664f81d31817091c5184c0598ba06e461c80e713ce32340c58065071e32ac1bb89c70602010404b86130c2a17d42fc86450cba087c159854d0aa21f324c2c88f0ba226144c4c2470511261602280f7098d25de44785570172011430080f712ee131c5004977810e174412a853103b20944123899913fa0a2406b826f0efa097c3e68551122f194c66582b2911f011450380f7008a0ab406781b3111e06ac2e684cb151d223e07b8045055a0a6c060859b0b4a0c941bb83810366155c05c8447010e18042e68a5b19b6273c6558a1f01be2fcc54784ad111e035c63989a8911f07640328c9f017a09b4137861d146e17e402a86370152062c0bc415984de270a026c04d02b1155e07b855714951dfe01d80748d2717340d584cb14a9155e05c80f70c0201142638a450a6217441c783770672091c1448a2f04de1f2a263c29b055b16942cd81b3190e0c941bf404581ee1dfc022425b94a6140c554404584b606f462780b90c0203dc2e68cb1055a131c27c855714a6023c3e386930a9a1b0c227841d138a10845278271008a109c1598ccd01351f2634f86148f73312c159469381ee18043e380b90d261ee23e3c0d50f771b0c4e247b9817203dc2e68c2714a2112c67786010f760acc32d85f5111e1ee43618c9a8f7709bc517824714951a4e2a886c31936271413887cc8aaf02e407b81bd189e096c26384f9055a32c430085cd0aae309c349826f147e091c54545578172140c0ec80650c022aa43e4855704be194432985f50bf2196c3238c5506020ddc1c082b101aa1f1a2abc0b90a0618042e685570aaa1b0c64d89d70f761e8c06a8173193d1f2605c85030c0209c43e3c6c313ad1a2e1808c5489f3173450c8a290a06309c51344c7837a313c12d80f70172131c50c8503092e289a263c0b9055a06f412d80f706b61f246278cb10a62131c52a849b14a213fc27c85310f8d131e22381a7095a131c24b8a50898f0e9c20b86810bf21a2c263488f8c36194412f826103aa05cc51780bd0492035c4d047c981720ab4298825b06b6140427d87c90f8f1f1c25785e70b1e0d4444c47c78b9a1f1a3e4c25b01720ab429885cd095a1f1e4aa855112a214a44a942ad837a313c658825b0172180407b85cd148a286c032850314c2309c24d87c714c6299422381a7095a02f430d861d0c3e17d42fc85fd0cb618dc3408649055a1f2410d830106ee0e0415b85510a9a25523e4c26d0b9a140c5308c2714c6111c008801503a605e420b84111462062c2aa80950e3e271c3c1c05501510ab60328447017a18742fc86810c3617d432d8c9f056600542a6841684b706f462780b90c0203dc2e6825b184e126c156877f148a299450d8a63089a021c3e38065093629940d38783017a313430f83810bfa0ddc3248301043d1f1e03580d701aa268c63c89c68f0706f424d8a65095a069c0438065189e09b43c180bd01ae03544d189c71a12342a3c1c26d010e019430e861f0bf217f431b86810c92087c10e8301002200541bf8179082203040c58427012a02bc4e3477f811a0a6c1338cf919361a560358c78855b06f412d849b189e02e430080f7055a1a4c298877d14321a5452a477d810a01940ec86b90e77097c39ac6470e2b1a7c3294695817203dc300825b037a0ab43498531088e095404285d10b9a069c25687150f720a2412382490d2a02f430f85fd1496192435c469581ae26a2349c085037a126c2e68c27189e01ac5148a53155e))) (q (ReplayFast.packedGroup 6 0x262634986169193037c09948698372216614a837a908f021412e481f852209aa3fcc6970cad1f5e32c86910c311f3604482830f051e9e6488a1c8f3b079c14c826a8f27100c51246f382aa1272377c5770ac51af631180bc8d0f28846278a088ca3281c16ccc4f143d061616882ec81fb0b643c98687030a03f210bc2511355061635e8217189e28240318a6d0b9a06bc0c48185195600bc01880e7031627444f7808101aa010404b86150c261a7c34e861d0ca21bbc13580cf053a109454e8a99088e02f45f981ab15351bbe4e8808114ba097c0ec81d5149a28e41168a808dbf09ac52e4217989e173c2e886df0de6085c377839f035e32ac123828e8de71af42d2859b0ba20ca41918225195e08b419982890de51b7e35e85a50b3617441c086f30e820ca41918225195e273a07ec68714421b7c07e87418702207c692889881fb0b643438a210dbe085c3c98a1d0b9e1744377839f01fa286c65887410512286412281d91336097c06b87538ca2307415840fd8b9e1e4c3438a210dbe1bbc1cf833d01fa095414e8a2d0f9a1d4c2e6879c8dbf03f43438a2105b216942cd8301044a28641908333065a1b7c12a829d145a17343e687a70f3a23223e6ca2d0b9a22643cec5e10f391e9e1af87538ff21cee16883588de71e7c3e6835f0f4d1b7e0328a1b1962040e0ec873b18a903f63438a210f260b642e786f3143203f4081839f06661b7a379ca210d7a173c65787410de61e7c3e6835f0f4e0ccc1cf46f38ba21bca3a0ca210ba2085c379c289045a287a377c81f10b1085e693879e82070b643c986bd0d0e173c10b80fd073e0ccc1a381028d7b1744046808905161af236fc1b113f60c1c41a41038d0e28842e681030dbe211c068845517e628b42f08a2a82071bbc3c9868714420b642e88367060e1f343a081028ddf1e4c3438a2105b217443cf86ef10160c1c081c9fb028200bc135898881fb286403287930d0e288416c85cd0ba2345c695889910f21e7c37986f110b20d8c4058d19143e1934324832d066e1a4434d87d70ea6180c32a8261143609ac01981d103c20a3c0e3819d014e278c2118869020603f45148409002d34ae68b8687144216942cd881f06420cdc0e64d1980ca315410d8cdf1435345e34381b1143228842d2859b13f60ca4183881f10151a1e3c986871a022872669c6490435273e11682888d0f34542d2859b189e1a1c0dc8c85064a334c535479385b232444e785a50b36345c51087930586207c1268d189a53093419047939a2e28844e785a50b361f341af83670f4e1e4c1998d189a4f1f341b38792903f207c1ae83671191207e423835f103d345e1268c4f139e16942cd83231a2e0b0c3e68d270f25345e2d2859b0646273c68b881f1192349e1b38a809a2f16942cd8323139e2a041af835d108d273e2d2859b11321e7c16188591922273c627824d0646345a16cc2d9110134961b1880a9a4708ac1904d1790160d8c5404d1184c61954329869b0d3e192432e8c550d720d8c27b8c25856e159c2af47dd837a0c923e9ca99088e2a7216dc08b05b51a1e68a862983720dfa16dc26904ce00bc0658c3885b316942cd82db06b618a41ac82d905ae0b443438c4f1a220d7c3ee87d3045a345c194881e8fa7313c04585930b9a16942cd83230fa60be40d780e703111f762d2859b0fba345c61283230fa51f762c985a50fba207c19682f68d0f09b42e68a1b011a09a4133801f006607840f380cf05220a742128a17143228745168a2904ea019410d8087088e270432680ad0d22109c3438413074a10ec5124d19846e0c82314c6291a3234861238a1e9a33285c1378a1d139f093450f462986b618a41b3835d119234644e781af04aa0e646558159139609cc51949cf835e32ac4e78273146d34662e78d1906922642314cc4f06b634441af86289a33090c1cf4629989e16942cd8629064620d2314cc4f0c52207c1a488448c5316942cd86289a2316942cd8847064618a611d832885b70d541ab82db05ae0b4412a86291a3234444cd8a1f0496091450e826f142d34661368a21135634644e881991a15346613982711472090453646298b9a3464510808b189e28240d781891956039c4e889ef01a605143144c4f836e313a314cd1f00c209b403a86070c121a7434f86450c5231545268d2113a209cc1388a39045629b2690c08b0b9a34744f781090316061c00e80a89a3b022c2e68d1c9a3f022c2e68039007627444f78d1d81ce066c0c34d1984aa34546888d191a3706cc1bd4d19943e345e199833d0fa5344668a81b91a2232146488a6a9a2b0a8c689c295008934460dc8c4f0b4a166c1538045054632141bf8325195608c40ac4d0985ae0d9c1aa4d07943614c45144bfb97f6266a681c0df05513406153804519ff0a8c6774cf988be33ce286856499df115463c4ced88aa0342673c4610995334e1538045054606cc1bf82270aea1582662c06314ca334c0d58138898f112422284c6997b06f4188837e993f039c63d4c47817e311a64dc0cd18f3159428f856298cf01ac0de8c6698eb0a9c0224c6786220502610c163071e071a605c2d105d51a1605e86850ca51dfe34e865082b31dfc0ac89c6980f17345318c2714c13016046829b04ce09ac13681d1193d2a1e2e684210aae109c01c809893af019462a821f0a06) (q (ReplayFast.packedGroup 6 0x17341d4c1b514422a7452e8a9b036228e450480bd01be187434f86370d0232a429884ad082e0ea44aa817d0756176c1a8858e9953068451c80bd0c3e1a6c33b8ca906020aa2668cd05155a110c5584c998c3602f2630c6c3153109f60d8827c98b71734222844919a128e62e6844508922a6451bcc27152d28361628266940f336455748bd9aa62a8a40cc5e1095a1322402c5cd14ba298c2f084ad129d1b7e28186b88ce7140c6a945938a6221e44aa841706a2176c2c9462386120e0e181858e856b14c443c427d836a09f40d781a1019602fc03089fb13fe284c04182b51a820e0c500826b0066188c50a86730cde035c0698d43140519ce06680c509ee140c2008a0e8c4709f40d789fb036a284c06680cb13fe350415a808303420184311466f98c208721c1c27d036a284c6a089ff056a06bc4fd808303420334065806107062854311c5650ac613dc10e864d0d22188c05e80d70aee280a1c1c27d13fe06d45098d41035e27ec06585cd07062844256853112aa17841568a088b270ea41d5858e87070ad40d789fb0106068406680bf00c217346138421084a283c213803100420e841d88503141a00fc20183f70ce619d433b869d0d3e1a6c33785f70c3e0f4400b80bd0906037406989e1137e281c0ad819d024d0ad606580bf03a207641358a0084fb16942cd812f056a0e0c36f835b0652164c183881901be0684030827d03a6360a2c9c2b507061b7c183812f0b4a166c1ad83291032018406b8593100a06d45598083117a29941a788111af6202a45ec1a1019a032c05f85cd04d6099c019826d084a31342238aae900b018418380d70b26206404181af0342032c05f8805117a17842268d46917b316c69a826d04cd164e06680cb0aca158c27b85670b26087a40cc1af0342033406580bf1ae6346432286490d3a1a6c32d866706da178451685630ace361c50e80d7056d09f60658805069e326413e8399103109f652d827d146d1b7e0d78d8114420ad436f812f019606d46be838300c236145408a39117a2a746c38d3f01ae35326c3c0cd01961bba45eca81035e288404186df025e068422688bd049a34fa66dc53114b922f603080d7017a186c30f869d0d36196c32482b7043a159c2a684f7117928e60d78a2101061b7c0d080cb017e01840e183991a7e035c6a68a9d089a3134136826714ba336c13789d10f0628e26a6c0cd019615942b184f70ace08742c9cc1f056d0e0e09781af019635340da8383055a28821c1c0cb025e35346be82b50b4a166c6c0832915021b7c1c080610b26087432686910cf6361c54c84450705361e06680bf0b9a309c2128a97074211241fd4593819a032c2c985a309ee159454e8503152e2fe40b385cb039e30441a5812109190e0e04181a100c2188c05e80d70705361636f80df034201846c1cd7f0435360609780cb055935fe32686910c6604e26bec2ad1535353615a812f0b4a166c1ad83291a9935ee0d080cd019635ec10f864d0d22188c05e855918f22aca6bdc0cd019613dc2aa8565156535d61268a8e9ae706d45154d4d860e3532669c69b19a53536402835f10710ad609781af019617342d2859b0b46286415681b50652293452a82b51aea22d62e68d4d06ba0d8c43d42b5836a295426380cb025e0ab452685a50b360ca40d78a190106068406680bf00c217346b98a570ac6159c6bd8a4504d6099c019826d084a294c2568853058e291c06b82b490a7173440b88b506ce214a6bdc1b514aa032c09782ad149a06bc50c85cd0b36168c1a78d7b1aea214a6bdc0cb019a35cc52b85630ace06d452a84c7038635ec5238399149535ee0d78a190106068405f806101ae0ad46bcc26d04e209bc6bbc9c50f0628ba6b9c1b514aa032c09782ad149a166c0d78a190b9a168c2f08d73148a0d3c43d8d75895a318c5294d73836a2954065812f055a29342f084c7035e286404181a1019a02fc03085cd04d6099c019826d084a294c25688b514960e6452380d7189935a60308d689ae30d3c1b44c7f98fe19526b7c6930cbd35b6303869d0c5604d236fc0cb017e07440ec86de9ad7124454b407d80c201f26b4c03d00e9359e533827d148535962e6859b0b4602140438d6398c6298a6b0c061189132260308c889abf145c2b24d5d8a622aba6adc0390076271468e89e4898f17342634d5993c6296c1168a309953033406580c5017e173454c8c27084a2a5c01983a1195208a26abca43045a2a4a6aac0cd0196031405f80610b9a309c2128a0f00660e841d88229141a13dc6a9c40307ed354606680cb0a1f143c2b24c5f80c2333c348864d043600440018c5e999f01843078633199d353e2268c44898b131410f4d4d8b9a352e418835f100535262f0836c9a8f02f41b686211a8b1a5c3344c899912186a6a1cd2d137d35062e68445089228446138a0e9a7f29b41838a029a7b0a543144d3b81be068c042834f060e05dc46488c50c7134e6311825d1a6f1a4432c4c99946629640468c989a6b34d4516427d83c209f269ac34f14cd349e0d280831a4d34ce0f0828a9a630a445224d2f81ca319a33ec66d0cf934b6044827f04cd34ae14b86ee9a4f0da40bb8d258cd6345e348863c9a1f343c05e4caf8c3a02f2649c34f017a324c0bb4c1d94b20d3c53649e3811a1e7213ec08d04fa09a24e7c14513d9) (ReplayFast.packedGroup 6 0x364e28d825b1125364628084fb0b1d363e64880f68c47001c529862315320dfc1808cee8c47294c0ec81a701060d3c2f0826306de14bc3114d7d80c202343ce826b14a6009c01981d10cde13dc200825a99df018462a4cd58192030c01184ad1a9e069c041800700c21e741358a53005e07440f08a3f017a00f430d861f0d3a1a6c303864900ea086c0a1830102820dfc6a383071531008e041800700c217340118d7d19de023c613845b10ba10945558a6507622a8c01f84030d8627740698cd5052e0a8453d8a5504e2076412e80791a231a4c32a4cd5811e116c2e68cd499df35f4011808300c22abc22a8cef052e0a84151829d14f6295454d8a6501ae07640d28d8f081a344444c4d8f88aa36360308d8b9b0219ba60fc2b7183e31526c4c38d151d360e6488a7a9afb020c2e681a7095a33bc06080cf052e0a84151829d1afa29746a18a9914da1084217842501ae0e846c18d8189ee15d42af4d7d99de0a741508297019e030425681a70046020c2e68d81184e1084361842f084a0e846bd8d850aea01842af84f71b0629446be8a749b0701842248cfd1b05361606b80d31395360e03086770c920fdc20186b9149d35ee25681a7010601846aa8c0714be034c01c84491af5360614e82a1052e033c0308a6314f2294c06b85751afb07642af84f7043a19bc32484c30d36227432a866704ba0aac1b54d7b880633da6b9c40303bd343e2e68d0e9a6b324453c4d0f811e3356212802919a93416046826b004e176a66ac08f01a1176e04680d08993004c1fa40238992008c06382a319aa2a6a011c0231536321c5474023869e33545328027004609aa264c16f02e6020c03084c90bb60a5c151829d18c2297451c8a6d01a600e41388d0f012d176e2ed845b18f1176e26484ad15320a8c6438a8a899312b42e6834f0992009c0118029018e032413585da99ab001c1a78a65011a0a7467644c9895a001c1a784c91a82023414e885d155231f622880d090bb023414e826b0066173422d84248d1b13dc33744c9869e12b40b78173010601842e6844908aa09f45318d55011e10840698039084e343c04c427d88aa0a7463c4007819603340d7800701ae034c13e8a1d13821b0c3778cd484fb001c06980d704fa033406585cd036606d468285571ae615dc264868d15362abc559834f05691a362648d73000e034c0668d050aae06cc2e6868d10f221ec42e85e11a69217634681a1035e09f44f18cb11ae606c40d984c90196033400380d71a0a15dc6a986390d3618bc50a80df00c2173409a807310b91a360d980cd04fa001c06b89e31ac63072264c0cb019a09f400380d71a0a15dc4f18a67036629740da8a650bc206c450080df1ae602dc0d080610b9a132434688e70d3601cc63e45778ac6357c2bb8a749ae73414066800701ae034c2ab8d731ac629e26b9c4ad000e06d406b8a7b019a358e2c0846a9abb1b0c4ee4d598d86277a6abcc45155d318654d89d1095a31826aaca65138e12b43618a629aa7285454e80df069e05f26a8ca0914220ea46534d4d8bc23572312c625017907761a78531095e22640ee82629a8f284c2568a10988717346214d438b9a2a5c54d8c27095a2a626a0cc07095a299269ac531153134662f084c89a0b06c40da8a4099ef02f430d869d0c0e01e266cc4270841318e0a28134800f09f411b80068bbb018463141dd8bba077266ac27d13c606bc654c0fd1a0e28b2653c531082d318e40c80bc988b1304520c3eb117b166c2d1849c9033186c34e860700c21d0601f840300f1176e2128a628757329c54743a9869e004c00a817d081e098a003c00704fa08ec535400784fa354400341df80c233da003c1af04fa278c65881a100c2173407b83a903be176c00384470e81001e0da827d13c6077c2ed81af1962068403080bd0c361a7432d80070bc22994547822d07562902003c1af04fa278c65881a100c202f431086970cd206c40ef836b000e28041a789fa800f06bc13e89e31962068403080bd0c421a5c33481df06d6186c34e865b0c0e06c42ed85d1000e296c6ac822d007a0a24158807502b2051465d89e6800f06bc13e89e3196206841a780fd04b2001a2edc1af04fa278c65881a100c2299c0da8ab3188a02f430d869d0cb6355c1d5c26f0561077e13e89e301ee06bc65881a1019a02fc03085cd0756077c5168d35036206d450a8ab301be311405e861d0c3e1a7c34d86370cee05f42568ab1184e109455683a107620c2e1fa8403154d077e03081af04fa03dc4f183ab1962068406680bf0b9a077c2ed85310a5e1d0405e861f0d3619dc40c830b1452309c2128a270f270e841d8879307e920663a085e10aaa06d406680bf00c217345578c27084a2aac1d083b111791d062e6844d19510c2e1a785cd10f606bc13e89e319620684030859b0b4602f430f86210d361a5c33b866906de0c040d881b506160c142558c63155d0c2e13e8d5514210c1618583050b1d176e65881a10b9a166c2d18a1b19aa06c40da80bd14ca188434b868f1032358a0efccb1034203f43a0830103be33540d88d031401077e0d085cd069e22642ee85e103be176c329869f0c3a02f4654c44b036a281a44acc27155d176e13082ab112a14a444b41df8b9a21e422384af017a187434f865304c607760ef81dd0b1d0eae4f18cb10342)))) (q (q (ReplayFast.packedGroup 6 0x110c184440982da28021fcc29d19e50eae0308a5114c2023414e8cea870717340038ce6861309f4531417588c234aa0b6c0df013b0c1c15440238b9a008c04e816d184e2aac0ba830903be2a6c0ee8cbf1981077655981dd0896020c03081d9069b140c33741df8612020c0d281de8613034c6ae41df956617346138aab0896023c03080bd0c361a7430981df14f61b0c227830b13b9077e2e68c2706122acc555844b00c202f430f869b0cee08dc5598aab089601841fc8a5482eb008c04e8ab30b9a05b46138aab0896023c0418a650f3a2954281834d02ea2a6c0d281de869b0274532816d01ae1c041488a7a83bf0c242e68c2703be2aaa184c5cd184e2aac201841d154505b604e816d01ae35d453d42c18a0622320edc2911a5905b604e8aaf02da076c54d41dd94aa0eac07b41db804602740228007052a36241bd4175800e0184046879d0536317452a826b06fe0dec13681d106020e0410d86450d3a196c1588d8282db008c04e8ab3088e020c03081a5017a187434f865302da278c0ee8a6482db008c04e8ab3088e020c0d28061017a187434f865314aa05b45328531069e0764131416d813a29540118ab3088e020c0d28061017a188434b8669095e05b453d81750ace0b040678467084e076c1a6836f11320c24181852d0b1d0d3622380bd0c3a1a7c340854f0aa2104c00a866e83b7020c0d2834d1b22076a160c08d000e01841358d0503a211443378503155505d604680bd0c3e1a6c32487b904da09a40e8866f0436140427d838282db023430e869f0bee186c34e8613013a020c03082911a5a099c13589dd04da074401c852f012e10240b68016813b008c0ba809d058219cc25580d31b1e3182255c09d004605d41608673011e353c0d3808300c2173405e861b0d3a184c40c80f714da12ac630430b84e20c2a40cc1750582001c3ddc2930df919ce1a787bb0526095433985e10d86174414587a3046208ec0ac8a6a8f7701b40478007119919ce11d8a92895709c4227830b99b214ba160c09d02ea008c40c82c10616034c630829509550c2e0118175013a2064160808f0b9a033c21283b10742353c0d3808300c202f430f869b0cee344c011830500c2350c526867315290b0604785cd019e10941d883a10b36309c2d0851b04aa353c0d3808300c20d6c1a782a5058202f406985571ab2178444985030f750b062cd85a10a360c2c2f0889311321534160889c8617187c34d86771a9e01841858aac903305d400386fd889e343a10cc24d152502762e68175184e001c2cd85a3013a08644f18a5d053e0dfc18d849c8433008c04e830502ea023c6a781a70106173410c86fd019e0a6c14884251a86293453683b10a06035c6b98a948dfb08640ba85cd011e1bf2182c0b91539086604e81750046353c0d3808300c22974182870119fa0862182c175011e17340678425076235ea10cc62f000e0dfc1808cc5140232f452d409d82ea023c0118d4f034e020c03085cd0432033c21283b1013a278c1498d4114be296401f840301ae33da04ec175011e173410c80cf084a00cc0638305052209a404e84ab8d86361204ec26d0046166c2e68175184e023c21283b1006212ac6a781a70106001c03085a3017a186c310869d0d2e181c33487410bc21b0c04e836f060212740aa8140813b020c03080bd0c361a74309808f0b9a1084213816f069a027454389c50a06076a3a0c061155a1d0455343058046299c18280d31aa908660ba80231a9e069c04180610b9a1c0410c89e31a8202f420e881914bd1c06047800701a6355413580271199086601185cd02ea023c6a781a70106018405e861b0d3a184c10c83050dfb09ac0198623889e1092297c03901350c162f080231a9e020c0d38061017a186c34e86130b3617340ba8c270b42146c0478d41148a140c449816f1aaa113c01c8cd90131086604780830b9a299c133826b04da00cc0f084231486109c219803d0136277a0bac4ad0c463654256817514c6188c0118ab10956353c0d38083000e01841a785e1113214bc10c829314f2035c05e86210d2e19a41b7836b07022a2c1828d971a8d086601184ad156217840ba8a63069e069c5298d7d03b2086418384971a8d0866030836f19a6199a0bac623018e030401184ad1562353c0d38083000e018414d879d05222a645298a790bc2035c05e861d0c421a7c34b86370cd205d41b7836b06020c1c1c08d471516054c0e38141031603640bb41758046353c04181a70c460184256829114f2035c05e861d0d3e17dc060879d14a62ac414d8a99019e031c2558175069a076c27b825b17f22a8401f84010742005c10c84970552351a0edc0bd0c3e1a6c324866f043e076c184858e8c47008c2568ab10956353c0d38083000e018466a8a6319de1bf454c8701017a187430f86210d3e1a6c34b86530c9219a46c786228e03035c69a46fd94c60d3c2f087010dfa0342677c023095a2ac466a8a631a9e069c041806108a233bc05e80d714f2324454c834f0bc2364a677c023095a335453180070c3e1a6c3248d5715320dfc1808cef1b1e294a6abc6210d2e19a42288aa91562069c1a785e106d6355c1c08a8b1b2f054c0e64d93846e35f655885a10b36364a66ac023095a2ac46a781a70106365c66a8d7c9b2f035c0698a791a5a276a6cacd151531) (q (ReplayFast.packedGroup 6 0x227621384668a5b0744136889c899302e4264804519fe132605c808300c229b40d284c9017a188434b868f0a5a29d45368a7d034a008c2488d1914f514b605c8a6d034a020c03084c9017a187434f86810046001c2e6852d13c629642ac8bf103bd14b62968894899302e422a8a6d034a008c04180610b9a02f430e869f0c6e132453a8aa707f2124452c8c1d19ae29ea264c0b914da0694011808304fa296460e84c902fa05ec20180d901ba037c0c58a7113d2280c0a7805b0916049a621c34f060e200a553c5cd19c525461af82b69297125c0b68a14913b020c03080bd0c3e1a6c3248023189a086c18088b487570a741fc856509ee0eaa3b7c76f129122561f5859b0b42146c2e68a6d148e29f453d87bb8bc2140c4a744c98106018405c80bd0c3e1a6c33b861d0d3e18dc12a8023183a132238cc08300c202f430f869b0c92187434f86370c361a7432d86070046291452e8cbf00f213dc00080030abe05f410d856706ba0ada2bbc5cd12ae25442aa894a8ab329b40ee8a7c8753033c061826b04ce07441368ca28173008c00385cd054e0ea403689e3052602e422087bb0aee225418280d10e3e156438c48959a9e008c51782b48f77110414983eb0dfa34ac66840b9817232442eecc6f0e2502e664880b907520a4c4f1806d054e008c00386ef0aee22743dd85dd1129227618286fd113a03422eec5cd0bb922562e68a6714ba1ede2f0871f01a11bbe229845501c2038c2ef81dd0569177e2288a9683bb17341a785e110f5038e22a8451155903862288a6081730ea41498083000e03841bf830101c634ac05c8d030bbd038e07083a9000e0a4c1bf831b13c6038c622845303b9140628080bc8bbf03841d4800705260dfc18d89e30046020c0308a010dfa284405e87d30a03331430e40e387d6166c2d187b681c30ea414989e30046020c003806101c21bbc05e861d0d3e1a040718895010601841d4829301c21bbc05e806d0046001c2e685010bbb0d3c37480d081c3020c03080e1017a17742298a9a8bbb187434f868108aa0ea44f1845303bd03861d4829313c6008c041800700c2115405e861d0d3e1a0407080e394ba0c1437e87d3153103860418061017a187434f86370982008c00385cd0a020d3c43c887b0bba05f42f085df154e038c070841d1aae14cc2c74a379ad62a6a44ec71d15311eee4f18023000e173415a889d0f761c041a78879119b14c446642b58b9a2aac5328ab3184e0d3c15a8aae912b187434f86810752278c29681df8046020c5598a6503be2abc3e9c3a7194d07760ee8a648f6f118424e45018c421a5c34780231a321402389c1a5034e2a6a1d4cc91075113f60018074898b131405e43a98046001c2e683a909fa110469587d30e2628da27ec3a909fa164e6378a9a89fb0ea40118083000e01842e681a709fa34ac18280bd0c3a1a7c3408713152e01bc6138a990e3a0344148859314b91c762e6808d19b61c62389c305149a17342d0859b07d6140c28d87110e26252443b894f01a2153c148894b14ba0af412c87b689fb0ea452680230b9a16842cd845108aa2a5c28d83050a0625244a7854f0b02252a1d4c023000e0ea451784410b9a13f46a78ab30896111c44a8cc089fb110469543a98a5a008c00385cd197a34ac1d48a5514ae178443d871d0e3e03441a78d30875306940418061197a34ac05e86210d2e1a3c01185cd09fa0fac61383a918860d3c43c8d4d10f5310e037800719b206940118d18875306940418061017a187434f86810ca618dc01185cd0a02310c1a781d907521044374817b04ba109c04a818b04da02bc4ef44fd8046001c2e685a10b36146c66084fd0a061c4443b894f069e337e2f08cd98bb6299227ec61d0d3e18dc0d28023010617345598501069e21ec0be88770bbe038c07084fd0b1d32f622a8cbd08a2283265ec1a50106018405e86210d2e1a3c01185a10b360fac28d8cbd034a020c03080bd0c3e1a6c32480cf0186008c2e68cd90a0621dc4a7834f06ce17845328cdf044133660d2808300c202f430e869f0c6e008c00385cd156614042278d57069e335e43c8cd590f605f429985df01c603842c74cd38cea331634f86808843023c21044c9899205f2660c5cd15562ab42f0887b0e3a0d3c53085db8522176a65fc061017a186c34e860700f2000c3374cbd94aa346452b4a0d819e030c01185cd0b42166c5558aad0a36178443d8955129e0d3c2a68a61141a255a4e2ca4503b62712630c9d103b62972620c1a50046020c00983a702fa0d3c1844c3f8b9a2a8e0478424954331040684a9d860e14c44054a9380da0a4c0684a8794ce076c4ef4a6b88b2132a527c2a11abd28be2e680070882132a466c49115511a36030868c82db0694041816c913b1244556489988c213ea40cc4590ce51c062488a608ce7001c66b46698922294231fc08d0c3a1a7c2fb861b0d3a18fc303808300c2099c135826d003e00bc0e881e1145e00f400b807503ee01e406e814305d2100c4f28c3f149d0d36030834c8813020c0d28061017a187c34d867714c629143348a6109361022334c06119c9008e011852d800e17345f845018c3e1a6c324861b0d3a181c533808d0f3a295c00380611ace0a440e98d6904d6086c0a18027005e0c041838141142913ee150850e895712ac13e8a608957) (ReplayFast.packedGroup 6 0x1cc1e687650942247205cc01301ae02dc0578c6f004636140448a590f3a225453a84510a3e11aa05bc01301a6318411b801301a6271463780af150e001c01185cd0b4a166c05b80b9198201bc66c85e10e3e0344152c2bf1a520ea205cc5cd0b42166c1f585030a361c4466f894e816f008c05785cd0b42166c228851b141a140c4a4894f0a9e16042bb40af8026035c01180070b9a115469580af1b0a29b4044834f0dce03441508a47016e29d405c8803092e34fa05bc4551a56004c06b80071b0a02242e68023015e29b41a786e701a20a8452386c314f202dc05a808300c2173c1d380b90752200c1cf8d3f068e1d440a0807301b20fd40be8c9d0ce902e600384551a56004c06b80af14da0d3c01185cd1b0a022437380d10542291c05a8083066d004e05c82a5002601121c1c061183d004e00982a508820a8c63c42a580260e0c1528a39146d0cde03085a50b360c041908c5506660cdc255864c8993062c0e342a5854a0d3c01185cd10e512ae34881c70c7a062c0bd438387060a940098441000e173422484ab09962a6a255c0130892110c05c8023069e28bc12a85cd0ba22abc361828b13ba1026138879a870702e400985cd07062a9c2228cdc875322d44294383802602e4221844914f2206453d42a5802611042e682a51a9e0ad4225844717e60c2e2e68a06856b001c2e68c52854b004c15282b5180e11141c18a64856b11246378a64854b110442e83f9095502be52c829d1a09004e05c8013015e011213ec0610751077e151837f06020dec1c0806118aa191434e865b056e159c22a8562815f33fc009c4c90046020c03085cd0bba09f44f180bd0c3a1a7c31b86530d020a940ef830b056a0c1454b8c2715321c742988ca7082a004c00a842702f2097c0c5826d04e202bc4e842b58dde177404185cd069e21e4374817d02f6004406e80df03160974136827104de155c2048d5103ba14c415a849b15510c2e0ef82a50bba020c03084c9017a187434f86810c361a7430980230b9a143c18287d31532023c361844f06162742287c1df054a17740418061099202f430f869b0cee187434f86530c6e008c2e6834f10f221ec374817d02f6004c00880dd03160974136827104de10242aa83fa881327e44ef8a4300b202a20efc2a50bba020c030827d13c602f431086970d1e29740ef8a6700461c0468c82b483bf09f44f18a5d054a299c2ee808300c202f431086970d1e187434f8681004617345f98d1903bd0a9613e82a108aa143a13ec5dd0992008c04180610b9a09f405e861b0c3a187c34e869f0d36181c32d86370ca61a04324863f054a102454b8a4d060a309c54c86b9194e13dc1d28bf91529102601182550dde177404185cd069e21e40be801104ba09c42ab84090c02295a204c5dd0106008c1a7817d000203642e686e710f6001c0308c550d7201d418087b7028605046a942a58c7e17740418061017a187434f86810992008c2e682a5152e177c5268a5d184e2a642048bf9152a0e94208852d884e1192204c08d017a187434f868109ee19bc0e8801504d2104413684270f72159c23342a58c7e1774041806104fa02f431086970d1e008c1528a570cd21dba152c63f0bba020c030827d017a186c34e865b0992008c2e682a5011a14b436f80c7019e13dc20487410f6e25542a687b904da100401982688f6f17342aa855112a221e23a0c6210d2e1a3c6378d19155510264a58aac854b18fc13e80b90046001c2e682a514ce301c53086ef080e01bc20487b705691b7e04680bd0c361a7432d84c50cde0c040e888b504d209b4158452d811a14b4264463f8bba020c030827d017a187c34d86490c3a1a7c32986370c361a7430384c907d618fc3a0834f149a1b7c18247418b36168428d80230106173443c887b0dd205f40bd8877002203740c5855504ba27e43a0826d04e2016c38cc0a913bd18fe2cd827d0b420fac28d85dd0992008c04180610b9a18fc5268a5d060a023428189490cde253c0e8854f0ce709a413687b88c7f008c13e85dd0106018405e86210d2e1a3c38c8a57148a18fc339876f9a32295231fc0cf089e18fc1d38a528e33008c13e859b0b420fac28d85dd0106018405e861f0d36192430d869d0cb6132438c8805011a1dbc2b387b9056e09b445a82690602074410d476f8b3616841f5851b004617344eb85030ede15da4ebc02307d6020c03080bd0c3a1a7c340861b0d3a181c2e68741083a2ac41d38bf0900b0fac2e68a6713ae140c43b8367129d1c6613e859b0b420fac28d85dd0106018405e861d0d3e1a0426480c3019e114c22787190a5b09ac29682668e33299c0ef8503100909f62ee808308aa09f438c8a4d03b2363238cc08300c202f430e869f0ca618dc22a84c9004617341a7887b0dd205f40bd801103160974136827104de35dc1d5c061017a187c34d86490c361a7432d8c550d1a0d8c612427d8bba09f422a808300c202f430f869b0c920eac6038a450aea020c03080bd0c3a1a7c34084550046157c3468467002a31b213ec27d0992008c04180610b9a02f430e869f0c6e194c38c8a4d069e1ba40be817b0022062c6bc825c8e33187c34d864908aa0184184cd810d7109f62648023010601842e6845504fa29740d280bd0e321874201869f14be18dc3408575083a31041848bf18822))) (q (q (ReplayFast.packedGroup 6 0x6a40118491141d0a0605780e106060fe42e6808b000e06240738389189e188407080af06060fe40458c4f071217340038189005e0364073830b0b4a166c19484c70502111422382b485030b6c04385cd0116001c0c480e701b20e246278061017a186c30f869d0d36181c31786690a1e0a046ad89ff066e2792140c08700c202f430f869b0c92186c34e865b0c2609b400980fd056631342a688b50cde087c205800303a60c1c04d89fd050226fa287c061140627a42ee8a46898f173404580070312039c06c8c4f0ab2155a1fcc013145a0d3450e8a29144e2864043844707f206a4011849b13f50fe606b808d002603f403080bd0c3e1a6c324849713f60c1c262821b0a9a0744339430381c202bc00980fd0606278c1a68c4f071218041a685cd0116001c0c480e701b2313c1f58cd1002603f403083f9010e02f430f869b0c5e12a4263853118c627e2263c06118c6279a254c5df14290fe60308a63142227d4042814519010c0e00983030046114c2554303815e038418185cd0116001c0c480e701b200bc62783890616132c07080af0aee0c0a185c0cf04d618fa181c3eb19a2004c2e68a2d145228641818bf300450c0e28180870026287406b80610cde074c6908a1681c3115427d8455095631bc057845501c20c0c0458c4f000e0e242e6818901ce0fe414e8061061629146ad89ff13ca29540428145098e3122185c0af08aa0384181808b189e001c1c485cd0312009407383f9053a00c418583ab0802176c0ec808500c213dc34686b9088a193450989f70d220c1c0a28cce87f315942868a5109560eae507850f13e50c2e4f3850f14010c0e0098a29144e28642488013144e0fe450d81d901fa14cc0438a1d01ae01842e680231456316c33780bd0d1a0eac30f855f0d36159c32487b918aa09642dd830310f612a42c740e188aa13ec22a830b189e12ac05783890b9a022c003818901ce31e414e80e10c43294c2edca1113ea143e183814518bd12ae00980070b9a132c0114389800e32ac6c240e1874e110c04385cd0116001c0c480e701b2313c03080bd0c36187430f869d0d3e1a6c30385f70c5e1924070838913fe318c4f243898b9a022c003818901ce0364627806103b2005c01d89e1060e3152070c5cd0116001c0c480e7189e279c50080e114890c2e22a8013145213ec0578013143a001c2e684cb0026286463c829d14360764221808701ae01840118d8a81c3051430240af802603f400385cd0172038451083050116062401880af0a62038e3118a98815f0384057829114b9038605c800701c20c2c4f182930712038a185c0e10026001c2e684ab0616023c6138425144e00c40c4430b895602e4070801301fa001c2e685a50b36143c0458c4f03120e2419480d901ce0a441858557119a313c5318a01035215622abc061142a299c52b81a9060e31ac334430b8522173404580070312039c06c8c4f002603f403080230aae1564603830b14a628444fa81d90bc20c1c0a288110266096431887970d2e0af4325884b0a9a08822acc5cd0116001c0c480e701b2313c00980fd00c2021c2238531148a279c5008145060e04cc31886970c4202f40698cab138d155e00980230b9a022c003818901ce0364627806114ce2acc33480851a9e18c434b86210aae02f2287c013000e289c1a6806f0bb512ae07085cd000e132c2cd80b90b420fac28d80e10026001c03085cd004612ac203808f084a00c41d083b1187228945168a2b09f2100c22585e107ee1ce433b869b0c3e02f406986c3138112ae2cd80b907d603842d184ab0a1d155e06985588a1f166c2d083eb0a36004c0038a2d143228ac1a685e10a060234148873701a10e262e68388869b004c65440e1846e03820edc0850551038e00980fd000e28b437e8d0681c3004c22980cf018603f400385cd03b6038c1a68189005e09ac07085310dfa1144554434d88a2289a0edc0cf000e1bf400980230172033c06180fd000e17342d2859b03b6313c0c48329005e0364073826b0c7e034c1a685590a6232ac4ed434d8b3616841f5851b14ca155c28741db8882033c061801301fa28b450c8a291a0e021c0ed826b13820744069834c8c7f110400980fd00c218fc04280bd0c3e1a6c31786690a62294c50885dd13e919a60308a1513f2177452b463f8882033c061806100e202dc5228a01010e0c1c05e8cc7130918060d48a151422177e2988a008bbb0c1c4bb4577989e29022acccab13bd155e53385031489143e5338a451402178418388428957313c24e43898116062401280d0868f00ec19bc14500e90a9664b86068173115469540af8026001c2e68a2114ba022c05740b78026001c2e68a2914c602be6748188804706a40d68a13189e28aa009c0070026008c0578d85011201141518455190e2a82057cc910047004c06b8023015e02dc05c8c6f0ab229ea05cc237016e001c011801301ae034c05785cd0172274418280890d862a6429887170432114406882bf071222ca10cca4d060a17342d0859b0a362a5c28189488173001c2e68023016e0d3c37486e7015e02e406885a50b360a9205cc5cd10f621e42d0859b08a2146c43b8555043102de011801301ae02bc2e680b71b0a31bc5368a7d14b2022453d879d0bc222544aa8a7501722fe44a78a710a9a255c29288e7128e) (ReplayFast.packedGroup 6 0x6940418007134204cc5fd89b700ca076401180b702a61a7c323866504321a2c1d4421980d60d3c0d28083000e0e046b88301028203640be863b0d2e195c12e826f048e267a049c34f0026069404185cd0ba20a2c10c809304e203543cd86b10f3e12b42068a55017a076469c4219800e17345fd8409132905661a785cd17e6001c2e889a514f612b40118245051228cc3cd827318e6272a03fc5cd17e6069400389a314b22914532806900ca1114256802302c601fc00389a302c6020c4e380d5017a186c30e869d0d3e184c31b81c901aa020c0c58179048a00040ac80968127174414585cd13962774256879b02b20914011c5a50b36173c190839f0751004e0098023036a024a0bac0651a75024e2d2859b01260ca40ba824f03bf001c2e689a1133226e45fd89b7060e077a0bacd870045004e0038012812706c4011c0070026008c046829104d6009c63e8023011a0a44135802701c222f4011808d052209ac013809301c3114c06840938172008c046829104d6024c057c59b0b42146c00385cd134226e44d88bfb0f7626da049c02f004e16942cd824b064200de0ab8140804716842cd8037004632a40d281a30e262a645268a5d060a282424d85310a362a5c10c850302e62232011c093144205d4011409382ea1c4a01bccb1000e02bc0708ca90482096c00985a50b360ca41a7803714a62844558806503b2037c1838811101615546bf8220806f0d3c2d2859b0652173401b809310f212a4298830714ad024e01b8491095a351c1838a54806f0d3c2e686d30dae200c405840d095214c420780df14ae07640b681390c6218bc34b869b0bfe195c31c801704ba05dc01b809304da062c38c425b800e004c2cd80e10b42146c1208ca90b4a02bc194834f0502294c5088ab104b60c1c40442818482038465485a50b3602bc194834f049e001c4d08999153a26e2120c0e1195202bc00389a314ba2914500806501be0c1c09c86310d2e192c1208a3104fb074c10d41df8bc220c2070c297015e33e407041338b4a166c19480070b9a26844cc89ab17f6310a070c59b0b4605d424e40af815e02e40708ca881c70afc06840e1849e001c2e685a10b3626844d589b513720d3c298887917f6126c28d82c1136102de3298637095a001c2e689a1135607641a78cd504c502be00389a30496296a009c24f1355001e0578c91000e004c09980ae800f02bc6808013015e0c2407b800701c2022c14f806d06fe0344230831b016e280c0d58a7a81c302bc0098007053e0dfc18d89e3016e330c44c834c802702bc00385cd01c6023c0098c4f031200c421280cf0559004e071808f01c202dc05a80af0026001c2e68a19143a077c50d829b06f60dfc1358381060200cc13e842483bf03840098a1d1432038c0578045016e02d405780070546116c1bd837f0ac60e0418085670705038e07180e1015e0ad402240e381c202dc05a80af0026001c0308a19143a038c0468c5d053609ac136837b06fe074461e40e3802602dc05a80af000e0d340ef8a1a816f02bc05b80e3061204ce1a380f681c702dc07080af0502011205bc0af016e0b646488388816f02bc0718007053e01b403085cd0606022c0c48c9f01b203442208133017a021404380b6826702bc003829f06fe0c3c18080610c3e1a6c317830b139e04ca185c0af000e0a7c1bf830f00261942184cc91015d0c0e05780e3000e0a7c1bf830f0026287a071c0af0b4a166c07182d9189e0e244348d3d071a0c9216cc0d7015e004c3d342b5815e313c15182ac81c702bc0718d15189e0ab405740e381c2004c50e8a291432038c2228c6f1455038e0098a29010e02bc0038061017a301430f834d14361a6c15186490d160dfa070c0af0026001c2d2859b052a0dec1bf838d05b20c92057c013000e17340708a210116062401880e3002603843438a210b9a022c003818901ce27bc0a280af0712347c07e8087056a29344f18a5d0a620c141818d610356226454d43038882110c5278a96856b004c0708687056a06ac2c942b5815e038400986871442173404580070312039c4f7814507121814303869d0c560364030813481c302bc00980e1056a278c1a3830b0b9a309c0478013000e166c2d183030612289a181c5cd184e023c003859b0b460fe4181801300c20eaa1fcc01300c2313c1d5ca1d196228b406b844b017a187c34d8677089e1e4c61f434788b613ea15ac0e100260ad4185c02308b212aa15ac0af0b9a0384613808f080e004c00382b5154e289c52880d7189e062407383aa856b02bc07085cd184e023c003859b0b460ad4184cc4f06070624018842508b2127215ac281080e004c0308a2d143a286427c844b01ae113c61f83b1144a100c65f8cb9001a0872140c5cd184e004c003806108b6217461f8031076230e45128a1d144e286450d803f0806035c03c86070d3a191418440e1802603f4070828113c60d34627860101c20a044f1834d0b9a022c003818901ce02bc1c48c4f0606018415a8aa9142227d4531803b028a021464480bd1a9e124455742b581c20a044f1834d0b9a022c003818901ce02bc1c48c4f00c2021c15a80bd19a21114223849115650ad600980fd13c612a4030861b0d3a181c15a8531068e279a15ac61b0d3a181c030834713f10a0618180e1015e004c1fc8c4f0502)) (q (ReplayFast.packedGroup 6 0xc1c5d380df00ca35fc032824504fa2dda182c305167e0c1c0ec808500ca3154324869b0caa097c137836d96b609145b5430583b202141a782630caa1a6c324806518aa094411c42d9834a019418388c882f709445ca4103820605ec5cd8bc316da2eb456b8b510106076406b83050286051416c8b38860b037c0d181d9010601941b58b39197609b4182436b81be068c18dc0d700ca35b430242d9833a32ec136825f0ca61a7c32e82d905610c1663f825e85d3020c182417b820605ec5c68b8915862d7c5a28085069e069406f831b02fa0ba40bb434d848e2dd2174c18b00c2021419b86550d3618bc1a68b9d05d204d21a6c6530d3e199430e806118fe050c1b54337810a0224131826103aa09b43c18b748637035c1a780850c7218ec34d86970c16195c1318261000609b40308cbb066e2cba120c0df034a035c030834f010a09040be817703160ad45ce82e9034a035c030834f119218ac34e860700c2021466786910cb213f413142e98286096a15ac2a90272130c31982ad06dd090603080850c7218ec34d86970c5e195c4648261028a09b465d8b2e82f7040c032824104720c1c59f8b4915762d1c04181a501ae0d3c0ec82630caa194c32c869b0d3e1a4430586430c3a18f405e844102f6129c15a82e916a50c0e041818b033a05dc06e8b2685d306d426542b581ae02f4220844d16aa0a062ba846a82f7035c041817d02f6036400080dd031601d4593814300a6049417482f5168209bc0fb424180ca090455e8b6716ca2cfc06b808503b206a462a8c5f0c92051434d8b290caa32ec136825e84830194041834d034a2e7c5a38ac701ae317c5d38143028a2cc40ce825b04820c0c0e7425b836a0722120c31b0481040e140825b094e040c11c82b5171a2e245618b5f160202141a780d7034a00e413882610ca6196434f86910c3a199430c809703160634597815b06d62fcc5ce436b81ae018405e84c306d60b661c081ce856b0c1c15a8b3e8207040c140825b0106069416c8b8d17122b0c5a28b01069e018406f827106da098216cc1a50106019416c8b9f16920d3c0ec80df0707098c1b6cc4b0ca90b66032808305b20d361a781d904c6195434d864918a90b660d28b47158e035c62f814306060b641a3c1b503990b665da80d705b10c0e0d2808307020c0c1a38bb48607037c03281a506da130c0b642d982da130c41c428197362f0c5b68bad15ae2d4458c80650106076406b81a301be00e4138825f0efa1954329865909ee1a6c34f86910bf6182c30e8619002e01e405e809b07860fb45ed8bf917bd096e181825b02072d7c5b38afb16ca019404082710205096e18182810106069416c81a50106096c5cf8b49069e076406f830582fa0976160826284b70694041825d07020c1406b825b06360d1e1a3834c86db0db46258666869b06d4184434780ca110422e8461098a2ecc2818bb686370c6c1a4882e863711ec25f4305834a020c5638abb069e35c406f8d2502f9097612081a5060a037c12e8ac701ae317c0da830b82860732184c4cb08f612f212ec065034a020c1a7825c860b01940418b4715e60d3c62a82710e6a0982181c30316be0c1c59f43038106069415a82d9971a2e245a28b01069e037c138817d04c20b063fc863a856b06940418065060e2d2455d8b4715e6035c1a781d9007209c413186530cb21a7c348861d0cba186405e82b3013611042b3889c85032dac5e4823905022e52156c6910cd5096e03281a51ae2096c62a428180ca06940418ba7169e0d3c06f825d98aa05f468b864c84b7192434d8666848312ec6a5881684732e540eec307169d0626336868881fb324400940b98d3a18d2009c1dd1516004c0ee8a808027004c05c80fd0b9a022c0d781890433007460441dd8172004c627800703ba26d454c8a79142208e4122806314a628fc18381d3043619343488619035e32ac64689db0316085e04080d504ea010c04b41dd84a2001c4d580fd810e06bc6468197031632ac62780070b9a26944cc87c7132a265c03181a9008203f404b86150d3e187405e844517e626da07ec00704da09c416d89a28173004c0b480fd035e022c2e68189005e207c05c824f02b102e612580b882b3001c4d440b9800e26d44d18531017226e2009c007002605644cd8239143d05660098007042e004c11e8241069e086400989e3000e077412d8159045a26a20acc007134a17342e8899f0512056212dc00711322fea0eec0070b9a26e45f981dc8483004c4f18cb48433004c11a8218843b06c40684219800e08cc4d44217935608e454041df8d0a098a009c013143e001c128899a826701445f7401380262a040038216802717345f9801280ff12bc2c7402388ba146a009c007026601fc0098007004626dc1288a8e804716942cd84ad00460ea419481b11b2d077600389a317f607744db40af8362073203fc5cf00260e7c03f8251015e0ccc24b81de82b309bc3cd40b780ca087203fc07f016d04ce4da8251151501fe03f829d193502de03f8093811a0a74135802719d901fe03f80cd019631e203fc013034a020c03f8a5314c601940ec834f0126001c4da804b17de058c545409394c629e42e685d10516276c13880d50f3609743d186530d3e187405e84c317e62aba03fc0130b9a2fcc03f8159012631cc2e68bf30026) (ReplayFast.packedGroup 6 0x37401d84f90bee01e40a28b510706103467d438387da10921b6c30106da06c40ec808500ca18ac3238c691942270c38a860f0cb6098c12f834f04da2af465d80d7165213e40a18383099233ea1c1c40f09520ada1b6c1d90c56191c634871504c6097c1a7826d157a2cfc65d80d70352333c0a28b28866f037412e424182f6004c05e830104820c9e5e18b67173e0d3c0ec831f84c60b0632a89c30435098618f859f064d09061fc817b002602f418081d90c56191c38a826304be09bc1c1834f06d905ee00980bd06022d7c5cd8b89171a0d3c0d2817b16020b0413880d504c2195432b8d37118a351430c862f07022e540ad8241158600e404b818b060a2d140d881c6860b037c09c4241960203545c4827116be0c141228c0f16ea062c0ea83c282f72e6c5c48b8d002602f4180817b15862d7c1208b45095e2d7c1208b45036206941a783370956067459744ab96be0d3c0d28241168a06c42558337838e0cdc1c086571a8a0da2255cb5f01ba09045a2834f031612ac69342b5835a0ad2004c08700111946032866e898b0194262451180de1442326c067197119262608d648c8b021c3e94643889a3462320c44519c118fe0378c7c8a5f0204297407980c201e203ac06100e901ee030807a80ef018403b4177810605da10dc0650435026e040809a813f020404f425f810a097a0bcc08302f105f6041817c87ef019c1fb40978102025a209c08708250fd603383f487f7019c1fd422180ca088210fc065043d04e60318138826b018c09a413780c604da208c0870821105604384148133020404c4263810a098a20bc087082d098604282608bf71a6c2fd463d8d3a32622f9c69d0be518ee34e867e8c6f19b434c46358cda19c2318c6970d1d17de34f85f68c071a7c32040178c06005a2ffc5ff002d17ee2fd80168bef17dc00b45f38be6005a317c34f034a0da2315c06518a9188e06f806319590bd617a805902b60492310c1b31841187e68a8c848c3b0234616461b80b230a2058c089016102b604480ac85f716d417d42fd8b6a0bf220fc08f083d108e0478422845301b4114426b811a09aa132c08d04c9099e046826684d3023413444b98b9a12e225dc5cd097512f62e684bc896f173425b440180de10020a0c06b028102ae04480aa8153022405444f58b6213d2246c5b309190be62da82f885ff16d417f42f78b6a0bda0c1c08b030506060458180830f022c0c340fd880e03f20a6c14d1a5d18560288c088c1701b45f24605800e26da300c0071369177e00389b08bbb001c4d745db800e26922c9c0071345163e00389a08aef001c4cf4559800e26622abc007132d14ce003899a8207001c4d540fb854633b205ec10301f602f45cd44fb8ea6097a212c49717bd02f62638b3916da0e0c56b8bc3175a02f4206c1a709262f8205ec03b01ae03740ec808300ca125c2498bdf017a2f8213ec5430bb103ee081827d084a03ec5b38b8d173e2c3c04181a5069e076413186590d2218f42068bbf06c301ac0d88153028103ee07d8b6517122b1c2638b3106c2130e0e98b77048e2e9a1b0c0d700ca0694041803b01ba125c2498bb3176a02f622480bd0cde186c30e869d0d3e181c2fb807907de005a07dc4c7036201ac04284fb16522d7c55e8afb007601940ec80d704e2097c32a86530cb21a6c34f86910c16192432e861909f231541588097028603ec1b081410062130a27dc085098e06c403581a5069e0b040ec82630caa1a6c29981410286054c27d4533810a0d3c0ec82630ca61a7c30e86550d3619242fd8065034a00c406c825d0a1e035c05e86b9088213dc299818d0076005c1f98401164114ce27b844115da00e400b83f308022cea287cab9031a2ada160c08516022cbc13880dd031a09841608176898f06c4035814b18c91096081842516ce2e345cf81d9177e01ac0d881530282036425f442584fa040c2128b65158e131c27ec153174d131e0d88b89095206c4035814101ca2cc401d801d00ca069404180d70112125c2498bb3176a112405e8c4d0c3609b434e80ad0c0e01e4201843b176110260298089024a311c05582f508111096042827d020610940ec84c70286054c0a584fb0d361954131834f16d513ee3058ad3166e13e606b8604898f07640d8806b028200c406c80e5097e2ca426484c716d513260d6849316e1131e55e803b01ae0764042806b0986097c137824716b5130e0ec8065010a1954329869b0d3e17ec30586490c3a005c03c86b9017a0fbc27b844108022dba25fc25d03160722212c27d02062b0c5af8425095f054c5ca4425836201ac0a08425095706c4254c3810399109606c834f034a035c03080850392062c0bb86370d3e187432e80bd056e103e220856708d500de03581b1006d103604180d901ca05dc0c68b3284fb09f408144098a8e0a221fcc251174d0f0e042834f04c61964348861904ba000404b43ab84be194c32c869f0d22197430c82b1012e0e04264425d810a06941a7825d02ed0ea6665865284fb01ac0d88151028200740358c768207040c13e838287132dfc1228bc8870709445e4427d84fa2d9c5c68b9f1692020c0d2834f01be01940ec830707050dbe5bb8245174d0c165c48b5f168a2c0404281a5069e037c13882610cb21a4431e8177031a0134597427d82f60c145b28b47034a))))) (q (q (q (ReplayFast.packedGroup 6 0xfb40ec82bb16320d3c12e817504c603645798655006e19664e1836e8577160c1f680bd04960aec3328658857702f4125858307da0aec332c19d1792076412e80dd166d19761258bc88b07160c0c583ed03b20214032865915ae2adc1a781a50112098c32a8715118a32bc16c844115760876035821c8cb30fb40ec808500ca02f4034865916320d3c0d282630caa1c544628caf05b2110457981b102a21a84068465983b2342c136825f0caa23141618c0f04962f2416c8b4e8ca706940d18b508b07062c15dc0bd0196072c15d8399162a342c569457d8b0615f42ec462181a600e403a45f987020e643178301098e08e2204c4090c0e01d4000800304b910261a780b90efe05dc008826282ef0d3c0d2817687db2e541dac24d01790eae14a81bf01c1090629f85d8837b06fc120412d824e04b407482f682c70e8c1fa40bd817a058c5df40fb837a01ac07d436f860218aa0b1c0bd02c62e9a18dc3b307c9091618e83170b5909061518c0c82c702f40b18b6a817b02f4120824506362e3218fc27308110c6e5cf81d916ce2c3c1c7825115960c6c599815b039e062c18f82730bf10c6e1c7831b028a0c445a4431f8072034c1da431b831a037401c80d303b201d430386090efe0de412f826304e60dba122c31b048202f418f8b6515f6076413880d50366097c32a8693048a2af401c807502860eaa122c2450c422d6c0c58408863f090405e81631612194c1288ac70072035403a86090f920c7c5a3814d1662063404b827507d90c7e01c80750c0e32dc27e431b96be0c7c5c44241817a0944300831b171a090456545f9848e2de2120cb67173e31641208b49166605142fc4623826a305c2ff45f9895e0c041c781b314ee188c27dc4c908d513e62288464899315fc1b5c5790bb10c6e12880bd06d62e24563831b04822cc20bdc17b1ad109060d9824086372d9406e8c59168e068c0a2831a87230e442ec436b82ce0daa206c2d706a90dae1b581d904a202f40b18abd03660e3c0e3824103162ca4188803b167e051406d865d099213e21b5c31f16bd0d360ec8ca104360c041ba4163869a058c06b831f03b202f41b584fb0286056c58a82710072103227dc1b303b20eac2fc8b1486d70d340b1831f09f6050c0b3836a89f70c7c0ec8163017a06cc1d5834d09f62c521d5c0d7010a09c401c83aa89f706cc1c7819f038d0dae0ec8b15166e09c427c8d1104bd0d360b1831f017a0dac32981430366035c00381d906b62a241a68b7d039a01540428381072e13ec2ec826d087a02b21b5c65902ba19640b3836b00aa19740ec8b3701ba13e401d86070c121dfc1bc825f04c609b4054818b06dd0dae32e8b7d0cba056c0a98b2b06d62d0232cc1b30bf219740ec83f903922cdc0c586588cbb035c137840e8cb3037427c803b0993181c304877f06f2098c1b7cc0b0211058e18f80bd02c60dbc06a8ab704a22c521b7c1d9010a0d6c264836f156d058e0b180bd09522b4c329c1b3028617d2188c31106ed0d361c3834c8953050c30c4163817a12a406a8653156e035458a81b3071e058c0e6465389520c7c05e81b318e618044d9865900aa194c13680ad087a17641cb81cd02ce2b4a329c0bd063e31cc05a81d904be19544628ad303660e3c1208ab901ba194c0e646598366076432c8ab904822b4a32ccabf04de097c32a88c5016a037456985f90ca7054c09a8aba8c47033c1ba461980962fba1b7c27106dd14b60de80e5028113f60d180df026913261ad84c9048a2c5413881d9010a0dba264c35b03b20e1c042834d09f609c457e44c3922e097a254c0bd0952223c56944ab85460dea254c4a904de094425544af8c5631c431144a9817a12a418f44ab84922df2254c1d9010a13ec1ad838688571a4c03a4425875e0f92207c1d5007a103612f8d1100e9102602181d5076b025c3eb825e869b021413781d509f50c7e05e831f172a0d6c580834d01aa09c404281d506df0e1c27d431f863e02f41b78b9487670ed41d985ac8787069c31e436f860206cc1888241168a2cbc1288ac301ae051401d80750d6e188a18fcb9518a202f2120c15b07f105ee3038cb7026902f600980bd02f609045b38b9f1786076417ac34f06020c7a160c18d066d090600980bd02f60b045b2824116120f0c5d6830106de2b1c5d3803901aa069404180650812191c63487c90d7a11042068b7705ea14b404c440d80720354634860f00f2191c30187c903a609d40fc852f079610aa204c30108190bd60c5818d05ea2cc21b7c36f01aa010c0e982750436191c65087c90cb6025c158818b0702303a1e1cbad04c22d1c18081a501be102410d836d8c96305c09c42f581ca0bd2160c17b03b2090400980bd06020b0457d827104be1954193c9c30c550b060ec82c104c6097c1a78271163109060bd8013017a0c04193824102f6004c05e836d16ca0f0c563440d843610260e983ed848e2dda1e1c0d7078613f406b83c303622eb40d2808306020fe459880dd098606c41fc8b310076035c032821b0c8e31a430786bd00f217dc1f6849717650fe60ce81c887872eb40d2830104c22d1c62f8143028a2cc40ce81c908120b942e2832886db05ec120801306da02f21c1c2630e2a19921b6c1d9010a0194180836d15ae2db406b862b0c8e31a44e187150c1e097c1368cbb1672) (q (ReplayFast.packedGroup 6 0x224045833d0d9e30c40cf446f88de041424343998c1217e435f83990112023404586170e7e096457b827516c1185e044808d01162bd45ab827116b1182619e86cf03e2302a2fcc089011a0e6414345f38a820a2a1acc25906b1160e26c85ac8a77096429b453989a2139a287c08f011611ec25e44e98b6a176226bc0890116067a261c46f090d12fe2aa8c3a896309641a941ef83da07bc2d6441788860e9c1fd8cd3082d12be22383a70a060fea238c2b515450cfe19f811b05fd115e0da80d0809f013c5f7442b89a213a2207c53101651026256841087ef145c11443f38a62104a1f8c42b0c2d025e4c4809687df023414d80d087db035c03a43e980c632021f3c1d504e6211a1d4c4df0b8616b2158c2b10752211a1c4c45707110f8612c854f175d0f7e26784e6878b045c17c43b58bda17621d6c0e703010e362a785e487130edc20043838b9a17621b7c5eb0bb10da61ef802107d10d462d484f4869b0d7c1ab433787b2123218fc5c509390c762e28322862f083417f431187b213d2186c5c502760c8a185c54f0a71077e041808703bd09f62d8827c85eb17bc2ec42e9823e1232160c4dd09b600d215ac47b09710a1609082fc84f30aac13c4193820e064a141c5b30bb109760f082648497021c0428238847f0b0c1cf4191810602040c8423989a214ea0efc46f0961077614d8628838f019433d8cf518d233ec00680b682e3021c223863c82b7015c055415387ee01e6152807881c306d4070414d80c6190460c81388097012c055410b88f612da05ec1b701da060205cc547087d02ce13781d5098500de05e80b3006e02f41f680b902e2034c0858b6b0216001c0a1814d162a04b6096819d039d0536085814305d206c40a68bc903ba07320a6c1b1191d042e0a18399029a2bec0858b29028a02bc59f414d873207640a9810b02b62bcc0a684c705ea2c620adc14301be07340e781b30316097458c410b833a042a0a9c1d9028602bc0a181cd039e06cc0c582b5164e0cdc5a840b9817a054c05e817107da00dc05c815b038e0a5468d41c7817a00dc1f681710172056c126830b034206c40da8bc903b20194042834f04722f5411f8b4e82b707641c9839903be2f22096c399197606740298285050604b42d9817a8173092c17481b1191e092c17481b105820764032814317920d3c0d2815b04c6110432b8cb303ba0c340e380b88497050c1cc88bf07320c2c0ec8143034206c40da824b01ba05145a8825d0316073a125c1d900ca021459c8b2704962cf211fc0df047d0c360a1830381960732174c2c1169d07760ec834f04c6195c6a281a507020da40ee8b370362037425f42c1828a2cda0e3c089038e0344035830285770c1c31542b581be051412e8b3884bf0a54165424b869e037c183823f856a0ba20efc34f070617e20c6c3bb077216b20bcc0851925056e042834f03bd00de05e8037016709345d34037817a054c01b817101a602f4059824d162902ce05e80b302b60e4c0d9819d02ba071a0adc0b307da02f40ec8cbb033a09b412f8655138618ac18084c7021608e45e4410b8732056c0e740b382e20fb405e80b3049a2cdc14a81b3011218fc1c9834d0c0e00ec03d80dd0c4e001c0c6818b0496042c5a78a8917a2120c1ba8403063a0c5c0bc8bcc831b06cc1c981ca82f3015c21d83b307c102ce01b817101660fb405e824d166e037401d8179179105ee1ce85d882f30764032834f04c6195434989c30bf601ec2a983a107de13dc5e8817588a210020a5c19d029505c605e824f049a2b4a01bc037076a2e9a0b5c2dd05ed00de05e8c91006e02f40a9c24d16d502e615d8b1480fb054c0e34037806e0fb40ec808500ca02f40bd812f00fa069405c8b19007201d4303860919421dfc3e483790c56098c12f830102d605c413984c7013217cc5bf8b39084e0e840858483078a2f6c02e84f307cd02e60d281d902ea32ec59c803b058201d203ec0bd07da00dc0bd81d9010a01940c6807d04c60d3c58c803900ea181c3048ca10c7a1f241bc862b0aa60c0405c84c7167102e605c817880fb021403286550e2a1a4c4e18caf00ea01f42a98441007e00e41f884f7163a2fdc590418d817a0fb401b817b031a2f240c6812f047e07646b482c18c0e32843bf862b0aa6098c2dd8351061906360ec808500ca0d3c20482630316195438a87cd0d26270c6578d6900ea01f42a98441007e0fc427b8b8317ee2e120bcc0dd031a17cc0bc80990216135c1f98471078a0eb215dc2c1166d05ee0ec817b16a20d3c2048263031619543498d6900ea2d0401c82ba82f7194c62f83071792037c0bd823f847e2dfa15dc7cd15e505d61368283081e2dfa01bc3ed017a00dc15d817485b30e341ba42bb849e092c55d8ad3071a0c42125c1b307260a541ba8301095d00de05e803702eb2af41258b6a806f0fb405e82bb03b20b6401b8ad7069e0b040ba826315722aec32a8659098d00de18f838903b20d3c12e826301b219544e1858306de00da16cc09103b2062c0c6865d15ae143c1a782630caa195c4628d4505b217e455d81b10297052c0e3465d8cba07641a782630caa195c4e18d450b06303c1cc85f9166d160e12582390c550aee2c183ed03b202f415d8ad7156e0d3c12e817504c6037455d8657157206c40a58d45033a17e40e342bb8b06) (ReplayFast.packedGroup 6 0x153c2b445858a9e14d42c285e48f3b15442b5479b8aa21e4e155856a8f070ec4211477f828212723bec2cf106d1dbe2e085ac8ecb01743a9c05909191d461e783cd11a11d0602e83e4832b15542db85e2812b02540ca473b85920e7a39cc5c306491cde0fa85388b0717042c1473589aa155429a473380aa02aa397c2a70511185e2688616877b0ef4271472d84120a22393c44f08d51c7e2278aa28d23023c01a81250d211c760f884ea85d30f6c174471b8b660e0a38cc0cd02811c5e017803104d6033c551470181960334380471382d21cea388c031004204a2386c47d00691c2e162828e8e1316e41b185e48e0f041c0c2470184d600cc55146fd86b61792377c68715451636161858c8dd724cc2a8892a8dd3153c2aa88fa8dcf153c2aa89648dc3153c2aa892c8dbb11fc2d6436f8b5e0dba36dc5ef058e091c1cf43b58b5e0ed2365c54d12611b26161828e8d8f180447f46bb8b160bb235cc787020e24e235bc55118751ac608382ec8d5b082427a46a7879a10aa2c6c209051d04ae083848881cf039c0954487890e16341764179834a05e2352c45b08e11a8e1e5866e829b06ac0a6409b8086026a345c1a70d151a062d986808c9304bc324464588861912321c1ad0c8503160dd80c487ef0a841fb469b836a072a18bc33d062d14be069852e885b020c2e680871452309c51380851436278c50c885d145a16842cd842c8ce7045c33946998a3e1002348c3b1091919ae28181528c9b020c042873a8a7b118414e80d0885b140c28d872084f7193413d8087010210b213dc087010a09ec29e85430e121c2c185870c84f709ec383853f0e5e1cb4043808506161cca13dc27b0d22151c335427b810a02040fa827a8d23092c35d466b84961c22326c64d0d9614f4364824b0d8d1936364864d0e42092c28e86c68c9b1b24043866a82a7054c326466188c219060df84ca8c3b0764110460f8c0223f42a689028c0315442a788f8812f00e404b45df88ea12e22b0c1bb0759157e270803487db143422f41e783ce187204bc0d3012e01d20b0c0f5096a30da0a5c1ef04d503260d8814a818b1164353406981da319a014c03b07d9009e2af80cf0ac1006628180b6800301a40008019004e03e42e585568033009c014801902c101ae2cb8591093901a60b38027804e050c034815900d6032450280c4819301a40138001028a269c0a18159018b032406286410d7211aa013c069004e269c0ac8698804f009c06b85df080601a40ac86010db62eea300c0c91ac5009e000803b00ea1b74013413597b22f542988ba8818f036c09a406d835604d2013c5df080601b45c8860f0cc2181c65080c9018e01bc034802708d61a442b385810cba2eec28182b30aa609b41328ba28bbf032403780690bbe180454284fa86eb0e3c1ba4605848e0bf2300c06f00d2177c0b084f18b6630420b0c6a307361a6a02fc5a70919000630284f100020584320805e8aaf1b3c2524001819211ac000806902b2269c2644161898201bc03588bc8003190400384f10002017e064846b0afe059c608805f17d61232000c001000e1ab204dc2750135000600081430d6d017e064860108d500062018605089213c4064806f00da01a402f86a5035605845c8846b0d22160432e8bbb0a06035c358800082c3100c35b81610aad1ade20186b70aae001c300c60109911ade064846a8d4b01ac5a68b250b961a922abc0070d6e1a62278c605098201bc03588bd0aae122c278455780d2155c36d421b83a6086a36fc25917cd1b7603481590db7006434c44f182ba13c42e384a48daf16ac2cf849c8003035c31e83e90c0e000403a40298192031c0148c3f190e004a369c1d90ca11b0e0fa82ee803300a400c85b30b620f92278c48b0d86122c2784601804a00642da85b3025103f607e86008c0b181439346cf88e61232361c025003213a409446b985ea0732351c0c50d451ade01480190b6616c41f289f08d63071c00783fa8d5b0324235806f150a13221f8c03907e2026219bc473066d1a960b086a48d4f12cc26546a382ce0732208c3a708211a860d18c8282a70054001815289e300a400c84f107c91a7e2a285d88d3b041424446978b6e15442f146058d2e1a74302436d86da088234ec0c9018a132c2e681430b5e07342f6869b8bb2190606486408c0b01a430285af0d33032427d469789461a8a1a8c35105ed1a4606482808c9b193405b468f83a602da346cc150801117e22f84008d1712b40be430583460c12344c19901511a1e23e83bd0b591a160d481388d0311cc33fc5c50b5919ee1e6867789a21392339c32f186519c61e584e48cdf133c272466d85c2045417e466b8a9a135429a46698a8e029c145466786c60e1a332c39f054e15aa32ecbcf15aa100c5e9465995822e442018b928caf2e1c5ca8531173119562bd8089011a0b0c10282868c53081417f457b8dd615ec35f86290e7e1d2c2fcc2d706ce12c22bdc5ed0b5e17e42ec86530732030405f857b06fe0e7a329c0c308d519062bc846a8c531b84314850f0db918a624f86290d4e1b6c044808b033e03e42614629817e062c25181c88c4f0d9c1f04617879e1392304c53d0bb10e661a483988be7022404682c70be50b3e16782ec8bf3030405f808f06fe004a1ccc6fb073217e4356816f0a1e1c6a2fcc6e105ae))) (q (ReplayFast.packedGroup 6 0x5b406780d900621c5464e826302fa14c428c40198442006456f883f156a01840768adb01f60a7c573829915c20d3c31880d90022112c0bc818b01de0e0403e8ae481df18c4158822c803318c42498aef089a05b403280ed15b6020c67d8cf50d7a31a40778aeb0a06005600a801881df03ec06780f101de00c44de89bb0a2105b60768adb034e271207dc02b004a004407d80d0802b00541fd40fb93962704570844102da2b9c1898adf01da2b6c015845101f6114c5758af115de140c0d386d2939720fc55a80d7001927162498aee8c8705f42218519894e2a8c57644b989722a8a0b6c16d0a170094015801119d905b60768adb06262b7c012802b00222bc4068845108a6113c5758aef15da12b4257816d0c850c4e189850a8a2b145428c85ac8a1703c4077802f045226ec4de85c10a1616b24e0c02f04d526fe14b8cec937305540e649b798d21872140c49115d500461b680cd00220a04578463181ae0db641f8ab482db18c433c4011916206c40d781b315b22b6c573823b15ca2b7c126801102d9088624b8aea8023035c571400d95c60934572400b8352018c183800b19f60aa44e180110441002e005800d06d92316149829515be2b9c0ec83071177088463883049163112c2268aeb09222bba449c14115b10b6616c8ae4845b2b941168adc86270c4c57246d3810a1b4a3d3c42f0f4d222e2178ae890ab2b6424d8aee834b0694572436195be08ee11d8ae4834b0d840768adb034a3144573484380322baa41fc25115c9207628183a308960fea34cc69908d5206e17b8c3300b2049a22fc47308bd0b562a082c505a9202640e889306ba210a403c83f11760d7444547a38f46206c1b388548f470d8c1af88068f2f20741b1835f1011123e24a848f0b591e3e3c7879706ba1e8a407c80f118922be4578775020e1f7a438c8990639109602b84248fff0d8c3ff482d905a21c41ae88b0936b00cc1f2476f88e61dba4d9c12109ad26c608b84d6935f150c1ec892c8b1b15142c6423f818202fc1bf823e8733051459a423f873208fa4d5c44307f508fe044808d0af60b0c11f85d505150e661998398935300cc01882e6934b0814428436f8a820dba240c0310902266625e8999096d0b56102828881ff0b5407f82ec9313262429742a58a3614aa09bc0db026d01ee03d82a507e9268e219844f08cd251e0fa83de82b710ec0ad49338452094a461c1a9018d1de63bc8107124910962d885b308491cee199832088bf117c24e472f867a1cea36ec349047d0e161ae8be7070a09543974561854e251a269c4bd0ac212da058c05301610f1e36e803485a7118449941f985a60bb2002c275002a001432387c90c06026c0fc84d3078e139242bc32d02d52076461885706ce2072335c44b0cd5268614e826a933f00bc092499b807201da3d3c44f0f4d265e00e8996933306ec0c042b183aa09bc158499780620f8a4cac03300620b9c1d9400f801e005432849858baa0a224bbc61904a525ce02e821492d3227401a810f05f125960908c3292730e341ad893892af08344a8466586b619924aac32b18652546195816a928f13444a384e6929f173427445ff874a01242ff43f588860e9c1fa4397872e17624a5c1ab02710d561688354929316a42ce83248e0b2b042818ad0800300043824947902e07c412a828892730a9c1cf405f8a8a017c27a40b9814e02e2188c5430621026e06a809a8c97140c2578cf1043d1836325860d00ea000c05b46a181061a82499c29708ad24c606580cd0ac524b6044808f087d247609e83248dbb226436e49178b560c72119c23306510c8e2d4859d0645244e0df837a8cdb0f74336411989ae04643db48fd835e30da47dc05b025104360bf810d033d231646288ce91cf11f41df4097812e2b32402c5c510090af6146828f057a09aa45ec213117909de12c827691a734042ed478f86c60d7c3c748d1822e073233fc47b0cfd07860f08268836f06dc0768140919b0a6c13547f78fee1e32464c033005e173461b8c7b019a30fc009456585461592462c89f06ba213245fc35f070d1f4e3e984bc917b2fb444e88bc911f170c44c85ac901f203c44748bd82220be23ffc35f0ffd22d61d7889c8fef1f6412c87f68dbb171436e48b3822200d244ec2df05c200d2336c3d70cd9226617182e500692256229846483d707ac009466d824219b2447c85b06ce20822f3c35f0bcd19b633682fd05be00d2446c12105fd21ee2e2847f05ca16b243cc5c51869214608b82fe902b21441b38814901f0d8c1af880e90ef04fc18f40e981d203ac2d64873819a0732434c35f0d6d10c621885d890bb09d404b485390620bda425c7cf03ea1fea423c2310649202e26a85368e33202c38c48398b8216b42afc4df0abd20de1e9848c8e7717bc39d483183fa082c01a482f88fa0ea231dc63b0c251fe61e783cd11a51b9e37387f912e5207e0828486903307d4175c2eb0b16139a40bc4d10a6d2046066846490171164210480588fa16b2056c0ad1007015c0cf47f98a9a25a23ebc10505d91ee64b68971106e1ee44ba47d388b2107a056c0ad033d0f2648983c911d91f3629285f08f8f13740ff84f48f7713542a685368f73153c2dc85e28f6f02fc0e64719984e108438c849c8e3f1c7c21f4265852209923d3c3b1083d102e20587348f3f) (q (ReplayFast.packedGroup 6 0x12320a9c95100b225520a6c2dd065e046c17d413985ba0cbc186413185ba0cbc43c40fb840a215a07ac547051d03ce16e89510656348c1cf40f18062008409240ef922e0c7a06cc2c7073d02d668a837a80fb151427a40158bde13a2008c3c1080e02e2007c3c10e39003621a878280170e941f94003804a003c575845100de20fc55a800d04762b7c3188011000603c41f78ae1001613dc5fc8ae9007e00543418693138601d4079862a802b003c5758451001613dc20083a101de2bb4578801100de000c07883ef15c214c406c8413084e13e2005c0ef15da2bc40078aeb08a20044037800301e20fbc570853104762b7c0ec80d90016154c323864f0e2a331431b82630ab6159c2338427082a129c0b98014800703bc5768087001e2bac22880d900de003411d8adf0c62004403e86d30006088203ec00d0c6203bc5768087107e2ad403080d90c4a062457881710cb6003c5758451002213dc5fc840115d20e8401f8c49028602d2001c0d9001a08ec56f883f156a18c4030800b00221944262800306020c1c624807d15b103c657381a9035a2152077c00f15d60edc228869881b311040078aeb00de00444588af101b22bbc2228aed19920e242ae846a81b30a04007c0f1001e03bc06c8ae700222b940b385f481e70c040058011028604c444940ef907e2ad4006863104762b7c077802515e2054c2018ae90c961e9c57640ef8a0603ba078c44308922bb45778453107e2ad4078840311161192078c00d04762b7c41f8ab50c6219ac077c02515e1003e006823b15be18c40128af10896003a070c5730ae103660d48ad90602069205ac1cd07020adc2b3854d08da109c209409d80de0344016840080fb050c0a040258aea006622a846a802b30dc56d400b81de2bac00a8adb001611242218aef018a2bb2005c07d15de00940708adf01de2bac00c8ad9013a02d40788af10a06002c573829b15c2154c327867d095e2074576841d15d102d606780e115be01f457780ef15d6006456c80d9016a18c45718179052e0a4409c8af115c218cc28189b681e3038456f801915b20364151829d15ce2b840d4830703b502760708adf00fa2bbc00a8adb00322b6406c84b315da021c07880f315e20a8c57381a9013903ce078801515b601f457784b315da129c0708adf01de2bac00c8ad90a06002c20b8ae70a620a6c57040f1819e01f4577801915b2036405a863115c605e414b829102722bc4570862d198a005456d80ef15d6129c259864515d90386070829315c618c400c8ad9053e2b9c0d4829915c2021403e8aef002a2b6c06c83e90286096c0bf8bf281c301f45778025804a00ac070407d86c201f457180ef15d603d4578850301e2006456c801101e603ea078c01915b20364148829515c22b9c18380f1129503d603e8ae3052e142a079c3010459003e281800e80fb18c400c8ad9035603bc575802f001e140c578807d010a2684570407d80322b640d58ae5002a2b6c07980d907d20aa40a18301060e172c573838f0c0a0d2a007c1c7001e0fea00ac02b002a2b8c03e8025002203d200ac01515e200940158011052e03d6068801508aa2bc203ec631002a2bc411d8adf00322b640d180ef15d6036400882a3053a2b9c5708307069e01f407a817d0892129c6738aee802b08ec56f801915b2068c0778aeb0a06112c00a814d15c618c40b6830704822b9a0a6c01501de2bac11d8adf0a06006456c8291118a2b8200ac0ef15d608ec56f850300322b64008814d002a18c407d8ae3045b0c1c16c8ae6802b03bc575844b04762b7c281801915b2068c04180630d7a1894634867d002905b60778aeb0896006456c81a3010608ec56f8503098905360778aeb04762b7c281830101f703bc575801915b20364012802b00220344229844f15de053457640f580322b6404181a301b20aa2077c16d01f6006456c8031137a26ec07781ab03462bbc56d845d01e603d428840ef845a05b427b801915b203bc1838ae7048203bc180801106fd090614a829b15c62b8431886d2845b03bc180801915b200bc00888b115ca2bc41fb8adf060e2b9c151837484432b9c1f78ae082f3006456c8025005600441d58ae715260c1c56f416d80621004077830100322b6401780cf04522b7c1838ae718a22b92077c45106da03bc571803108fe100400c8ad901b200444de89bb09222bbc0d58139182e05b40a18ae5039a11ac232839b048105b631884f700322b644de89bb0c1a2b7c28a851701e62bc456d844d0d4103ee2898ade81df006456c80d9006203bc149829505222b7c5738ae1080213dc34280f198e21872077c02500560044068407d8c72270c15d401981b200c40768adb010603ec0b6801915e20a5c151829d05422b8c5738ae115be18c41a7806500fa2bac24d8aef0d4a2bb43458445192901f607d801915e20a8456f807d053a2b8414b8ae305462b9c3158ae5060203b456d834f0c62091c56e828704de1e3c158407d81f6006457882a115be01940768adb05462b9c14e8ae1069e0a5c571863102da033c04180d90062191c4e18c9d0c8633ea00cc0fb00322b8c148829315c22b7c03e864701de13dc2a940ef80fa191c07d801915c60a4c56f829115c2076442180fb019e00c4200407d81da2b6c07d801915c60a54573829115c20d3c1498adf03b2) (ReplayFast.packedGroup 6 0x6430e84a5067e00bc399833d06a214aa00cc51f0ede0cf43ab81fd04161cb417c85a90a3a170400c84168c1f183c422472d8b6a0bcc396476f8942187400a86a48eaf0cf460182fe829f053c24e4733841a14aa396c0eb0bea043c252461d88da0b2430e46f398060be42d5859f0de518e62e0855f0a3501be31c806e8c3b0cf430e872d12a20b7409d87188e5b17bc19e839f0bfa119230ec5ef067a187238cc5c5108d108e38c803108451c7e01883e4850b26cc0908284883311b420c846a8c1f26443c2889702de254a2d3c60f0b4d08a62f6852104511c7602682fe80b7016c1f242b781ae0adc6b780748e372ef45dd840315910d563c2889706aa254a38ac0cb03910d462a183d506a114c65838b1d0a622c7a374c7b50cf61f12001c03b0072000a307c60f0dd108a6114839e8e23234c1cf461d8c3a0e7a1e9c48b050b0f4c14240b787b211b2002c1d3000a02da374c6e9120d1c3612c87b48e17241c41288650bf21eba2fec0cf0bf91b763d9891f08fe21b2363c2f705f201645ff437f86fe11aa352cc1b08d5177e41a896311021a944b745a78d8e240a160c2c10a7a1a0225ec9af07b2169a23ac4750bbe0ec425e45718752157c2b846d381ea1314148814a8d4b0d9c35b428d811a02241464285850a0be22efc4750fa6177a351c3771501003e007888c89b31364186455d886a26cc1eb855c8aa7147410485450aa518de495890b0d462372305c2c50a82154a03ec60b04a5017e2a2820900fa017c3e384db023e18da101c20d0405154e144828f0c1625da142c5ab05090c662cf83188407154c4d982028d3f17b436e447788ee20da2ffc2dd103501e601f807889a711ec26945c3810e17fa2aec55d0cd5154e4d9855288b30a3c22c828c8ab7131407a8459857209aa20fc5ab05e2156a1d6c645083e03341d68458801f003c21a40bf818202fa28cc2dd0b860cb411383250b6a04f441785188c73082c02d82fe8ab720dc142c2df0c72059c2ad42138a9e24e42b5402f8686156c2b0802f090d080e0908285091a084c101469989be239a19fc20b067d19b63cb88088b4f169c33682c0890b19ac10581fd090919ae17b82ff023a156a242c4850ab60be223cc66b0511080e101847882e308340b846098b661822348c5f9110d1a1610688568cff083c0ff80348cdb044c24644ab837212aa335c7330515196e617887a8ca307bc144464788e6127222cc5df08b2191623a84d2863316ac18c849c8c73048c31c46438a7a24740924639822a00d231bc113006900060898000829b082c0a6463188fa17d2312c0a107c518760d981c886db093407a41a586da204c1b681a5109d0db61b6835d0ffe20a2306c1ef04d1182623985f48c0b23f40cf4603932a0f8a20ac12107e5000600084148813000420443c780020f1a0fdc00103f503ae00080ea8abf00042af45f5800220e22e5c001137d162600088708ae3000444742c180020b02071c00101c51586000896885a70004169455d800222f22adc0011139154e000866c8a7b000444c4519800220c228bc0010d21115e0008456837b00040de40d18002034201ac001006911e600084788a2b14843ac45118a8e0ed2285c5b517d113162a380a7051912ce2b0856a8937128c3ab44878002214a242c001023a22ca1e8c3a307a112062f7828288bb14fc14142858242117414240158a7e005223fc259102d11762d5848c888f151414140f5814e03d221ac121091a16ac17c441d80b6200a20bc23105490dfe067837e817f02fc1bd441588f212321e3c805078d0e661cc8acc88231b9c4b5440d83ce31741904409811a14f21e1c08307850fde066846a83ef07d4605404383ee010a1f9c32d18650fbe0dd8459187200c461f43db814e151c38f43b9841201f21d5c3cd0cdd0e560dd8c8a86eb026c6668d0c86db1ffc433416f82de34221b0c02b02490d560b7840c83f707ec1038034869f0d74206434185a21f5a198c185059e20320cac96712da06544ba42b58fd204043bb40bd892602f415a432f8f46201a195c35f06a90c4e2cf85990b4a16ac0a541ad835a3522186c5b30edd0c1e20d848085f7110c208417d8bde05f216cc1b113710b1e1a189a4857b034c4cd42bb833a02aa158c54105790aa62e6867e85470ebc1dc848c8543015c1d8843507c50a7e1ca85d8853b1504141429b879a12142c484e4853316c430442978a8e0a0a140c4d90621098e2d8869e84831514161872c81b317bc06c421780ba26d410a41f783ee262c2aa898e83ef153c2a88986808726344c9854d132100160e9806504ea010c0408647000a1f2430185f7042e03fc0fb423b8aa215a20d4c48b035108b64d4818c8253016c2458c2b0251076e0ed849f0f1603e424387aa83b714a43d7822d0f4a0d044a882f705be17b429081db054e0e7c026822984a60a7c114422d82d61e443cc835d070d05ae198816a844315442f441db8a421eb43ce87b083b30d9c3d041c78ff2237c1e5890c830f11842b2406f80de22d20c0c181030e06ec25b400b888e002a0d4c05b0e220f92093c01f005e049a0d2c35d06ce22a203cc40300f1068e222840880f301e41fa4189817e072a0bfc2590f7503ae075870c82fb150438d40ab80a602aa0bcc331186505ce019826882e30d0c428416d8a82081c385416787b6)))) (q (q (ReplayFast.packedGroup 6 0x9543dd40e1805e00ae35b802a818309541a940bd913e233c1c2884c806f003c1a2852b005f003c128800f068a002c1a1824708da12942f88377006e00bc2854037806e107c17e847306ee16d41788115024600dc40781030be9023e05e84990ddd01f63e88991113e233c36f884c806f0304061803680cb1c9c21f40378ac600da017c80f0205003e007800b005e053a01bc08d06ee1cfc35f86fb0e961d1440783e0805f00bc00583770b6a01f4017800f00660194005808f04d200dc292852911d6147c1bb85b5086a045c0708111079a2a542644111926a24bc2aa893c81c32f745d783cd01c101f61d880130991019628f811c806f002c294880e805f11b40078033011e04bc0b9800b06ee00bc1ea8037011e11b4007802f02220a14032800b06ee2f2c2d3829b00f9038649a870d10dd00be007846d0066023c09781730222002c1bb80e10a4e00bc01bc2c9044100be032800b06ee2f14032808f08da003c019812f0222038421a8173026a00bc0f88036805f002c1bb800f025e0bfc0ce802e826b10d40058377079a2f2c03ec07d0dc21baa08dc3f703990196088800b101e149c03283c102350196005800f101e0694293832f022210d403283cd023504be102855a82370cbc337866c82230ffc007808f08da04441428521004200c40168639094a08c4428411189be106447340e18a56080c0b884a4811f002c1bb800f01c2023c009812f026a121408d8110829f121409ac9b10f6d04be27c80e0823b0814163860a82230ffc013408f811e0edc24240e180160ddc08e80e10026044408dc53f0269045e4448983107a046c3e241118222002c1bb80e1002604742f884e9004e10e4007812f078a045c2d585a909ae0efc242412f801e002c3db86990909038608e812f0a52003c08e812f0b6a053c1e285a501c1053e007808f090a0ec421a84a4826b15cc274412f801e002c0478485083600c40138931026a14840058377101e17c409784e8826b10dc4688604825f1694081824905ed0476005811d08da0ddc00985b501c1047622d846482231484013407d92761b2c49b400f823a003c0ae86288097012c03e40378a7213ac2738037079a133c495410f911225fc45c898310d225e2079c53909d61d4431b4065905a20541af8363100100be01385a703b62e045d782731635003e00784a3023900ae021898d11821c24420400f8222082c10681fd03e2002c09a811d11d6203c032800f01e60c1c0158560801f00bc00786a7124901960058135022207c410688eb101e0194087833f12f9043e0a783df0856261a032c51f0016044410688eb026a082c0fe81f1023a203c236812f05f2043c0798065005d04be40782cd05c204ba0a7c3cb079a243a0a3c6bf04b21bea08dc5f912f9044617b85a5022216d42644111823a0bfc0af82f705be167c2d5811b021e002c0a3846d01e614741a881110d1a053a0a3c11d026a0bfc087811b05ee0b7c005880f059a23ac236812f81e6183c00786e90cf604ba09ac4a10239044609a84cb019e044209ac0cb022104be49a84b110dd047600581ce82230b2c49940f3860e143c01a40ad833a10fa04ec53907be261a04ac52d0bfa190424e406f80de1f4203cc9290986250a037c789012a2462032c539001f05bc4c1400b867a002c124871d0017003c19e895100de002a00ac5290949002e0058529002a003c339833d12ca1292005c00f01f6003c4ab8653001e054c16e85c5002a0cf44b285b50636255408880f912a219cc18084850a320e840c6868703c2009c1cc85ed01e6090c118837306e20c941fc8197072e04bc10e84930a921104213800b0b4e2f045e98ad5179e2f5c06b8078806f23e447f86b71205002e013871b0cba196401b814700161a0c4e1862b043e140c5d2400b8cba01945678ac500162b4a032c13500ca02b406b86070786325c5b484af16d500de01b809d0c961a0c1938ba4815b1884298840316462c840d18af8813b104c01b400f867a003c2d282f700df173c1218710801f19540078015058e003c00a833d090a08141618033111a08a2007c00f0a4e003c18b8015067a003c2ae81170949003e0378529067a005403781c5013a129417c82cd0bde10d422e80ad02d2003c4be87c506b2222204ec015038a0484252406f802a0cf403782f9023a044404e857b06fe0e662da852b0c621212037c015038a01bc04e8015067a12941bfc5ed073e070c1bf422984521292037c59f0af6005419e8121086a0a1403780ad036e191c260849f0f710276121809c86ab0e645a5422184421f0a164c83310fa256c3de862712c10886208883a813b0b2419e80150af62234428866b094a148415f822107fa070c04e4221867a005417b859f111a214417f84a50a4216ac15384c7093a130411085a70ad61c2c47f422186aa105c25f887d12b225841b38220897f177c373867b0db9105e41588330cf620d2208c9810d2225ea1aac95d0822220c3df847f12d5005619e8159002a14a400a801989461a9200ac01505ba054c4aa89510c3a0cf400c85ef08ba300438c401980320054342852a8033147c00a89510ca6146200ac019002a187219fc979097e260a0b7c77b128a22240b7883c805f0d54422401997ea18743b780190bde14fc4a7833d0e5e06cc25286f30bfa132a00cc76f0caa) (q (ReplayFast.packedGroup 6 0x2b42f5836a81b300e460140ad81362fd432c409b82ba00e404d8369094a148c236409b813600e452584391806128c2e384e911f5026e01c814f1806292452585bd09da03a201cc1d90072109c2418009149601342458ac1172200fc250809b172619641e886350c2201de15e807715fe035c0968b8a8137114422e846a80730574245803880c30d1c2f78bfc807317545248a4b09f6113c0568c1a801303745608143007207240d981cf0e2a002457f8a49149620441fb84270a7e03640bd8b8b00c214bc04d81c080c3050c01c81c901ba2b0412d8b970342002457f80d300c20204309863d089a00945cc40398316050c5248a4b0216065c5ae8129172213240048aff01ba2b0401c80d317fa11ac5cb844f031904a6007848b035204a460180150a860ed408d410b81ba2b045248a4b165a05145a182d902161194235853f05e9042e06e8ac1165a05145a181b10012114c227810b18ae067a076c55702b603b40cf40dd8012050c099804d1812007406e855702b714a45fe846b07ee113c0cf810b186d03760e483f7014714a42ab400982b60764051800918122b02004c1d908662e5421e842702b606645ae819d165a03740c58a49149605145a182d9034e124c0bd8b971716111425680d7001107665248a4b03471324236415b828607242548ac100c2056c5c88143149606840d781b503622d745cb8b4301060514596812d05762e2c213843301ae2e541d284450a02068a0d3c1a709262e5a064c053033a03240058c22831b06345ca41c184e22dcc12e8b8682e7124c5a1401189a200420b7c5211241051e0e28bee821b067c12a871281e70d7c0b740bf828a00aa006c5450b46166c2d085a50b9a14742928209004e07640228013001a01be147824f049a0562022c5a50b3601bc02280b506ee02fc12687dc8127149c08680f301250436104836c8127051c292865303fa07040a180a7084e09b408684c501ea0a4431f82370a3a259c049817315aa00ac58b41738e0a00ac0fd410d814e13cc0b9810d07b507f61ea84db077107ee589850315fd051e2928147023507863808c3883b71aec29b41d98b6213d42e885ac838f147401341a589e60da20c6c3a50852068c31d809880f3007c4cf404b8a3a09042c682c3041201e40254127920a049c43284a30eba002c3f2818d0309049e4528127070d063e1ad869e824f219429388f3120e0d7c452800b0fca128c3ae849f11be041423786c30912238c3d78127038d0636082849f11bd05ce10882010069000e001807682e316742d48233064501d60ec879480bb000c03a403780ba00da0b7c54f0b0a17a4256832a82d71534259415383ea054a0afc3770025054e00787d48247048c0cf414f803a1c7a0a6c0f10c85051e161820901e904ee31f851a804711840114139972611245cb4135828e1cfa098c22b051504be23e88e714d61272093c5cd0a21048e0d781cc823b07ec143410f8b8a043a08ac21512e61d4a008c677002214d2032c06508d904063b881010e99043e172891c81df04fc0da80ee81f703c423b40f7823e107424640e585ca0394046c2270e7102260468089051503ce127824901e900b600d802d07ca24b2075c5390fdd038614489e304a502ae05584588183089c27140bf816a03341bb82270aca03dc11a8ca502b102f61e783cb11c102a62898318813b168427a408f87ba0f5c160407d87360e3c009844680f30b0c0e2855280df0b0c02240578a8a0a3a015c9890c41003e015832d05ba003c11385c10642002c05f800f05ba16d400585c1065a089c1908739027e02d4417813d090d00de02b8458801f003c1a285bd001600ac16e816b0a5208c41928321027e0dec017c0cf08d5003e007802f018200aa017c00f082a00aa007c02b001e01f4075802b065a1714037400f805e00ac05e812310ae08c401585c5001e14fc16e832d01f6002c2da8321064a02fc09f80a907a602d4231808f087d00be005807d03e2083404e810e801f16d401b800f01f61a1407085290a9200bc2e38382805f00dc00782dd005e215c1f980e10b7e1a1420a852901f207c411880f306420d6c4ac89610d6e01e2070c037001e00bc20a80c18ce61292037c231026900be01785cd006e003c16e85b500de04c4097865b018221e4111822501c1030616e85b5024e0302037c037001e171401785cd05ba16d408e80bc805f00dc00780eb005e00dc007811500de171416e85b5026a05ac2ff86c7045e08ac32d88d3063904d600782dd0d8e0c92097c685001d01be24f802f806e003c07d8c3301f21a14017806f0272133c0978134827322443c0818f129904d648088d508162392098cc33001d04be338877710d6063c488411d875a1a1c32241178f9619dc3e241158d0a00aa075c00b027204c41128d1a81c3171416e800b0b6a053409c813b017e244c1e380eb006a0eec24e40c185520ef426940bd87e600aa03ec857005500de196802b80561494005800f006e0d144074037870e00ac00783450016208442d82d7006e030416a40378016003c1a288b90f52216c467802b118e134412c85370aaa147c460402f92fa24544bc898308162512015c02f001e0d14005802b1196264c42480430e1100ae005800f068a00dc106802f0056151405e800b001e0d1440780e08057203c015807c8223) (ReplayFast.packedGroup 6 0x4c63a80fd0bb500ee2ac81590b9a171418084f7007612746138013061e327c2c7853303a622ea01dc5cd0b4217142488c1300260c3c330851a806f042408f8bef006e0934064828e806f04f4146800d093e008c23985b302b215c429582c501c100360068037093e098c19987cc806f00342a2849f08e6082401b83dd0a4a098c24680530d9217c201bc023001a1a0426d854504120a34160813d063a043c1318237041213744668984804700ec1718023093e12842a0803702da014c2ab403b85c6008c23684730a8e02940b3805908b100d64b689750f3e25c2011c02309420c0c24f80230076150406584a110e6151404785630a560b8c172803507fe02a431c408f8046032c250887308ad00ee2d2803b0505008e2d2803b0506032c19982e305ca00d416e85a508e6128401185170302049460d81090546028c18486d680470b0c06582e30a82169401d81c30666023c24f82e5006a16a42e284730b660e7c122831506e203441fe86d7004614aa047c5a90a8a032c17285a5011e1ab2065c5a500760a5c061810d0be611a201dc5d5007614f4044839d021900ee2ea82dd0b4a16cc25080cb02f6042c01d8715062611e2085c0cb021611dc2f7846c821716cc2ea85a5019605ec2f785c508e60674145802f0295032e25081290baa073c08c810b033a0734065813f03660c4c098826082171284239810a82330b8c25081cf0baa16942e284730b660462094c5d505ca0b8c2d285c508e616cc1cd810d006a128412381cf0233116436982bb02170a8c085410d82320622085c34710ee0732084c13f039103ee14f817081cb0ccc07240ef93d627b42ec40ed8cca1792075c00f0ff5008e061855f004503763378915128a25f4205898281b7003c1a540d9928e0356293808a81771d6c3af8761017617b41a485210a521d6409385b7042502ee3b0875f017616dc28a40bb8ec21d5405d81270a9e17941af874e818f14a409340bb8a521d7a056c5cd03c1028e0d980ee813f022c04dc5270a4a049c480879f121102660bf8966811723d4294808b1142002c3f0886105a20bb404588a100161f8447a809911b2041424d4099893e23d2045c861024e23d447b835f11e2153c2908c3b11dd01fe3f9807f0fde1e7c3fa407f8a521fc203dc8850a4e221443e885f0a4221fc24f807787560072020c0410f2901b63f785550ff9019e26d84f480c31e843e8835f0f51011e2d885828083054c41e403b894203ea008c54f002100e6053810d098900963828ad4803b249401288ad0a521484293801d123d0096492816f070200e40128922807314a44924025915a21b44348926803b24844938923004a1ecc00e8924804b003c4a387ea803b24842a885b70dfa1a7a004c2eb01d5000e0128ac1003a000c5ca808700722cb40048077172e111424b8451168611ac06d81ab0b020fa406b8b8a804b007401c81650c2a028c5fa401d80720074020802502a204cc34a80ec804b01040c5801d036200e45968a4914962b0401d80470cb205540e6802507022e64033806d15fe018421384390132124c0cf83970c262e5c0db8b8f0cc60c040d64061949629240208ac1008e19640368aff031611b42bc85810afe0a0c0d2806080db10ec0d1406781ae034c5c58aff0b0210ec236404780722cb401d8003172a2e4c004807a808300740d8815503910076056809b00722cb45a180db00062e545c983a70886019c043806d0c5a33143e482fb0826129c00e8b97095a2d74023818b03322bfc020809901aa027c2fb8b8b04da074412b8265170d011e0d78219030500765c98003172a0e9c2218b430136031c1fd806d0c5a331420984d505f6129c31982ad0f92327427b81b5003a10245c380470d36061c5c7807f072a2d7203fc3810a9618bc2dd8506808f06d42048b8700722cb406d818b008e2d740bb8661171d011e0c58039165a022c0cc82d315fe2e2c02080d5013100765c98003172a0e9c2218b430136031c1fd806d0c5a331420984d505f602b401c8b2d01b6019c0438b9909fe09245b980470bee075c00e807f16b900760338003172a021c01c8b2d01b60e9c02385f7036a331417d84a7003a072c01c8b2d008e0de43e48009031606640848aff03e6027a00ec8fd191600740a3406d80062e545c98b4301360e9c22180ad00722cb406d8067010e002409b806d09fa230c1808b9716ba2e3c1248b73008e02ec20986830bf607540ee8b868177022c0de80030175031e01c8b2d01b6000c5ca83a70886002433a8679198a305c209813700da13f44618301172e2d745c7808b037a02ee0ee8656815b00e45968ac10076026c5a180db00062e545c983a70886019c0438009004a01dc5cb81ab00da188c31681d1198a104c32b83e901ae034c5c58aff04fe099204dc42703b101de5248a4b08a613ea001c00315fe113c219846480071e9c01c800302ca113c051846a800702440408039165a002456080d300060edc2488497172e2d0c06d81ab07d211341f68b9880072b043d38b9100722cb40048b930cb2000c3038c97196e058c05d8139018e05ca030cac116e6002442e8b8a807302b401c815d01362e440268ac1007e292452580d9172601dc3038c9702c60fd42208139172a1194030843080ef0024525807681b3114400a846a815b013406c8a491496))) (q (q (ReplayFast.packedGroup 6 0x1aba019c191002600ec04180850d520d34355401380261cf402280138076004c01980870102012c19c81991629012e041808706722daa009c0330026021c042815f06ee013402586b30dfe1b541b18bad009e1bd41558bc305220b2a027c087010a17ac14c86ed04721bc2025c04d0106012c027804d81061b943818d090db100ce0268013001e014401988bf0d650146372864d0d8900ce0268033098214a4028856f0de9013600987030d820204042852904f21d1a025c34f0dc500ce042804b009a00cc0408199161501462f385b700dd01360378033033200cc025804d09ee02040428051160a0ddc0dc805702c22c0c0348389063d0146031805100bd018e1b183670dc9017e36c835f0da90146040808500bd01360408085009a018c03e8b0500be014203ec081010a017c1bb404d8dfe020c042819b009a0d5a031c6ff0e0602040428b0d09562c141ae805f0dc5013638186ff06ba1b8c0bc804c809700cc00985af05b6012c25a85bd0c1901462f087030dfe0d743714033802601441338269019e00cc238405180c616bc007842d00a101be290872080c7020c04285c916c5017e19c8b0280af0204042833b1605014613d85d8809b19343684013810e021400985eb0099013e041808506990136391872506161caa009c5af002601342ec404b8e021c5c61b4013810e020404285cd085a004c4e3804b13b5004e21688c90b9a029c02788cd04d6004c0678420809f10b46278087010a2804531864907de2992025c7170159011612587310a4a012c3a1403b80761ca4387849f03be007201dc03b00890136007827a808b003c02286cc80971d2404380850615011632686f88077003c13d85cd076900d60a184a48063050c2948031006e00d200dc01b06c100de2d984a4806b05642644031828604cc294804d0aad00be2a880ec804712840e740218efa01fa00fc00d08e6128400f849f004212340cf8615014e008c2e0802f01b602bc1a38159093a018c1d7808e805f007c010819f014e0034017804b003e00840e180230b82067c05384a108e61234006808f132e0a8c0a088950c8d00be00580230b82007c010819f014e11cc24680f7001a16cc628851d0542004c3014023803e00840cf80a708e6123424f800d08ea1e0c011802f18a20e6c03e8013053a14aa017c023003e00840cf80a7001a012c01084730046123430a849f02b200da011c4730042123400f819f014e11d425086150782127c00680db02b2259c03180dc8043007c23980f7005e048408980f9093e00340108377004600d42a2823f0a561824166803b05da1fbc3cf87fc8043122c00f847301ee00bc0908113093e003401880230586067411f8021001a11cc2d985c10c120b9c4d481ef023900d6017801f08e603dc0908113001a011402782c30069013e11f855e808b00bc011848b093e003411f8020806b003423985b30b820c3417381e30ca100c624584a1003e11cc026802f0242127c00685b301b6203c5e28acd0062100c5e384f908a21254248822d097202e2018c8a71212199c413402f893e12840068473091600bc06d880f0d4500be2e685a10b3600bc04a801308460f6c0e184c7025d00be2e68c27017213e2010c05f0a55007e0cb804f003e00c4010817d11f90086239848d003e0ebc1eb8477004200c4027800b093e003429584a1036e16cc2e08647037630e4301401f809e11cc246802f0586007c1f182090332015a00fc473093e007c0508765056200d2017c04f0586013c006866901ea077436d80a70a8e0114334802f04d5013e250800d036e013c006849f0942036c1bb880f1502018c02880a70245018e24f87cd088d01460068377093e128406d8473091a062c13683e3011e01445888355012d013e250847710e61192022cd33051d00ee19887fa806f14ac011c5ef0539003601b82470b66003401b8023094200ec24f84c90a5500ee0278158804700dc10380370046089c02240238076018c2a380230b661824044857d0ca5018e23980230b6600ec1d485c5006e079400683e3091a018c60a846480c7008c113849f01ca171409e832906b6018a022c247021d00ee01b8249048e056201bc4a1007600dc006847301461744246806f014a0a8400980b5008a147c49840a58ba20b0c1478619054205641c78012814700dc239848d004600341e08681099a127c272895e811f18942464063870e22da01dc023006e003424f84730a5615041628289051e186401d8159091a0ccc150801303d6011201dc5c508e616cc34081ef09c60ecc2464037806e127c2a08034806f00dc00f805308b100de00680230b8a11cc2d9803b0d02018c01b81e9018100de031803b011e00dc0118681001a138c23985b30a1100de04780370b8a008c194803b0d02018c23985b309c207bc2008289019e033407d837a811f00dc2e28023065200ec340894900c6003424f84730b66191c0df85d9072217c405181ef011d028e28f84e280c7008c01d8681006e17142d980330776191c2ec806312920ca41c881bf119a023e42c898480c7003c078819d046e0a3a01dc03717de122c18085770bba15640248063007600cc1d084591a3a10b4299830501be18b42fb81d303aa163c4f18592807705642e684730076023c6098013037e187a047c5cd0b8a11cc24e845f184e) (ReplayFast.packedGroup 6 0x14744b384d50efa006a017c00d098d00b600684730b82136401a802d05e60b9a00dc96d0f1a1f64036853a801b022c29384a1011600343b5808f006202da006c053011e003c2e28473001a0ccc017848d003608c40a6402f8116014c3b5808f00620194033802f066600340078473091a049400d813d006e1622032c08b0a8611b2017c5d101390036047800d0b8a0ccc017840d03da09a2017c08f0666022c292800d00a6071c28e804317562f3c2368135097a2fbc000804d005e2b52029c09701160f7404a805308da150c032409b8e6a1f4204ac0950115025e292808a812b0f74367408f8116023c048c3370a4a11b2047c08b0a4a03e4006800f00fe06143d0885b0ade226a045c00f093e022a046c7c10d8601fa018c3330061022e045800d011a03e43c681850f41022e24f808b011b257c40c807e8117127c0068473091a0f0408b408983ee257a043c00f00fd020e002895e8027004c02881f5010502165e7802f805e2f4a041c96d00a209dc025408180621daa03ec5c108e6114c22884a10efd01d603a87d080b71e34080805a807f130401f405d8026017203bc7d9117e1ff2017c403005d01ce039802e805311ec014406b8f3e25b202ec7f712da01ac4b687f70a3a0172038c51d12bd01ae009880b12cd018e1e5802e80bb205c4af405b8f1a0b3c3ca40578a4a257a02ac67712d901463e787cb0a9e1f42009c7fd00261fea027c54307aa019a026c3fd08d5011625d8028807f12dc014403d8fde1e343ec80330ff500e6605818503e200e2001c003091d00de0018396806b000c074402d80060792015c00f0ad2018a014c9410a4224fc00789410a4e127c251802f00ee1fb443a891b06821d8a009c54f0fdd00161e6802e800700a4009802b049209440ab823d1522000c24b80050a062a12015c035005a1304015851f0b5e0652015c029002616442d7802a806b1244016c013005e01c403583eb08090016009802d0c3228d45348003000a2732015c23d009900a62788455002615d40168a690b6216bc2338249008a14ac51a8a85047a13dc00180050d1e2734028864f13460e8c33e89ab1511004e0408013092200a444a8012805300bc0158029080613c454240298b66004c03e802d0b5e29bc54f80d70aea129455284930286112c50586a1144600b4537807d0286109c0098567005200f451d82b706ea0e0402789d2805300b4537807d0286035c00985670b6616d401a89d300aa00dc13680a70566039c32f89f10d2600a201bc0550d1100d62eb8091018a10fa015c427005a16c42d785b30b6a00d4539843b094a27540a1802b04da09d410b8a3c806b004c5f9843b00ae10bc2d785b3094a050c2d8814f084e165c2538999031600d41f889d8806b015c0a182fb0d061a4c0ae805c802713c400985af02aa00da009c08100b600fc03e8a8d0b5e16cc50281ab0aea2a442268035005a29a406b801280b701ac040802d0b62174c2d985d7140a29a45418425075e0da43a089cd00b6109c51a80ef04ea02fa040c4f1134d01f62d785b300fa0554252407d97fa11ac228806a80af00b406b80d3139100f601e89ad00922672022c5b10b5e0112028ca830876273201ec03f007a28ea025c89f1136153c44b402d805a16442cc804b00a21cec1c9802c80a3012c1138050809708dc01682bf00a2012c06180cd00f9012e016804b047e038a025c08107ed00b6028851f005a16bc02b824d04be012a02bc057005a06cc15c837c80af093401685af009500b6016813f00a2166402b402d8b2216640168295052634a2016c02d0103147c028402d80a2089c2d885b30bae01f4061802d08cd01f62ca85910b9604ea02bc24d011901462d785b10b0214aa025c80f14fd00be04488eb009600bc04188db103e128c05d404b91d6003c01785210fc500be04281270476027c481802f00fa23ac294816b024d00be04d808b00ae00bc4a387b0805f022c04386b5005e23ac3338529024e02042a8856b0d6e0abc028836518d2012a043c08b128e015e017800f0fce1e2c47585290f36049a017c8eb010e17b400580570fce16dc1a48529005e049a044c49f11d5015e47584a3010e23ac05d8057024e022411d87b08113036447540878f4a026c045800f128e1f6a040c4cf0aa216dc28284490d2d01f647580c7001e020403e879f0fdd02063f3807d813e021c03e8087010202243d287371145022647580c7010e15bc47585210f5a21a43cc408791d2021c2a388d711d6127c25180bb11c202f434e4081810223a2041c52111d502060408082810b14a4475408191da23ac06a8081010a002c475852110461f8c2dc8737071a063c3d640858baa23ac2db83490425020647680850102021e47585d106de1e7c093408591d61744040836f0a42169c09383350baa240c47c85b701d9020647585270116020c04085210c020cd42ea80ed0b6e23e43d6847f10c5020e06388ea810323ac06a800b0fce01f648187370f61000618883d9041e07fc000867e80df12843b5403382fe00ca034c11112cd018e4bf884b07bd017e44481f50fb1015e1a4803080a316dc2a884cf07be086c283404f83321a6a026c5950b620a92009c0131ac1012e00986bc802f004c00b40458a1a14aa01dc7870f0a153c3c4403981f200e2019c51d12cd004e0c880330026)) (q (ReplayFast.packedGroup 5 0x21c03d82d105da1de403d8003038a1dac004c3410039000e0068009000603ac35c81851135000e0048003001e009a001c00d00120074001800f00ed000e4b680030022153c00540118e0e227a005c10705de002c1af86f70d6204ac07f81f903b6162c0248535074a170c00b8cb31a6e0f9c2c381930d16178a005c5e50b0e1ac2001c96d0f121dcc01d835f065603cc2c285e902d2101c0014009801a006c0048011127a246444f88cf003e1f444b682ab0ada003c009800a803f227c00787fd181607c400f82a712da185c4af85450a3a01a4144401f8716233a008c06b003500260078011001200e403f400992da003c008801b001a007c12c805d0042008c467800917c5008e01184d100e1008e008801b0a9e14ea010c09912d9007e4b6800d00a2006c00887d10f52003c3c680f300c200a42c28407007e17a2008c00d003600443d0804b0f26216a008c09312be227c00d801112d9006e0068993001a232c45f889a801b0034292801a801b003c00f87df10b6003400f80250f52007401080231155009600f800f0fbe009442d40278fbe00743ba870710b50096292808880470f3c02b40218126020a00fc01f127a22fc437401f8a4a020a006c8af0309002e019895e801307d4038400389820112000c49f0012002c03f800303e20004175895e80131284004801f039d00262508009048e000a004c49f0102003c2508003000211cc08a800907821b3c03c83c1005500260018001093e07c4275895e8007003c012802309420094001800d0a8e0022006c49f001a009c36780f900410026000849f001a257c0168008804f0094001843b0782000424f800d0d92257c01684ea804b000c24f800112be0034239801f09420ba401380250057000424f801f001a1b3c1fb811308d601f44b380430055009e3b585670a7e2fbc013848101b6203c1bb8b7b159a16042ba80731772094c5e5851f03ce259c5d0826f081e026c05940278aee160401388d3020500b602d81f500fd009e020895f00ea07d402f83670ff900961e080548007000c07c8001093e11cc24683c1003701544af40038002127c2508003011a257a001c49f0ed600044af800d003e008415a806300a9000604885250942006c000861b08da0f6424f847309de092412381590006011c4b38027008608c4012400188da0f644d7849f0942006c02c84bd17de091c0ac802d12ce0004118804d004e010c012c0850049006e292802f00360a04188804f0b3a05d45fe8646803700c400d80228063127c0378143093e0034005801b00f203e401880b10a8a02aa018c58d0efa00f200dc12101f2127c00f800d12da) (ReplayFast.packedGroup 2 0x2c008811b0006002c00c80030002071404385ed003a01ec004876d020a003424480070792001413e89608013000c0e2800f00121da400985510a421d9a009c00f038a15a43b44009810e000400440118946000a007c1c500020052006c1050291002e29480038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26225 : (runProg 6 (evenMask 217) (s26225,get4 s26225 0) p26225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h54 h58 h61 h64 h80 h84 h93 h94 h104 h107 h108 h110 h116 h117 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u104 (R u80 Z2498 80) 104) 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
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
  have u48 := (R (R (R (R (R (R Z2480 u16 16) u40 40) u44 44) u46 46) u64 64) u176 176)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s26225 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5421 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z6188,Z897,Z897⟩,(R Z1814 u100 100),Z3324⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R (R Z5568 u48 48) u93 93) u112 112) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z6536 u28 28),Z1108,Z1108⟩,(R u121 Z2126 121),Z3663⟩,⟨⟨Z452,(R (R (R Z5703 u60 60) u100 100) u117 117),Z452,Z452⟩,⟨Z1341,Z6965,Z1341,Z1341⟩,Z2631,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R Z646 u93 93),(R Z5861 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1606,Z7538,Z1606,Z1606⟩,(R u116 (R u104 Z2923 104) 116),(R Z5049 u60 60)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5441 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z943 u23 23),Z6260,(R Z943 u23 23),(R Z943 u23 23)⟩,(R Z1921 u117 117),Z3386⟩,⟨⟨Z290,(R Z5592 u100 100),Z290,Z290⟩,⟨(R u71 Z1174 71),Z6608,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 (R u107 Z2272 107) 108),(R Z3996 u93 93)⟩,⟨⟨Z485,(R (R Z5769 u48 48) u112 112),Z485,Z485⟩,⟨Z1389,Z7016,Z1389,Z1389⟩,(R u116 (R u84 Z2701 84) 116),(R (R Z4655 u48 48) u112 112)⟩,⟨⟨Z705,Z5980,Z705,Z705⟩,⟨Z1659,(R Z7643 u28 28),Z1659,Z1659⟩,(R u121 Z2958 121),(R (R Z5233 u60 60) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5501 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),Z6392,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1977,Z3489⟩,⟨⟨(R u71 Z325 71),(R Z5645 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1215 84),(R Z6808 u28 28),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2401,(R Z4251 u127 127)⟩,⟨⟨Z540,(R (R (R Z5821 u48 48) u60 60) u112 112),Z540,Z540⟩,⟨Z1433,Z7209,Z1433,Z1433⟩,(R u126 Z2813 126),(R (R Z4718 u117 117) u127 127)⟩,⟨⟨(R u80 Z785 80),Z6040,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1712,(R Z7696 u28 28),Z1712,Z1712⟩,(R u121 (R u107 Z3058 107) 121),(R (R (R Z5296 u48 48) u60 60) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5526 u93 93) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u23 23),Z6468,(R Z1047 u23 23),(R Z1047 u23 23)⟩,(R u71 Z2023 71),Z3550⟩,⟨⟨(R u1 Z404 1),(R (R Z5671 u100 100) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1271 121),Z6889,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2548 121),(R Z4364 u60 60)⟩,⟨⟨(R u108 Z588 108),(R (R (R Z5842 u48 48) u112 112) u127 127),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1559,Z7332,Z1559,Z1559⟩,(R (R Z2873 u117 117) u127 127),(R (R Z4848 u100 100) u127 127)⟩,⟨⟨(R u65 Z843 65),Z6104,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u100 100),Z7784,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3231,(R Z5357 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5426 u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z903 84),Z6200,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1876,Z3352⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5575 u60 60) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),(R Z6546 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z3670⟩,⟨⟨Z461,(R (R (R Z5707 u60 60) u100 100) u127 127),Z461,Z461⟩,⟨Z1359,Z6976,Z1359,Z1359⟩,(R u116 Z2642 116),(R Z4539 u117 117)⟩,⟨⟨(R Z651 u93 93),(R (R Z5865 u117 117) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z7572,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,(R u57 Z2945 57),(R (R Z5056 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5453 u100 100) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,Z6272,Z969,Z969⟩,Z1931,Z3413⟩,⟨⟨(R Z294 u72 72),(R (R Z5597 u100 100) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1196,Z6632,Z1196,Z1196⟩,Z2306,(R Z4067 u93 93)⟩,⟨⟨Z490,Z5776,Z490,Z490⟩,⟨Z1393,Z7062,Z1393,Z1393⟩,(R u116 (R u84 Z2710 84) 116),(R (R (R Z4667 u48 48) u60 60) u112 112)⟩,⟨⟨(R u7 Z722 7),(R Z5992 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1677 1),(R Z7649 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 Z2962 121),(R Z5245 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5506 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z6410 u28 28),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u7 Z1995 7),Z3501⟩,⟨⟨(R u71 Z329 71),(R (R Z5649 u117 117) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1226 84),(R Z6829 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z2427 u43 43),(R Z4299 u117 117)⟩,⟨⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R Z5828 u117 117),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u84 Z1438 84),Z7242,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2821 u117 117),(R (R Z4731 u60 60) u127 127)⟩,⟨⟨(R (R u80 (R Z806 u72 72) 80) u112 112),Z6058,(R (R u80 (R Z806 u72 72) 80) u112 112),(R (R u80 (R Z806 u72 72) 80) u112 112)⟩,⟨Z1723,(R Z7735 u28 28),Z1723,Z1723⟩,(R u108 Z3116 108),(R Z5306 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5538 u93 93) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z6494 u28 28),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R (R u104 (R Z2080 u72 72) 104) u112 112),Z3610⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5689 u48 48) u100 100) u112 112) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,Z6893,Z1288,Z1288⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4392 u93 93)⟩,⟨⟨Z599,(R (R (R Z5846 u48 48) u112 112) u127 127),Z599,Z599⟩,⟨(R Z1574 u23 23),(R Z7355 u28 28),(R Z1574 u23 23),(R Z1574 u23 23)⟩,(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R Z4886 u48 48) u112 112)⟩,⟨⟨(R u65 Z851 65),Z6128,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1764 u100 100),(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z5371 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5430 u93 93) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,Z6212,Z909,Z909⟩,Z1893,Z3359⟩,⟨⟨Z247,(R (R Z5579 u60 60) u93 93),Z247,Z247⟩,⟨(R u71 Z1158 71),(R Z6566 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u108 (R u107 Z2220 107) 108),Z3756⟩,⟨⟨Z472,(R Z5730 u60 60),Z472,Z472⟩,⟨Z1373,(R Z6992 u28 28),Z1373,Z1373⟩,(R u116 Z2647 116),Z4630⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R Z5871 u60 60) u117 117) u127 127),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1639,(R Z7589 u28 28),Z1639,Z1639⟩,(R u121 Z2949 121),(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5487 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6356,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u104 Z1953 104),Z3427⟩,⟨⟨Z298,(R Z5616 u127 127),Z298,Z298⟩,⟨(R (R Z1203 u20 20) u23 23),Z6672,(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4197 u93 93)⟩,⟨⟨Z499,(R Z5782 u127 127),Z499,Z499⟩,⟨Z1424,Z7112,Z1424,Z1424⟩,Z2735,(R Z4687 u60 60)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6004,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1692 65),Z7661,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5257 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5511 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6424,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u104 (R u71 Z2010 71) 104),Z3517⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z5659 u100 100) u117 117),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u57 Z1242 57),(R Z6841 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u57 Z2512 57),(R Z4311 u127 127)⟩,⟨⟨(R u80 Z577 80),(R Z5832 u117 117),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1464,Z7259,Z1464,Z1464⟩,Z2830,(R Z4818 u93 93)⟩,⟨⟨Z811,Z6068,Z811,Z811⟩,⟨Z1734,(R Z7748 u28 28),Z1734,Z1734⟩,(R u126 Z3197 126),(R (R Z5312 u60 60) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5550 u93 93) u127 127),Z141,Z141⟩,⟨Z1079,Z6504,Z1079,Z1079⟩,(R u57 Z2100 57),Z3641⟩,⟨⟨(R u65 Z428 65),(R (R Z5694 u100 100) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,Z6900,Z1317,Z1317⟩,(R u116 Z2598 116),(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z611,(R (R (R Z5850 u48 48) u60 60) u112 112),Z611,Z611⟩,⟨Z1584,Z7385,Z1584,Z1584⟩,(R u116 Z2905 116),(R Z4935 u60 60)⟩,⟨⟨Z864,Z6138,Z864,Z864⟩,Z1771,(R (R Z3315 u112 112) u127 127),(R (R Z5400 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5436 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z6244,Z932,Z932⟩,Z1898,Z3378⟩,⟨⟨Z269,(R (R (R Z5583 u93 93) u117 117) u127 127),Z269,Z269⟩,⟨(R u71 Z1167 71),Z6580,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 (R u107 Z2225 107) 108),Z3825⟩,⟨⟨Z479,(R (R Z5752 u60 60) u127 127),Z479,Z479⟩,⟨Z1381,Z7003,Z1381,Z1381⟩,Z2659,(R Z4636 u117 117)⟩,⟨⟨(R u80 Z680 80),Z5964,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1649 80),(R Z7596 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u121 Z2953 121),(R (R Z5223 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5493 u48 48) u112 112) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),Z6368,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u104 Z1962 104),Z3445⟩,⟨⟨(R u7 Z308 7),(R Z5641 u60 60),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1209 84),Z6742,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2344 u110 110),Z4236⟩,⟨⟨(R Z519 u43 43),(R Z5786 u60 60),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1429 84),Z7139,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4707 u127 127)⟩,⟨⟨(R u71 Z745 71),Z6028,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R Z7688 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3031 57),(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5517 u93 93) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z6452,Z1032,Z1032⟩,(R u71 Z2018 71),Z3524⟩,⟨⟨Z387,(R Z5666 u100 100),Z387,Z387⟩,⟨(R u57 Z1253 57),Z6884,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u121 Z2535 121),Z4319⟩,⟨⟨(R u80 Z583 80),(R (R Z5838 u48 48) u112 112),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7309,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2839,(R Z4844 u100 100)⟩,⟨⟨(R u1 Z823 1),Z6078,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z7767 u28 28),Z1755,Z1755⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z5338 u60 60) u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5562 u93 93) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6512,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u121 Z2119 121),Z3647⟩,⟨⟨Z440,(R (R Z5698 u100 100) u117 117),Z440,Z440⟩,⟨(R Z1337 u94 94),Z6925,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2625,(R (R Z4415 u60 60) u93 93)⟩,⟨⟨Z621,(R Z5855 u60 60),Z621,Z621⟩,⟨(R (R Z1602 u93 93) u127 127),Z7516,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u116 (R u104 Z2916 104) 116),(R (R (R Z5040 u48 48) u60 60) u112 112)⟩,⟨⟨(R Z887 u20 20),Z6168,(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z1790 u43 43),Z3320,(R (R Z5414 u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5423 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z899,Z6192,Z899,Z899⟩,Z1822,Z3325⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5569 u48 48) u93 93) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R Z6538 u28 28),Z1114,Z1114⟩,Z2136,Z3665⟩,⟨⟨Z454,(R (R (R Z5704 u100 100) u117 117) u127 127),Z454,Z454⟩,⟨Z1352,(R Z6972 u28 28),Z1352,Z1352⟩,Z2632,(R Z4467 u127 127)⟩,⟨⟨Z647,(R (R Z5862 u60 60) u127 127),Z647,Z647⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),Z7540,(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,(R u104 Z2924 104),(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z5449 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z945 84),Z6262,(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z1922 u117 117),Z3388⟩,⟨⟨Z291,(R (R Z5594 u100 100) u117 117),Z291,Z291⟩,⟨(R u71 Z1175 71),Z6620,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u108 (R u107 Z2278 107) 108),(R (R Z4022 u48 48) u112 112)⟩,⟨⟨Z486,(R (R Z5771 u48 48) u112 112),Z486,Z486⟩,⟨Z1390,Z7019,Z1390,Z1390⟩,(R u116 Z2703 116),(R (R (R Z4659 u48 48) u112 112) u117 117)⟩,⟨⟨(R u7 Z716 7),Z5984,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z7644 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2959 121),(R (R Z5234 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5502 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6400,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u7 Z1990 7),Z3491⟩,⟨⟨(R u71 Z326 71),(R Z5646 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1219 84),Z6812,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2415,(R Z4252 u127 127)⟩,⟨⟨Z546,Z5825,Z546,Z546⟩,⟨(R u84 Z1434 84),(R Z7217 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u126 Z2815 126),(R Z4723 u60 60)⟩,⟨⟨(R u80 Z787 80),Z6048,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1713,Z7699,Z1713,Z1713⟩,(R u121 Z3059 121),Z5300⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5527 u93 93) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u23 23),Z6472,(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R u104 Z2059 104),Z3606⟩,⟨⟨(R u1 Z405 1),(R Z5684 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1276 121),Z6890,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2556 u117 117),(R Z4367 u127 127)⟩,⟨⟨(R u80 Z589 80),(R (R (R Z5843 u48 48) u112 112) u117 117),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1560,(R Z7333 u28 28),Z1560,Z1560⟩,(R (R Z2875 u117 117) u127 127),Z4877⟩,⟨⟨(R u65 Z845 65),Z6108,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1761 u100 100),(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z5358 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5427 u93 93) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z904 84),Z6202,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1879,Z3353⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5576 u93 93) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),(R Z6548 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u108 Z2177 108),Z3752⟩,⟨⟨Z462,(R Z5713 u117 117),Z462,Z462⟩,⟨Z1360,Z6979,Z1360,Z1360⟩,(R u116 Z2643 116),Z4543⟩,⟨⟨Z652,(R Z5866 u60 60),Z652,Z652⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z7578 u28 28),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2946 57),(R Z5196 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5466 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z997 84),Z6284,(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3422⟩,⟨⟨(R Z295 u72 72),(R Z5606 u60 60),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1197,Z6644,Z1197,Z1197⟩,Z2308,Z4071⟩,⟨⟨Z491,(R Z5779 u117 117),Z491,Z491⟩,⟨Z1421,Z7089,Z1421,Z1421⟩,(R u116 (R Z2713 u100 100) 116),(R (R (R Z4671 u48 48) u112 112) u127 127)⟩,⟨⟨(R u7 Z723 7),Z5996,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1678 1),(R Z7651 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z2963 121),(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5507 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),(R Z6412 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u7 Z1996 7),Z3503⟩,⟨⟨(R u71 Z330 71),(R Z5650 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1232 u72 72),Z6833,(R Z1232 u72 72),(R Z1232 u72 72)⟩,(R (R Z2451 u112 112) u127 127),Z4303⟩,⟨⟨(R u80 Z573 80),Z5829,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1443,(R Z7248 u28 28),Z1443,Z1443⟩,Z2825,(R (R Z4732 u60 60) u127 127)⟩,⟨⟨(R (R u80 (R Z808 u72 72) 80) u112 112),Z6060,(R (R u80 (R Z808 u72 72) 80) u112 112),(R (R u80 (R Z808 u72 72) 80) u112 112)⟩,⟨Z1724,(R Z7740 u28 28),Z1724,Z1724⟩,(R u116 (R u108 Z3117 108) 116),(R (R Z5308 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5540 u60 60) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z6496 u28 28),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112),Z3611⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5691 u48 48) u60 60) u100 100) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6894,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R Z4396 u48 48) u93 93) u112 112)⟩,⟨⟨Z602,(R (R (R Z5847 u48 48) u112 112) u117 117),Z602,Z602⟩,⟨(R Z1577 u23 23),(R Z7356 u28 28),(R Z1577 u23 23),(R Z1577 u23 23)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R Z4887 u48 48) u60 60) u112 112)⟩,⟨⟨(R u65 Z853 65),(R Z6130 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1765,(R u126 Z3301 126),(R (R Z5375 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5431 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z910,Z6224,Z910,Z910⟩,Z1894,Z3372⟩,⟨⟨Z259,(R (R Z5580 u93 93) u127 127),Z259,Z259⟩,⟨(R u71 Z1161 71),(R Z6568 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u108 (R u107 Z2222 107) 108),Z3820⟩,⟨⟨Z473,(R (R (R Z5737 u48 48) u112 112) u127 127),Z473,Z473⟩,⟨Z1375,(R Z6994 u28 28),Z1375,Z1375⟩,(R u116 Z2649 116),Z4632⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5872 u60 60) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1640 80),(R Z7590 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u121 Z2950 121),(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5488 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),Z6360,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u104 Z1954 104),Z3428⟩,⟨⟨(R u7 Z302 7),(R Z5628 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1205 u20 20) u23 23),Z6708,(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,Z2336,(R Z4199 u93 93)⟩,⟨⟨Z514,(R Z5783 u117 117),Z514,Z514⟩,⟨(R u84 Z1425 84),Z7122,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2738,(R Z4691 u127 127)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6006,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1694 65),Z7667,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5270 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5513 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1017 84),Z6428,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u104 (R u71 Z2012 71) 104),Z3519⟩,⟨⟨(R u7 Z335 7),(R Z5660 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),(R Z6842 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u57 Z2515 57),(R Z4313 u93 93)⟩,⟨⟨(R u80 Z578 80),(R (R Z5833 u60 60) u117 117),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7280,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2833,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨(R u1 Z814 1),Z6070,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,(R Z7753 u28 28),Z1743,Z1743⟩,(R u126 Z3200 126),(R Z5323 u117 117)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5559 u48 48) u93 93) u112 112),Z159,Z159⟩,⟨Z1082,Z6506,Z1082,Z1082⟩,(R u121 (R u107 Z2112 107) 121),Z3642⟩,⟨⟨(R u65 Z430 65),(R Z5695 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z6911,Z1322,Z1322⟩,(R u116 Z2602 116),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨Z615,(R (R (R Z5851 u48 48) u112 112) u127 127),Z615,Z615⟩,⟨Z1585,(R Z7491 u28 28),Z1585,Z1585⟩,(R u116 Z2909 116),(R (R Z4977 u60 60) u93 93)⟩,⟨⟨Z869,Z6144,Z869,Z869⟩,Z1777,Z3317,(R (R (R Z5401 u48 48) u60 60) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5437,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z938 u20 20) u23 23),Z6248,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,Z1902,Z3382⟩,⟨⟨Z270,(R (R Z5584 u60 60) u93 93),Z270,Z270⟩,⟨(R u71 Z1169 71),Z6592,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2233 107),Z3854⟩,⟨⟨Z480,Z5762,Z480,Z480⟩,⟨Z1384,Z7008,Z1384,Z1384⟩,Z2665,(R Z4644 u60 60)⟩,⟨⟨Z683,Z5968,Z683,Z683⟩,⟨(R u80 Z1651 80),Z7599,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u121 Z2954 121),(R Z5227 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5496,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6370,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u104 Z1963 104),Z3446⟩,⟨⟨(R u7 Z315 7),(R Z5642 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,Z6758,Z1210,Z1210⟩,(R Z2345 u110 110),(R Z4239 u117 117)⟩,⟨⟨(R u107 Z529 107),(R Z5787 u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1430,Z7152,Z1430,Z1430⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4709 u117 117)⟩,⟨⟨(R u71 Z746 71),Z6030,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z7689 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3033 57),(R Z5291 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5519 u60 60) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1041,(R Z6456 u28 28),Z1041,Z1041⟩,(R u71 Z2019 71),Z3545⟩,⟨⟨(R u1 Z389 1),(R Z5667 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),Z6885,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u121 Z2541 121),Z4332⟩,⟨⟨(R u80 Z584 80),(R (R (R Z5839 u48 48) u112 112) u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1553,Z7314,Z1553,Z1553⟩,(R Z2848 u23 23),(R (R Z4845 u100 100) u117 117)⟩,⟨⟨(R u1 Z827 1),Z6080,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1756,Z7770,Z1756,Z1756⟩,Z3228,(R Z5340 u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5565 u93 93) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6524,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u121 (R u107 Z2121 107) 121),Z3649⟩,⟨⟨Z441,(R Z5699 u100 100),Z441,Z441⟩,⟨Z1338,Z6926,Z1338,Z1338⟩,Z2626,(R (R Z4416 u60 60) u93 93)⟩,⟨⟨Z623,(R Z5857 u117 117),Z623,Z623⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z7522 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u116 Z2917 116),(R Z5045 u60 60)⟩,⟨⟨(R u84 Z891 84),Z6172,(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1791 u43 43),Z3321,(R Z5415 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5424 u48 48) u93 93) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),(R Z6194 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R (R (R Z1843 u40 40) u44 44) u52 52) u164 164),Z3326⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5570 u48 48) u60 60) u93 93) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z6542 u28 28),Z1118,Z1118⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z3666⟩,⟨⟨Z456,(R (R Z5705 u60 60) u100 100),Z456,Z456⟩,⟨Z1353,Z6973,Z1353,Z1353⟩,(R (R Z2634 u52 52) u179 179),(R (R (R Z4486 u48 48) u100 100) u112 112)⟩,⟨⟨(R Z649 u93 93),(R Z5863 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7546,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2939 57),(R (R Z5052 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5451 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z948 84),Z6264,(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z1923 u117 117),Z3390⟩,⟨⟨Z292,(R Z5595 u100 100),Z292,Z292⟩,⟨Z1177,Z6626,Z1177,Z1177⟩,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z4042 u60 60)⟩,⟨⟨Z487,(R (R (R Z5772 u48 48) u60 60) u112 112),Z487,Z487⟩,⟨Z1391,Z7045,Z1391,Z1391⟩,(R u116 (R u84 Z2705 84) 116),(R (R Z4663 u48 48) u112 112)⟩,⟨⟨(R u7 Z719 7),Z5988,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z7645 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2960 121),(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5504 u60 60) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),Z6404,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u7 Z1992 7),Z3498⟩,⟨⟨(R u71 Z327 71),(R Z5647 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1221 84),(R Z6819 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2417,Z4263⟩,⟨⟨Z548,(R Z5826 u60 60),Z548,Z548⟩,⟨(R u84 Z1435 84),Z7221,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u126 Z2816 126),(R Z4724 u60 60)⟩,⟨⟨(R u80 Z796 80),Z6052,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1717,(R Z7733 u28 28),Z1717,Z1717⟩,(R u121 (R u107 Z3060 107) 121),(R Z5301 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5529 u93 93) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z6484,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),Z3608⟩,⟨⟨(R u65 Z415 65),(R (R Z5685 u60 60) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R Z6891 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4371 u93 93)⟩,⟨⟨(R u108 (R u80 Z590 80) 108),(R (R Z5844 u48 48) u112 112),(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨Z1563,Z7337,Z1563,Z1563⟩,(R (R Z2877 u117 117) u127 127),(R Z4882 u127 127)⟩,⟨⟨(R u65 Z847 65),Z6120,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1762 u100 100),(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5360 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5428 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z905 84),Z6204,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1885,Z3355⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5577 u93 93) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),(R Z6558 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2187 u110 110),Z3753⟩,⟨⟨Z467,Z5714,Z467,Z467⟩,⟨(R (R Z1364 u28 28) u155 155),Z6981,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u116 Z2645 116),(R Z4551 u127 127)⟩,⟨⟨Z657,(R (R Z5868 u60 60) u127 127),Z657,Z657⟩,⟨Z1637,Z7582,Z1637,Z1637⟩,(R u57 Z2947 57),(R Z5206 u60 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5472 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z998 84),Z6292,(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z3424⟩,⟨⟨(R Z296 u72 72),(R (R Z5610 u48 48) u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1198,Z6652,Z1198,Z1198⟩,Z2310,(R Z4116 u60 60)⟩,⟨⟨Z492,Z5780,Z492,Z492⟩,⟨(R u84 Z1422 84),(R Z7097 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2731,(R Z4679 u117 117)⟩,⟨⟨(R u7 Z725 7),Z5998,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1680 u161 161),Z7654,(R Z1680 u161 161),(R Z1680 u161 161)⟩,(R u121 Z2964 121),(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5508 u60 60) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6416,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u7 Z1997 7),Z3505⟩,⟨⟨(R u71 Z331 71),(R Z5651 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z6839 u28 28),Z1235,Z1235⟩,Z2507,(R Z4307 u60 60)⟩,⟨⟨Z575,(R Z5830 u60 60),Z575,Z575⟩,⟨Z1459,(R Z7249 u28 28),Z1459,Z1459⟩,Z2826,(R Z4782 u60 60)⟩,⟨⟨(R (R u80 (R Z809 u72 72) 80) u112 112),(R Z6062 u28 28),(R (R u80 (R Z809 u72 72) 80) u112 112),(R (R u80 (R Z809 u72 72) 80) u112 112)⟩,⟨Z1726,(R Z7742 u28 28),Z1726,Z1726⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5309 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5544 u48 48) u93 93) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z6500,Z1076,Z1076⟩,(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112),Z3613⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z5692 u48 48) u100 100) u112 112) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6895,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u116 Z2589 116),(R Z4399 u93 93)⟩,⟨⟨Z606,(R (R (R (R Z5848 u48 48) u60 60) u112 112) u117 117),Z606,Z606⟩,⟨(R Z1578 u23 23),Z7364,(R Z1578 u23 23),(R Z1578 u23 23)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R Z4888 u48 48) u112 112) u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z6132 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1766,(R u126 Z3303 126),Z5391⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5433,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,Z6232,Z915,Z915⟩,Z1895,Z3373⟩,⟨⟨Z267,(R (R Z5581 u93 93) u117 117),Z267,Z267⟩,⟨(R u71 Z1163 71),Z6572,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u108 (R u107 Z2223 107) 108),Z3821⟩,⟨⟨Z476,(R Z5741 u60 60),Z476,Z476⟩,⟨Z1378,(R Z6995 u28 28),Z1378,Z1378⟩,Z2655,(R Z4633 u117 117)⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5956,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1641,(R Z7591 u28 28),Z1641,Z1641⟩,(R u121 Z2951 121),(R Z5220 u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5490 u48 48) u112 112) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1002 84),(R Z6362 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1957,Z3441⟩,⟨⟨(R u7 Z304 7),(R Z5631 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1206 u23 23),Z6713,(R Z1206 u23 23),(R Z1206 u23 23)⟩,Z2339,(R Z4205 u100 100)⟩,⟨⟨(R Z515 u43 43),(R (R Z5784 u60 60) u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1427,(R Z7128 u28 28),Z1427,Z1427⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4693 u117 117)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6008,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1695 65),Z7675,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 (R u121 Z2998 121) 126),(R Z5275 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5515 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z6440,Z1023,Z1023⟩,(R u104 (R u71 Z2013 71) 104),Z3521⟩,⟨⟨(R u7 Z337 7),(R (R Z5661 u60 60) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R Z6847 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2518 57),(R Z4315 u93 93)⟩,⟨⟨(R u108 (R u80 Z579 80) 108),(R (R Z5834 u117 117) u127 127),(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7282,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2836,(R Z4826 u100 100)⟩,⟨⟨(R u1 Z817 1),Z6074,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R Z7756 u28 28),Z1744,Z1744⟩,(R u126 Z3201 126),(R Z5325 u60 60)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5560 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,Z6508,Z1088,Z1088⟩,(R u121 Z2115 121),Z3644⟩,⟨⟨(R u65 Z431 65),(R (R Z5696 u60 60) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,Z6918,Z1328,Z1328⟩,Z2611,(R Z4411 u93 93)⟩,⟨⟨Z618,(R (R (R (R Z5852 u48 48) u60 60) u112 112) u127 127),Z618,Z618⟩,⟨(R Z1600 u93 93),Z7495,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u116 (R u104 Z2910 104) 116),(R Z4989 u60 60)⟩,⟨⟨Z882,Z6148,Z882,Z882⟩,(R Z1787 u43 43),Z3318,(R (R (R Z5402 u48 48) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5438,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z940 u20 20) u23 23),Z6252,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,Z1919,Z3384⟩,⟨⟨Z271,(R (R Z5585 u93 93) u127 127),Z271,Z271⟩,⟨(R u71 Z1171 71),Z6600,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2241 107),Z3866⟩,⟨⟨Z483,(R Z5767 u127 127),Z483,Z483⟩,⟨Z1386,Z7010,Z1386,Z1386⟩,(R u116 (R u84 Z2696 84) 116),(R Z4646 u127 127)⟩,⟨⟨(R u80 Z689 80),Z5974,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1652 80),Z7620,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u121 Z2955 121),(R Z5230 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5497 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6374,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u104 Z1966 104),Z3447⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5643 u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1212,Z6773,Z1212,Z1212⟩,(R Z2346 u110 110),(R Z4240 u117 117)⟩,⟨⟨(R u107 Z535 107),(R (R Z5788 u60 60) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1431 84),Z7160,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u126 Z2809 126),(R (R Z4715 u60 60) u117 117)⟩,⟨⟨(R u71 Z748 71),Z6032,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z7690 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z5292 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5524 u93 93) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u23 23),Z6460,(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R u71 Z2021 71),Z3546⟩,⟨⟨(R u1 Z392 1),(R (R Z5668 u100 100) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),Z6887,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2542 121),Z4340⟩,⟨⟨(R u108 (R u80 Z585 80) 108),(R (R Z5840 u48 48) u112 112),(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨Z1554,(R Z7322 u28 28),Z1554,Z1554⟩,Z2858,(R Z4846 u100 100)⟩,⟨⟨(R u1 Z828 1),Z6092,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1758,Z7775,Z1758,Z1758⟩,Z3229,(R Z5348 u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5566 u48 48) u93 93) u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1103,Z6532,Z1103,Z1103⟩,(R u121 (R u107 Z2123 107) 121),Z3651⟩,⟨⟨Z443,(R (R Z5701 u100 100) u127 127),Z443,Z443⟩,⟨(R Z1339 u94 94),Z6953,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2629,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨Z625,(R (R Z5858 u60 60) u117 117),Z625,Z625⟩,⟨(R Z1604 u127 127),(R Z7525 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u104 Z2920 104),(R Z5047 u117 117)⟩,⟨⟨(R u84 Z892 84),Z6180,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u107 Z1802 107),Z3322,(R (R Z5417 u60 60) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5425 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z902 84),(R Z6196 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1871,Z3351⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5574 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R Z6544 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z3668⟩,⟨⟨Z459,(R (R Z5706 u100 100) u127 127),Z459,Z459⟩,⟨Z1358,Z6974,Z1358,Z1358⟩,(R (R Z2635 u52 52) u179 179),Z4531⟩,⟨⟨(R Z650 u93 93),(R (R Z5864 u60 60) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z7568 u28 28),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u57 Z2941 57),(R Z5054 u60 60)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5452 u60 60) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z952 84),Z6268,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1924,Z3412⟩,⟨⟨Z293,(R (R Z5596 u60 60) u100 100),Z293,Z293⟩,⟨Z1182,Z6628,Z1182,Z1182⟩,Z2295,Z4064⟩,⟨⟨Z488,(R (R (R Z5773 u48 48) u112 112) u127 127),Z488,Z488⟩,⟨Z1392,Z7047,Z1392,Z1392⟩,(R u116 (R u84 Z2707 84) 116),(R (R (R Z4666 u48 48) u60 60) u112 112)⟩,⟨⟨(R u7 Z720 7),(R Z5990 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z7646 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2961 121),(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5505 u117 117) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6408,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u7 Z1993 7),Z3500⟩,⟨⟨(R u71 Z328 71),(R (R Z5648 u60 60) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1223,Z6823,Z1223,Z1223⟩,(R (R Z2423 u43 43) u48 48),Z4291⟩,⟨⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R Z5827 u127 127),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u84 Z1437 84),Z7232,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u126 Z2818 126),(R Z4727 u127 127)⟩,⟨⟨(R u80 (R Z805 u72 72) 80),Z6056,(R u80 (R Z805 u72 72) 80),(R u80 (R Z805 u72 72) 80)⟩,⟨Z1718,(R Z7734 u28 28),Z1718,Z1718⟩,(R u116 (R u108 Z3114 108) 116),(R Z5303 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z6492,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R u104 (R (R Z2079 u72 72) u100 100) 104),Z3609⟩,⟨⟨(R u65 Z418 65),(R (R Z5686 u100 100) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u93 93),Z6892,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4390 u93 93)⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R (R (R Z5845 u48 48) u60 60) u112 112),(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨Z1566,Z7347,Z1566,Z1566⟩,Z2878,(R (R Z4884 u48 48) u112 112)⟩,⟨⟨(R u65 Z849 65),Z6124,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1763,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z5362 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5429 u60 60) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z906 84),Z6208,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1888,Z3357⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5578 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),(R Z6560 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u108 (R u107 Z2217 107) 108),Z3754⟩,⟨⟨Z469,(R Z5715 u60 60),Z469,Z469⟩,⟨Z1372,Z6986,Z1372,Z1372⟩,(R u116 Z2646 116),(R (R Z4623 u48 48) u112 112)⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R Z5869 u60 60) u117 117),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1638 80),(R Z7588 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5208 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5486 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z999 84),Z6352,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u104 Z1951 104),Z3425⟩,⟨⟨(R Z297 u72 72),(R Z5615 u60 60),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1202,Z6664,Z1202,Z1202⟩,Z2313,(R Z4119 u127 127)⟩,⟨⟨Z493,(R Z5781 u60 60),Z493,Z493⟩,⟨Z1423,Z7101,Z1423,Z1423⟩,Z2732,Z4683⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6000,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1689 65),Z7659,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5255 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5509 u93 93) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6420,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u104 (R u71 Z2007 71) 104),Z3506⟩,⟨⟨(R u71 Z332 71),(R (R Z5652 u60 60) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z6840 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2509 57),(R Z4308 u60 60)⟩,⟨⟨(R u108 Z576 108),(R Z5831 u127 127),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1461,(R Z7251 u28 28),Z1461,Z1461⟩,Z2827,(R (R Z4814 u93 93) u100 100)⟩,⟨⟨(R (R u80 (R Z810 u72 72) 80) u112 112),(R Z6064 u28 28),(R (R u80 (R Z810 u72 72) 80) u112 112),(R (R u80 (R Z810 u72 72) 80) u112 112)⟩,⟨Z1729,(R Z7747 u28 28),Z1729,Z1729⟩,(R u126 Z3195 126),(R Z5310 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5549 u60 60) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z6502,Z1077,Z1077⟩,(R u57 Z2089 57),Z3632⟩,⟨⟨(R u65 Z427 65),(R Z5693 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6898,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u116 Z2590 116),(R (R Z4406 u93 93) u117 117)⟩,⟨⟨Z609,(R (R (R (R Z5849 u48 48) u112 112) u117 117) u127 127),Z609,Z609⟩,⟨(R Z1579 u23 23),Z7377,(R Z1579 u23 23),(R Z1579 u23 23)⟩,(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),Z4932⟩,⟨⟨(R u65 Z856 65),Z6136,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1768,(R u126 Z3305 126),(R (R (R Z5399 u48 48) u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5435,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z6240,Z917,Z917⟩,Z1897,Z3375⟩,⟨⟨Z268,(R (R (R Z5582 u60 60) u93 93) u117 117),Z268,Z268⟩,⟨(R u71 Z1165 71),Z6576,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u108 (R u107 Z2224 107) 108),Z3823⟩,⟨⟨Z478,(R Z5743 u117 117),Z478,Z478⟩,⟨Z1379,(R Z7000 u28 28),Z1379,Z1379⟩,Z2658,(R Z4634 u117 117)⟩,⟨⟨(R u80 Z679 80),Z5960,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1642 80),(R Z7594 u28 28),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u121 Z2952 121),(R Z5221 u127 127)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5492 u48 48) u60 60) u112 112),Z35,Z35⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z6364 u28 28),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z1960,Z3443⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5636 u48 48) u60 60) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1207 u20 20) u23 23),Z6725,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,(R Z2342 u110 110),Z4221⟩,⟨⟨(R Z517 u43 43),(R (R Z5785 u117 117) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u84 Z1428 84),(R Z7131 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4706 u127 127)⟩,⟨⟨(R u71 Z742 71),Z6020,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z7677,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3029 57),Z5287⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5516 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1030,Z6448,Z1030,Z1030⟩,(R u71 Z2016 71),Z3522⟩,⟨⟨(R u7 Z340 7),(R (R Z5662 u100 100) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),Z6850,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2521 57),(R Z4316 u93 93)⟩,⟨⟨(R u108 Z581 108),(R Z5836 u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7308,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2837,(R Z4843 u100 100)⟩,⟨⟨(R u1 Z819 1),Z6076,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1746,(R Z7758 u28 28),Z1746,Z1746⟩,(R u126 Z3204 126),(R (R Z5336 u93 93) u117 117)⟩⟩,⟨⟨⟨Z163,(R Z5561 u93 93),Z163,Z163⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6510,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u121 Z2117 121),Z3645⟩,⟨⟨Z436,(R (R Z5697 u100 100) u127 127),Z436,Z436⟩,⟨(R Z1336 u94 94),Z6920,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2613,(R (R Z4413 u60 60) u93 93)⟩,⟨⟨Z620,(R Z5853 u117 117),Z620,Z620⟩,⟨(R (R Z1601 u93 93) u127 127),Z7506,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u104 Z2914 104),(R Z5010 u60 60)⟩,⟨⟨(R Z885 u20 20),Z6160,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1788,Z3319,(R (R Z5413 u60 60) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5439 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z6256 u28 28),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,(R Z1920 u117 117),Z3385⟩,⟨⟨Z272,(R (R (R Z5586 u60 60) u93 93) u127 127),Z272,Z272⟩,⟨(R u71 Z1172 71),Z6602,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 (R u107 Z2271 107) 108),Z3868⟩,⟨⟨Z484,(R (R Z5768 u48 48) u112 112),Z484,Z484⟩,⟨Z1388,Z7015,Z1388,Z1388⟩,(R u116 (R u84 Z2699 84) 116),(R Z4648 u127 127)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5976,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1654 u94 94),Z7637,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u121 Z2957 121),(R (R Z5231 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5498 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),Z6380,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R Z1975 u110 110),Z3488⟩,⟨⟨(R u71 Z324 71),Z5644,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1213 84),Z6800,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2347,(R Z4248 u60 60)⟩,⟨⟨(R u107 Z538 107),(R (R Z5818 u48 48) u112 112),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1432,Z7182,Z1432,Z1432⟩,(R u126 Z2812 126),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u71 Z751 71),Z6036,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,(R Z7691 u28 28),Z1706,Z1706⟩,(R u121 Z3048 121),(R (R Z5295 u48 48) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5525 u48 48) u93 93) u100 100) u112 112),Z88,Z88⟩,⟨(R Z1046 u23 23),Z6464,(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R u71 Z2022 71),Z3547⟩,⟨⟨(R u1 Z398 1),(R Z5669 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z6888,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2547 121),(R Z4354 u117 117)⟩,⟨⟨(R u108 Z587 108),(R (R (R Z5841 u48 48) u60 60) u112 112),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1557,Z7326,Z1557,Z1557⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4847 u60 60) u100 100)⟩,⟨⟨(R u1 Z830 1),Z6100,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1759 u100 100),Z7776,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z3230,(R Z5350 u60 60)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R (R Z5567 u48 48) u93 93) u112 112),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1105,(R Z6534 u28 28),Z1105,Z1105⟩,(R u121 (R u107 Z2125 107) 121),Z3661⟩,⟨⟨Z446,(R (R Z5702 u100 100) u117 117),Z446,Z446⟩,⟨(R Z1340 u94 94),(R Z6961 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2630,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z632,(R Z5860 u60 60),Z632,Z632⟩,⟨(R (R Z1605 u93 93) u127 127),Z7533,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u116 (R u104 Z2921 104) 116),Z5048⟩,⟨⟨(R u84 Z894 84),Z6184,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u107 Z1805 107),Z3323,(R (R Z5419 u93 93) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26225 ok26225)
