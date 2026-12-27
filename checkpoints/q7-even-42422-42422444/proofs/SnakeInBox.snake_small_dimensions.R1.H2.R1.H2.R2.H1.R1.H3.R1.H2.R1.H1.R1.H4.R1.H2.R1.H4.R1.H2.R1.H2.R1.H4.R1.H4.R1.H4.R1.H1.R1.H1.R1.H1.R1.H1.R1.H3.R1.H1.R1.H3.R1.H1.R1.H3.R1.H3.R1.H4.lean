import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s38731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 7674611231267590848538) (lf 57349)) (node (lf 8338730055520019054755) (lf 864776894657298456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 125351037157430) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 109412288176133265261412394) (lf 7453115184498247565320) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1269899) (lf 109960223064088) (lf 7305703376888051138596) (lf 1269899)) (node (lf 26941055082509) (lf 136347495530520) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 105560230428736) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 8781397851398063046664) (lf 2023543) (lf 2023543))) (node (node (lf 188435) (lf 94565113888779) (lf 8781623047872106397734) (lf 188435)) (node (lf 102266595197074) (lf 900805694495195164) (lf 102266595197074) (lf 102266595197074)) (node (lf 103367511405016791359471638) (lf 1144039658134208588) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260681) (lf 6125012663782550487052) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186381) (lf 109960491614280) (lf 130854232637544) (lf 103914386186381)) (node (lf 175926223028272) (lf 94563771973676) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181492323) (lf 1103475377529241626) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 6125039690877872898070) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3244399) (lf 738678306798600224) (lf 1204363)) (node (lf 125355869642884) (lf 94563771711512) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729796874311) (lf 864793388808405050) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076833839) (lf 7969669054559328321544) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 702640716170477700) (lf 139647037456408) (lf 7674755351953225105444) (lf 702640716170477700)) (node (lf 130303739076749) (lf 1144039658134208536) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 9150611986836148224064) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988264484952) (lf 8781442887394336833544) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 696325) (lf 126453166161974) (lf 855785096081817648) (lf 696325)) (node (lf 11585104751532957909034) (lf 1026906483659030556) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120901657) (lf 9371981933915436531796) (lf 8120901657) (lf 8120901657)) (node (lf 3227925) (lf 7453205258689818394636) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 136348770959436) (lf 972885278631592004) (lf 4228112411)) (node (lf 869299194305052832) (lf 1144008871808516140) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13134568224772871192612) (lf 1103489671851704356) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522881) (lf 6494001593950499291158) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 909828290536620064) (lf 9463472261)) (node (lf 7046750217) (lf 864793387331960856) (lf 7046750217) (lf 7046750217)) (node (lf 99135754527527676485877768) (lf 102261695545402) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040730801) (lf 828750301493461000) (lf 16040730801) (lf 16040730801))) (node (node (lf 1433739) (lf 954848892238331932) (lf 7674638259462424887334) (lf 1433739)) (node (lf 7449468967) (lf 9150359765465805717532) (lf 7449468967) (lf 7449468967)) (node (lf 14027448521) (lf 8412670170690432434248) (lf 14027448521) (lf 14027448521)) (node (lf 1941725) (lf 7453367386077380771848) (lf 1941725) (lf 1941725))) (node (node (lf 5972893719) (lf 102260353220619) (lf 7674755358550294872112) (lf 5972893719)) (node (lf 12685107357) (lf 864785690750533676) (lf 12685107357) (lf 12685107357)) (node (lf 14966939803) (lf 9371981942711529554020) (lf 14966939803) (lf 14966939803)) (node (lf 3490077) (lf 8191102043237306908684) (lf 3490077) (lf 3490077))) (node (node (lf 2214846493) (lf 126450683002891) (lf 1071978764487688286) (lf 2214846493)) (node (lf 14161633475) (lf 1035930175722176566) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 1103492970789290026) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 855785094336987158) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4899020805) (lf 9059893259) (lf 8191327234213792120864) (lf 4899020805)) (node (lf 90068884478223274941366282) (lf 105560230330392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972891882211803272) (lf 9371981919621785370682) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 679987) (lf 7674584199774221926408) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 837764098019508268) (lf 855775195645329446) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 837755298369716252) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 9371981927318366765128) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204243140798) (lf 7969930263337716285448) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10671595675) (lf 105562176667712) (lf 936856486981271620) (lf 10671595675)) (node (lf 96114251527134608856825886) (lf 864785691555921964) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17114587343) (lf 720652914447876108) (lf 17114587343) (lf 17114587343)) (node (lf 3391789) (lf 8781505939988143390732) (lf 3391789) (lf 3391789))) (node (node (lf 105563922088080) (lf 1117019160485757030) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377215173) (lf 1035937872303685686) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 1103496271203270726) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490133) (lf 6125039693076896153626) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 7453340374375221149722) (lf 286739)) (node (lf 368677) (lf 85767678558232) (lf 368677) (lf 368677)) (node (lf 127007486189767) (lf 139646433148982) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742821) (lf 5682272789415183171592) (lf 7315742821) (lf 7315742821))) (node (node (lf 24740957921293) (lf 116553869885451) (lf 792723701350400036) (lf 24740957921293)) (node (lf 11068532857727317475340) (lf 1035944469373550616) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124496039062568972) (lf 8412670166292385923136) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121147447) (lf 7453250292487068925960) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 1144008871808172043) (lf 7969786166841337839658) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 85767678951452) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973401673) (lf 139646433312844) (lf 5973401673) (lf 5973401673)) (node (lf 3244301) (lf 7231817308207136849932) (lf 3244301) (lf 3244301))) (node (node (lf 846764701413228684) (lf 1144024265575612488) (lf 7674755366246876266558) (lf 846764701413228684)) (node (lf 175926222913568) (lf 1116987273641558060) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 1103475377931894816) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 7453205264187376533526) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3482023) (lf 7453232291282698944544) (lf 1597587)) (node (lf 6912663591) (lf 1116987273641295896) (lf 6912663591) (lf 6912663591)) (node (lf 57729259986953) (lf 9150449853951027707962) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584176538449985582) (lf 5903651732698609958920) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 139275) (lf 85770967105564) (lf 8191327236412815376420) (lf 139275)) (node (lf 8707709976289488486540) (lf 136347495776280) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730831) (lf 9371981922920320254016) (lf 16040730831) (lf 16040730831)) (node (lf 136905775325369) (lf 909828288926007304) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 30238650343447) (lf 136347495350283) (lf 999900284157935664) (lf 30238650343447)) (node (lf 103916399583387) (lf 1144000075715493916) (lf 103916399583387) (lf 103916399583387)) (node (lf 136354006204616) (lf 1035953265466703958) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227927) (lf 6272631652368769122316) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 1026937272333533268) (lf 8781560015069509140550) (lf 6375858207)) (node (lf 4765294659) (lf 9371972904725949218860) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260036) (lf 134701181108260) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227973) (lf 7453232285785140805654) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 7453340377673756033056) (lf 13221601413)) (node (lf 7046832137) (lf 102260353220632) (lf 7046832137) (lf 7046832137)) (node (lf 110514274869385) (lf 9150539925943575281722) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857723101360) (lf 7453205256490795139080) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1695879) (lf 1035913683047514123) (lf 855785095410728998) (lf 1695879)) (node (lf 12819243183) (lf 900805692213346332) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 9371900862525073948744) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 882780300735184904) (lf 2089087) (lf 2089087))) (node (node (lf 2214797321) (lf 1035930178205564986) (lf 972874283515314224) (lf 2214797321)) (node (lf 864795044787617948) (lf 94563771793452) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 122060556288154) (lf 1144040757645885542) (lf 122060556288154) (lf 122060556288154)) (node (lf 3244321) (lf 8191120057635816423436) (lf 3244321) (lf 3244321))) (node (node (lf 2214830097) (lf 136348770959446) (lf 2214830097) (lf 2214830097)) (node (lf 46734412128323) (lf 105558217064502) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563297027211302) (lf 108864000188486) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342667) (lf 999900282413105174) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79174032212100) (lf 85770966892568) (lf 7453232293481722200100) (lf 79174032212100)) (node (lf 102816082665643) (lf 954873077803057176) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291179273090748661770) (lf 900825483691229248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 8781388844198808289288) (lf 2007251) (lf 2007251))) (node (node (lf 9731940489) (lf 94567060308012) (lf 7453376409769309945894) (lf 9731940489)) (node (lf 106114751766673) (lf 7822284264148849655836) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070630109380) (lf 116554004594764) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3219847) (lf 8781623031379431981064) (lf 3219847) (lf 3219847))) (node (node (lf 102815008776339) (lf 1035933476472012864) (lf 972886383511928902) (lf 102815008776339)) (node (lf 140200686117039) (lf 8486367059599694495788) (lf 140200686117039) (lf 140200686117039)) (node (lf 6376071201) (lf 101164466003980) (lf 6376071201) (lf 6376071201)) (node (lf 3522861) (lf 7674755338759085572108) (lf 3522861) (lf 3522861))) (node (node (lf 2886000675) (lf 1144040757645852683) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276696404162) (lf 116553870311478) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274569) (lf 972891876976427088) (lf 7047274569) (lf 7047274569)) (node (lf 3490135) (lf 7231844337501482516506) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 909811794104107034) (lf 1138821)) (node (lf 6778363941) (lf 1116978477548142616) (lf 6778363941) (lf 6778363941)) (node (lf 1035941177416278150) (lf 1144039658134208566) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315693613) (lf 6272568599774962565128) (lf 7315693613) (lf 7315693613))) (node (node (lf 80999653353768227677749252) (lf 126452897726488) (lf 909828290805055524) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 125351037157400) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 9371900858127027437632) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 7010555456314998652936) (lf 7986798679) (lf 7986798679))) (node (node (lf 945853788618670227) (lf 105557411676171) (lf 999900283755282474) (lf 945853788618670227)) (node (lf 16644571321) (lf 1116978477548535836) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882073) (lf 116555346788436) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162383) (lf 8781343810401557757964) (lf 3162383) (lf 3162383))) (node (node (lf 990895282651873420) (lf 125351037075467) (lf 8191291221909447508030) (lf 990895282651873420)) (node (lf 106115691389089) (lf 8486457131592242069548) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 1103490771094913056) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 720658410730946582) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 3539315) (lf 8781397864592202580000) (lf 872488965)) (node (lf 126455045701766) (lf 5100716056) (lf 126455045701766) (lf 126455045701766)) (node (lf 57730333745221) (lf 900822185827434554) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911055) (lf 7010456377123196321800) (lf 16040911055) (lf 16040911055))) (node (node (lf 647199) (lf 837755301926486044) (lf 828755801064947750) (lf 647199)) (node (lf 3288719403) (lf 7084324429206577840156) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 954873077803089992) (lf 14966972615) (lf 14966972615)) (node (lf 1040507) (lf 101164197412872) (lf 1040507) (lf 1040507))) (node (node (lf 84023517438318590189256710) (lf 864793387331960843) (lf 855780693203468336) (lf 84023517438318590189256710)) (node (lf 102816351084699) (lf 9371972895929856196636) (lf 102816351084699) (lf 102816351084699)) (node (lf 16644776136) (lf 126450951569494) (lf 16644776136) (lf 16644776136)) (node (lf 3162395) (lf 7969732107153134878732) (lf 3162395) (lf 3162395))) (node (node (lf 14966595743) (lf 116555346771979) (lf 972886378143219782) (lf 14966595743)) (node (lf 6644359235) (lf 1116987273641803820) (lf 6644359235) (lf 6644359235)) (node (lf 1099008066820014244) (lf 101166210834470) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227975) (lf 747680008495218710) (lf 3227975) (lf 3227975)))) (node (node (node (lf 188423) (lf 3506557) (lf 7305793446681575456800) (lf 188423)) (node (lf 1333122667527831560) (lf 1116994970222805016) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 119311039013061) (lf 1116994970223034426) (lf 119311039013061) (lf 119311039013061)) (node (lf 974947) (lf 720650714149552136) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 85771235967004) (lf 936849888703545382) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 1026906483658768412) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 1117002666804428872) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902398014) (lf 8191246156226359771144) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10330573015638421454856) (lf 1116994970222805003) (lf 909831590682116158) (lf 10330573015638421454856)) (node (lf 35738356244511) (lf 1144008871808253996) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810589) (lf 1103489669972656136) (lf 1810589) (lf 1810589)) (node (lf 3457321) (lf 792710507210866700) (lf 3457321) (lf 3457321))) (node (node (lf 4362346513) (lf 1035953267949748324) (lf 4362346513) (lf 4362346513)) (node (lf 55531042054213) (lf 1035933474257109046) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 134704671424600) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178833) (lf 891795196571336726) (lf 3178833) (lf 3178833)))) (node (node (node (lf 109960827576454) (lf 94560952975371) (lf 747687705076613156) (lf 109960827576454)) (node (lf 837765199746654346) (lf 109958276907032) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388921925) (lf 8486403099391829803072) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 7010510420318724866056) (lf 2023603) (lf 2023603))) (node (node (lf 10805715081) (lf 954857684640038923) (lf 891803992664358950) (lf 10805715081)) (node (lf 864788446912544912) (lf 864776897476165660) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775720983) (lf 1117009263874179148) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 6051207673089068548108) (lf 3318163) (lf 3318163))) (node (node (lf 6862900449933387776138) (lf 1116998269764829248) (lf 936859785516154954) (lf 6862900449933387776138)) (node (lf 864796144299262110) (lf 7822320301741961707564) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585318751787155488) (lf 1103492968776024076) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3391797) (lf 8781559983183671934988) (lf 3391797) (lf 3391797))) (node (node (lf 11476967587) (lf 139646433312779) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276495052932) (lf 7114162230) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196222757368004680) (lf 5682227753418909384712) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277151) (lf 6272631660065350516762) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138823) (lf 3441003) (lf 828752502127362080) (lf 1138823)) (node (lf 94569074278532) (lf 864785690750451736) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964805) (lf 139646433312822) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941677) (lf 7231799291609604079624) (lf 1941677) (lf 1941677))) (node (node (lf 86321394720901) (lf 9329000472) (lf 7453340379872779288612) (lf 86321394720901)) (node (lf 130304007577765) (lf 139646433148952) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989323) (lf 1116998268757917760) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 7674638242969750470664) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704491033) (lf 9060401206) (lf 7674755355251759988778) (lf 5704491033)) (node (lf 16644571321) (lf 8486457122796149047324) (lf 16644571321) (lf 16644571321)) (node (lf 66526426865737) (lf 9150611997831264501844) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293455) (lf 828750301761896460) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 7114162187) (lf 7969885260326791331908) (lf 2214846487)) (node (lf 106115557105825) (lf 1026915279752052780) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731139018789) (lf 1103473179177041956) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 828752501456273430) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 7453277327278972731424) (lf 2483134469)) (node (lf 2617548809) (lf 126450682740760) (lf 2617548809) (lf 2617548809)) (node (lf 48933703852041) (lf 9150485882748046737466) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773452463) (lf 8191047997842755108872) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302673) (lf 85770967285788) (lf 828759099599880230) (lf 1302673)) (node (lf 3154468903) (lf 774704903586414620) (lf 3154468903) (lf 3154468903)) (node (lf 5436465229) (lf 109958276939848) (lf 5436465229) (lf 5436465229)) (node (lf 25502367852) (lf 8191210127429340741640) (lf 25502367852) (lf 25502367852))) (node (node (lf 10134634630) (lf 954865384644313146) (lf 7969876242132420296752) (lf 10134634630)) (node (lf 846779546229620890) (lf 1116978477548781596) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967087259) (lf 139646433312854) (lf 14967087259) (lf 14967087259)) (node (lf 3293467) (lf 828753600296828940) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 1144030862645379156) (lf 936859780147445834) (lf 12819095703)) (node (lf 15235326147) (lf 900822184887795766) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 909818392448942118) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424585) (lf 828759098526138390) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1237127) (lf 3408255) (lf 891800694129475616) (lf 1237127)) (node (lf 58827831877675) (lf 954868679756480536) (lf 58827831877675) (lf 58827831877675)) (node (lf 972891882211819716) (lf 9150611983537613340730) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1007699) (lf 828752500516749320) (lf 1007699) (lf 1007699))) (node (node (lf 3288473613) (lf 1144000076319801372) (lf 1071957877524906022) (lf 3288473613)) (node (lf 1450033) (lf 1144000075715231772) (lf 1450033) (lf 1450033)) (node (lf 5973385299) (lf 9150611991234194735176) (lf 5973385299) (lf 5973385299)) (node (lf 140204310257855) (lf 7969903241739952013320) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10404224882845128286218) (lf 900825487650652224) (lf 104465953521726) (lf 10404224882845128286218)) (node (lf 69823350956063) (lf 8412553061706957799468) (lf 69823350956063) (lf 69823350956063)) (node (lf 8523604055) (lf 972852294557827080) (lf 8523604055) (lf 8523604055)) (node (lf 3260715) (lf 936849886958714892) (lf 3260715) (lf 3260715))) (node (node (lf 864779649745649808) (lf 1144039658738401380) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926681115941660810297348) (lf 109956263641142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108012517094375590) (lf 1103490773510832196) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3375445) (lf 8191327228716233981974) (lf 3375445) (lf 3375445)))) (node (node (node (lf 221195) (lf 102258473893899) (lf 7969759141945038684196) (lf 221195)) (node (lf 26941055131685) (lf 5771984920) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551710733) (lf 954868679756578880) (lf 59928551710733) (lf 59928551710733)) (node (lf 1108019663920054450) (lf 7674593206973476683784) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14027071633) (lf 1035922481355735084) (lf 7969930279830390702118) (lf 14027071633)) (node (lf 417827) (lf 7822320292945868685340) (lf 417827) (lf 417827)) (node (lf 47834326425623) (lf 136347495612492) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 7453160222693544607756) (lf 3383707) (lf 3383707))) (node (node (lf 1946378253) (lf 1144019866924613643) (lf 114361558171728) (lf 1946378253)) (node (lf 1144019871287591070) (lf 900814490588217388) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 193519952724000) (lf 1103512759985618956) (lf 193519952724000) (lf 193519952724000)) (node (lf 3522869) (lf 5903651740395191353366) (lf 3522869) (lf 3522869))) (node (node (lf 12013854883) (lf 1144050654123114616) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 1035944469373550646) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076801067) (lf 6272523563778688778248) (lf 61030076801067) (lf 61030076801067)) (node (lf 3490145) (lf 7453232287984164061210) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3424613) (lf 8191120065332397817882) (lf 155653)) (node (lf 1351717) (lf 900805692213133336) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 126450683002934) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288167125515646877738) (lf 7969624018563054534664) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1400971) (lf 109960491499544) (lf 7453277329477995986980) (lf 1400971)) (node (lf 59926672416781) (lf 139646433067032) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124497688531386436) (lf 1116998268757835840) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523817079) (lf 6494019600652427411464) (lf 8523817079) (lf 8523817079))) (node (node (lf 221203) (lf 94567328989228) (lf 999890383721447462) (lf 221203)) (node (lf 20669939748) (lf 9150485866255372320796) (lf 20669939748) (lf 20669939748)) (node (lf 1777753) (lf 126450951569484) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 6272586616372495335436) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230797) (lf 1026930675263766600) (lf 7453367415764194721854) (lf 121506572230797)) (node (lf 175926223028256) (lf 1026915279751970860) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024067) (lf 1103492969715548186) (lf 6913024067) (lf 6913024067)) (node (lf 3359035) (lf 6493974572352735019030) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3285391) (lf 6494001599448057430048) (lf 1335435)) (node (lf 1368103) (lf 1026915279751708696) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 8412580091001303466042) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324303) (lf 8191029983444245594120) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 774698310208405636) (lf 139646432641035) (lf 909817291662245924) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 126450951569432) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 9371972915721065496640) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161192) (lf 855785093397463048) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10182981046451145162756) (lf 9060565046) (lf 909828291610361904) (lf 10182981046451145162756)) (node (lf 11585104751532957909018) (lf 1035913683047989276) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526426767385) (lf 1117009263874359380) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326229) (lf 7969714092754625363980) (lf 3326229) (lf 3326229))) (node (node (lf 6375596059) (lf 139647037456460) (lf 7674755370644922777670) (lf 6375596059)) (node (lf 869299194036617376) (lf 8486529189186280128556) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13134568226422339960868) (lf 1103490771363348516) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 972878685319921696) (lf 11074084997)) (node (lf 3288637449) (lf 900822184887795736) (lf 3288637449) (lf 3288637449)) (node (lf 99135754527527676485861384) (lf 1116994970222952506) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906513073) (lf 7010483398720960593928) (lf 15906513073) (lf 15906513073))) (node (node (lf 1695883) (lf 85770967367708) (lf 7969786164642314584102) (lf 1695883)) (node (lf 7449600047) (lf 9371720694350722990108) (lf 7449600047) (lf 7449600047)) (node (lf 14027399313) (lf 8486457146985404858440) (lf 14027399313) (lf 14027399313)) (node (lf 1941693) (lf 7674728314962298044424) (lf 1941693) (lf 1941693))) (node (node (lf 18143619768329) (lf 1026922976333217803) (lf 7969903263730184568880) (lf 18143619768329)) (node (lf 12953559213) (lf 900814488306368556) (lf 12953559213) (lf 12953559213)) (node (lf 14161633435) (lf 1117018059967381604) (lf 14161633435) (lf 14161633435)) (node (lf 3522845) (lf 747674510937079820) (lf 3522845) (lf 3522845))) (node (node (lf 4362346527) (lf 126453166162006) (lf 4362346527) (lf 4362346527)) (node (lf 15235375299) (lf 1116994970222805046) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798886) (lf 1103500667773452336) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 891813891356016662) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4899086345) (lf 85771235328007) (lf 6494001601647080685604) (lf 4899086345)) (node (lf 90068884532267570048622602) (lf 1116998268757737496) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1663051) (lf 1116994970223198266) (lf 1663051) (lf 1663051)) (node (lf 13651140118577370775602) (lf 7969732104954111623176) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 3288604689) (lf 864785690750451723) (lf 7453367402570055188518) (lf 3288604689)) (node (lf 106114751783085) (lf 9150422815860589019164) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510599237829) (lf 1117002666804592712) (lf 121510599237829) (lf 121510599237829)) (node (lf 140203706269886) (lf 936823496263729160) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 102814874558611) (lf 105558888153099) (lf 107764488405060) (lf 102814874558611)) (node (lf 106115691405487) (lf 7822284272944942678060) (lf 106115691405487) (lf 106115691405487)) (node (lf 17114587295) (lf 1103473177566429196) (lf 17114587295) (lf 17114587295)) (node (lf 3440941) (lf 8191246158425383026700) (lf 3440941) (lf 3440941))) (node (node (lf 105563922071696) (lf 1117019159478976523) (lf 105563922071696) (lf 105563922071696)) (node (lf 117111478853765) (lf 109958276907062) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274597) (lf 972886379418288198) (lf 7047274597) (lf 7047274597)) (node (lf 3539285) (lf 6272613645666841002010) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 8191210137324945391642) (lf 548883)) (node (lf 6778363941) (lf 1026906483658555416) (lf 6778363941) (lf 6778363941)) (node (lf 927851487757353094) (lf 1035953265466703926) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742797) (lf 5903633718300100444168) (lf 7315742797) (lf 7315742797))) (node (node (lf 42333143965709) (lf 116557561364504) (lf 8781442902787499622436) (lf 42333143965709)) (node (lf 11068532859376786243596) (lf 116555346771992) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12249124497688531337228) (lf 8486457142587358347328) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523800679) (lf 8191120055436793167880) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 102263641554998) (lf 792726999885283370) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 1026906483658948636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901719) (lf 1144050653250650188) (lf 8120901719) (lf 8120901719)) (node (lf 3260685) (lf 7305604284502109274124) (lf 3260685) (lf 3260685))) (node (node (lf 990879889489084556) (lf 116553870311435) (lf 7969903271426765963326) (lf 990879889489084556)) (node (lf 106115691421881) (lf 1144008871808434220) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007363) (lf 134702523744288) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 7674566193072293806102) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597603) (lf 3359091) (lf 7674593220167616217120) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 102258474139672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 9371810782835944980538) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503584176538181550126) (lf 6125012661583527231496) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 253969) (lf 85765531074571) (lf 972867686445547556) (lf 253969)) (node (lf 8707709974640019669132) (lf 139646433312792) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 1116998268758081600) (lf 13893198023) (lf 13893198023)) (node (lf 136905708437720) (lf 936849886690279432) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 47832447000599) (lf 136348770959414) (lf 101166881767472) (lf 47832447000599)) (node (lf 105015911276715) (lf 8486529180390187106332) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564360392) (lf 125351439925334) (lf 14564360392) (lf 14564360392)) (node (lf 3277079) (lf 6493992581253686394892) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 1026937269984591883) (lf 7969930297422576746566) (lf 10805829787)) (node (lf 5033730115) (lf 1035922479409578028) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260004) (lf 1103512761596231716) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342661) (lf 7674593214670058078230) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 7674701306558673305632) (lf 13221798021)) (node (lf 1333122667527847972) (lf 1026922976333217816) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 119311039013063) (lf 9371900854828492554298) (lf 119311039013063) (lf 119311039013063)) (node (lf 15973613744) (lf 7674566185375712411656) (lf 15973613744) (lf 15973613744))) (node (node (lf 1433759) (lf 1035913685531148316) (lf 882806693175001126) (lf 1433759)) (node (lf 16040468655) (lf 85767007682588) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 1026930672914841672) (lf 5839151171) (lf 5839151171)) (node (lf 69826438225983) (lf 7453376393276635529224) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972959257) (lf 102263641948218) (lf 1071953475720249392) (lf 5972959257)) (node (lf 1564735) (lf 1026915279751790636) (lf 1564735) (lf 1564735)) (node (lf 120960373571738) (lf 1144050653250650218) (lf 120960373571738) (lf 120960373571738)) (node (lf 3277089) (lf 765688909446594572) (lf 3277089) (lf 3277089))) (node (node (lf 4362346525) (lf 139647037456470) (lf 4362346525) (lf 4362346525)) (node (lf 55530505150531) (lf 954868679756480566) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143526599) (lf 134703731900490) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391821) (lf 101165136936982) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900799099506311300) (lf 85763786211339) (lf 7674593222366639472676) (lf 900799099506311300)) (node (lf 102815948431523) (lf 109956934729752) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175328513094792527882) (lf 7822320312737077985344) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007219) (lf 6272640657369000624136) (lf 2007219) (lf 2007219))) (node (node (lf 10805715085) (lf 94563100622859) (lf 7674737338654227218470) (lf 10805715085)) (node (lf 12953460909) (lf 864776896133988380) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653364932) (lf 1026937269984591948) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227907) (lf 999873891047030792) (lf 3227907) (lf 3227907))) (node (node (lf 10671579283) (lf 1035933474257109003) (lf 999907981276201030) (lf 10671579283)) (node (lf 140200686117023) (lf 864785693569187884) (lf 140200686117023) (lf 140200686117023)) (node (lf 6376005665) (lf 1103489670241091596) (lf 6376005665) (lf 6376005665)) (node (lf 3211569) (lf 7969903243938975268876) (lf 3211569) (lf 3211569))) (node (node (lf 3422871587) (lf 1144040758518464614) (lf 3422871587) (lf 3422871587)) (node (lf 954873085387358340) (lf 5771984950) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121032805) (lf 134704133898320) (lf 8121032805) (lf 8121032805)) (node (lf 3178841) (lf 7305631313796454940698) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 8781559990880253329434) (lf 1204357)) (node (lf 6778298373) (lf 1144000075715018776) (lf 6778298373) (lf 6778298373)) (node (lf 1035941177349128326) (lf 1117019159478976566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315497005) (lf 6493929528659879837704) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000833945388945089052676) (lf 126450682494987) (lf 972878685588357156) (lf 81000833945388945089052676)) (node (lf 130303739125901) (lf 126450683002904) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 1026926274868330560) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 7231916385199915925512) (lf 7986798647) (lf 7986798647))) (node (node (lf 237587) (lf 109960223064118) (lf 7453340383171314171946) (lf 237587)) (node (lf 16644571321) (lf 1144000075715411996) (lf 16644571321) (lf 16644571321)) (node (lf 5973385289) (lf 1117009263874195540) (lf 5973385289) (lf 5973385289)) (node (lf 3211535) (lf 6051252709085342334988) (lf 3211535) (lf 3211535))) (node (node (lf 990895282853224588) (lf 126452897726540) (lf 8191327250706466537534) (lf 990895282853224588)) (node (lf 106115691323553) (lf 954857686116761644) (lf 106115691323553) (lf 106115691323553)) (node (lf 55531981545509) (lf 1103492970118201376) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309887) (lf 6125057705276382412822) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73733) (lf 3252619) (lf 7453250305681208459296) (lf 73733)) (node (lf 126455515504774) (lf 116553870131224) (lf 126455515504774) (lf 126455515504774)) (node (lf 48933166948361) (lf 8412616119798322495546) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 7305604282303086018568) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044590002182) (lf 864776894657298443) (lf 7010528451209908797478) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 7379472334386467536924) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 109956934762568) (lf 16040714439) (lf 16040714439)) (node (lf 1007723) (lf 7305766411889671651336) (lf 1007723) (lf 1007723))) (node (node (lf 84023517546408279781031942) (lf 900822189115768890) (lf 7305793455477668479024) (lf 84023517546408279781031942)) (node (lf 855787295844221098) (lf 1035913683316555804) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136354006204616) (lf 1117019159478976598) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195163) (lf 8191093036038052151308) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 1117009264881107028) (lf 999907975907491910) (lf 10671579287)) (node (lf 13356277955) (lf 1144008871808679980) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1103489671985922086) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 8781397859094644441110) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 3539325) (lf 7453367399271520305184) (lf 319495)) (node (lf 1400875) (lf 1144016568389681176) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1144016568389910586) (lf 114912455598217) (lf 114912455598217)) (node (lf 974931) (lf 6125057697579801018376) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 1116978478555529244) (lf 972878685722574886) (lf 1187857)) (node (lf 12819226791) (lf 1035913683047727132) (lf 12819226791) (lf 12819226791)) (node (lf 1728707) (lf 1144024264971305032) (lf 1728707) (lf 1728707)) (node (lf 14093884496544365527102) (lf 891787499989942280) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 1116994971498381370) (lf 936853188446388286) (lf 1269787)) (node (lf 69823350956091) (lf 7379535393577343860780) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832803997) (lf 1103492968507588616) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 855785093665898508) (lf 3162411) (lf 3162411))) (node (node (lf 87045020344130017658339344) (lf 125351439925259) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042086981) (lf 105560230330422) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846534) (lf 122058139721822) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211601) (lf 909809595080851478) (lf 3211601) (lf 3211601)))) (node (node (node (lf 109960827576452) (lf 9060139032) (lf 828755800930730020) (lf 109960827576452)) (node (lf 837764100167843978) (lf 1117002666804314136) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921869) (lf 900825485704495168) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 7231871349203642138632) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 94563771711499) (lf 7674755353052736733222) (lf 11879456905)) (node (lf 1466419) (lf 9150449837458353291292) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1144030862041055308) (lf 48934106488855) (lf 48934106488855)) (node (lf 3449251) (lf 6124994649384040972300) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 1116998268757737483) (lf 972888582535184458) (lf 1286173)) (node (lf 1144019871287689390) (lf 900814489246040108) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 193520355442720) (lf 1103496267310956556) (lf 193520355442720) (lf 193520355442720)) (node (lf 3424565) (lf 7969930265536739541004) (lf 3424565) (lf 3424565))) (node (node (lf 12013838499) (lf 139647305891946) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276696404100) (lf 136347495530550) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61030211084387) (lf 5903588682303826657288) (lf 61030211084387) (lf 61030211084387)) (node (lf 3318163) (lf 7453223280784909303834) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 7453223284083444187168) (lf 1204359)) (node (lf 125355869642914) (lf 900814488306286616) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259987013) (lf 1144050653250650166) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 7305586267904576503816) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293082253) (lf 136347495104519) (lf 7674728330355460833316) (lf 95118293082253)) (node (lf 103915728511117) (lf 1035953265466703896) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 1144019866924793920) (lf 7449731147) (lf 7449731147)) (node (lf 17114783975) (lf 7969786148149640167432) (lf 17114783975) (lf 17114783975))) (node (node (lf 696345) (lf 125351036895243) (lf 7969903260431649685546) (lf 696345)) (node (lf 1531963) (lf 954848890023739420) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 9371972926716181774420) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326223) (lf 7010483400919983849484) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 9329000524) (lf 891820485338775620) (lf 4228128799)) (node (lf 106115288670369) (lf 1035922479141011500) (lf 106115288670369) (lf 106115288670369)) (node (lf 59930162274341) (lf 1103475378200330276) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440961) (lf 7453223278585886048278) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 792721502327144480) (lf 4630618117)) (node (lf 7046750245) (lf 7113981976) (lf 7046750245) (lf 7046750245)) (node (lf 57729796874249) (lf 9371846811632964010042) (lf 57729796874249) (lf 57729796874249)) (node (lf 1144045712428351662) (lf 6051252706886319079432) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1433745) (lf 85767007469579) (lf 7010555472807673069606) (lf 1433745)) (node (lf 4228243499) (lf 8412490002516081475612) (lf 4228243499) (lf 4228243499)) (node (lf 5436465225) (lf 1117002666804346952) (lf 5436465225) (lf 5436465225)) (node (lf 2007277) (lf 855758702970912776) (lf 2007277) (lf 2007277))) (node (node (lf 10604437638) (lf 954865381221548043) (lf 7453376415266868084784) (lf 10604437638)) (node (lf 855786745484361882) (lf 1144000075715657756) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832787659) (lf 1144050653250650198) (lf 14832787659) (lf 14832787659)) (node (lf 3375389) (lf 7010510422517748121612) (lf 3375389) (lf 3375389))) (node (node (lf 14966579351) (lf 1144030862041055243) (lf 1071967769371410506) (lf 14966579351)) (node (lf 13624729795) (lf 954865381221548086) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1103500667102363686) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 7453277321781414592534) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1368199) (lf 3441023) (lf 7674755349754201849888) (lf 1368199)) (node (lf 58827831894059) (lf 105558888153112) (lf 58827831894059) (lf 58827831894059)) (node (lf 936859236700815496) (lf 9371972912422530613306) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1007667) (lf 7010501413119470108680) (lf 1007667) (lf 1007667))) (node (node (lf 5435957261) (lf 1144000075715018763) (lf 7305766428382346068006) (lf 5435957261)) (node (lf 35737416622125) (lf 7084387479601361141788) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933445) (lf 9371972920119112007752) (lf 5704933445) (lf 5704933445)) (node (lf 140203773386943) (lf 8191264170624869285896) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10404224882845061103626) (lf 900825483422728203) (lf 1071961177267748926) (lf 10404224882845061103626)) (node (lf 34638576148527) (lf 837764095804915756) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376054815) (lf 134699302060040) (lf 6376054815) (lf 6376054815)) (node (lf 3309867) (lf 101164465848332) (lf 3309867) (lf 3309867))) (node (node (lf 88521290514576) (lf 126452897759334) (lf 88521290514576) (lf 88521290514576)) (node (lf 97926681115943860034904068) (lf 954873077803057206) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108016365720617126) (lf 1103496271069052996) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391829) (lf 972859989864153110) (lf 3391829) (lf 3391829)))) (node (node (node (lf 352267) (lf 102263909990424) (lf 8191120070829955956772) (lf 352267)) (node (lf 26941055131661) (lf 125351037075480) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162629) (lf 105558888251456) (lf 59928820162629) (lf 59928820162629)) (node (lf 2040053) (lf 7969741112153366380552) (lf 2040053) (lf 2040053))) (node (node (lf 14027202705) (lf 1035922479140667403) (lf 936839988938145830) (lf 14027202705)) (node (lf 3959873587) (lf 900805693153017884) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1035953265466703948) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 675616916899020812) (lf 3178761) (lf 3178761))) (node (node (lf 2214830093) (lf 954873077803057159) (lf 999917876880851032) (lf 2214830093)) (node (lf 1144019321196232862) (lf 9150485875051465343020) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859683) (lf 747680009770287126) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 7010456384819777716246) (lf 3359031) (lf 3359031))) (node (node (lf 15235080355) (lf 774704900767711256) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 116555346772022) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 6493884492663606050824) (lf 61030076604459) (lf 61030076604459)) (node (lf 3514795) (lf 6494019610548032061466) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 7453277323980437848090) (lf 548869)) (node (lf 303139) (lf 85767007469592) (lf 303139) (lf 303139)) (node (lf 113812943986883) (lf 7114244150) (lf 113812943986883) (lf 113812943986883)) (node (lf 109412288176132714901618730) (lf 8190984947447971807240) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1663115) (lf 9060319256) (lf 7674638258362913259556) (lf 1663115)) (node (lf 11068262641749675245580) (lf 116554004594712) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12248998395249496195084) (lf 1144019866924712000) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8121147495) (lf 7010528434717234380808) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 8781650069469870669862) (lf 1812127763)) (node (lf 34638307581975) (lf 9371846795140289593372) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401685) (lf 1117019159478976588) (lf 5973401685) (lf 5973401685)) (node (lf 3178765) (lf 828747003226963980) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638221) (lf 1035937874518523976) (lf 7453376422963449479230) (lf 103914654638221)) (node (lf 1441187619047604256) (lf 1035922479140929580) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 1103472079396962336) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 828750302432985110) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3309935) (lf 828753601639006240) (lf 1597579)) (node (lf 3691307043) (lf 1035922479140667416) (lf 3691307043) (lf 3691307043)) (node (lf 57730333745223) (lf 8486367067296275890234) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438324271) (lf 675614717875765256) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 774704907479523466) (lf 774704906874748956) (lf 8191291207615796346916) (lf 774704907479523466)) (node (lf 8707709976289488486564) (lf 1117019159478976536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 1035933474525855808) (lf 14027448519) (lf 14027448519)) (node (lf 206716307161176) (lf 882806691161735176) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1237015) (lf 9329000502) (lf 936849889374634032) (lf 1237015)) (node (lf 11585104751532957843482) (lf 85769021210652) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 103972048106303450790821912) (lf 1144030862041235540) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3162391) (lf 720652913172807692) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 139646433067019) (lf 8191264204709729747014) (lf 4228112407)) (node (lf 869298094524989600) (lf 1026915280154820652) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 125909316706469) (lf 1103492970386636836) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178821) (lf 7010510428015306260502) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 999900283084193824) (lf 13221568645)) (node (lf 7046832165) (lf 102259682131992) (lf 7046832165) (lf 7046832165)) (node (lf 114912455614661) (lf 954865381355978810) (lf 114912455614661) (lf 114912455614661)) (node (lf 15973843152) (lf 7231844327605877866504) (lf 15973843152) (lf 15973843152))) (node (node (lf 1302663) (lf 85767678558219) (lf 8191147093527231856678) (lf 1302663)) (node (lf 11879702699) (lf 837755296490635292) (lf 11879702699) (lf 11879702699)) (node (lf 114912791167120) (lf 954873079279550536) (lf 114912791167120) (lf 114912791167120)) (node (lf 1810621) (lf 7969876220142187741192) (lf 1810621) (lf 1810621))) (node (node (lf 48930482233367) (lf 1026922978950807610) (lf 909823888732012592) (lf 48930482233367)) (node (lf 12953559197) (lf 94563100704812) (lf 12953559197) (lf 12953559197)) (node (lf 122060556353738) (lf 1144039658134257764) (lf 122060556353738) (lf 122060556353738)) (node (lf 3178785) (lf 7453250294686092181516) (lf 3178785) (lf 3178785))) (node (node (lf 35736342732825) (lf 7114244107) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 1144016568389681206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214755541699262988326) (lf 134703329247300) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260747) (lf 909828289865531414) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4899151881) (lf 136348770959367) (lf 828753601907441700) (lf 4899151881)) (node (lf 90068884532267569981440010) (lf 1144019866924613656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829174317131) (lf 1144016568390074426) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023669) (lf 8191093033839028895752) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 900814492534374444) (lf 7674728331454972461094) (lf 5436088337)) (node (lf 11879702701) (lf 9371783744745506291740) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406084) (lf 1144024264971468872) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3187075) (lf 8191327221019652587528) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 1026926277217255488) (lf 909835988728627270) (lf 10537361555)) (node (lf 106115691405471) (lf 864785692227010604) (lf 106115691405471) (lf 106115691405471)) (node (lf 139652943691934) (lf 1103475376589717516) (lf 139652943691934) (lf 139652943691934)) (node (lf 3457325) (lf 891789699013197836) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 1117019160754192486) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 1117002666804314166) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 1103512763877933126) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359063) (lf 828750302701420570) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 7674755346455666966554) (lf 77978150488493595035746308)) (node (lf 303109) (lf 1035913683047514136) (lf 303109) (lf 303109)) (node (lf 8486430125394151096454) (lf 125351439925302) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742765) (lf 6051207670890045292552) (lf 7315742765) (lf 7315742765))) (node (node (lf 42333143932933) (lf 9060401176) (lf 855785095276511268) (lf 42333143932933)) (node (lf 97318390292645) (lf 1117009263874179096) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 954868681233039424) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 765686710423339016) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 102258474139659) (lf 855785095679164458) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 1035913683047907356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973401625) (lf 1026937269984608340) (lf 5973401625) (lf 5973401625)) (node (lf 3293453) (lf 7453178237092054122508) (lf 3293453) (lf 3293453))) (node (node (lf 990895282853224602) (lf 9060401228) (lf 909831585313407038) (lf 990895282853224602)) (node (lf 106115691421873) (lf 954857684774584364) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 101165808181280) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 7969714098252183502870) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7969741125347505913888) (lf 7158066364012550996100)) (node (lf 95668720124038) (lf 105557411676184) (lf 95668720124038) (lf 95668720124038)) (node (lf 57729796874309) (lf 900822185156345914) (lf 57729796874309) (lf 57729796874309)) (node (lf 110621361574202983892762670) (lf 6272586614173472079880) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 385041) (lf 85771235541020) (lf 999889284209819684) (lf 385041)) (node (lf 8707709976289488437388) (lf 1144050653250650136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 1144019866924957760) (lf 14966972619) (lf 14966972619)) (node (lf 136905708437688) (lf 972878683709308936) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 47832446984211) (lf 139647037456438) (lf 7453340386469849055280) (lf 47832446984211)) (node (lf 105015911276699) (lf 1026906484061798428) (lf 105015911276699) (lf 105015911276699)) (node (lf 16644776148) (lf 1117018059967332438) (lf 16644776148) (lf 16644776148)) (node (lf 3326231) (lf 828752500785184780) (lf 3326231) (lf 3326231))) (node (node (lf 10805829783) (lf 1035944471588290644) (lf 936857581124190278) (lf 10805829783)) (node (lf 6644342851) (lf 9150620983040286703660) (lf 6644342851) (lf 6644342851)) (node (lf 1099004218327990436) (lf 1103475378334548006) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162439) (lf 7969741119849947774998) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 3441021) (lf 7969849211738563002400) (lf 1105927)) (node (lf 1333122666856742920) (lf 1035930175722176536) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 114912455614601) (lf 1026922976333447226) (lf 114912455614601) (lf 114912455614601)) (node (lf 15839396016) (lf 7969714090555602108424) (lf 15839396016) (lf 15839396016))) (node (node (lf 1695903) (lf 85770967531548) (lf 891813892429758502) (lf 1695903)) (node (lf 11745452199) (lf 954848888547098652) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 1035937872303800392) (lf 1745107) (lf 1745107)) (node (lf 14093884496544902529118) (lf 7674737322161552801800) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972893705) (lf 102261695397899) (lf 882809992917844030) (lf 5972893705)) (node (lf 35738356244535) (lf 94565113970732) (lf 35738356244535) (lf 35738356244535)) (node (lf 122059885199514) (lf 675614719150833672) (lf 122059885199514) (lf 122059885199514)) (node (lf 3260711) (lf 7453277316283856453644) (lf 3260711) (lf 3260711))) (node (node (lf 35736342700049) (lf 139646433148939) (lf 35736342700049) (lf 35736342700049)) (node (lf 46734412161093) (lf 105558888153142) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526567) (lf 111063023444042) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 7453340372176197894166) (lf 3457357) (lf 3457357)))) (node (node (node (lf 900799099506311300) (lf 85771235328024) (lf 7969741127546529169444) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 1026930672914726936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 900825484362317888) (lf 13893198019) (lf 13893198019)) (node (lf 2023651) (lf 6494001586253917896712) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 94567328743468) (lf 7969885243834116915238) (lf 11879456909)) (node (lf 11879686289) (lf 8412580074508629049372) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269854716100) (lf 1035944469373550668) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3260675) (lf 1071931485487693832) (lf 3260675) (lf 3260675))) (node (node (lf 12550660251) (lf 105560230330379) (lf 108864000032838) (lf 12550660251)) (node (lf 140200551866543) (lf 9150449846254446313516) (lf 140200551866543) (lf 140200551866543)) (node (lf 5973352481) (lf 1103490769752735756) (lf 5973352481) (lf 5973352481)) (node (lf 3309873) (lf 8191264172823892541452) (lf 3309873) (lf 3309873))) (node (node (lf 6644097059) (lf 136347495776267) (lf 6644097059) (lf 6644097059)) (node (lf 1026930679425286276) (lf 125351037075510) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258185) (lf 134706147213416) (lf 7047258185) (lf 7047258185)) (node (lf 3342681) (lf 7453205266386399789082) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 6125057710773940551712) (lf 1335429)) (node (lf 125905692565667) (lf 94561624227864) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 1144040757645852726) (lf 1646665) (lf 1646665)) (node (lf 13429720636300764741676) (lf 828744803935240200) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 81000834017446539126980612) (lf 126453166161944) (lf 101166076461092) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 7114244120) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 1035933474257289280) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 7305703361494888349704) (lf 7986667575) (lf 7986667575))) (node (node (lf 696339) (lf 116557292929078) (lf 7453367404769078444074) (lf 696339)) (node (lf 2031801) (lf 954848888681562140) (lf 2031801) (lf 2031801)) (node (lf 8120901717) (lf 8486529211176512684116) (lf 8120901717) (lf 8120901717)) (node (lf 3244303) (lf 6125039685380314759180) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 126450682920971) (lf 972881980096708670) (lf 1302559)) (node (lf 106115557171377) (lf 9150539918246993887276) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930430971973) (lf 1103500666699710496) (lf 59930430971973) (lf 59930430971973)) (node (lf 3350935) (lf 6272631657866327261206) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 8191120068630932701216) (lf 4630585349)) (node (lf 1035923583015338118) (lf 5771804696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 8486403096093294919738) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718415) (lf 7453178234893030866952) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187979) (lf 900805692213133323) (lf 7453250308979743342630) (lf 1187979)) (node (lf 4228259887) (lf 774704902915325980) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 1026930672914759752) (lf 16040845519) (lf 16040845519)) (node (lf 1007675) (lf 7453340364479616499720) (lf 1007675) (lf 1007675))) (node (node (lf 86871553228934) (lf 102259682131979) (lf 7453367408067613327408) (lf 86871553228934)) (node (lf 855787295844221082) (lf 9150620974244193681436) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967087315) (lf 1144040757645852758) (lf 14967087315) (lf 14967087315)) (node (lf 3244315) (lf 738667311682322444) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 1117009263874179083) (lf 8781650087062056714310) (lf 12819095707)) (node (lf 13624713411) (lf 9372062976718496792620) (lf 13624713411) (lf 13624713411)) (node (lf 57731273482311) (lf 1103490771497566246) (lf 57731273482311) (lf 57731273482311)) (node (lf 3293511) (lf 6494019608349008805910) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 3359103) (lf 882793494874718240) (lf 581639)) (node (lf 25841543503907) (lf 900825483422728216) (lf 25841543503907) (lf 25841543503907)) (node (lf 119310502109321) (lf 8486529196882861523002) (lf 119310502109321) (lf 119310502109321)) (node (lf 974899) (lf 6272631650169745866760) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 1116978477548142603) (lf 999900283486847014) (lf 1140957193)) (node (lf 16040452263) (lf 85769020948508) (lf 16040452263) (lf 16040452263)) (node (lf 1728659) (lf 8486529204579442917448) (lf 1728659) (lf 1728659)) (node (lf 140204310388959) (lf 8781541966586139164680) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85231410240267290920763402) (lf 1144016568994218042) (lf 972881985465417790) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 837764093791649836) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 1103496267042521096) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 882806691430170636) (lf 3195179) (lf 3195179))) (node (node (lf 106113677910173) (lf 1117018059967332363) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926090784102505085681668) (lf 1116998268757737526) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720846502) (lf 16443179112) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244369) (lf 8191291199919214952470) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1138699) (lf 3624075275) (lf 7453250307880231714852) (lf 1138699)) (node (lf 837765199679471754) (lf 1144024264971190296) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 59928551710789) (lf 9150485886046581620800) (lf 59928551710789) (lf 59928551710789)) (node (lf 1859763) (lf 7305658325498614562824) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 1026915279751708683) (lf 909818391173873702) (lf 14026940553)) (node (lf 450611) (lf 9371810766343270563868) (lf 450611) (lf 450611)) (node (lf 52232641470535) (lf 125351037157452) (lf 52232641470535) (lf 52232641470535)) (node (lf 3514795) (lf 6272568601973985820684) (lf 3514795) (lf 3514795))) (node (node (lf 2214830107) (lf 1116998270033264704) (lf 999910180299456586) (lf 2214830107)) (node (lf 1144019871287689374) (lf 8412616112101741101100) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 193520355377184) (lf 1103503963892465676) (lf 193520355377184) (lf 193520355377184)) (node (lf 3473717) (lf 8191327223218675843084) (lf 3473717) (lf 3473717))) (node (node (lf 15235063971) (lf 1144050653854679160) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 116554004594742) (lf 1630279) (lf 1630279)) (node (lf 61030211084331) (lf 6051162634893771505672) (lf 61030211084331) (lf 61030211084331)) (node (lf 3408225) (lf 828753601236353050) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3506539) (lf 7969732118148251156512) (lf 1335431)) (node (lf 125355399856260) (lf 94563100622872) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 7379562422871689527354) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 7453160220494521352200) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 136348502523928) (lf 882795693897973796) (lf 95118293049477)) (node (lf 130304007577741) (lf 125351439925272) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 8486529200181396406336) (lf 6375989319) (lf 6375989319)) (node (lf 139654621749478) (lf 8191147077034557440008) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 237573) (lf 126452897726518) (lf 8191264189316566958122) (lf 237573)) (node (lf 34638576050203) (lf 9150539909450900865052) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901705) (lf 1035944469642133588) (lf 8120901705) (lf 8120901705)) (node (lf 3178773) (lf 7231844329804901122060) (lf 3178773) (lf 3178773))) (node (node (lf 6375612447) (lf 136347495530503) (lf 7969930296323065118788) (lf 6375612447)) (node (lf 869299194305118384) (lf 94565114232876) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568226422340206660) (lf 134702523777060) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3473729) (lf 7969732112650693017622) (lf 3473729) (lf 3473729)))) (node (node (node (lf 303109) (lf 3473785) (lf 855785095008075808) (lf 303109)) (node (lf 3288653833) (lf 136347495350296) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745161) (lf 1026922976333365306) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960209) (lf 6125039683181291503624) (lf 16040960209) (lf 16040960209))) (node (node (lf 1695889) (lf 954848891969896476) (lf 7305703377987562766374) (lf 1695889)) (node (lf 7449468971) (lf 8486276978811053899804) (lf 7449468971) (lf 7449468971)) (node (lf 5436448841) (lf 1144024264971223112) (lf 5436448841) (lf 5436448841)) (node (lf 2007261) (lf 8781505937789120135176) (lf 2007261) (lf 2007261))) (node (node (lf 2214797335) (lf 954865384912748602) (lf 7969885249331675054128) (lf 2214797335)) (node (lf 12953559227) (lf 9372062967922403770396) (lf 12953559227) (lf 12953559227)) (node (lf 14832722075) (lf 1035953265735155812) (lf 14832722075) (lf 14832722075)) (node (lf 3391773) (lf 7305658327697637818380) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 125353386082390) (lf 972891875701358672) (lf 14966841503)) (node (lf 14161600707) (lf 102260353220662) (lf 14161600707) (lf 14161600707)) (node (lf 56631493189671) (lf 134701315325990) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490121) (lf 7969786155846221561878) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1630343) (lf 3506559) (lf 909815092638990368) (lf 1630343)) (node (lf 58827831861283) (lf 1026926274868150296) (lf 58827831861283) (lf 58827831861283)) (node (lf 972888033719779464) (lf 1035930175990972474) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811091) (lf 7305649318299359805448) (lf 811091) (lf 811091))) (node (node (lf 2214731785) (lf 94561624227851) (lf 7453340380972290916390) (lf 2214731785)) (node (lf 4362477613) (lf 7379535384781250838556) (lf 4362477613) (lf 4362477613)) (node (lf 5973385285) (lf 1035937872572366920) (lf 5973385285) (lf 5973385285)) (node (lf 140204243271902) (lf 909801898499457032) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 87421711769747) (lf 105558217064455) (lf 891820490707484740) (lf 87421711769747)) (node (lf 69823216705591) (lf 9150422824656682041388) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523603999) (lf 1103466580496564236) (lf 8523603999) (lf 8523603999)) (node (lf 3326251) (lf 7305766414088694906892) (lf 3326251) (lf 3326251))) (node (node (lf 105563922088092) (lf 126450951569419) (lf 105563922088092) (lf 105563922088092)) (node (lf 125907571876035) (lf 109956934729782) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870067985174806694) (lf 1103500669115629636) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424597) (lf 999881587628425238) (lf 3424597) (lf 3424597)))) (node (node (node (lf 614411) (lf 105562176487448) (lf 765702103586127908) (lf 614411)) (node (lf 24741897609229) (lf 126450682920984) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 1026926274868248640) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 8191102041038283653128) (lf 2007269) (lf 2007269))) (node (node (lf 7674638256168252833928) (lf 1035922481624170540) (lf 8191327237512327004198) (lf 7674638256168252833928)) (node (lf 12550824099) (lf 8412616103305648078876) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 125351439925324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 8781325796003048243212) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305635340) (lf 954873081225707592) (lf 118759604682840) (lf 1279039888305635340)) (node (lf 1581121) (lf 9371846803936382615596) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 134702523662358) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 7453178242589612261398) (lf 3408183) (lf 3408183))) (node (node (lf 12013887651) (lf 85765531074584) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1117009263874179126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261609034) (lf 7010393326728413020168) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539297) (lf 7010528444612839030810) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155655) (lf 3506533) (lf 909828290133966874) (lf 155655)) (node (lf 3020202019) (lf 954848888546885656) (lf 3020202019) (lf 3020202019)) (node (lf 127007083520195) (lf 136347495612470) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941613) (lf 630578721601978376) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 116557292929048) (lf 7969786163542802956324) (lf 1155085)) (node (lf 11068532859376786292772) (lf 1026937269984591896) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124497688531386380) (lf 954868679890862144) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121147479) (lf 7305676339897124077576) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 7453277332776530870314) (lf 10403111059)) (node (lf 65424633159703) (lf 954848888547278876) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 136347495776332) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 7010456379322219577356) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 1117002667811340360) (lf 7969885257028256448574) (lf 121506840682637)) (node (lf 1441187619047604256) (lf 94565114150956) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789635) (lf 1103473178908606496) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 7010483406417541988374) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3342703) (lf 7305658338692754096160) (lf 1335443)) (node (lf 3691372583) (lf 94565113888792) (lf 3691372583) (lf 3691372583)) (node (lf 48933166964745) (lf 864793390150582330) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503516619794991923246) (lf 8781325793804024987656) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 774704907278172292) (lf 774704900767711243) (lf 936838889426518052) (lf 774704907278172292)) (node (lf 8707655931444491223180) (lf 1144040757645852696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966989007) (lf 9150620994035402981440) (lf 14966989007) (lf 14966989007)) (node (lf 206716307046488) (lf 891813890416492552) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 30238247673875) (lf 136348502523958) (lf 972878686393663536) (lf 30238247673875)) (node (lf 11585104749883086422042) (lf 1116978477548617756) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136903762026697) (lf 9372062998708729348180) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211543) (lf 6125057699778824273932) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 116557292945492) (lf 909835983359918150) (lf 6375596055)) (node (lf 1597507) (lf 9150611975841031946284) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 1103500666968145956) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 7305658333195195957270) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 101165808025632) (lf 11074117765)) (node (lf 7046733833) (lf 954865381221548056) (lf 7046733833) (lf 7046733833)) (node (lf 119310502125765) (lf 8486457139288823463994) (lf 119310502125765) (lf 119310502125765)) (node (lf 15973843120) (lf 7305631303900850290696) (lf 15973843120) (lf 15973843120))) (node (node (lf 1433735) (lf 1026906483658555403) (lf 792724800862027814) (lf 1433735)) (node (lf 11879702695) (lf 864776894657511452) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 9150539933640156676168) (lf 1728595) (lf 1728595)) (node (lf 134156258083004) (lf 8191237149027105013768) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 48929945346057) (lf 1035930175722176523) (lf 936845486496284720) (lf 48929945346057)) (node (lf 12684992669) (lf 954857684640120876) (lf 12684992669) (lf 12684992669)) (node (lf 122060556353690) (lf 1117019159479009382) (lf 122060556353690) (lf 122060556353690)) (node (lf 3211553) (lf 7969759128750899150860) (lf 3211553) (lf 3211553))) (node (node (lf 2214830105) (lf 136348502523990) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 900825483422728246) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118569510) (lf 134703463465030) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293515) (lf 972878684648833046) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79791760533807327459983364) (lf 85763786211335) (lf 7305658340891777351716) (lf 79791760533807327459983364)) (node (lf 96218878664867) (lf 109956263641112) (lf 96218878664867) (lf 96218878664867)) (node (lf 12175202411205714526218) (lf 9372062984415078187066) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007267) (lf 738665112659066888) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 900814488306286603) (lf 7969876236634862157862) (lf 5436219409)) (node (lf 12953460911) (lf 7379562406379015110684) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269854716114) (lf 9372062992111659581512) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3195139) (lf 972852293282758664) (lf 3195139) (lf 3195139))) (node (node (lf 12550643867) (lf 1026926274868150283) (lf 936857586492899398) (lf 12550643867)) (node (lf 140200686117051) (lf 8412580083304722071596) (lf 140200686117051) (lf 140200686117051)) (node (lf 6376071249) (lf 134702523580428) (lf 6376071249) (lf 6376071249)) (node (lf 3506477) (lf 8781541968785162420236) (lf 3506477) (lf 3506477))) (node (node (lf 2885984291) (lf 1144040758250029158) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1144024264971190326) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032807) (lf 134703731245130) (lf 8121032807) (lf 8121032807)) (node (lf 3424599) (lf 7010483408616565243930) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 8191264180520473935898) (lf 1106053)) (node (lf 827429) (lf 85769020735512) (lf 827429) (lf 827429)) (node (lf 1035937878814244998) (lf 1117018059967332406) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693645) (lf 6124994647185017716744) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217805837) (lf 125353386082328) (lf 891813892295540772) (lf 42334217805837)) (node (lf 97318390292621) (lf 1144030862041055256) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 9150539929242110165056) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 828759097586614280) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 105562176487478) (lf 909828291207708714) (lf 14161240211)) (node (lf 1573049) (lf 85769021128732) (lf 1573049) (lf 1573049)) (node (lf 66526426882121) (lf 1035944469373567060) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 693631315408535564) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939724) (lf 5771984907) (lf 7969930293024530235454) (lf 8117414157133615939724)) (node (lf 106115691389105) (lf 8412670155297269645356) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 1103489671583268896) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211583) (lf 8191075027137100775446) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1089541) (lf 3506547) (lf 747685506053357600) (lf 1089541)) (node (lf 1035923583015338118) (lf 109955995058200) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 7822320309438543102010) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718439) (lf 6493947543058389352456) (lf 17114718439) (lf 17114718439))) (node (node (lf 647185) (lf 837755296490422283) (lf 1071946878650482724) (lf 647185)) (node (lf 1433647) (lf 774704901438930972) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 9372062987713613070400) (lf 16040714443) (lf 16040714443)) (node (lf 136905573990584) (lf 999900281473581064) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 84022336846697872777953286) (lf 139646432886795) (lf 7969849220534656024624) (lf 84022336846697872777953286)) (node (lf 105015911211163) (lf 9150611967044938924060) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354006204616) (lf 1144039658134208598) (lf 136354006204616) (lf 136354006204616)) (node (lf 3490073) (lf 7453223273088327909388) (lf 3490073) (lf 3490073))) (node (node (lf 12819112095) (lf 1035944469373550603) (lf 8191327255104513048646) (lf 12819112095)) (node (lf 5033746499) (lf 9371981911925203976236) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 134702523793446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 8191102048734865047574) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 3473789) (lf 8191210140623480274976) (lf 73735)) (node (lf 1333122667527847944) (lf 102261695397912) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 119310502125705) (lf 1035930175722405946) (lf 119310502125705) (lf 119310502125705)) (node (lf 1007735) (lf 8191075019440519381000) (lf 1007735) (lf 1007735))) (node (node (lf 1695919) (lf 85769020735499) (lf 909828290939273254) (lf 1695919)) (node (lf 12819226795) (lf 85767678771228) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 109958277021768) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529086) (lf 7969885227341442498568) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 48930482233353) (lf 102263910383674) (lf 891817192172601406) (lf 48930482233353)) (node (lf 35738356244527) (lf 1116987273641377836) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810645) (lf 134702523547656) (lf 1810645) (lf 1810645)) (node (lf 3408169) (lf 7969786150348663422988) (lf 3408169) (lf 3408169))) (node (node (lf 4362346521) (lf 1035953265466703883) (lf 4362346521) (lf 4362346521)) (node (lf 55530505183301) (lf 1026926274868150326) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 134704134553680) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490125) (lf 8191210135125922136086) (lf 3490125) (lf 3490125)))) (node (node (node (lf 109960357789828) (lf 94567060045848) (lf 8191102056431446442020) (lf 109960357789828)) (node (lf 783720904639398026) (lf 1035937872303685656) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113263322349706) (lf 8412616123096857378880) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023635) (lf 828753600028393480) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 954857688062918700) (lf 8191246172719034187814) (lf 14026940557)) (node (lf 12953460881) (lf 8486367050803601473564) (lf 12953460881) (lf 12953460881)) (node (lf 52232775721031) (lf 116555346772044) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293443) (lf 5682272791614206427148) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 1116998268757737479) (lf 1071965575314260038) (lf 12550627475)) (node (lf 140200551866527) (lf 900814488574951468) (lf 140200551866527) (lf 140200551866527)) (node (lf 193520355442768) (lf 891789700288266252) (lf 193520355442768) (lf 193520355442768)) (node (lf 3375413) (lf 909804097522712588) (lf 3375413) (lf 3375413))) (node (node (lf 11208532131) (lf 136348770959466) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 126450682921014) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121032777) (lf 5534653800828964536328) (lf 8121032777) (lf 8121032777)) (node (lf 3244383) (lf 720660609754202138) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 6272631663363885400096) (lf 1597573)) (node (lf 125905692565637) (lf 837764092583575576) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 136347495776310) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941733) (lf 7010438362724686807048) (lf 1941733) (lf 1941733))) (node (node (lf 81000834017453136196747268) (lf 9060565016) (lf 1071957877390688292) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 136347495612440) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 105560230510656) (lf 5302214727) (lf 5302214727)) (node (lf 17114800375) (lf 7453277314084833198088) (lf 17114800375) (lf 17114800375))) (node (node (lf 237593) (lf 116553870131211) (lf 7453376411968333201450) (lf 237593)) (node (lf 16644571321) (lf 8412670146501176623132) (lf 16644571321) (lf 16644571321)) (node (lf 5973385241) (lf 1026937270387376212) (lf 5973385241) (lf 5973385241)) (node (lf 3260687) (lf 6272613637970259607564) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 7114162183) (lf 7674737355146901635140) (lf 2214846491)) (node (lf 106115557171361) (lf 9371900847131911159852) (lf 106115557171361) (lf 106115557171361)) (node (lf 59930430971941) (lf 1103512761327796256) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375425) (lf 6493992586751244533782) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106501) (lf 3408249) (lf 828759099197227040) (lf 106501)) (node (lf 3288653861) (lf 125351036895256) (lf 3288653861) (lf 3288653861)) (node (lf 57730333810761) (lf 900822187169611834) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718383) (lf 7674539163777948139528) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187975) (lf 900805696709787676) (lf 765703203097755686) (lf 1187975)) (node (lf 7449485359) (lf 7822194192156302082076) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 1035937872303718472) (lf 1712209) (lf 1712209)) (node (lf 1007725) (lf 7969849198544423469064) (lf 1007725) (lf 1007725))) (node (node (lf 86871553228934) (lf 102263910137914) (lf 7674728336952530599984) (lf 86871553228934)) (node (lf 855787295844155546) (lf 9371981903129110954012) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967087307) (lf 136347495776342) (lf 14967087307) (lf 14967087307)) (node (lf 3277083) (lf 6494001588452941152268) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 1117009265149542484) (lf 8191291228506517274698) (lf 14966579355)) (node (lf 14161584323) (lf 864793387331960886) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 1103492970520854566) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 7453250300183650320406) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122439) (lf 3383707) (lf 7674737335355692335136) (lf 1122439)) (node (lf 32438747504683) (lf 105558217064472) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311039013001) (lf 1026922976736215098) (lf 119311039013001) (lf 119311039013001)) (node (lf 1007715) (lf 6493992579054663139336) (lf 1007715) (lf 1007715))) (node (node (lf 2214731789) (lf 1116978478823964700) (lf 101166210678822) (lf 2214731789)) (node (lf 16040583343) (lf 1116978477548355612) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1026930673317609544) (lf 1744981) (lf 1744981)) (node (lf 140204310388927) (lf 7674755336560062316552) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10404098780955983101962) (lf 1144016568389681163) (lf 999903583229689918) (lf 10404098780955983101962)) (node (lf 69823350956079) (lf 7822257251347178405932) (lf 69823350956079) (lf 69823350956079)) (node (lf 6376054863) (lf 1103500665089097736) (lf 6376054863) (lf 6376054863)) (node (lf 3244331) (lf 909828289194442764) (lf 3244331) (lf 3244331))) (node (node (lf 106113677893777) (lf 1117018061242564708) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681079912863791333380) (lf 1144019866924613686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071983720075411622) (lf 134706147819630) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342673) (lf 936831192845123606) (lf 3342673) (lf 3342673)))) (node (node (node (lf 106507) (lf 102263641554968) (lf 7674611236765148987428) (lf 106507)) (node (lf 1417261) (lf 116553870311448) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 9371846814931498893376) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 7453232278088559411208) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 1026915282369413164) (lf 8781559997477323096102) (lf 11879587985)) (node (lf 483379) (lf 900805692481929244) (lf 483379) (lf 483379)) (node (lf 52232641470487) (lf 126450683002956) (lf 52232641470487) (lf 52232641470487)) (node (lf 3547567) (lf 6493929530858903093260) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 1144019867529101376) (lf 111063023288394) (lf 18143888236557)) (node (lf 9371810785588751483038) (lf 8486403088396713525292) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1585318751787155488) (lf 134699570495500) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3506485) (lf 8781650055176219508748) (lf 3506485) (lf 3506485))) (node (node (lf 11476983971) (lf 1144050653250650123) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 1026937269984591926) (lf 56629748359235) (lf 56629748359235)) (node (lf 59930564976683) (lf 6124949611188743929864) (lf 59930564976683) (lf 59930564976683)) (node (lf 3440993) (lf 7010510430214329516058) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 8191093047033168429088) (lf 1597575)) (node (lf 1026915284114751620) (lf 954857684640038936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852103) (lf 7822284280641524072506) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438324327) (lf 7674521149379438624776) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6346382602072256233604) (lf 136348770959384) (lf 891802893152731172) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 1117018059967332376) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 1026926275271098432) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 792708308187611144) (lf 2039929) (lf 2039929))) (node (node (lf 696349) (lf 126450682740747) (lf 909820590197129258) (lf 696349)) (node (lf 32439015923739) (lf 9371900838335818137628) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973286937) (lf 9150621005030519259220) (lf 5973286937) (lf 5973286937)) (node (lf 3195157) (lf 7305631306099873546252) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 136347495530507) (lf 936856481612562500) (lf 2080595991)) (node (lf 869299194305118368) (lf 1116987273641639980) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13134568226422340206628) (lf 101166076616740) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3506497) (lf 738672809240461334) (lf 3506497) (lf 3506497)))) (node (node (node (lf 565253) (lf 3506553) (lf 891813892027105312) (lf 565253)) (node (lf 7046832167) (lf 139646432886808) (lf 7046832167) (lf 7046832167)) (node (lf 99135754527527676485877828) (lf 1035930175722324026) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960177) (lf 6493974564656153624584) (lf 16040960177) (lf 16040960177))) (node (node (lf 1302667) (lf 954848888546885643) (lf 7453277330577507614758) (lf 1302667)) (node (lf 4228243495) (lf 774704904928591900) (lf 4228243495) (lf 4228243495)) (node (lf 12396576851988690042896) (lf 954873077937373256) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007229) (lf 7305793433487435923464) (lf 2007229) (lf 2007229))) (node (node (lf 1677910025) (lf 102263641784378) (lf 891809490222497840) (lf 1677910025)) (node (lf 12685107373) (lf 837764092583657516) (lf 12685107373) (lf 12685107373)) (node (lf 14967005339) (lf 9150621013826612281444) (lf 14967005339) (lf 14967005339)) (node (lf 3440925) (lf 7453232280287582666764) (lf 3440925) (lf 3440925))) (node (node (lf 1318945) (lf 126452897726550) (lf 999917871512141912) (lf 1318945)) (node (lf 15235342531) (lf 1026922976333217846) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 1103512761730449446) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 792716004769005590) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122313) (lf 3539327) (lf 936836690403262496) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 1035933474257109016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972891882211819656) (lf 9150620990736868098106) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 811059) (lf 7453223270889304653832) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 837764092583575563) (lf 7969849215037097885734) (lf 3288473609)) (node (lf 35737416605713) (lf 7822257242551085383708) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531272257522516036) (lf 9150620998433449492552) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140204243271870) (lf 8781559980984648679432) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 102815008792731) (lf 954868679756480523) (lf 909834889216999492) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 7379562415175108132908) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913288357382309134366) (lf 1103469879031496716) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3375405) (lf 7453340366678639755276) (lf 3375405) (lf 3375405))) (node (node (lf 864779649745649808) (lf 126453166194790) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377182403) (lf 1026930672914726966) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 134703328591940) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473749) (lf 6051252716781923729434) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1155211) (lf 105557411430411) (lf 828759099465662500) (lf 1155211)) (node (lf 59926403964941) (lf 7114162200) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 1035933474257207360) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007253) (lf 747672311913824264) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 94565113888775) (lf 972868785957175334) (lf 1204243)) (node (lf 12550824083) (lf 8486403079600620503068) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 1117018059967332428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 6051225687487578062860) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397517) (lf 109960223178824) (lf 122058139566174) (lf 88521223397517)) (node (lf 35738356162593) (lf 954857684640301100) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 972859991139221526) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 8191048005539336503318) (lf 3424567) (lf 3424567))) (node (node (lf 15235113123) (lf 837755296490422296) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821732469624815622) (lf 1144030862041055286) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133265261609002) (lf 7305541231908302716936) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375461) (lf 7453250302382673575962) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p38731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc0ed53658736076295cc0b3257204c29b1c61f187d4d861bf8ae6a6bf099400481548e3300c404a462b81661c643f988250c554d7616885d90c754d6e22584c48e371c6c0595359809e050c09853578bf611aa9aac6ff0fa94d4e38880b2905b212c4168662a6a304ac629534f85d60e829a6c31d06bd4d2e06680b909894d260278035086a019a3c8c8230f214a9e082819f00f60c74182815526521ca439a46e7801a02cc95386e6a68f1fcc3ad52a981064aa29a2c2cb0c754d0e02c8138a68301640dd81368f5320cc3d4533f83e20aa299ec059035a04da3dbc7950f6d1e4e3c987f30e714cee9809339a4ee4bca963d2c701654cde0f88218a66b1c4c059533385961912998d31107114cbe34f8314a65b013c06a809100ce4cae37f8708a6530414097425f863a097a948c05b25214c9e03d825ea64b0b741c4532386a60e02990c8590f0b212c3c2531f8e521d2298ec8230eb14c6e1758218a6331f5c3ca870e8817017425283b308154c5e04893158eb61fcc386531381da0a5c17852cd80fe03b414b92cca62320e43cd530fa61e045c08d8b1aa61f2a2c986c11f141d08b6163822ca6171a8c984c6b9106e212c42453078eea1d464148750a60b18742ee5291858e4a42981d2310ae54c0634186a2a5ff0a5c0c952fda45a08dc18152fb8e521d5a932c61d0c8d1e0e9328782a5f315cc91886a4907320ec41c52f78e3202ca3edc84b0fb54bd62ef8c56a4d70e0493587828da31a342ac86d0a5e70bdc18152f18afa4bbe2ef91dea5db0bec1ae832290ab215c42a92788e3f1c7c42286fca5d712a406852e9836a0dea962c0e925894b9e02c81b902694b961c880f103b14b7617b92dca5c7098405992a70ea91d4e4218752a5c306e409d52df8e921bfe41986fe8277016409d52dd8606482419152db90ae1e0a96cc0f903c14b5e066837aa5ab0c0c969d2770d454b4603f80a28e0f211438351e58cc61ae48f2882aa59f1be436852cd808e027a965c8450ea94b260cb81770166024c963c71110861c12962c07f0082027a961cabd04222caa38ac71501654b0605983fd0e2a1ec641987b0a57f0ebc27d8402a57b021495dc4a301a11db63b680b28e5320cc39452b98e5220cc38a476d8e2e483c09746f18de21db295bc04704311c964218724a5430144950529581664a5437d52b585a64ace02d822ca563208c39b52af80fe0282956c19f025d4aae4228732a55307c413a47ad90861eb2953c8450e254a961be848d03a602cc94a8744a54702e417852a1820a1ba605987130dd21ccc0ab474d81d201a2395c72b10461d3294fc72510861bea94ec8450e3d08860418220a5370104034529990b2205e425881684430b3c138421b84360054110529788aa4a3a94ac8430e214a4e05c80bb06f54a460f7822ca51f015c037528da3ae1a82945c05d0766103a944c017250f00ac10c5285808a47aa941c68b25031b3c37cc8550df2211e42386b8a4ff03c403451d98a1e2e821bac68323b10dce1ba80cb06e51e0631786de8def1bdc3c05209a4121e0a0fdc1f903f619e293ec2291f591aae33d85270d551bd63f086a50dea20fa93dc1c70ae549e6341925aa49b49343c15277906e1dc64258770a4eb20dc3525273a4ae15ba379c8390de61e6c1c047d185b20e02372c6e50fa212fa938c0f903bd49be0de837724db033c2b2525f8d7215d492f8848a4d71be43cb52698d1e1b42933c1cf0705499637c87970705498e1c1830b24c31e5c3bdc8570ef5497e42587f4a4bb072c1c1525b8d621b4292cc8552413215c3b747738d7248243b95257896e191292ac12b0615494e11483088fbb20ec3ee52518d2e1b7a397c6f50e5d493e33d86990d5a0e3c325524d90ae20d2925c67b0d554926379877f0615491e27e92458fb21f9642b87e4a4870cd419b82fd04dd48f691e8678a48320ec3b9523f85de0b9c068523d804e00a42c7523b83fe0b441375239868a1b1a91bc2cf04d948d6166826ea46715bc918c83910761fda917c67d0b521b04272522d8d1e0d54184522b8992137a914c01300520faa913c3670669489602b80f300d1488e36281dd03b606bc1ce522186860cf45aa521f99e217ac675521da43a3b842108ecea43b485477184251d99486e19f8338a4330d0c3635217817a03340ed5215886e107c769521380ba102a000c00500060004248841f09e60fec09892118f66483e411872aa41b030c064802ca4171ae4401920990762132903c1f303ea19e2902c05d0956102a035c05701f2115c035520381e206b40ec52018c8a193416591ff896a03428fec0f1035a076a8fdc0f123f3015c03451f781e247d602b845500d5078e05b80c503bd07760f180b903b91abe33d86aea3e7032c0ef51f180ae03cc03651ef8362076a8f6c4a500ba11141d9840ca3d7015c07a845300d547a6252844d0815479e35c83811092212c3cc51e590ae211a8f1c2d104e147860fb826ca3bf1a8c2cf88371003212c40051dd850e476e35c87651052213a8ecc6a30d9e475e41a91d590ae21528e9c6870a221a928e8c6730cde17642e982d50459473e2f7851d0d4d473634486a4899f133c268802ca3971a948e4c6550605471e35a82fb069a0c8211ac1f7059a08d221fc509097a10fa8e2c50b0a3a31b28e1c50b0a3a2f7221fc3f9087d) (ReplayFast.packedGroup 6 0x214c35c484990a21ae2418c8490d7120be42786b89057213435c46639062198a40fc82f0cc51bbe41586628c2b207c30a400d8dde0032376c6ed00191bae375800ca3c30b3c1b38274a25b041402892aca22f065c98f422d80b608b2368c6b10da11d6e0d792e48eab1a643554739810648ea39bc08324691cce04192368e2701748f440a780fe029a2d5c67d0b5511be042846e8463016c118422f80b608ba119c05b046509d6041827484db020c136426f810609ba138c08304e11ab604191e084e7020c13944e78cfe139a206c05d081901c602b8070813f01fc04f40a580fe029209bc059026d16a633e85a88b6319f42d845ad8cfa16b22d7c67d0b5d13b633f84ec89d319fc27444e58cfe1392275c67f09d501b602b806c882319ec3564171810205c2207c05d081d0b8602e8410846b1a64925418b8776481209cc04323e102ce02291f68143016c11a406f85ae4baa034c0690142437489690092226014c159807903d24614824819701c604e47af827b02ee09843aa875b108a1fcc389870d016602440178031007601bc75a4139a25a1cdc9dc40a380b20b82050c06901421ccc0519005217e441c7a6807903420afc18e81e904ca1d6c3f9873903164cf49c040a3a30a028c9ba8ff88147028c9e282b500b207a488b8138814701e415a90b51cee40a479f831d01be05dc018827b01454ece0bc8e008e6701a43999005217e441c03c81a1063a0afc0f482650eb61fcc39c8135270340e498fc079020605d40aa413580b206b409a801301fe4c7a399c0a10e664d7e9e290b4a3131dd43b2c8290ec91cce05091890e664d7c9bac23d1c694d7e15a81e902061d340ba823d1c911cce15a8e771ff240a406f81a1063a0dfc0a481750e66074a9a6c34305494c7e075807f26ea1d328c4c069230b06b409d40a180d2028480290bf220e01e40d0831d057e07a4132875b0fe61ce439b8f4d03164cf481c81772309062e03c80ff2781028603480a123124c5a0c4c18b0d8a062298bc23f223d49fe26e8a32a3131e4c39b918923d708fc8085189856a07a47dd918582061d3288bc0ff0e9a3eee0ba81791e411e4e02c81ad27011e3e13d82791e5d1d3603d81a1063a4ecc0aa40a1856a42d47fc807b03420c74050902901c61cdc79f827b02ee098c3ad87f30e1a1ce43c7473380f61d2c3a38823108a1d64399935e8e6f010402c874c814301ec02c81ad026a008400980ff01423cfc06c827b006e05e4051d31704c5028607880a101e201ec0b981550e6e208c3ac80a304c501a63c9806921ba44b480491131f9a014c1598079033e07a47dd904901c64e447af827b02ee09843aa875b108a1fcc389870d01660244017803b00df460c02b806f23d611248c4849123093eee11b876ba71e4262170c04124fd01a60349005217e441c7dd81a1063a041415f81e9256d01a615a9391276a014c1708fff1f6e3d1406c823720ea010c9c7903306fe05dc3b58145223601e402b806900de03d422a844f2232445488b847d00761244964476b83424ca498f81d285c30ad403d81e905c23df477c81a1063a036413d82650eb61fcc38687390ed63e240bb878f8122000c0aa476ba71e08dc7cd42e183d201ec15a93c30f1e3c347f680d904f60dfc1308755108a1dac170478f860a06940f4807b056a0c741328755108a1e3c9a6837d06fe0c3c82053c3a78608dc8fd80431fe54f0e0d281e9056a0c7408292b6a76b0ad485a8ff91f523cfc03d81a127694f060bc8154a6530684029830526514ede1bf82e08f271e4c9e153b180fe03ac05040a384ee028a95bc07927811e4e3c993b1217e42d47fc8fa900f60c740d0810502b60c7403d82b50e6e208c3ac826504c607940f38277256e41a29d8d3b1276d4f2603c8173020605529dbd3b7057e01e40d093c9063a07a41328755108a1e3c9a693af06fa0c3a9e4d3c5220d4f1e15a82e08f271e4c9e1441380ba104a9e2c23d1d114f0e86e912d277308f475a47938f263fe49dbce35047a40123c9d3b900f206849db81a100f20afc3c991071f760c740f481052783056c9d9d31d04c91e4e15f93b306fa08f43c953bf836215929ded2170ac91e4e0d080791d12387418e934d020a1e4c0ad53b3a76608f47448e01063a09ec5db8b4127770cfc19b53b3857e068403c823d05ba3a2470e831d020a4eca9dcd3b91ff20c147be53b980f206849d893b7a17e42d47d48f3f056a4ed618e810504f64ece0ad8263263b4c7439b53b1860a3eec11e8e1ca75f448c11e8ea8a75b0c147e247c98f2a1f22398c8430e614eae080813d025d4ea601483f0a74f083c8ef53a583de4e8e16a92b2a74306b4068539f80560fc294dc0f325354b0621092c0a3c7020c8f1539d8d1e47929cdc2d10c754e6602b804300d94e5e25885dca72b03ac0f047178e2e02ca9c9c04123f54e4602080570e994e3e02191faa71b0e6c187538b808648929c4c04124494a9e02992a6a70f03ec25280d0a70b13248f2538381f64b1e25380d095b74b1c04a4ac5958a0d5456d5381826e004c93f4073808a01ca9bfc37f03a54df61fa85d28e231eb437d46e581661b94388537ba5561eba9bcc17303b14dde067837aa6eb05cc0505373875e4d5a9b8c39b03c14dbe3d787c1908a1f029b6c083058a03429b5c0f726c94da617680d0a6cf)) (q (ReplayFast.packedGroup 6 0x43caa02c17302ee40a407b8db8a8070af438a540185e24ffe06784c4a1c7165c73b90b521ba0aec9fd8f3f01aa4ffc9ab906900623fe49d886fb00ce1c14049809104ee4ec438e810324d2048c0f283cd0432012c87153ff9ff24fec0bc8f3ea7f7165c73b806901da4fec8a09068a7f7091c87a53f7801e4aba9e5c1bd06e14ec618e82bb0e621d4c98b800904c94dd60769141808e450298bc31d034205526dcc3930c2b06bc0ec45979ff201a48f593172052433c79f80d702ee065c07990b5276243741c782c905e24dd413b8f3f01ae42d46dc82d900724d5c04882bd0e161c3487b874b0c82074c87a90f323ce11fc2cb8614a7630aec9ab9375a71641a298bd0cf1e7e03cc85a839b271e41a40f3926921ba0b24964c75b23ff0bc41a38619055547ae9c48068a28b0d940685143859206f49c15141852e4b4289dc1bd2009448e9d881d285670ea41fd406980d20acc891513580960faa037c1b900b201ba887c1370052484a3a3c7070e8d0ace03482b3221d40e62588412a00b0b5c8ff4edd89620b823c7c7210e110ace0349007259207a41598edd04f609849a380d900f6014c034878f032e05dc9e592f7265a00bc01d8ea922be4a148b8849122ca11249474edd80d23b747ab431f876612c4909406980d24fec8f590bf220e4c5c8a28f4d217e0ae4802903902ee035c9ab9083008601e40298037063e052c8fc928f228603d422a844f228244d489d847d0922214218fd0bf0572065c0f48103263a0c7c1a5938127ed4d5e13e9356a62f4c5c8a2532d806203549965317872206bc07881e0a3d74fec9649375262e47aa9e9c2f706414c5e9e99316a7fb11f404953d3856607a411f93fd0006065c7b7827b02ee4f4c13053fd9ede4f2e071817704f64cb29bad2c905664fec03493cb1ffe3c347f6827b01b24dd49c7875b1fe605cc9ab53cb80d21e3c9e59032a5933fe496490b4a7f74e4476e90bf228b451474b53f9894a484a9fbc74503a61cae18187710f320e02115c72b04554fd609893f3a41e1bb29afc4a509893b769c88edd26bd4f960d7813a9dbb4e4476e93e4a7e34b6c4234edd847a08fc76e53ef8766484a9f6c3b307d54fae01583eca7d319ec36353e78d8619329f2d2c91ff14f8e26e8122a7bb065c9e9c7592562055a9e7d2e11c39354e9e983708f1f4b24034823f1aa6417411f823d046e07a43c753c38766104a3c7c2b10f1e3d5c13d80d9275f05e498ac03726594b3e98a80908f1f0ac43c78261268e1c3496780d91edd4b3e9e191fb271e1d6c01793dd1e5d1e3e13d878f271e38026a9c23d279e354c9c993ae9aa708f411b839101d606bc9c881d91aa64b3c72f53e184ca4f7e18d8370a7bb05cc048531d82aa4c7413253db808e4aba9ecd207043d4f5e377876ea7ab010c8fc53d385ae1b729e8c3a907f94f3e9c88e488c5318a476f53cd894a104a9e5c391061d4f1602092ae854f3c847dd82a6a78738049d982a7806e0242151c2a70d860a8a9e0c6db0ac94ee636d82d706f14eae90585a0a6a703ac96852c9a59240a49d59352a76b011c07792aea7574e449d553b186fa0dc29d5c0e31e7e09ec0bb8197020600dc04893878e0a4e063988156a6e703bc9685359887643d29abc03903ce4cb6048931504c14b2615892c91e7e09ec06c932d26a739dc12490f4a65b05e401b80910e0a1d4c13081e7271e41a298fc6b90f420e0a976c185030e1b1a972c3b9076e19e296ec1a30f7d4b260758db7272639dc121906925924b3e0c281870d8e0a8602382a0a593011c9d842a185424b4295fc495097d4ab6181830925431dec3b7526982f247c291dc849246f1fe42b7523581f21312911c7cf109148564159205a4824bca8a2c241228947de20a8530a3e3040c3a651e982e6077256dc1a32541215e03b8ada90a71ac4967485181ae4b223a6c2bb0e99097e03d825e909f01f49ab484d80fa4dca425c499257d211603b932c86eb1ac41ba48438aa6488a41dc199275520ce02e9386906306649ac471980ee1c62414c6b525b9209e35a92ec904b1ac4934481b88724852033c04f00cd181635986048c031acc30046038d66180a2ffc6b30bfd17f635985fc82ab01e40aa409580ee025204bc077012d098603d826082af01e40ab415b80f2056a1ffc05507fd0ff602a83fc812301dc048446980fa11a21fdc05507f5100e02a840288030154200415980f20562115c053045504ce028813282630144098412f80a204ba233c07d08cd024e03b809284cb01ec132446b80fa11aa366c6b10d990c8635a8320864f1ad419343258d6a0c92191c6b506451b3e35886ce8da71ac4369426380f6098a407c83b101d1f9e41d87e68f7320ec3dc477f90761dfa401c83b10051fee42588308f97212c3e5476190961d8239ec84b0e791bae41986ea8e4320cc39047bf90864d4a3d1c8430f7d1e863d187a08f1b1e8c3c647798f461de23b4c7a30ed11d0e3d187428ff31fec3fc47e98ff61fa23f0c7fb0fc11f3e3fd87ce8f7b1fec3de47418ff61d0240ac8291035204641488108f9b20a43e647bb90521eea402c82910091bbe42b86ee9027215c40a480b90ae202a3cac795104d1fce3ca88128fdb1e543f647d78f2a1f5a3d5c7950f5518563f9861490471fcc41247f190461fc23a5c8230e951e9e42287a68d73) (q (ReplayFast.packedGroup 6 0x1a405193590f264e24808c1030e9a3d7c06b90489fa745440f490128f27095c0f4806904fe034c05680a326b21e4c05690f327264e3c7e99099047646327e9c1e9254e1d6a051c0a31f764e242cb40a382e605e48088fd31eae028c7544fd383d23f4c879501183d2403c87993931ebe404477c50f383d23ad470e9011863a4ca497d82649fa73d5c962827704c21d5c8a890f31f89185631a86dc85370b2407b839305e109fe13f8257053612ee120911e853701a413f8e8904ae0a6c25cc23b223d0a6e9c5907484ff095c034829b0972404413f819f032a04ec7e9427f857207a40299141048245dc1a582d90c2a02e48dc8f6f26ca00c40bb84bb265a019c13f86fb0e021d4c3a5826503a64de635a91e6a3730e3c164807b27bd12ee30a80fb097646e29b2c0f720b918561c782c905e209dc7b7932d02e618540bb905c8c2b0e3c30a531781720dc28a0c0ed059208e498b838f2282424298bc24121474c4c85144b9853612e412b9011848240423b5c0ed0ed54c561ca86c68ed708e48a08ff289730a6c12b8069097203b407b876b048246328fdc031085e11f48f5c067201b4cac049476ba3e60ae40f4831d04ca1d649588fbb02b112e614d8257048246340348257053608e412084b9057207a418e82650eb24ac48068fbb0ed5403612b82b903d20c7413287570e524ca43ac92b100d20a6c11c8241097240327e9c2411fa540363ad9013201a403a809d2691ead403e0d693648eb749a477c44b989720ae40f4831d04ca1d5c3ac872925624ca47e9875b0ed605cc966817520351d6e3ad900d82e61dae08193168eb706b49669365212112e68a090988537095c034829b097238d4079875b22ea3df23adc0f305921d6c3b548d188fa12fa3b5c0f300ae0b2415c81e900f6014c3b582f104ee09849659335091a47ac806900f037a2342806c4a10926404c320900c91a33fb4068807f1e1a06240bd88d0a3d703cc02b82c9035e47aa3adc1991fda0e4c803875b23f64b2404e82f0a3d7034400891fa8ed70e3c80344b9857207a425c80b901e603b407b8e011c9205dc0cb876b224738747549411063647aa3b5c19705920ae40f48105263a0c6c1b8838f1d5112e625c93cf1d52041416482b903d20e3c8918e01262a39240bb876aa62b0e3c0d792a5a6f24e82891c38f020a0b2415c81e922463924952876ba7ba1daa952c38f0b2e448e0cf82c9057207a403d8053274205cc891938726691dae3b582f0a24706bc03f82c9091a4fdc06844b98972448c8bad2e722cb004c8fc5123a75e0ae40f49315280e4d5c89181bd1f8a424409c904122ca45cc2b49174a2cb0ae403d844f22ea459424e8adaa2474ebc0f482b927c24c54a03935700ae4a947e2801100460b2415c81e9020a4c7418d90912082086413b82610eb21d2c89152a5a7c20b2415c81e900f6014c068848d266a4b2c132831b2549501e0bb9040a62b021c164838f05e23eec13b9314a75f0e4c16482b903d20bc413b93aea5930e4c164938f259112e615c81e90972501c9c48f21032e3eec081931d06363d5ca08c1b905920e3c1b85407857207a49f093911df23d5c164838f05e209dc1308fbb28094a9615c807b00a6410406892a506e150163ac92b127f704140ab53e1832e067c7c444b9897247ec00992e6a7bf4bdc9a393e0897312e40b993a127634e4c77c53a1835e0e4c16482b903d2067c08293df263912e60d782c90eb63f1415c81e900a6067c25c8f56a70f0bc4965876b84ee098225cc05700f601fc96280d104ee1234971429b84ae0ae40f4807b00a601a414d80f301da03dc07d8e351d6a392470091f31dae0c740bb931d04ca4ec400192cb0e0a12e499a429b84ae01a414d8e350ed63b7e11d90108ed74e2c7f9429b84ae0ae40f4806905361dac8f993a1270e0ae49ab8edf271642629d0c0871f751dae0f481790ed649a475a520385960bc23b5c2b926ae1dac76fc1e924d10a6e12b82b903d20a6c90191f31dbe4e1e75a831d23d709943ac92b102b13b7e12b81e923d63b7a901c29b04ae07a49019359a3e23ad2901c29b04ae07a49c98edfa3e23d7a171d15103d247c214dc06904ae0ae40f4807b00a60a6c17191f324063ad4700831d00fe09943ab92cb0e524cd4994848d1c3a016406881bb1db6124c2508ed70c823b7a901cfbb02e64f12171c29b02e6095c15c81e900f6014c1718eb51c020c740d0807f04ca1d5c9658729266a4ca42468e1d21c701649d042e384ae0ae40f4807b00a601a402b93931ebe0c740d082650eae4b2c39493352652123477c81ad2406034443d8399066d0a6e0b9806905c64d6475a8e01063a438c14d8337149d4d667dd817305ca4b128f9c1a1032e4122879c7292651438e0b992c50b2f05d472442e380d247cc171839b1eae4b14754425780d23fe485a85971cee4fec79f90e3280a504481490f3057a43dc0cb80d50062501c37d86fd0e621c1c048825702b143ce0348ff90b2e39dc9fd8f3f21c650448148197280a0354018804f00f24e1c07d90f326b2019c37d86fd0f7e1c1c25cc4b901254e1e85a80691ff2165c73b93fb1e7e438ca0890292826065ca0282c901aa00c41788277265a02440049386a8270e3c867541180d2438ca07c0f7281b0e4ca05c1af03c1502632186c6a80f019c32090f50876) (ReplayFast.packedGroup 6 0x180a410c2cf065e4ba23c9c07d09361efa3acc07f01d603423abc01304311d361d9844724251d1e0e987470121165e02492ae8977165c0cf84ba8b2f165c7bd81a72015165e0d281a103523dfa25dc1a303423f3a25cc7070f5d0a9e0d880f9258d09fe02884fb109648440994257806e014406b81d910761c9438241d982f602420e6c67d043904d601a841d07fa043e3888066815302a489e8433226502a620e84272271028e0d9810702e101a60b8810f0a890036034800d014642d405484bb1d1102be02492d081533ffc25c9033271641d4079805700f2014c94d91f900e23d140a5813d007a004c022911b1f6e4b9c9a0911508ae113c8898ed922320afc23e885081470034034825703b2034c05180dd01aa02a4790904103d23fb43ac80af20924b9ca0880130212486c19c8341013d02be08181170e9902a60549007026a02a61cd8dc1027e20847be40a383b201a405180a91c6a3fb402b80d725363c32054c0a303b2095c0068069015e0ae40f480530b2e07340548457054d02a6069806d008202a20e6d2852716015c069807b25363eec0c491f92022040c01782c9071e0bc413b864304c216c43ab8b2d161e2bc437583cb039a414a057c0a303b201a40578e012712039476b40a38146401c05181d901a6095c00680690f26392413f81ad1ed23e6c7544e49a81a3aa403580411fa51e4e0ec80a31f12028c9c88ea88147095c3c980a31c691e4e034839b03b2034c4108fc503b2034c12b81e9001a01a41cd8e490f2607840ee81af02e64d6476fc45700e1392670e8e4927264b249348fcc8f2704147f98edf0e9a3fe496487929dbf05cc76f4ff98282462a7f9d3930f253f160ec80691f8a06fc07280af27123b5a7e2c1d900d238040ec825700d23f1475493911f113f1605580d30736040c7e280cb035e3fcc9c5939323fe3b7a7f9c2b903d23ad418e92b69f8b0e6c06981e09f5318fc3634f89a2e2036c7ab4e49a7623872700ce49271202ba13fd17302823f120ecc00d04fe076470081491fd938060ec827f04ae003470080689df3129c2b24ed99db2124c24e91a29db346dc24891a48b97172c2e786789c0307a415c8e01061e3b62700ced9071e380276cc149208138068f98e01063a040c95b4e01829241223acc13f02923e220ecc27f001a01a40ec80f7027e38020ecc06904fe095c0ec800c86bf163c33c426581ee07820ecc0f71db204d61af81ad1ed23b641af81ad01ee0ae40f49151063a06841328759256207640f4813520253b6607b8dc18736502c1cd80f703c207a40d68103027e3f348f4874c86bf04fc7e2413583d20ae418e82650eb21e440d0837d06be04d49d642e38d8619120ecd3c903b109fe12b82b903d2003403482e304fe165c71a4db98aa61b1a2cbce49032e165c09e912326b10a9e820814b22e509fe034800d04ae0ae413f938b1fda3fcc9c48f0d02f64d5a13fd38b057207a413f93911f76370213fd38b01e6015c94d91f91f7600bc8f8827f05920e3c8ba82f104ee09849a3870d054e024409e8ef885c7095c03480f703d20b8c71a8db902e650349ac4db99dbe3aa23c9c1411db10b8e15c938b05c63fcc3c9817326ae4e4c78647939dbe401a171d38b01ee0ae40f48db902e61e4ca0682e28f2703dc9c992c90f2536e607b8edf1b713e6e9c88fd29b833d5c9ab90909b734e446dc8fd28f2747c413fcf5f26ae426212bc00d04ae39dc13f814920511dae1df83bd0cf109fe867938d00d1095e034800d271641a40f380f31ff2040c12b9029027a05d47d4874d22ea437212bc069271641a47fc81e701e64e4c79f926921ba4b24867400d80d2095c13f80d3001a1dac74480dd01aa40cc7a28dc104721e4c83a476b801a09fc034876b2066035c9c48f448ed7095c00684b9a71e12e483a475b830e4aba006c27f04ae01a400680d50eb61dac7864e019efa401c0d693708eb709fc00680d501ba02b4069825700d2380479081030eb650347af4f69872607823adc1e9063a1d3413281730eae1ca4994875b201e404a76fc39b03b9380613f800d01ba095c0348e010472090476f937520353b7e16483932145380613f800d01ba095c0f480ab015a01a47009049063a040c98e8173259a08e480d4e01801a095c0f4827f015602b40698069047238048a89091063a040c9668173263938060818e0126ea4262700c1e9063a09943ab872926521d340b992cd201e3e6a1ccc3990d8d20860d681e08f274b34023809725d918a6252840c801b09fc12b8069001a38d49c48f0d01ae3fb4051d38f1dbe3fca006c27f04ae01a400680a2812f0a74968400d8c5200349d98e0101ae39249d093ce801b003404b80a8815f02bc06b80e51ed102be79080db20b502a67ab80d72081025e069940c801b0b240f480af015a034c029838f22ea4b241788fbb04ee040c13087570eba4d1c39087290f2a003406b80e51df23da489686410452189c7b8400d8e1a02a479080db006e025c82d8123001a0f2494290528c53034c9c887930b2e3aa406980ad015602a43c98e4901ca3b5c08181e9263a0c6c1648053071e4b849898e1d1cbe00f41b88373019a06f43648edb0c521ca43758131074e13c427d8ed91d96112c9094629815e02b441086410c511e4e0d7839327ca4a9470e40a384ae07a413f80ad01a6)))) (q (q (ReplayFast.packedGroup 6 0x189aa3fc67928fb12bca3dc3c308dd51e641788150bf951de409876ea8eb51d4505811b162d51d608b811f150d51ce434811f110d51c608b811b117951be41b88010b3951b634b924aa8d70cf436354698c5e519e34d86dca8cb184c24153cd88ba4f3423054638afe1672a30c1af2571136e32e84db0b41517e36186c1031951762c285a8a8b717842be860f0b3a120ca2cc7cf100d47a62d585a9009647a2a2bc613011e515641787cd0915514e1ee83e500594ea600993a8a8a30d541c1544f8092029aa26ce6f21961074866544ba162433c2fd90d8a89308a486b5447905651169208302a8871acc4a747818d361e02a20c697082150fe34c8410a87b0ebc373543b818250e601192b2a86f104406180bf010a020433786970aca1532a1ad2c90ae550ce3bc9432903f207c3f084dea8670844979499b8c26266a481c60b12054fc630e86de9e2f01fc0088083004608741554eef9e2e4fc418e8eeea863167ca17c8050ee950761a1807f01060baca0e437586ba0dd2777c07f01023bbc9f8542d8ee24bcaa0cc57f0b3d3c5ea0c8179283201fc04181751e2d266e306899aa84b5094a14c34500fe0204a14542b8c261ae2a14c5510321509643688c1810a0204445c54f284921b64368117023e222a436c86d0236230292ac69524a9509e03f808103115096266854aa843004401182189ddf50841828f7902f63bbaa11c0bf004204daa10c07f01023f840bd8f00a83f0734155541d8c320aa2a0dc8150f11506603f808301023c0c0bd8fe2a82f0aaca0ac011004608727fccff90bfd502ea0586a2a8271ad43fd53e38d6a4f8a9f8c07f01023c6e78d93f0a81b1a24a064f1b82ea05e478d54118f0a1df2924d24910b54fc69f88fe6a81b0c2c352940b8dee2102995c03100ce4cac38c54078d120bec1a69262a34b469426f53f78d8a0e929f8c17b1e0d4a7e9a4929f025d4f9616393dca5071ac4306861f25054f8e3068259108e4b6c19053e183fa07fc33c53df8fea15ca9eec1ef045d4f3e9b98347255d4dbe24b83af08064dbc23553c981ee0e6c17853b180fa12643df53af8492435a9d6c0ed051e4b429d0c0f7272706bc068538d81ee4e260d880d0a70f12cc1705369858a09ba9b2c2c5051a4d660f8826ca6af00dc7ad485590aa20d29aac57f0b414cb695c80d101020ce2994d3092399043e08783faa64f4ac4385809282ab067c0828154a63b0b241b852fd85920bc297dd355097d4b263fc8848a58f00fc9f152b981060b3c068471f88661374033871f02454ade30c92d0a54f061c0ef52a580a24ae294dc04b005949a60f3827d264d3b6615881e704f20982754c49f0b6e0ff26e0c1b3020e04da4f4c1b5065e0b3c1b84733865e1cca4f1c29d13bb03b496849cfa4821e6a4b5c35d239a475c92d494786963aa248fc1bf0ae523ee2be859e9193202c3ff48938ff2217223dc8fb0e8201dc23d88c900f2224c0be48fb9db2247c4f486b1109111ee47d855108f523ee03c807d00ee01ec3618347068223ec4a382f7064e1e243b2881512d60a241018211139e16ac4ee857b0c0511ee23d89e30cf63704363522f900620628ffc741135d47ce30b864ca3e3185c36343f38cf60d1c30c86c687d30fa400b83f2a3d30ed41f551b9a49619b42d551b785ea1de418151a58fc221228d1c2f506aa463697e83809383153c26684e688f711ec41b89c088f711ec4e7881713ba462e3048f68a2e71f6c400859d0cba137a7e6c4cd09d526561a9832488f7270441b88170f9645cc4ca8fcd078e185c03e8077090e16a42bd847aa2e745cc4ca517582ce06428b9c9c1106e1f2c03e80771f9a12228a0c203060544f63068601908e204c30049c1923e27a434189c10d4944e628a86a4a2670bd41aa830aa24720bc40a8602876f19cc2d585a900960edc1f5511b90261d7a88ac07900f63dfa889c551213143ce3a08848a16b1fd42b750a3878e139284cc1670a8d416e1f0922e88f701f403d847b0c062772829c6830d4941262c485870059270628589c0a08313342a2502985ca4da280dc33f0d8d404e2378548a02318dc068500fa6220e0a805c7690511401e2838f209ff320544174893838e224a48fced9123d3f3630589dc9f370d2c1c14ed993ba182c4ca473ba5b61cea4b5c6131329247e4ee86b3123e01f403d8ed927e21ae442387431026180430e86df1f3625ac2a88fcc9db327743598dc1123e01e403e807b0d72211c3a1878d102618043018f690c3a197c4e786df064e19f47cd89470d8e3b644b54ff38e7e1d0c41c8fd38d72193c3524fcf84120a227e6c9af11913eee35a807900f63eea7e2c6b51f77211c17b92db064d3ede98486a09f3701e403d834b064a0d9c4a34f8985d619227bfc2f7064d37063038dc11026277435988469efb07c41374f6980fa01ec41d4f21a6121a9248fc91f0c0e270434b89e30a161a043528837102e370276bc6d9066926be03c80771c91247e4e0869713c6142c48f866500f201dc03d89af12d6473441b873d0f0a471c4a38ed90d8e154476b4ed980f201dc1a08ed7919239260e5817c935f270434b89e30a161a043328671123e39244a3833d244e1b1c0b3854f1192047c4d74e4980f201ec17d8e49064d3aa60df839e9c931e1c700c8390d49370603e807b0c2e273c4ee883b8afe) (q (ReplayFast.packedGroup 6 0x52ce02b800f003a0e6c71d82190aa252ca97fc00f00b2015c00e8e131c1a51c41ca839b0432154497f524580b2015c74f8e249f7f0164120823d1d3e3efc1cd81491f213a7e74f805b00ae04fc73f4e9f801e015c00e92452952087409f8e9ea48b532c09591bf823624528dad02d0a061044340869921de52fc8da89931f2716ec8bf4993923a26b44df84c9025649124c1d02d070e260c7c980591f56108c02b84211c4a016c73f86a9001e00744c994a9043a3a7e73382371d3e04f41cd8e509327015c7d5842100b6108c73f84bd132608a41fc89189f57017402d805700ca39d4769823b047e397498d8e949f270e1c02b841121de52fc21184211dd5260e489805900ae3eac02d89831f463ec47078249048e3e8498d8f929f3f186c363498380b2015c007801d0452261434c94a9130608741078f9f04823832816c387096e017402c8057237e40b422f924b1102244c877897f02563f62816d1bf070e40b402e80571dca108c8d7472b85ea1caaa6cc4f31f2504d61d48134a37f0e1c25b805d00ae117c8df5067a0ce090c85e54d7841e26f29ebd3d70605535611b82391d35534ea178302a9a34ee42ed54cd9f3a398c0a1901ca9930504709502da1de492a2bbcfad028640b21c3c57721de0e1c92551bfa37e143428f897ea37f2204284888ca36726b41148914a1df032406294c88aef0e1c02d94cd1da215dc87e8241237d3ebe3d383d48aef016c02c90ef1f5e0e1ca6682350a1a15dc43950efa99a13cc1c38ed100b60174877824123653b4602e805900ae3b9471184f31da1533e06280b700ae073c0f08e4ea99b0e1ca66805900b6015c87e8e7d1f5e051c44654cda4961a64a65c9bf04522462a64c6970ac9051675681451c295316a6194c500b2015ca63c13d1c29531602c94c300ae3902a61c149027e3e12a60c13d1c3d52f60a19044a383031405b8f8f83c20d140ed4387a97a0e1c06480c5016e15948da91c129863e3c0f0839b2982015c775823f1d39530e06280c90aca016402b8149027a388aa60d1b500b204fc1208fdc9f1f016402b8e4f027e3e3a8e0d4bd018a0e1c064856500ae0164757813f1f9146d602d805900ae39f409f8faea20b46d488190ef0b6e44128dad1c1236616e48da51c18b7616fc8e054bf80ba45aaa5ec3870a06032406288a1297a21cca5f84110ce21594a60834b228e2092a60c0c5016e455c1ae8877067a0cd41cf816703b552fe43983871142032406380c510fa0de41aa856522ad52f61c388a10d52140c439868f297a451c36654bd80ba016c30e85db1122187c44b54bb86aa2094a5ac381294b1e8442f5237846e3a7a8a3d23710b943062a88167031941ae0e7890e9d3322040e7895892d349043fb4571839e25821c3d4410a0615c41c38697019202dc4b484c51d313eae095897e9d33016c02b800f003a41ac10e821929523eac7718e79047e0bac74c4fab80b601640328913130a08a487d8fab0492050c860839b296925a634b805b001e00744408873294641ac4b4821d204652a487d8577845222421c3c6970cf6032405b83870aee073c0e58869098a220406380b700ba016c00f800f20d625a481190fb235a08f420e9147233e0bc414a829921d71b1c2a983eaa047017402d8429048243aa4b4c05d00b6015c7668ee31cf216ec2f688912952223a2bbc0c9016e256443e8065098a017402d80571d9a3b8c2bb8e7892cb08fc72b4387818a02dc0f0869700ba016c02b838712b221f40328e471c7a39442bbc5bb0bda25a4a548964870f52d42bb87fd0f42016c02b94a51ca240bc811823d070d529602d8057294a38f411f83871c7d5296124886f070f0e1c320834b24a115c6a2085030a4e52942288570a94338f411f8e3ea047016c02b903b1ca121be1208249204515c6a52867b018a02dc18794a110de15c41b3833d0742076c19e80b7001e15440b3946b256e0642437c1bf10de26a61b38939867a0e82437c86f0ade1fd43b889a9023624e24d4d2f310ed21be101886f023626a2a57d47128e524e60df8887134e245449c81c70d2a04ac17d92f3117a1dbc1a2877b06160d2ca5083a08ae352dc2b889a925e61ddc3fc85769353080c104820f11de52bc4d445718ae252da437c209041e21bca57888ea96f24e408d88768ae31ad408d85710fea52dca1a54b98aa21b1aa5bc7710c0e4bcc101820f0b62223aa5ac05b00ae392c815824120bd491627f924509bd529683594a50c2e193498dc00f003a4c6c187506b80b6015ca5a94b71cc341ac1208e60a96f016c02b823b048e39e2a5ac05b00ae3b8c87d8239214d52ce14c9218a96308f411c907ea95f186c2d854ad80ba016c31785daa95708e477154a980ba016ca53c5850bb15296007801d0439528e06480b709895286320949fa4a21a5c1c78410a83f1afca0f549da3f2005495940058e021ecc21183fb000a019a931c19f0342498a100c6730cee0802a4dc33f066952660d98136a92f0ea420c83faa92b142c590479580821e5294bc045252d524e00b801f004a00ac26784e8a923123c238948f88ce0f543d487c2a91b12cc206503ba07608f4817548b817a02ec36d863aa91307ec959548788d2189c41187c68267067c0828132a90b0e441cb8332a9070f0c33c5481821604da3cac0e900d91d76130875d0f2a) (ReplayFast.packedGroup 6 0x2644360860700fa01dc30c861711ea3da440c881d10721f3c24483c707a60f3c47888e7099a1394438852711e6474c48255298c322402a93c6b90e8605f2a92c50509bd548e3388332aa430844144551f82ce52a288dc1ef2565266641787cd090d264630b89910c32181c03b807b11d608444cc828922363da2a8ec66f2495082e2f1820b0c2223ea3a7c2c70465093612688fb10021d3aa8dc02700260872a8cc33506760cfc39c551783de08c2a84c6750bb10ffe1d483fea9ff03bc05254f787a64d52a6ec42329f94876a6e921c90375374771881b1dcd53b666094e5823e2bf2a6ed4e529b9401602b80e92009537e22b8794a78b03a49e254b3956a2aec1e98ab6a95313342a3528d8d064a3436654a3875611c4233546f86f60de419e83388e6f07dc39b5067a0ce08f4a8453718412083c55d52ff8c320bc28fbc5050a16323a7ebc071251e02f400b92128b3b183c2ce4fd18d0a15f4a3786a29f57145428589a693070bd48f2452f8c1e477a1c3c05900ae0e1c7d58415019202dc2978983098a387a4c1c38725fd14be02c8423085253b47eb4387870e04fc8fb4387870e3eac20a8057294653fa1c3c983082a4dc41c38fab019202dc02b94f723ee04fc2978fd1098a392a7e8c4e3082a3f42297c01f001e0fbca5994a90d5214baa59c05b00ae537ca5985bb294639e2a6fc05729463b8a8fbcfab29be47daa8ac38f0c9947de8fb9370a9ef4dc420a8531027a3eaca6fd4f7060d491636691d70d49260e4c18fab26e2537c2718415248a3f468e08fd0a48b108c92252c9a59215e2a89c2190b5d54460bd874781ae1d1a79fc07700fa3cfaa87c7db09bd542e183889ca9cf0e242bc87f90f3d4dc67d584152946539a1c3d37100ae53b41c38eaaa6e33eac2148423082a032405b84c522f1408e0d384fb02613eae7d5805d2046105406480b722da10ec2629166a04710547d5950b29464dc402e805b204643c411e913ea04710ec81154fda9fa10bc21a91acaa173eaca85805b00ba409ca86c24120b1542e4c194ed1f56017481191acaa1308e484049838ad6260aa83c17b01ae024aa82c9c107d5540e39087348f1f00dc06b878eaa0319cc2754fbf8c82176a7d5c05700ba3a9c02b805d082a528c7668fab1f7d53fea688ec9082e3b8aa68c42129a102561408094a9fb465c21d919aa9f7185ca2e54f9907a1a9aa7bc4fb11190b061608856a9eb05fc95754f384b2471aa78c6870d4953be21284311d7d53b620a94a2a9cf017402b94e5243a539c20f8ee2a9d753ac8cc843d233553ae2198435236153a620e8429084e4682a73c05d00ae48747735371818a02dc9b845a3a85e168aa72c4270852108c8de54e390aa4c02a70ced308323b22a6fc415003e003c1f554dda9ba10e421d91b0a9bb46ac21e91ac83d707b40f586eea9a3106c76154cf8afe18242cf54c58b0a16aa91bd2371cfd234e46981cb12e1214603c8850a97f1e4c37d54ad8afa16722edc5db0cda175a98dc42722d93fae20e91608f1f05ec3c74fd1803e003c8f883ec9e3f3f447f581791e3d3f460bd81751e15260e4c1843b08723f4420a830700ba14c48d851f18cfa47c2816c6830d99260e18389830a3a14244e3498380ba3f4402b89831d9d3f4618380570842108c20f91f71dcd3a6634d94ac9c9f032400f846e9c870ebc2334e29906e37ce3b883029327083c9794985930a37cc0bc8e28930b05ec0ba8df0930710541838530912f031405b81e102511e3e049878f024515c674f8ea6870f017402b8ea708423ac2183c983060e04fc18380c5112e02dc4c181e100b601640a48f9104823e02183cfd1018a225c05b898303c240b4063805b00b2015c1838e251c1e382c74c8527047e08eca388e131c1a154417882952626064a183cfd1018a225c05b898303c240b42818387096e017402d8057130a04ac4bf89610ae2149c22d94cf1ca238f472383c721de16ec18283071326534472149859fa2031444b80b71306078481680c900ae4c6c72790ef0aca015c728805d1c8e016c71e85bb295a261429394b3823626b298dc89720d6260a7e8c0c5112e02dc4c181e1070e3f44922857125fe04ac83552ff80ba016402b8e250842386a7e8c05d00b210ec2118fd102864162922c05d00ae39442108e46a1830824306944693070e1c7df902d112e140c1c384b70cf6017402b887d1102149c22d888d110e0f1c26484df0fb61fd42b981cb130621a27c9c3412181260e02e8057096e116c25b80c7016e007c00783f10c2e193417883472971225e8168503070e12dc02e8057003e003c4c18f9310e60bd492288810a4e116c4468887078e132434a84df0fb20fc430b864d263616ac44b857b0d661bba922c9831f7e0e1a7c9c98308221a648778891297e016c7c990d4a36b185c2d4515d86860bac1d24fbf897a2212094c0592989049e09481270dcd3a7e211842f22b9260e8168387096e19ec02e805b00b2015c4c1852708b60f1c8da86a91f7e491497f82491d3e3ec297fc05b00b204fc7d0814907363e02922c05b00ae003c02c801d1cfe383c09e94711c7a0d142a8839b0d8e39b41228e530b4e08727dfd02d1306149c02e8057070e12dc22d83c7236a1aa433d8fbf248a08fc11d92ff00ae003c00e813d28e252cc72b8219043a1544a6dc61b2431))) (q (ReplayFast.packedGroup 6 0x2c3c26486b12b654f7e12995a9193e34ac6a28b2d0992072c2ac95ab27bd56a6ad4811f15d956a6129811f2b522c84598855910b240cc568513984a654f4231913929ba56dc28a95b9823e2ce2adbd4dd023e2ce45928b3b161e1a1c35895b0a27354f423191392b6b047c596513984a6047c585860b227156ce1e9860f234956c63078f20ab5f1564a1a55ad877612ac23755ab8fb6137c08f95a9165a0f4c58755a9902e1acc41d87fb0c162c2aad3c459008a117aa9ec55102ce54f2a91d5230dc1569610795a38d6656862bf86092b3f482c2cf559d85ea38a2a3cc6b30afe1824a3c473b8e764452acdc67f203554b6a968aecab3314742908a6cab2f03341bc55958396283aac9c57324621a82ac8c1c52b1138063418e00ab1f0d0c9f450a38a06428aac6c34d201d261e1c38986ab170e1c4ac558986aa403aac3d54b05595616343945a86ef0b3c0da8376ab071944ab6558186960c22abfd3310d4955f62858d0c9077182441d557b8a0a34b26cec3191b3955e63308302aaef1a3c1aa86cea41348249e955758fc2201aab9c3c32ae30ed42d441ff83fe07c42d5435786ae215aab7d2590d9d55b628a8f20aa7f0d2ca9f86a4aad738a435355378d6254daab4c5071649559e41b86a2a2731acca6e87fb22462cbc41b86512271559641b86a6aac7047c59955618b0a44a2aafd2b30bb544a634c85d2a24b1dbc1815037a24a40dc2b59128aabb08a4186555b823e046c50955078a2e541aaacc5812245487634b86149037487440d5557aa62137aaaad5470c29280608f811b1401554e025821caaa31b84338949aa74f17ac9d3554f87124c44351554d991a5374644554b802e0872aa4c6e12a8f19943635545895e1922aa1c2e905593dfe7bf920925e5215642a86a4aa83160430f8604aa7f4c4492e553d8a8e19a480d553b963632346918d1124ba1a1c2858e010f35403e80791ccaa7306ac06855378ff620dc98055358b764a32891c6b3224554ce289851519b154c6289851519c554be3ed881709be1974301552d838e2972a95c2d10c8d54a60fb82cd04e9549e22585daaa3f1a5c37055198a2614542828cd0aa0f144c2828a6aa9ef142c54254eb8356077aa74d3210d9d537635986090afe448aa68c6b129471a0c790549da6121a9aa48c1cb2a4d18063598600a90f0c446e8545b8a163c82a24c1cb2591510e24d948692d71a3c4b54fd18bbe3f42a0fc6bb283d00160708004a7fb03c4038503b87565242437c86f20754f3e2f39448a7730f3ca2d427f834e09fa9d0c6752a314d5630494f6a00b12dca6e409580fe401201cc03901294ade163949ca54f10a4a685271a9d253aa913c1a302b547ee07792b6a23b036c9fe511983624a9a883c2c92741076601b81d8a17f036c8fd425f8576097a427c49b109d213624b884c909701544254845806221127b8c5511ee142662a7951ea0f707e41185077891e528a83ac0372a0d41a63049354a0670d544125017837a4ee2805c0ef279d3fee0d89270812f03bc04b475b81d61d6a38cc0d50e313fc619e92269207184c4814f2f8d6a510a356c2cd0d593ca614985dc93a718642ee89d3017a3da405249d38c3217742378f69002e029a2eec81d13324b422ebc5d70bba01dc03e86190c2e274c10d8f2e93a7185c30c89d29e1711bc2668e97876a13aa72fc46f00560f0484c82728bbb17742eb807700f6186430b821b13a63ca24ccc015002e23c613780cf08dd177630c87370bba266406782d108de0eec47849998e6e09bc015846f095e12ac478c6b30c0e01f403d85db11e211ea4c8c6c10dba1b8c337832f0a8d175e2eb8f0b132203bc07580ed0c3201f403d899901761cdc13781f11d2d266688e91190ad640ca4c8c5dd0c3226443038617014a1acc03c807d00ee01ec72f911d1ffe05fc819856b1331397e96880470082005439b826f058a274c03e90831cbe08f48344f7182ce1522785c5d71ee202f4077846f0056005c30c881d014e185c10f8f0a9ee3186405292d1002a005c023846f019e128c1378f0a9ed31b0c3608f4d82ce3cfe2a3867706713c2e03c807b0c2e274c7f8907b20ee05fc2b5901693a7083c10488f48bbb2644360860700fa01dc03d85dc903b02ec05e826f0ecf00ac23745d793221b04303807d00ee01ec2eb85ddaa52185c4e9821105121d9c3e78489078e0f4c7e689b08baf181c03b807b0d6617742eb8f0b04061ae4805881c9e1701f403d80771e8a41d478589e3223e01041238e889e1701ec03e907500ee3d1430c91071e7e03a47854f3f80ee01ec03e8f4525a20104785c2431d11175e2ee861900fa01dc39b85d7017609bc0f88e9701da3dbc79f823b1e5d3a5e03e80771e9a03a474b45d78c321cdc2ee86171e16175c10d8f688baf01e403b807d1e1a06dc39b8f3f0c7e0b147b78f7104de16e400e81ff08f64db425885d69ed301dc03e8f4d9e5e3cfc11b8f4c9e2312d416880d09e171cdc96880150082011c13782c51d2f01f47858e971cbe08f48414e97846e08e474b4f0ba0d242fc1218e768bbb185c30c86c300f201dc03d84ad08de00ac00b83c30776150410f85dd1e063fc496889e301d23fec1218e2c91e3160489145dd80f201dc39b827304de02ec16782d125a20cd47888f0b1e0219c42df85dd08f5239e258874c903b) (q (ReplayFast.packedGroup 6 0x12140e1873704a656b42318cfd174a2cec55f8b0f165a1ac410883d30d7221243b487cf050e120ca89c2d92a994d762a8816728d619a42a34cfd84a6118c67e855119ea1acca6e9305aada2cc267ed46b0cd21994333854702ce537467a8b0b2ab218049828b2a974b2e94308860f170d2e965d2861319f948be306860b170547de1a09174a22319bc2a3483b8c1615fc1e9883b042248bc2d04999824a20744cc846f00562ca613782c52a55266606788f185e24d72466c6b1011e476c1444485804e00a447841c39332070c015838587860ed4a8941c388de07fc9064125867e0214a9e81252222070c9f4853d066e0ce433a82fd070a121490e846f003e40a40688b2905511216888954506f10e1605c80cd08de005c1da92af055616a410e41c383860cfca9e8125070a51a4a919549069654ec35984852ae22c72242c6b3119a12145838b190c161a14ac348cd8d6631e4645860b0d0a47dc79044858d6623345f481cb090a403a8d1c1cb263d0e160e1833f2a7a0494aa291a31a4a348c58d8c8d0d0656e43528385108156e62858d10a34754f40e186b323462c1c58f8b1d0c161a0cac3cf210a162c528d1c6b32a7a070c19f81252a8a468cab8ccf1119a323a8d1c6b3234631e430587fb106e324434186a523ef47dc6435557a3ce1874aa8c2d90c8d468e35991a3119b182c35c83858ef21e8419f81cb070a0e2417982d9119a0c0a8d1ccf317d2072cac484858a1633a20e1c33f2a7a04940e195232a920d2c242811f16722bc456a8515239a0bd441b88410ee21e841818381040617e616c82a4890b0cfca9e81c32a9251a4359811f090a2bcc5778ac70a2a160434282f50d4a20dc41684c915d5121619f81252a7a070ca91811f069651a423185f90d6633d435c882f0ff61e843bc86f7100a20dc8d18b2f16222cd456b857f07a651e42ce869305ea12128d1c38105b20a941018515239517e633e901b0a7a0ce433886750c2a55c423741c3867e54f409295450386047c59c8b3b15e2145434186a5106e20d442087710ef61e848d18ad483870cfc092953d2a8a047c0e18af515e61a0c28a86a5106a2b1c18882f50bf22baa888c0bb019e0b9423782a9002e4aba2fcd1d50d061acc26485590dde40b42fc9110aa8b0bac15282a9008e4abc594c0ef0c99070e35981c316222cf430586b90f421de437b91a315ad074611b838083871acc28a81c31e421a0c3438b28838714543058b1311761a0c352883523aa2b2c17a83552b1255dca0686d1038607440e786250c46045495243858e861e840e5833f24360ccc0a9834b1c920e1404382d905514f3e305860919fd450630e9256a2731ae442487fb1e421de43f088370ca61a0c35391cb09be16645984cf58c16182458548cd84060a92302c61f28f10496129953d067e118c67a867d2a8a51a489c9549203614ec29e955106960494a9d88cd22821814aab5141960e556458c48cd9916556463c4605a4ba1acc3cc879b102e1fec41c877f0c1633b45f485810d0a0bd430286a3090b16e41844125a79e56e49e7955106560d2ca34826b067e118c08f88cd161e2ccc5788ad50a2a1a1417a86a5281a20dc42081250ee21f2c3ed87a107020b64088914109094f3ea34825308c64f3c08f95871621560e1c1861d06961b8a9e7d4690142094c231811f06221acc9e7860b2b06448a9e7d46915964f3c5865277a4ee1a82aa2ccf504d65512adac46f094612bc322555799e2556468f5545aa8a56d414685ab078651f423784a30c89450604294530b5216c41e182170059121658083cd097a1214aab80870cc2450415655bf83963c843528837107e1cf43fc8e4908fe15e2aa2d545298a00a414695aba6ba11baad4d57308dd561eaac8b34aadb1a0cab655458b0a16ac2d48217076a4834237535d89465512686c4d502de151a67ac26b04d20cfc67a82eb2a924d746864d2b841e23ea686c4631a56343419f8cf52a920bacac38d251a4633bc35886830c1e56ac35c87fb0ef220dc5fd82f50d461664181558784a6118ca6e535da6ba56d29dcc4bd277134ae686833f19ea552417582532a7a118ca6e8d2b07a6047c59d86b12b55499626d84de9a1b54f4ad48cf505d6094c2318d0d19d6182c9328600a6bb56b49ae4d0d867e33d413582532a7a343430586b305d6118c42486010f9e18747c484b70946121c23780872b0d55261b395490dc214f4adec6711fe14d7634c935d2abd56ee251846eab6f177c351535d895e51f4959935cab6b193432384a3273556ae30788490f9e120caa6c4b70c9933d6129953d067e118c67a91392a99558e1e98fd0aa9b51a4aa694dd2ac6348c6778d1d0afa1a142ef820f0a5d558ea6e8d2b07a6183cadc94692ac532967e88ca4aac753747e89562aa9b51a4aa695a9ab6a345aaa6d54d1a2a5564675554d9a1a5564a2dc11f16554f7e3078fd0a27319ec34b951f27d21b74195853b28fd34ae08f8b0e9a1b047c5854cf584a656b42318cf52a9a3434a6e8cef1a4a344430786b1108e47542ac903317f534366758d1b1a2e3434aac86b10d1a182c68a91230c0215ec30e912928b6346267ac2532a7a118c89c93df0a0608d467a94dd023e14145924cf599ea56a4aac85051a5555663059558ab5314146944cf58a0a33d29efc25327be537408f8b251676) (ReplayFast.packedGroup 6 0x1b0c04286e32a4612bc31b881d01a10f0634b951f243a1b74237947d0782151c19686788427049430b86190c0e1804109811f16762cb455f8b0f0d621972109c4630d66084c31295c1024a185c30c860128e9189609286190c02120e08f811b1409084e09286190c025744ae9811f15860494303831b08c60f4c3599479105e537431288050f9a4d542448483042649a406d92ceaba7049430c8601023e2ad2ae8c1250c32180430b95cf823e2aeaae6c6b32b81572e2ac86cc8c031b043008f68ab9302f425182f10c95571e0b6836f0a8e19bc37055c58a0651b2acec2f50d261bbaac3cb8f0c0a2e42999d3330c994d169a2864caa93073c964553b8f424c92a8ac2030b5551ee295924a96c7046c5014b1384222c1eace91cc838719eca354125824a118c0e194692a2a552492b8b1316c62c1c55b8b1b16322b3458b860b042216049828775100a20542cf85fd0bbe187458e939d8d2e1b725b1c1250386545492b8b1308c62d8c5c98cef17f62e9468b8211011e4c143ba87650f9a4e725b1d51508c648bca3d8c8916c631e45e58211011e0bd4a9d8775060551ee91795ad08c6561cadb947aaa7715fc3e688152a76121aadbc6b328f220ac30e92410dba1a5c5fe95c3172951ee91786b328d2118c68a947b1a31561e91786b328d255a4a3c861d0dc60d2caa891e6a5df1a4c9775569a45e1acc6758b8f1a2a2fdc047869310921f3c2448487096e5722aaac6930bbe4c2a92bc3852a892c4e09281c32a9251a408f8b13161e2afc5998ad5174a2cb41e982110afa0bd4a6985a09627118caa494692aaa48bca34956924ae15fc55a8acb1622084417a869716260c0aab4c6b3165651ec5975555a45e136491786b31056495c92095c5156913663598b2b15a21604349898309b23c82aa4c55106823d34aaa8e5ea8b31224a2c85a0aa7b08445a4553ba28217f2589cb130ee9545619e9548a8f7160441786971627205436e861d0bf914ee34295b68387070c7a681250a762c4c58f86b116362adc30695ad08c620bc40a935d163251ec58b838508de128c2579570a8f7118c58d860d0d6220bc40a935d163220ac40195ad0afe0844a3c859f0c3a17aca9e8b1c96270494ac381250a762c4c5c98cef011e34942318d170422184c35886b910921da43e7939d8516544c2434b13824a561c29d81c3024a2c4a053c047014d2c4e23195ad2ad248bc359939d0d72212441787690f9e20549ae953b162651ec10894790c3a191432384a305b211bc145802b011e08b42ed8ceca8f70cf42318d1919d634549f4808f0d3214f42438411066e12dca8a4b1388c648bc359882f102a4d74a9d87fb10b221243e786b90ed2571c10894790c3a51ec047848716260a2aa3dd5ad19da33c489488f128f5571ead68d191a2a3224478846f078644a4ae38bf6aa7756b42318b8f172a2e44a3c86990c3a1914a9d85d2aad348bc9ce86832ad2487e35988490f9e1ae43b4921f011e122424384b72b920844a3c828b0c3a2c2aae4c3c70ff620dc79086a30a0610c422c8cc0a43f1a7c6758211243e568aab4d22f0d661fec41b8b8f2a571a0c2f586a2a73b1acc91788490f9e1ae43b48cf3172e346c047821128f244e6243828b19fb1874589c4b716170b64325453b83863d34092811f0a762c3c59d8abf1616561c5964b0b8d62184c32ec21107a62c2c59c884910561f8440185a10cba15f426f8b330a0608d2585c6b1109220ac3f088030b421974ab484de8a770494ac3812503863d3408f8463227233d435995ad08c633f441788152a560cf458595c116622cbc9ae867b27d22cac29d853d0d320ce419b867506c652242ec4b0b8d6633d4415880316162c4c565857f0422136c17a939caa571acc67a882f102a1fec42c95ad08c654acae08b3115da2cbc9ae88f1165611bc34c83c30ba62b44ae3c61d2aed54ae3598cf5105e2054ad6846316222c2c58988f128f24d74237861d161a0f0c8944cfd99ea118c55a8abb296633f289ccf4d227254aaae2cb0b1596570e108930585ea0c0a89cc6b319ea44e4ae09304a2731acc67a882b10062c2c108913909ba41a2a95cf4d156a2aec56186832a5620dc3528507157154ae400952aab830f4c3058849105653743e78803091209f49aa4f4d8aa20d047a654838782520aac3c3852b6955c6a62956d8bb64a44325554d84065312aa2c8f108dd54f689486452a770f0cadd522f8c1248ba1c2c02b002e0e12478c0cf017a23c29aec5810c3e17f292bc3d319fb1acc42494790f9e187467e4d11811e122267ed2570905233607d82f08c0317748fb44858682059c2a386690d8d070e0928485038618044668cfd1a4a2c6c5d286b10aa20d049f48d112b0a348a67ec25308c633f49ae94dd162d33f6129846329ba1acc2ee8085162e48bc64485511cbe0d040b3818f0d72033c0df87a107060d2c92148cd8c02049424281c304a6233439b82532b5a118c67e513d8422023c14448cd972634946778d17174a08444664cfd8d6653746758b8f2ab244f468a89998c3a176a300c125090a070c12995ad08c6266408f935d19fa18045d291b796762afc59686b104222b5441dd1b70d7118069ae883b29ba1802a95d37126a9180667a8b0b22461804aac857b0c3a44a4595483b96222cbc41d8ac099fb26649ae811f024a))))) (q (q (q (ReplayFast.packedGroup 6 0x2eca141c2831a11329630b8baf894656a25d1d42f11f52cc664f8b6b0c22329247fc50b0a3a333a302c6112b010a0e34181cb29a21a9441b88410e7a1e847248389050623fc08e458da0de0904732455d8aba049433f854f078204942a7855d099a3a5c33f95ad08de033c25795c10b1a181c302458da252176c2c692b28c0b0494266854f0aba3a5c23784a3095e49d49ae867f2b82186423184cd0a9e4264598857f099a153c2a3816d1a1a04dc84c86b3175e2e8cac18605161a2c8c57f8a0d0ab212f40958fd4975f2ebc10893a6a6bb149c4e04ba38afe153c26686b3105651e4977861f022e08445124b318d6620bc3e6881516624d745d18b2a96632cc4680952b17515706a35901b11e156de1aa86d0ab072b4cac18aceab370b1c32355838ab22642ac0c2111075558e0768648aa9f0ce419a82cf04dd525630c826ea92312f42b75197866e094c8914d1b8396553a40ec437086210948cb455d903a0494266854f0aba19fca3586170c32181c84c86b31a362b0459782110afe4e9a68dc81d024a13342a7855d0cfe51ac30386b31a3615fc415820f25dd4ee62bf854f099a1acc9d3c82b25df200c961d3b90b41346e2a7867f28d6185c08b8a9e903b1574092867f0a9e51ac303881d1a361a0c2a784cd0d664b0a68dc4cd0a9e151c0b6867f28d6189430b861921322cc42f58d1a903b1574092881d0cfe153ca358607099a1acc967c68325874adc7904ba399f654ac5d1481d899a153c2a3816d0cfe51ac31286170c32181c3598463258615fc23192cf103a2d4434493a6a59f2e2c2f5817c903b1acc417857f011e084440e52c39a02518c5d44aad8d064b3a312c3670c491576092854f155a157292ed01b24af185c92b51cb811e392263ec61724ae185c6964aad8c2e495c30b959a8abb15742bf8609024a426497784cd0a9e31f43598463155a2c445798ac1042220ac4178803103a41a41e3847d09ca140c9648ca1839e2842556c125099a153c2ae857f0c124bbc63e8463155a320c5b6808f04224ee4a2c4aad824a157463e84630c1213342a786b3155a072c3fd94790f32560a2aec12521324bbc266854f0a8e31f43598ba70c1a3284597815319fe0d5e0479490823b072c34186a5106e20fc420873d0ff21e8472485730af2497408e84930aba036c1ab4c7d824a42649778c7d245e1acc4158803107249042a784cd292a472c28184e5078e142c83482111571472e29d94d12396084496194691585525691786b3292a534479091cb16621a14a3492c298fb4bbc23181250d6613342a7922f2ac631f4415947910061874ac084e52b0f0f1c1079068ab03140cab486dd0d023c82ab4c82b1072140ca518a6523a6326a63ecc7d16ce518e424808f0f9e518aab1d22f024a153c3598463105621243fd924110721d043cc956328f218740e5838905b23c2c251864aaac713342a7854702a649740e58e4906960e242738f0b0a0612bca6891cb0dc60a045d45555819e5722a95c08f28c712249dcc3c709d54bc628189c0a5df18640928d2d8a9e566a556d3cf0d661fec3cc88490ff2072c08b84e70a0615cc55685591a5a51e43658382a59f15fc9d352b78a06139a94cc54f099a012c27543858c2e0e1293ac6170c8933ae305860919d549a633885d899fb182467e521f84120a1a8e4c82b22eb49048b9c20906053e2630c8f88a2831bcc351472b86aa1caa4c8d35d2532264289cc6110ff53f4630c86449047482ca3147b590461ed27b4c60f29a13cfe36691410add3cce3bc91c89cbf4acc2ec4baf96fa2ebc9dc8b8a9a372cc40be8ac299fb15fc107859e93a7183442449918c3e1a2c366465d85ea20b493a460187a645ca109c60929a105f610895a2824b118c09286070d761b0430c86172b5a084c0be94690782264432e8601156e2c5c58c8acd163a08442bf92ee8cbb2e4c68b8d1d17f6348c108869325e1180630095b71a31180635994692ad251e430e86dd0d02487c5c89555168d05f610981250c2e274c30c86c30d82181c23186010cba349467786b116362e4c0478d17042220bc42487650f9a1d04144848704a63cfc0a9817d0ad6086c799465d824a186430082130cba185c58b8619156e08443598607105649049828acc903b1d943e688150516121c67e85fc8cbb197435981250c32180410986170c0e118ca3a881d0422346c108860717d22b2e17a86b3288d207635995ad0c2e1864361860708c62e5c5ca87fb29ba51e4ac3877d04a6187489485db0cea088c5a3833305ea1a3cac0465d8426049435986170c32181c231881d1596084432e8d1b811e20bca3c87650f9a44e232ed5ad08c619746794acb8c0e186430b881d0d662e5c3fd88372a552076ad684631a362e3c32ec683243d136607992b68427049430b86190d821aec303821328d20f044c884d9023e2cb45878b392ac62cca26cc1250c32084c4c886c10d760f0408f865d0c2e118c26c8b2f2b9a2c4226cd46913a6181c23184d90afe0844ae6881c93231b047b48e5f095e264240ecb0d25de2b2a26cd4690c2e1b0c360860722ea136232ed4690c32118c32e8b8915822eb47b482532ab119764e9865d0d6651a430c860708c620741e994dd1fa2094c7a68abc903b51a430c8607170a55545a2465d8c2e186436186c122ea2aea312ce4f0c32) (q (ReplayFast.packedGroup 6 0x1bcc8e6564987a65922b29c367074218fc36f56518ce2593e18784109a1b0d040af8d0cac9b5294367564b86820dbc0af8334ac930f4465d564786da18dc36f564584122c1ab21c50b2c85534ea6991d2ac87148454856418a2a55f295bd2b7265158362858521144153e62a98f0a824b04942cf52c38c224b0aa69c835107e1f943fc960c90ab1a0c42a53d7a9f2167a556c609155938063688e0110b52e3628585151719428e108861127ae131c108868905ea0c0c3ba8779100a21042d090a30d4941a6a699068a5870844415880324820c0c32f92c2ac7f073c0958f84ac7b18443048bb0ac77073c98f563984124bbab1bc0e7097d58d631794690c8e450c32254f9900a53e232ec6890cb958ce3088609172558c631b923f1eea0342b17d57526a94f5e17a93d6a85f14aca365353861e5102917c5052b01201e917834102ce1544a17867726a6553a3dec7bd100d58b640187f6ac570bfcaa74fbd827e3ef2b14d03324b3496498256278afe17faa0cc20f283150be2a881670682444c2a58d0d28c9208e359882290130a243b48808a8334c14a179418ac4b0844a699418ac4703c40c956218452170ab0fd251096a547ab0ec4bd2475586e1089446abeb57745ef4f9b8aaa3e6ca8f546382ce518a917c3412bea48baaf9d241166148be1a081670aa257cc889856326b92e969178ba4ac3319349c5845aac2f1dac209520b8d66482c9aa5353802a4d4ab0ac2d52911584e2d4804b0431580eb018cbf0a1a29a24e9c6b313a5584635291d70d9d583e0859342ac1b13fc09e8572ac171fec79fc7f510b23cfab04c1cf2a761ae2b03d29d0f5d58160e79434ac07142428f8a84ac0314ac3574f3f8d1a156479f55f382ce1544af955ffa6a601240c84ff3897a3fcaafec66122e557ee2d585a92bf3012c943d28707d557de3458cccabeb059c96755f38cee518a16fc4c70a950b6e16f82db0e2d57c616e94baabdf07bc2ec55ed817a1592af5c7fb10b21b32967c367259d57a635886b31a95579e256846eabcb0f1c8da55e38c6a130432250078d0e401aaf0c5550dc1577e30b94c4abbb0bd48e455db839e0e22aecc3c72baf185c2d855d5a5621bb2aa6c6172a9948ce91986a499df33bc309860b172533be677860d16fd4d4e0c693530321574e00a802b07d55746790865323494bbe7e9877925de0c0aae6c6890d0a2fe2ae4c68f0d9d570628e8cc8ab7f148454755bd85ea1a2418455a985ba0e02ac1c51d18d5343605f8d0cab0313248d25569843216aaaa4c2fd06655466a8c904f151a1434689553fa426176aa95d0d31d5a08f489354eb8d061a243428c14a96b12b4257939ca8f314c42725465895a1592a31c34126ba0cd40d7818ca3270cd419b808305f94646514850d173d463e0408083066d413e290850b0a3a29aa825d04b232215b4827504b8ad2159c825504da09a463c2b5919285fb0bf417f802ca8b3020403f8190a59f0cdc19a80830ce24b3a9d3d5bd24b94e561b3839ea6bb06349ca81909fa721047e952ef8cb6195479052cf86ce490c19b82d10dbd1ce619987390cf149761b386e0a3bf0ed423751cb8cfa0bf42c48678a36f488ca324bb39766182c3068b8a97672ecc3098d08a0df142c28e8cd29fe7147caa44fd59faa182c3068b889fab2ec43098d069eeb075c1d04f738c2e4fa2791c66f09c2492a74bd4b50d9d39962ec85d51be712cc9094d0d819606f49214c8184064b5263ed20704312cee04381909663082498249978ff61e641c446258ab249ea1e0c1c728690d5e341868918310a0e8ef88370cbe37ca092c65529a50476092854f2132157433f8463023a0f042978283067a4fa43038617236e153c26683570d6221243e789972a5618924cbc11714fd0d5e4cb8d088507049433f854f023a14bc1e090990aba0a0c5d2835716762afc57886b10ff61e6499281cf141d189608b8a2686af0d5c59892f10c492cc608b8a608c4b1ac40e59435022e156454a4357822e2aaa08ec1250aba04742a784cd0a8e05b433f946b0c4a1864303909908c60d5c6838d4b16722ec4358946286af153c266854702da19fca3586250c0e42641ab8b3b0d621a0c9788f2086af153c266854702da19fca35862525e219fc2a7946b0c2e186430384cd08c60d5ca68899797663514047821109d60f1c24494590f9a195c41743578a9e133468486b1259d047609290990aba153c33f811d05060d5c297c61920350d5ea34854f099a151c0a98ba506ae350c6838b3919562ec46a38211239615f4977873e86af51a42978b2d157e2c3c1ab8b328a5f51a42a784cd13823c2c2758503095e18541e386e30d0254fc5984357842215f42ef86850a5d0a0e30b925c823b1574092909918fa0a0c08e8b39022e2aa208ec54f099a151c84c92f1023a2cec5968f69161d047613b811d193e32047b48cac823b054c08b8aab0d621a0cadf899702390a0e092855d2132153c266854702a631f45d282831a0e352c59c8cab17621ac41ab4283824a4bc4092855d099a153c84c854702a631f427583b5289e11bc05e84a329d60a0c59d8af10d063432141cba50a9e13342a38153050632045b58cad011e1ac4ab48f731eea15ac7914283a9a20a0c7f991cb176534366868b3b157e2c3c35886131e41343635288370e7a0a0cadf91cb0d62) (ReplayFast.packedGroup 6 0x5a042c4865506a659bc2d588f10f2e481ca9891d50d02155492d5079acf641e49418c48a4af02e495190e0a43f413c2f251b7a986531c72050b584b25aaca3b85fea0f30d4c6424f4785ee5bba642c2092d8117962f2880718562ecc7a38c8517693d1e5d98807185658e483c949c990b319c632c209242930ae35a86b318c9309e6858c670412277630986cd8d6a48522f2c6cd2dae15442f294fb123f23c426695310a9606dcb4b96130ac92396309860d18811956b048a508bcb179436685512d75179640386b10d9a5b5c2a883c70bca07447ea8b69099a23941a9966f0f321e5c3c291d511e254c42a5855502a61952478d1df095e555232ac3230caa496a472cc39188612f461584630ff6247ca9845e58d9a0f9c1ef83c7100e1ac4b6b85510c2e414c41a884123aa1e8447288f111821334a98854b0aaa05949229279005a16242f2928d06a63d1c9b1861329451796829883d0f7620dc3b8880713ba309c2f2951525e527767a389dc91e35b5c30b88f123bd30ae61c8c43097a184c8db4b6998522db4641820925e6184c3b94b6584a64f4a4eecb6116be2da421f8b64923f155485a480f8102020c19c41d1ad462d745b68bad17620d4c34585810c3e1b3c42c885b10be1dc440787a125e607442e146cd985657a440396d71faa1ae43b486cd195e2ed464282dd243d1b3630b83b724ae5b5c6158fd52bd21fec42c96e7100e15444ee96690aaa1b3430e96e31faa1fec3fa940105c6247c0c9566f86a656a292bd6d724ad562eb46864a91cb562c1c3966f11c95a8604296d2a21306f419a50798bde2df2615d6e718563d3e30b96e29e8f5a84b594f319e6244247a7827d210d3cc6798827905023d1a798cf3104f641e2b77c35306455bb6021928ea88702d406082f0a6630ebc2fd85bf288530aeb6b82d90aa22774a0096e72dbe30ac1718193037e4cc45d983890f423f4a998d33120a530aeb6b96e72dbe584cb749401100e15444ee86171856414c41f87f9076e0b8c0c981bf2cd215542b9565f82ca597ab75c5650a915ba61c2846eac27033cb0956e78c2e53ecafc94c4adcb011494756e3a1c25b86b468646a547032c951540181f65002b6fd68d24055b7630b85aaac2702f4178511d807644720f9c67503e6584ab6dc25923b95a4605d80cf2d211d5e0138756adb3012c2d456d7868a5b5630b867d29715b4e1da802cada3424c1238eacad5b1454b5656cf820204c2b66c2eb05595b2eb648e2102923e32b64c13d027e3932b63c2cf04e95b162fd8260a4a70bdc92954798aa651e2b5dc4cd28f1239647295a92b155a4e169822e93bb5a4c4ee86172d76011c10c85890b515a9616b863a984f491461396a48bcb30942f28c1c82bb05740c681ad022132166428bb4a2671a3c8994c1b98ce0d3460d56c386a60e0ab60d42d2b515a4e04d89dd0c2e5a4c2d856bf88363b3ab5ec31922f95aee4ee95d6a41b154426a8165241a5ae6af3854aa41b1544b34854708de059490656b782c2151aa16d42d0f315ad65ed851517c95ace2f38b76ad270a5c870520984b24822b39d6732d255ac65838be6ad5f0d4c5dc567d8bf6510aa58c2091efd3a3e7478e5929624192a98c4cd2cd1092e104824aa507144ca98928319bd59eeb3e83532cf65aa2b56c51d185d5aae10492f2ad53323c1a98c488217042c33c56a5a60220dc3b89172990b352c12c8c6693bb012464289dd2d495a862f796a0ad4f108421d8ea6ad4b3214b4e91f2ad472decb50c5e917595a7ea758f20ad3b01249b951d9a3b22ed2b46c0bb017a18ea747d68d1d1d5a5e2669696ad33129c2624c85990a0a5c04d861721c144c631d864aa1c35a643264ebba2623aec11e90e0a18b3a5427d8e129d3b3a7486282491cf93a7611f82411d395a6e16a822ead3313142548646ac231a0cb0856978aa2152c0b08565096a129c32546d38aca032c31d46cd8d9a1b4c3458c5f06a6329a922c6832489598e979860b0ee530ae6159663195d5a560e78cacacd759ac9ae569398520d745ea50eba2a615b481e4cad897a15e2642c04921d5309e17b8c26985732bc6158c85195a1ad43058f20ad1f0d4c92d932106494a36980928d107e1fe4b47856ead2313143244c27984e187c612568f8d621a0ca7183531f6e4d8c25e860b186d4d8e9b18c40ad1b090c11b8e6ea1d70d1c30b867d0b56161c875568b88a25a2618786aead0f26e428289caad0b3ac4b41d12b047a435ab40c553099e139ab3dc51318715706b3d85152b812ef61a98355177959fe28a8bbaacfb560c63a8513191d560e28a9582acf7339c2898d26acf30d4c1905677869a294ab01d5072c053a3e85c94b11d1d59d618092e4983f307c1ae8bcaace70d541a98bc2ace31dfc42d566f86a624cab36d65d21720904747566b83620632b34c5510a89482697983532411599e0f08188accb156449f5259a4b255dab31c6851951598604d818eacbf13542a3565d847e0924737514586c64512b2cd6590a0e596428d8a5aacb7003c00f805700ba0fc422e55b98a2a56e2b2ccc870a2229628ecd1d916f9148e28c85231509428e34490a2acaf31b45e3812b14a9569e22f95a723f123961c388e4a12f059c2a542c584de0b44162864aa12302ec05c8378a0e741cc84b85fb2121349635886b31a4959561aa83808de7))) (q (ReplayFast.packedGroup 6 0x32402c80570aca0c4c7e494bd1d5d21562de836110fa21541aa88728b7b1a7c1b085bd0626225c44645bd86c202dc06281e10d3e032418985bd12ee15944508891839e41122dec6810d3e0d84352883f0ff220d43bd8313016e03140f0867100ba1a6c491887d112221cc2de94c70daa1b64434894b10ee0d34b5f915b0b7e453a4a5c55128c5248e34f890b862604a2477c16711b30d0419a45bd80ba016c02c80571ba63f248b590d51d5e411427c8143112221cc2de865c86c326cc442836089eb016c02c90fd060a3f621b0c3610192031427a85652e010d8627a83611366236434f869d00ba016c4cc924491b31a044e589b90992534c45048b98ade229625b8f8889eb0d844d988b909ea1b5445286810d4a20fc3fc9272914b13d436c89b31172229436186c10ce219bc06480c7018a007c00d801d08de152c0b894950665230e30387fb0d66248a452c665068a154436386810d4a20dc3378e4f212e2294303894b117b1acc3fd48a58c0e504a27ac9b3117219bc27a97050cde031405b801b001e05c42a386c10d8a153c95788a5236622a2452cb0704060824b6688ef023e229245cc69b0a1623644df45578a5e201a27ad3a706c226cc340866f1216444c2a7853d1f561a9441b883f0fb61fe42b784f50aae047c4614557801e02dc957922b023e22e423e84711ed913d62b9800f016e4abc02d8057117a24540bd8b071e8208e4702436193660d842ab84f4921719bcb7f48d9870e25fc02e80570a063eac4c6845d070e25fc1e383e127be26f2442c50b0a4222322abc69b0cde23642ab888510e6045c454488582560e1c4488881295e153c2758885078e0f849ef888e8aaf155c44648d98aaa19bcb82450185ee0c8a27ac9b30cde13d44e583872df65a1c29081171186046c2a889a709d60f844c68f69137913d61b084f70ab226cc28586810cda19bc1c394f12df620dc3b887db09ea255435a82f725e620b4101850111b2154448589b92456401c1e385930c0e16bc4ec490b89d60f844d189d911f3183cac244f58ab2155433791130a0223621b0c555136619bc1b084f50ab20e1cb7d96870fcb046c4dc854f022e13ac46c83e12226268c4ec89550c1e1e4635a958489eb26cc1b086810cde13d435288370ee25a1c08d89a7070e5bec4e585550a9e151cb43855702ce599497984eb07c2535a2abc1171185140608b968689eb0e1cb7d89cb0a063eac931898d07c226f42f583b18c1e54da1b0c9b30d021a6c1b08919137e0bd4a6585e728160c321b0c69b0d9215544d986810a16156c2ab84f5123a0bd4a78940d106e20d43b8877b061a0d84264970113590d861be890b057e1f941c3805900ae140437783b107fa1ecc3c8836125e65aac11c823711f20bac709490b80b2015c6a644f59366142c2aa868109ea1a9441a877b12160bd4aae490b8d02142c35288350fca140441b877112163ec434096f69f63016c02c8d7b0dde16d47d856f780b2015c2de86ef1a9b353411c830292171994337865b05ee242c19e91131152561430386c70a9e46ce08f891489eb1a6c2aa805d00b6016426484f51f4e5c048d944fd899213f2a9ac5bf2a694b7e02c83051f9126ceb7b89e71366046c44e50ef81ba074c96f806693cf19bc06280b7060e1a5c87789e70d525a1c09481db2e0b393cb345703883a467ab7ec3872df55a1e45085591119279e34b96f10d32279c93ec9a7023622324f3c05b00b21564b7e968724fa279ab7bd6f721de5c06337854f2dff393c2a256fd80ba016c2ac84fb09e2279c11490ecadf725fc2ac8988adef016c02c89c7062a5bdc7d1892702562272b7bc315113a016402b96f71c2a5be61208fcaadef271c0958926adeb154c91c56f387c246d24fac9f50ab2271ab78c9190ab224b297cc51525f15b8e86684fb21a95b4e09f813d1ca15b0635a82f70ddd000e27d8002ad7f0bec1a6830891f71824400881711f6589c101825305495aee30c82eb0c8d5ace41b96a38fb648aab4bd5010b5d59ee30b966f87c25172087c13d021d425e2a89096ac4f1824b134095837a025201cc0d900714466075911883b3035c0ec565f8aa2597a837c61b20dd30ae3588c2aa4c7153c276412780a2049a3b6c0510ed92b6e0cb9262906301e456d410f83325b3a002c42f006a019a001c143000a108c90788310016000c08748938ade224c92d42e986ce0e8417492ceaccf162c90956098d2e1b7416b951e8c731a6c31c86deaadf185caaad6350f01550e07c92eaa02318d4808553185964e32a8ac36b06d203429cac33d2729531e0e58572a68b4d1432254c39d5a04fc7e3409b8136550aa51c081010a152aa3bd2711d8a5afc7735401810201fc05a80bf2ccd4d96319864aa6c7502440d528d81d24b42941c58707be16a293cc149027a384a90fd2ab0df947662e88678a0f30d4c515506f8b1208542d541ff83fe09d20e8c1d1184f0d1cb6a4c1b983632ba5b4d36504ea02ec06782d1098a192a4c3c5892db9247e8558ee7047243fa478c2ab055a0b9413a47978ab248ea32ac2591f8907460e894fb0caa1544b6b891e8cab5b9c0e845e586a655bc979428784b20a1a0e8c8070bca07448ec906f184d07462f285030aa20744276951883a31ac440396d70bca140c30b867d243e261c7ea8b6903a241e446084cd07ce) (q (ReplayFast.packedGroup 6 0x174a446cb81111a2e2447488ed0bce17ac2f78b8517062dbca7d8617078e0f84aaa8b7f10c22e2a450c48f097d223e025821e911b2e04447888d16fd22769509304911f223c29382350d562e14337866d0bc6416c5c1488f96de223c2f482351709223e5b7888f170a2d1444e86170bda2e0a44eca1d02560bd433d88e911da55545c584f5113a0d745b08b5528d6138c2f694fb170522761aa84f4911f17a45b7488d82362872443c50b1c010f0e33985470a960f0caf3488586120c340d2813091031f8c3ed87a10fea0e24a898578899f133c272487d867a0cdc1d081ab2a8521de1a1934e90e751b428187fb286a1e647cd48698c3251aa430c5072d66414a3f2c05f2cda5a0a3cdc5bf0b7245b23bfc68f2492209238fcd430b93183c683459384d2201a2adc1ab010203e495d44f9875e125c02a807d033e1c6c3e48466875b07ec11843878066040c0ba80dd02ae487c0334361882600ac1184307834e13c4b67422b893a525a0f6c497075e0fea0f5c445063d078e081819702ad04a6219847723d50326019871e818f115c07a9698818b3bec6f782411de502de2e484f9061901662a794a8809b08a42e3401b818e006c446804d138e148406480c5016e016402b94c30252246429691c103b619fc2a986c70c0e078c49f84cd29f2425a0f1c88d0a421ad499440c7862a013600d838712fe223444285270236269a00fc55127d1006e0f5801f28da031c02681e3003604ac063801f018a02dc0f0831310fa410c0e588691f2608aa0f1c01b018e0134095801f03d6016c1158367062a434c1829154818f142c1b0404d803e016418a8fc6803f006c0f587e5009a04ac0f183070aaa1b841a58695070e0bd4185877d0efe1e143cd811b003e25f42a784cd0a8e054c280893324ba499c4ac401f8a4e078c18385550dc2031405b9471003e52dc92e81e11f25007e2a8834b0192007c2808153202501360f183070aaa1b841a5855b0a061a541c3804d10c2220417a8527110e1324063925d10ee1ad4a578173068a15449f48607022a04840f68303234a181c8f283c7040615ec2c985ad111d07b635a84c905ea1a543b787770ef64b6c37787e10612140491581ed02ae0eb4aea40c7818e031405b81e106e23e4ca5747e58a06006c29685310fca2274a7888370ee24c1443988918a9e3f32439c3e1041e223a42ac34b2bc11f9600d812b00b6016402b83151c2a5be47d1401b818a02dc00d8555060e1f940f0890b10e51f9600d8555060e21cc493850d23a620dc41f87f9023649ec48a88a90cfe153c3f2422b913a215443b405d841e41a200dc38703d6078c00d801d045621cc448805d0dba497448983011142149c8df48a18a5a19fc2a784cd28fe151202ec87320d608ac05b80c503c2228402e8057118613eca868e46918708ac05b80c503c2228402c80571c1609047c848a180ba016c02c8f8109f6409a448c50d12c2078c06280b700b2015c44881e12d95224602c80570dc20e44b65488583c6492a42ac2f70d6a142c34394f1106e1dc43ed89c125e6221c10184c9200e48ac41686070b360f1c2bd85af111d08ae43981eb03c6031405b80590a1a08ac42a8ed11fb2050c83081e107221b82115c3070a5a249c33f850d29e220dc41f87f924f622a42a9822b0fcb0d1446186c684570c1c06280b70626243c0f0889083d707ac115888511421f9227cc4f90ddd2286997822a8fcb140ca78883523aa0e1c34f80c9018a159448e88d3131214b445084cd0fc9247628180c9018a1594496805d00b61564922916b21aa1874a9a85db1239234e02d855911a61b42442c1eb04560e1c4bf89cb0d061ac434f85030a5a13342a784eb07c22634ad889bc845708ac446822b138e0c1c0f5811b110a269a115c22b03d60e1c49183070ab25bec293811b1371248e115892302560324062856500b227d418a8fc89247249cb788306910b149cb7e44f58d1a4924368422b913a5a1c18341eb819203142b2805d00b6016449186b112e21a0c4429053106a47544bb85590da23b448d790fd1fb213d415f84f92a6a04040d2813f025e07ac1154977938249f2442c88512e3248c4b889770ab21434a85497783c625da4b8c923019203142b281e312e225de92589c692e301642ac83071da23f6409f889c9247228408d89c11371234e96f90d490ab017402c8fc922f613cc8b541e383c6140c4e089e703c622140f18361138d16f6a5296c286c3143444e41e386c216f449181e3060e2154469494b8ce219bc0b3911306823b5a42ac927018a02dc02c885491a716f40f18307138d078e1b085bd1246031c062805d00b6078c4e386970d320de4b7889bf13960d54469918721be16ec8ca48d38d2e0d8406280b70d520784094968690ab22740f083132c7d078e4a585bd13ea0d8434d89e10cde0c444938555018e031402e805b00b225c47e190cd060a21541b8911311a6078c81f497180b6016427d82291f45258602e805922d213ec7e3494b86c216f44a5892292ab45f48b485bb21a5252e2ac8697125a031405b805903c25a1c0e7812b1f0a1aa47c6492392e20c1c34b89770ab225822dec69f06c2016402b85bd0a9e15440f194730a5a5b2a44bc34d0a0116f62de866f0aaa5bfa42ac05d00b23f0427d914e8b7b0d8442a85bd0d9202dc06281e10d3e) (ReplayFast.packedGroup 6 0x270a1f7c3ef0b7627444e185bb124202fc042807f004204dc2f68895025637bc70e8497075e0ff43d887d5047e384c3208e1f01b611cc25f43ef804202fc0608023045e0fbc09b8e0e87df0304011822f010a39dc24b807f1bee020471580831cd61b2402a8075020a067c1f78e7d0db639c415d831d02b64ac438b80d901b639b43208e7887df0204715819f010a39dc1d78497004a004427d855f0fde1ec41fd841508360fb4739425f8182008c11780bf0042097c34b89e5026e27242dd85b71c1e3a0427d86d51cf9097e33880c1004608bc05f8083010251bc19d8133124a277c4f9894f0b760d747384133a8460304011822f0186020c31d813304be09fc2dd892113d60d744a4427f9cd617ec740425f9d0a17ec75e41338182008c11780851d6a387473b8d4d060a2482044c0c1017e020c0408e55011204cc338946e8267022472a80c1017e020c04081330cea51ba099c0c10046397a045c6ab07e1022672a85b325be0154042807f00ea009400880830102275ca11827f024e12ec0458e091bde38447118e1d057612741d781331c3e022442684671c4e11dc9698e1908a20fb2044c2bb063a1f1c3e287c9268e4ac438d922702b20224004825e8267015406d92c08117508c13f85b300fe020c040808b1c0a38e4745831d02661ebc955817902a904ce0428edb075e125c012801107fa105420d83ed1d8d022e2d98085004a00440418081093a13ec0458e351d120c74099840308020ea420a8ec111820fba099c081010a38d403f87af25564ecc0aa408b8b6601fc040884b0f5e4aac099808b1be20c7408292268267212c3d987f1241e13ec24e81a501060204716810502663a0c1ae855e811716cc42587b1093a069402a807501020aec045871501b2036c7178e3728763efa13fc5b3010a01fc03a8083010237f475a8e311d0a049c70b808b1d71049e06180bf0ac9022e0cf8105075e125c27d827f10964dbc3d787b325561f04907922702ae119c098825b04ba022c046812693af275ca12831093af39544fc89d70022008c495934f12ea4d344a9821d06ba083c72d534f86aa3a8a9a6c08301024cc299dc08301024eea998c33d066d3a0e04180811c5a3844745884b26f6489a72ac62f0182008caaf4df99bf239541408e829d670c7475952df8182008c9598e7500224b7a984ced50b7239d296fc23b043a3972969c0c3018251b411a863a9d97020c74380851d963b542fd89ef2ac2277a962c02b00520c0295dc61927d14a361a291f0a4fb1acc30587faa4f71824a0c52738bd63f62935c33f249209acaa45249805a05bc8c9524781da4aba91bc3532c9a5b0a90fc28f258947ae0789398a3a728cc08f89fca383183c09251bf8d124b4c98251bb8cbe0c0a3f5c7ad0fd51c4638881eca3674c2429d4b15822e2c528d7c70720e946a63d687a4a34f15f4ace5195834a5b3a002c0e10009461e33d867f1b23331c08f8b02904718244114d879b22365c6c48d872662364a8bdd533198140b630e902ca2d71484544514f84222a7a895c11b163944261aa877ea1ef3f1c32250f589861932874c6330c8d431e504811f1509425e17b8259064d41fe107933aa0d71a4cb1050618c2e49d47bd8646a09b0a0c3a78646a097435c7e5830522b141160d5936684974c1c125503f836206ac9d34739866214fc39c45f9869a471c1c082530bf1404e33f83471b713fbe1b3839c9fd300549f54fe585a652227ecc20f02493f3630d85aa9f9303c40ed4fc7896a54c27e0c1b722113ec633e92ed0c3602ba7d5cfab246e399a7d5cfab047a08e48444faba0e2090c8634f9b8056008c00e8015068255227c6c67f0a9e1b1a7bdd39d228649427b6c6c10d8a0aa2267c553099d3da6020928c9e3b011c9b94f01a45613249234a5b86ba0bec19049f59e0227d452d4f198aa613aa784c08305a2550a780c17b14b532a60bd81751e0130968a785bb21912f466548c2506ba2f42782c2d104e93c0e34982292d7d3bee25282e09de7471c1a6926a9dbf3b5c84a912b046e435a76bced7048a08ec85c4ed7a0fe08fc8324ed1aa2a1b82727c3cf0b393806a5294509ba7353487a91a70b7e46ea6a6cd4d21d216dc87b4d4d8b7616e48d44d079a0e05e40ba8f1c9a0f3c240bd8fe8927b047c49e4b83a7f22bbe00b806c94b73c640ba8f0493eb05e47f249e782f605e47f749e1841e08245a549d9808631f24e5c9d70422241a4e3d43901a126fe11e8f4285330a6410d4145828a053c0a18fc6937b00c404849b9820a04c2136d3e104d926ce0cc814321dd26b60cd8f7a8817111420549a7875e125c1fe49a38062019a4cccf210d121a1c5ee498d8946477a4b8c01312e10c8e17d8322931306dc0b8497f837604ea447c04b005a0f7c447497d80f601e478149778b4a223a4b8c02907d9258601580292ce925668668305229d24fe3d5870e926703d476f492d8c3616a2493ca0d039e2bba166d04b209907de0fb82cd2565248e88d8043017647e248ec233019604ea48cd35d035a063248acd150a2a34fa489c4ab0776104a487c559121e073c0e58a08921f296c0e38aea92170ed4af346278f6a189a474c4a1092a15ba469c05100a60c32461c61926992216186888500a24fca328d3e707410a0e16a8232824b0a0c328812485070a0c35148a98c5e)))) (q (q (ReplayFast.packedGroup 6 0x1864814936d00fe505a6a8c2eb0cf60c641238dd49a9f06b496c4d4d8cf6521a64dc4b30825314e2f58d329897312c2dc85bb1bc9312e6df85b71b6927ae2838cca93cb4c6425f49df85da10544f289eb1896277c6f58ddb1bc210a40398d5493bf27ac62589df1bbe376421284291bba24cc6a849df882a277a625cc4b13d6279420a867d0cfe0fa46ed4c4b882a0bb49af49eb8cf60bac18c89eb086a37524f5c2eb13d627e633d83191a9d27ce33d83111ba927be0158017283d27ae20a884a93cb10544f2842d085e212c6ad49e5882a19f433f83e9082a377c21d884b1aa1277e33e867f07d1275e00583fa93a7272484a90d713a308e475849c99392090411d8e58939341941238e6e938f486c0da83329387283408d8b18937f26fc4e18dfb047e37da4e1c24104923cda4dfcf51137e381a4dbd66d2d09266e83c8a2c90df21bca508e5092cb07cc10d4953926602224a7c0ef2d31252647e8945a02a090471d48fd848e08ec71e47e58fca034215cc10d02e102267d588fd01120ae2492c3552d5d24865ff8c4b069a3242481cc5318120d3464d48fd9f560914123823b1cd923de307913c91c3129c9a5856491971a34afb48a98c1e2dba44fccb1113b183c3fd48658846105c764484d885a46aa425c0f300e11fce008802310950fbe008802307de18b23f7c5850c5e51a434d87ef0ba51f5622285a883c319cc33788a88267473492691c68033230400c807f01021f5200cc0bf016a07840ed8133003202fc05a81e1283a1fca00cc0bf016a0784a0e8023002208644268f2f0032219410485eb242a2512432cf2f2bbe00642f38209242a2522426c0190bd6179c47b95df11f9212e10c95de8fe7266c481888c823338048194019817e02d400c87f3023250a40ed4119913e230408c89b68fe7227c46089b7017e02d40f0811980fe02040c4811911ad195630686548fdf53ec30b81eb0c891f9606180bf010a0204b7540198032030c0128413284a1f123eac18910d91f1634c964e8c5b0cf440744f98ce219d42e944038fe61c0a12dc42929f9006612d801884bb3c4c0bc8fde84b71f14a1b40898482092412390628033100c00c808912a604cea0e880681130064a0e808913de091c124862c803327bc0448241009e030c06080bf003202d4042807f00ea020c0408975138e24ac099895328460dc41a690b31fee3cec86e8fa521b6097412d80d50062067c0828497287904ce04484f9003202fc06180b50182271c041808124360c4425d87e525fe04ca27cc019017e030c05a80c1138e0bc418887e48807022412082470806254c3ea80c3018202fc00c80b50022008c4e383110fca419497f82f1043a04cc27c933a8fab4d341b3892b069627e417a868f2559100e04482470492100a316c907050f183414392050ec5100e46b840312ea072ca168388880727bc201860d283a241a201c9ef0d6a5074b6d890688031ad40e5899684bf16ec76a408d82f23c52044c089011a030c06080bf003202d44e394a70bb613e434c869b0c3a100c200408d811a097c06080b5284a0bc21f7c2190cea16aa12fd4250112186c1f780c3018204ccb27869704be18ec3f78eca826701fc041892b13ca0c44349822902660bd499d833f06960aac1848203113909fe3b893048267030405f8371004608bc495897512a627941a68c24811b0fbc044808d0abe18b413f8367026518b603f80830c3618b2099c011004608640999353120d09fe3ea808d0112030c06080bf00fe020c040837928de5a943f786711d96279413f84110722509c11f88cb1bf638bc0bb8e3e8fab023404480c100464acc27cc0c1017e020c04094a709761a6ca37413380fe020c06ccdf901b237d413c8dfa81b309ec13e8e56811b0224042807f00ea020c040942507de04cc432892b13de25d442687d52846254c425834d1c623a146fe8eb51d22385c12d825d01b2125c1d7819f020a13e438b86e7256202340ab47d58182020c040833708061b0c3ea484d811227bc359897512560304041802301022794117884d12a60cec19b933b0cea1b0c48385ab0c1a2256101883a909b212c1a685bb1ce11f1e041808106760cdc33b86c5294504ce04483ef02661f1ca8f855528da140c92894250022008c04086170c9a12dc426889511624cec9d09568912b185c03f8083112a253c2b787f913a623841a382a8912b4cec403484d82e63fec03f808113091f1e04480c301821f1c31d87f18c2e191a3f7c0c1018618ec011822f0fe24c223e3c0c10fdd04ce04483ef01820c6c3e3884b02661fbe30b87ee826704cc3f889de9097020c0408e871d6638ca3f8c5bb04fd1fbe2c286990bb21f5688d94c48f8f51043e2d425061d1ed630c862d867e0aa22afc0c1017e50941b844bb8ce25422201c5db0106020419d93a124d1100649589f90d1e030405f807f01020deca118953284a25d491b81bf03123bbc46b408981120fbe05a801123f10ae64b28e528113022496f80bf0042004401182b904fe16ec4908895026e0874200812b0476383213fc0c1018618ec0608023045e021473b808304fd0ae60608023045e021404183ef057239dc13fc27f1d0216dc4ef42b98d9202fc0428021010616ec4e88921080204dc2f688950256384470e8e270572125c1d785fb0c5a1ed475444018b76) (q (ReplayFast.packedGroup 6 0xa047da4e098ed6484a702c2d32795270e4e1811f022e2a226bec28d1af9354e6a986e09c030d341ae8c768193040c0644dfd808e0642190c5ff28360c826fdd39b2d4a0cca6fcc60f0c1635126f8c3431b4937be792847720a937b63b5840e9bd717ac66d4bcd977a2f326f3c03b01ae05dc9938156928b1ad479048fd837a1e022c6cde711fa25142c6856b1cc123f647e8247047639f42b58e789bcf379c81090ad0ad6429a6f3cde71bd608e4817856b220537ae728856b1dd5379ea5590fa9bcb0d9cb0f405d87a601726f0c61905d619322cec3d30b39377e1a3818c9bb70cfc1524dd98c32193228bc5210a2d375e28a916a9bab021425693889b2f365c7a88f3504f23d2a689c6c30739145e28685171a2537460d58fc89b97372c5468505152d373ea618141029a38526e5c51529ed371e53b851515013716175839c93b73b9477486cb1d6d05160a289da9b7f0a148c483029b7b0f842748673236936ee39081229b73184caee4db78ee255349794db5861613c44124db384b2296a6d6c55309ce114478c4daba5a206226d4c4c907a6137a6d2c6191f19368e7e094649b434a149c5864c9b3b06f42b24d9b868219fc6dc4d7985ae4e4a4efc0e31af1266e4cd89df06aa0d745204d99868a0e826cbcd97221609f48444d97850209ec83e4d95a6e6005cadd4d9380925a82001c0dd0005363e20a818a9b1717ec3ae4d8983ee4a441554d8783f608ba6c2c04523f135f602193369af30adc38a4d778922105c9e84d7588a213126b9c4291d5135c60ce93b09ad703ec6b54d6d8b9a47626b5c2cb25d5053e06e814f00cd359e15e96c49acb03d40384d63882e0aca6afd3e104e9356e225818a821704dc084810a80af015c07980d09aab066c15a87be9aa301ec15d87149a9f12a49e04d4da5ca4a6a3aec2bd0eb93186224807298b756a44e79172989715b42b3901e9847281c28a8a109837288c60ac61314f52e2e308860f17152f463078a1c979f092412190aa97832f44630834d182927e66088ca3069a316a4f9c9f3179e0d7461149f386aa0d4c5df49ef97a20d541a98bc093bf266cb3b8a649337266c51f49dba08639040a38f84938f59cc60d485790ae0d4c1aa967e90af145460f476d867e271a35fc6bf04fa09e477b46bf9de209ec7cb46bd991e047c57944d9aab62a3a02dc05b022e046c55b405b943e047c4fd401d8aa25ada007c2eb001e27e402d867b05d60c446c584d9271e00744f9823b1b5d016e175800f13f219ec18881bf0d7a1afc13b876d0326359c0ec87090f62215c320928513be27cc6eb8dc500b611346e388d187523aa242bc2eb0cf60c4413b876d1ace003c4fc8dcf03b21c3c3eb80d70cf60c4433f856d1a9a14a42278455082a371c6e2849111a11db600782eb272227e22e9c1010ed90b0600a92ae8253374433d867f0a59003e6a889df02520bac6af85d302520b0414689ef0cfa505400782ed05ca0bac13b885713b611f433d8d6293b7038433d932b0e321c3c18c87d7027e12fc6be848d21c5174e09482c1051a27bc33e867f080e174a334c0d52655174e4ef812905820a344f7800f1a9e35cc2e995bb1ae1174e3208d79051a199c6bb8d650cfa505433282e50bf619a44198d6d0ba616dc9f289db189613046aa46698d7a19a40d581b10a8d353e175800f1a9e09dc06a8d5b2655353e33d83191b9e04fc6a78d7c9ab704a41758d5b1abf19ec18c8d669ab704a4160828d13de19ec1758d5b1abe11dc6b1c3191b89357e33d83191b95356e33d95bb0632373a02dc67d0cfe461c2f594ec801f0b94175800f01ba03546c293131abd003e4ef800f05d609dc094801d1ab6363c02d8d6a9ab70a344f788578cfa19fc203c04b07e10b06175801c801f003c094c2eb052e007633d8d9c801f0bac007801d006a04a46b9842f0292019c38187d70ad635d40e68d710a8235740cb8386839b11c4450412984ee277c02dc1490399007633d83191b15003e02786670cca0b94175864113be356c0078d851b1e365c989828d006a357c4f78d89057a00746ca805b089656ec2e98d9327ca11dc6c3401d8c82365c15e8d5f1b1e277c281801d00b756ec6c984770bf632e200ec6411b2e19f433f8277098256ecb2d8d551b26065424d847710ad003e6ad89df0c82199c33282e505d609dc00785d50ba6016c2528d55003a101c22581291b423774989814f1ad607360bd884482530654027803502520a3c14b8d9b1b56369c15e95ad029e3694a5f8066825319ecadd83191ba2372c6b38149006a05ec094401d894a484c015822c801f277c320804f0cfa19ec172800f00b64f9411780a11b5236ac01581e51b3600743148da30b6e358a00ec6411b560af403d8277098256ec6aa8da5032a17ec24d92e2801f277c32082e505d63664989828d13de36b4160801d001e07326d6c62913e6312e33e867b1896358e66f85eb19a90b0632089df1ab6366414682eb05ca4c4c4f7804f04ee13042378d55032a358c6ef8ded1aee379c6de803508ee126c1604d639ac609046df4d639b6a09046d98d631b5a36dc15e83ab08ee59f26dac04f189616e42258dbb1ac636b46db814f13460af4a5f4d5b8c8219f433386650cfe0b941f484450ba6356c11795531b3336a41208d989ab719f433f8015273d355633e86bf05da) (ReplayFast.packedGroup 6 0x383c11b8e0ca04308e47d04949929240847288239205d4f06437817b137d4ef630d9012a01f071480753bb868e0a929d9c6b323cd4ec6305930aa743142c76a539f8156019a9c9c2431cf50cc60eb966084db19e4198826c9c770cf41b3918f1c754e262b0805899bf4e2469f85ed19bd4e262f485e319b121964328ee32e0646b29bdc6750ce219dc2ec961509f1401666b93e316e9357e1678d5e90cb40144328ed2a6e7187492c536fa49619b42d6535d8aa613b282dc66d0cde149c82d52a1a5420c328bfc58903de16aa001d17f22da12748b6904722f23f2c0018eb0a69f06f4a3383729dff0204a9c425d84ba05ec0ba8efea68f3d6c0bd9046a67302d4036532b8dba0dea426c41b109946a68d091b1082e46f26bbc47d0076105c1d48d7723520f5a786c07700fa3c3282ec33f066537be6f7905ca1ef1a1c87b4dcb80f601dc03e8f448a2f145c6e543d989ba00fc1ec5327aa520aa298cc6791fcf1354269802c9f0f011c10e4f798d621ad463349ad935a067c0cc81a51fcd26b64d6819703423e1a4d6c9ad1ef14c46257846ea61305bc96ec4d502213c460418f1095cb01e496e4ad9836a0cb415c4ac5958a2b645725307a6721a82981c36725d70cf419951d7a39a475cabb52e5823a4102971ca1b25bf045c55952d3a3021e6c86b52d1896a1922967c6df1f8e1b82960c07b05621c52958d04f0a1a29ca956d30704a12bd630d8af520de514a94dd04f152e147c66852698ce219d42ea5267ac7a2e9c3068d429b6f083c4c98ba38bc62e8a508c6c32bbe0a543264441868e110458e811b1421328612183888fef17842be8e4e88830d1c19f8ae30d6a2c442208b2f0f73183c35c8779132511061a38b1106862bcc19f8ae30d8a499c3d087790f1a11041e18153112e2b5a220c3471b6e2cd4650834315e60cfc5718b272de62c0c2f4850907f212f49798389195a090c3fb87b90881499e1a38b11067e2b8c35a86b90c162ce2650c343068e32845794db7868e0cfc5718b270d8659bc5818509162236dc3fa94910aaa1564a348b3c9cab39541c15261912e50447814783869a1e0c44b5253924a30ea926c555298d490e34285e70d4521563fa8799039e499c42a85728a47436c291523d87064c449804af595ea16a291bd55b09b3136408b8b1ea44f183c71a52158bd617bc6374af5a092085c2d84ac5958a2b6656c8af506ba2b1a895d215022e44aa90aca8d023e2842906c6b5069a4c7a56cc353069a2b62905c1cb2d854816b698f90a3b70ae491e8170a3b3072ca1a51c7839e071c5764d098c1234228ddcc8b0c3e3232745ce8b20a546ae15f8adf023627fa15fc11f022e291a15dc2bf057642c28c4ca03039e2b9a8c3c1752d8527e618889b693e727cc4fc4d5f8ce219ac33b8d5ea2d70424973513d9c2e152a885c35d0da143ee1ae8824a1ef1a243418c08a1eb463c92146018c1e18026bcc0f91af1170e34585c2870f065c1c34d4f837a353a875c68d2b95219621088649eeb0d147ba507f8bd641fa86ec4952c6d42b601390ac81370d1404d4e999d321e027efc23d275d390e24b8e429bdb112c7ef46678cce37b26b1c4911ac525de0fa8976934703544d148c385d6230a183c141060d08ae277822a83c705d40f1502d8c3240b2820c54f208125f603b897ca1b703bc2cb4b6983e22da2859c60f241542b6009920ca0fb1834b1250798c22548274cce992c69418e0a096c8a05b0d0cb66501f867a4b3a80ac5632b8d3fde30b9570890b15442424fef87660ef42754fdf894a48d27dac33d23253eae07585969f4b11149af4f9f81d653d24dcc19f137126f613d89bc9f2b01241da83ec91a30e34363462b883623420d4c1a90d9618aa7c2c4c10c2e18c420495708ae315c48b34ded8cda19d46f64f5185a608ca702d4691c0a1e027a5cf4b038e073c5784f4bab2a298279bce2b05593cbe0e594e68f7b1ef421f48938ab2224a2abc5510aad3c5630c9012809b17a40264f138cee19bc92e853f1fe10ba619e82e89def1a4c9294ef5845e4f942c485aa9de3191c32292911ddf102c2ed4eeb85de3ba630b90f49db704ac27a4ed5a60653c2765c5610c293b1e30c82eb1c565b32760c6992ac2529c9d294c4849f179c114824e9d7b11849e1845e9d7306c49de44f586ba0bec27a4eb583960462026c69507f20132759c67d1f3d35e62548d789d5319041d04e8ba6225b0a744c5e9045243c2743d02d0c953a162668e83a5324f626e2c3431b8939f6b4980a10665170e2c0861f0b8539e604791db051539de1a0801e8a470ab4151833f1e09146e28d850f8a1e148a28dce770a22146c65f4e7794d2141c5354e11a1ee193235fce110d7e3bd2736d0eb22a93986962876a9cbf07dc72dc23305a60cca72cc34102ce553a72bc37322a9050e8128fa3028639ba70cce190dc1395693083089ca71a249854e3b86ce386492e4e35841e38d271cc33d1fdd20b635a82fb105938de24884be927f00ec1ea893f012538d641786b9100a1de48dd859e9c67142ca784e318a0a36a2717c3530da138b691f8d989c57086c10e8619267d389e36d81bd096a1592711c6db096a5a9270fc14b258d0e1e0a4838695d3045c08d8ae88cc715f434886629c3b177c34292d49c330e7c1ce8fc70dbd385e0b881b70a89384604386bf1f2a))) (q (ReplayFast.packedGroup 6 0x336426d8cbb0c02338c17b808f0c2215fc12c82890a761d7c193881302a6180c231888a8c0b0b7c8028b7b1872336426d8cbb19c618045f282590a76154c17d832702a613349c4854b23be51e229dc57f0c221e1c3c488030eca20542d0907908ee180a16fc6bf05be50641b38781200a33541d6882b107214ec3028ddc99ab136c16f941b19a940168c486be9bbb0eb48d98be085bf0b7c6ee9004a6530a9c7084605875a18145bb5005a4e60b7e99482de9f8b19fcb7a42df98661afc16f8cd595fa045c53642dfa3122dd417b84db075a154c66b8cb504b23f14802815306961e0466a86852ab2160423182df23c946266f884da8d7f1afc8c48a72a8373c5440354199bba4ca6a0d8cb4a3131afc53692730c1e299a821c5e719a91afe08b86be9333144461846bf8d7e509c0ee9189062614c482146bf89b63c5435f89990c0e366c99494190c2214845bd5329a8a218445af8b7b26522d4aa28cc6f19b230cc994c1cf2b19266635f8d7f09b63c541d689990d721fec3bc8837239a570c5bd4999875a4ca466c46bf89b63c5435f88a9915226645ba46bf9afe1afa4ccc61319691afe1d6899917c9051e35f814701b150f63ff88132c4d509e581852114055066acc8cd8a2e33c14154515fa30a3f2a7dcc1930092278a7acc1d703aa006c0b393309eaf0e4c9674f559eb23d5c23984711ea93d5e8af847d1ead3d667ac917108ee458270acfb91f32090c70a540b8d2e0d142a9867f1e325064a058192a8333c644b88fe9068a154ca2c867f03ae50640c894270d2e158477f94370c720d7e4b0830106bd509e34b8ed1296a4102a0cc6972817012458952e38abe50da686c31507492c4e4b083ec92332ee45898b5291f3370448c4759a58a3822300c21116f5136e26d860106ce1e043ac8cc117b6330ca0c8cc48eb3180426d833d06ce4d3447c92512a3e379434b8d0d2c8e19eca05821b203e06dc39c923f07421d64a83852b1e624b8aa05c367269a547c34b964710ee0a9c6f04d0d86ce4d3419e942703aa21dc6864b63823e2d8a47cc4db0c0223e481f8315272923e626d860111f20d9c9a683151c724e5490b923e9e23158437148f9916e0bac40348b786ce4d346cc8f7503aa252c80886de913f2c0c2838afa8c03227c281946d116e180244fc8b718d623e434b8cc1113e21545344ae781da029247cc8b71982331c47c8837113f0eb444f48f9a39a2f6a45bc8f9116e136c788811f15cd3c4633d8556916f23e4ae283ad287a53b445b88a910561ae440187dd0f4234aca05878106963c4245bd4ed075a18646ee882b0ff6200c3ee87f51a56502ca348e990aaa531c45b4d2b8bc634aaa1ec8f90cf6155c26d4f11ab520eb48d18ab28037006c7884eff80363bfa98cc01b26313f9e00d8fe69c77006c71d52cf80364b3a57ac01b15e93ed600d8fb49af3006c6bc4e1980363862708c01b1c21375600d8dd49c5b006c71652bd80364af26c9c01b1b25353600d8d4c9ad7006c6b5526b803649aa924c01b2491412600d90488fcb006c3f24ed180363b42a1dc01b2add3dee00d8f7aa0c3006c830488f8036223a267c01b099d3c2600d8f08a873006caa4543780365452a16c01b2a85156e00d855aa023006c8084fc780363f1a43ec01b10f9451600d9144a853006cb405427803658c217ec01b05f9464e00d9192a7cb006ca30536d80364db29c6c01b27194ae600d92b8a65b006c99651078036441a814c01b20511d6600d8758854f006c153513b803644ea8a1c01b22854e0e00d9382a47f006c91f520180364802068c01b01a100b600d802ca3a3006c8e848f9aa3223e4a138cb30c1e0f4c9f25427875a1324a138cbb1bba5612a13d519075a56caa0fc6191d31506e3058cd6901b203483554198bc649eaa0bc3d315ed136ea1784daa823152426995ba89b7136c300ccc11962183c66383ad2b0a32fa2cdd4ff2ac6029226dc60109b65394a8c859b27ca183c08f8af6a7cb0eb441591a50fba194c79093e4a81732dc7188ccc9bbb183c3048cb889b7180447c8ddd2a32166c26d4ddd8c0223e42a88619068e1b1c1f495190a52166c6ee48f9875a336465a8cd70c16561466544db91f218441d6882b234a200c10884da91f30eb45bd8b6f11f22dca2cdd519075a42641e98cb305ee166cac253f384b20c829f5c0690a914f9665d8e3119a118063008c33185a30bc1d6860f07a651b428191a5099230c2300cc33187230bc61696ad0bd61802892c20f0afa0bd4ace91248b37166c2ca956aa7bf09d478282cf0dbd22a630888a88c031804ab253d186860e921d6c6b10d660eb467252b1a89e13aa1d6c3ad0d66331408d8a70a5370d04a5c5099998e592466c43ad8d6629c42a783ad27a2045c580834102ce59ac84c4ed58b3a55d46d44d7fa5624a6a6bdc3670f010eb69e883670f0235fc9e88f130d663b5433d8697075a25fc6678cdd17c629c4114812b1af54e9e07880889dab1acc671801b1afe158c2b0855527a20d9c9a6833d247e0e840df86b3199e23fc76a4d7fa7a24e9c6e083672a3e1acc6678ce311fe2f8c2988a71025635fa9ecc53113814f4635a86b3186d3d3600d8f4d222609ac7f350fd89e6391a854d0a91dca08e487e4eaf867a594ca354e419c823abc2b58eaa844f0bec113835b06114f2e2f194aca05f) (q (ReplayFast.packedGroup 6 0x48ce18a92329ddf3bbc32254ab86f60e828ebd6e7123324642f782889233246487b94ab0c3217ac2f78cdb19962f7ca568c6f0d4a21043d091d6a95b5aec30e8510a65f4cbc91954ab8bd617bc5ef964516e952a612c8132a94f0064a0f54a581f23bfa8ebd1d70c3a5544b2a54a1836e48faa4ac3471d65521e7b48192a8ff326c81c86dca8f3011c0c954738b0a529c1d98e64a8e3179c52f546f8bce249a37cc6f921d5352635886b31a910e2e1c586c6966f179c59b54678c2e4d12a31c3e728c551962f38cb6a8c754042d454618d661fec93e860d1119148e83785230b61516e5d98f20a8a74bfcad3545199621932a13c22f2d36566aa06cc9b08b5502e05d92aea80f1a9437ac8370ee255e437a84dea7e7142c62253a78a2a33ba9c4d05329a220dca878ceea5ff326c32249278396249a97ccab30c262bda586cabd0c262c32978d5e702394ade9ed82a8a4a712dc8f9524f87ce41220f9c67503e54916b7696e50b6148f62f389c283e707cc2d54139827247ca919d15d003235e6b5d8de11af237128e6c559298d471e05e80cd03bd4716a278f6908c1470e30786091a0546ce2538644a3133f9c2a64e878c0e3cfa4cbc6b10ff6497c4cb8859096e0b647434c9d8bd6179c64e937918a9410e82190a38bd6148485150438d4a20fc3fc85eb2146471c2bc4c5398a615648214c538ab2314a48ac5eb0d3e48cc2f38914a2f7179c64e51398d6243a2899c4a90c82130c77f83a0a01f17ac80746058d6a1812874c5eb2b0a410a851c5e7153534562f585e71a29410e2f38d289a2b2a6c08d8d14a01f179c6a04cfb8bce33ea629c69f0bbe314a802c1d5068a15440b0818c9baf179c6eb4f8789ce11442754ec78bd617bc8214e8b85de1932742c019247e43a40684e83817257b2700cea3048e42326f5c3431d8d379634f85309bbb148428585eb152136d633f84cd0cf136b600b846e9a8b00648148dd89a5f19cc6d649eb93d612dc640923299ab4bfc9004cb18982130c0684ca3ad4621622cacdf90b2a3402640c5150bd655f25e7c6c30c8d27ae34189ea955b17ac65149eb8d0e17ac69749cfa28619124ccc565036e152a4b5c5db0baa12c4b334945854a3e1c15449258bde37aa48cc69f0bde17ac8bd48ff8c6210242ed4803899a200a445c1bd01a1221e3098e7890734bcc4e79322902742b401648038cfe3a0a3afc3ad234631ba3aec6b10d663512302c6b318ad14462ac850b248913dea2d8d1489b73b9c48f8bcf045a4522109c2f5190107a618a917c8233222c26d811925e2414c41a88031866084c61b411989b6222c28881190c0a2ab441c82fb06ba1a2408f81e90efa21646da8cbe83d3504c3078cb08233136c445868920a620dc41a878523aa1dec08c835d05f625acb08940d0612296c4cc81e909421a241d689452272183c304875d0afa20b427b8cb28233144408c888b09b61d7c08f8c2e8ebf414c41b8afd15ba0d74b08861d2d760eb489c8ab289b7249444541198a220a2426d875f1232249447f8887238a204c08c81cb0bd648f208cc1190ad217aca71481395fa072c40948ffa0a623fc401883482330464a0384f115f524961448cdb0d120eb465e860f0bd64c2a48cc28917ce2ee45648bc723863a2c0e28a2e8ebf54643af483993d63302418c6c10c8d1d7e288883105121a2426d883920a620dc41a87850ef623fc17d88270616595cac4875f02ea280a3afd589038a1d7a47fcc1d15ba56445214839960a31dc8078a7490630a245f38bdf17721a0c41c89448a23144441889192386142c665855311fe15fc29083ad214637c450d49199232414c41a892510062464556cc33155a30da492d053106e0eb45ef8df122722d0a48cc55305120eb461d8cdb17ce339434486090afe1a9441b882d098e4ada418c831124a2464b56907f22f524664188925123241fc829883523aa26668858cca9233144441889250d1230cc4cc89190696221a48cc8771231266661781bf25f2156461849258512336cae0889f841e2c1a418c51105120eb45f38bdf2d6a414c41b8831069644e45a18877037e1a0c5ed92f90ab22f72418c2891061222e1448be717be41fc5dc45118512136c4458511124a227c6bf81730ebd249614484db111624942884887910e30c2492cc1d1486266452191cd106a1dec618812b226514461448c77187629d4492851119a5249617d940d027a563244fc88718d91d7e17d91cd12d6475c745940d106e210425087850f42296cb77932305621d7a445c28909b620c64188be69073183c5ec4831910e2f723bfc12b05f60d743bf925490070d748ea92db100620923bfc77d0efe1e14401c55510060c8a409c1190f061554401c15300b11d7e07188308c0b227c57c44db89b62f1c26d8e011839136e929834d124a2f9a144c4db0512181434b867f0ebe0cf41b3934d1bca591c92887810466153c80a8df11d0a3abc7d493a701a11d7e26d82890c0a1d7c401821b284a1a5c76582df247e133433f946d102618bc3c0924f1fca254a409c54f099a19fc8ed8f0b0a95200e26d8df10c091d7e26d8f15100e136c3028289099a502a35fd3e104e518169a982888c031dc4b554327869a4fca16fc5632a3e06d402c42898d7e0b7c66c828906ce1e046718be519be49ea144c2df0c0a2c0c8028b7b1872) (ReplayFast.packedGroup 6 0x215c16c8bef1b3e30248e648578c3228443198857179e4c9a508c69f062253ec837861903fe4acc1548a11250a26da5f7cbef2cb2145441c93f297df43dc8299407107e1fe45838e289783006457a8029002641bc30c834305d65aec95782a927363c14742914502d23ed24f7c11d0a91135600c8af5005211bc26a488d8c32006481490110c8d13de2f384f68cb327bc5e045d58cd64dea27cc4f90bb607dc3b644f78bd613da283c9f31cad12862ea84a10232141c4038e7922d23812283c1190942141c2ea867f0d3e196444686172de60f846de95e3209a19d433695d70a060c5c0ee961718fe586422b8757268646dca38946f2cba55fa446c65909423f4c5d2869f062e0774a378d8d21d1196608c84a10a0e175444690a30cb1223633f80190c2e5bcc1f08eeb2bc619d433685892bae50dc76886df2c2e37748f796190d8a3aa232cc4a10a0e1a7c32c8315272a38e481f93668cb345a45d28d7a8bdf130c74545d5894217545f78dd718fe201c2f386588bab04642ea8bef0942223477480ed0bdd22365f784a1014a17be6eb84a118fe1a9441b81190a0e175430b95e30d3e5ba418885e7111a3c842f786b31b9a35a423b8d0289ab13542b1816b0a99196662e86591e4132a678f85bb011b32a40468fe097df141c00c81190baa185caf18eeb286e19f45f7901f28d605b429c90110dc52fbe2508dd70bce31fc62e888d1e41194e32986890d0a57348038beea2d31ad435992f518b92c9679086530d121a14ae68b25200f56cc6054c7f8d0a31fa73cd6f307c230fe3398f18911b30fc446860d1a051aee2f585e718a917562508d148a0f175408c85071b7a140c35d45078a0e128480745078baa128408c85070a0636f473c4fd38bd645ea73cc6b11c0b2e948744ddd8c2e518c10c4d498a2a34922eac5d50d7534be28a8bf88d77128428386ba983305bcb1546bb97665a7c2f38d488a0f1284a7594d10bce141a32ccc3f0cb117562508dd68a0f30fc73c8d028943046428384a11832201c35d94690f0206f4317869b1c0a0dc42ea82c91a5e192a60cc119094259ec6ee8507100e0464250967b174a30ac6bd4b678cfa48e2330cb3116cd05866588161282200722c5c3150739128660c8507100e046400c84a128761a6c31787811c0a4d3c1b885d50bb60b242c5864b1902549c389869f062254aa250cc190a0e201c6158661274e59645c682dd0942479a60cc1190d76306430b80190a0e201c62b8f85200a3a126cfc5152b7d198660c95df0a0e201ca7d90f704060f1c615866128b51aee00c869b1d3218bc3c0836b0d760da4658864b247e102447f81e11fc9315e05d80b9017a075c1bd8e2c98332e942838807185632046bd48578c2e16142ed87d50c95128642b8515124106a625081a893e717ac4f94b51abde4742592c5eb17d92b2e658864a924b1ac43598c1890c358cc5c7860d1a2d141e08c801918ae59eca1d94fb2bbe0f1c10189250a0e21846778acb1725218608f8ac310c22ae2283cb51168e2d242838660924b24945988b070ef249047e98507023e367c5924fd399de349435c4925924a2b3456a8acf0d6618348034925823e33bc5fd8be90d662492796c60d17e1367e359860d1055315e5d28c570bd62aec08b8a2298af1a7c62b8311043604647e98503238a3cb459882090ef2367c35c4f2d843617ac4f08bed15a2023c7964fd39fa61de459893729af73c84344937298af45a42f595dd0d6a1acc9168d7b18ad45a69b98503271227048b453898bd6047c568537393c24bba8e2d4ff23894a9e2f58c10a45b17ac3ae51698bd62fda68ec5eb1819317635a86b318b931fe3438689180530fe309860b175519666818c3f17dd17be3ed87fb0cb21acc68e41198bde0464a3291690c1631fa8b4c1190bce337263fc3ad2b0a179c6664c3f970a31fca548c3e9cf31a94a308836912b4adc152475fa86e5a9228cc3c70cb1046608c85190ebe154c73c867f0a5d04662f7869f0a321d7c2a98e79003204642c2861b20de518c7e682032852140c58388948ebf39e43af85ef0b0a3f3434f820322d235fc5835169875a2f8c5ec8bdd0c1656124cbc0eb055124668b490e0912b0eb45f18bd92cc62ee23afc5190bde39e44cb889528321d7a44ac5ef1cf20eb448c94191129265e144869f02322f7c5f18ac917ce18246f88bc70396265c90ac55525c939e634f8019245a50ec0e885ef24a6577c10194fb078e485473c5253a4a62dbc3058b78a4a718343098cb8a42b0eb441d4e79875a2f8c5a18ac917b21834492ce7928ae0b64929475f8512249490a83550bd61d7c57e522d8bde22a491683ad0ee617ac5988b74a45b17bc2f58bdea3af0cfc30c943905520b941bc516981de0aa212dc25b254e3afc2168ecc99935a9c755842922cd31ae8b484291d592466b5d86311bc240b407784c48deb45fc10c46598cb2574228cc919003250ecaef820323ae14642f78c6b19922f6ca5682f5245a1caa28cc91923ae577c10194fb003250ec30b86f50a32141c778958317ba4dcc669522d847e1dbc3bd922c8deb2464aef820329f60f1c00c943b0bde5ac434186f520a547365838bfe9c532f2c56691cd17e9196632c84de8cc338a43309388981343dc35288370fb648ac5838c089c5338a482951d7a65e475aa56d30517b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bb40e78a0a89ab073c4fe44d18c1209aa250c13f1fb5104e296917c86db0dbc1b6932c84d7527498586870d12148451a41e5a6da0cca04ec5511f2647dc0df809d0ae615547a641198a2a142c5fa4069894e12a499540538d0e1a24600400f801e128430c901300a6003c25086190232079403495e304d64a0c1f082c108265862135c0530b2a1352034c053094207946f0800f0c32046400c826b15ea4a0c1f082c10026134427c82e527164c4c22d85072b5a104c81c854f019a01a42a34507851a004c2ef80cd23ad13e61f092830c965a348fc940c83cb128434f92330232130c029800f0942186434f801906220794826859509aa2bd4b7980130cda47e44db86410dbe450c36e44d589aa45a487441e5801e128430c81e509f2165434f831103ca014ca8b85f884d7014c13541e58232014c00781e505b20b0426a859513e63272204c6191a590b061f095d683cb014c250861903ca2f3c291826b89aa44e480741e580a653ac25b84a10c320ab486d95d72085014e25081e51bc2003c30c81192cde529c33f869f0622014c1a3855304d618cc20489f306e60b02204c00f094218646cd805285833ea42044053894207946f0869f0622003c30c81192cde529c2ca89f306e60b040298633081213e614a8f8c881318649f391210d4a1962029d1531bc2105400c864b2ada456c17282ed26260a349488409092a03447a9910d2192065403b80db057a014c12086e51d4611f423984492b5a460a160c4a103ca3784a53859506e6003c30c81192cde27cc34f8311211a13e400782c10c664acc2e685d103f236d2160c4a103ca3784a53859506e6003c30c81192cde27cc34f8311211a12840f28de1294e16541b9869f0622003c30c81192cde27cc32582ed0582141c27c459589420cfc6d2800e84d7128430c81e50c89087633b8671291249a20f2c4a1001e3c5413581190986003c25086192cde07941a182eb2d76248c00a92af1bd507961358119001e128430c966f294e16cc13b869f062227cc1b9821d05ca19048ad81e52192176c22682411d4507960fb92b3221a00ac0f295bb22a2126c6c544f98476432210ec26b0942529c1b9800f0c320464b3789f30d3e0c44261912109f2179c3628bcf0c3a165428185eb043a07bc32cc23f219117ae1f184ec8bcf4f6c30c88951c5607dc2f544f984d61284a538373001e186408c966f13e61a7c1889121048a4232135c00f09424cbca0d84a102321304007869f00320c4413582e50c8240a427c876d089a49a459b89d284d70cfc26186192cde22540fb826b0bce08742f5c043136d179e30c84c31782225226ac5eb19f6182c2f38d3c801f135425081190032003c57a8653805242b22fcc3730bce19648648161847e4482007cd150d3e12840b08de10622046400c800f15ea41bc009865305da08b48fc85170bf1194e6ec84a0801f320425086bb05b2194c30e94a702c2378400789f32c224a9c3798aac801f128426a86bb001e155a3b6c1f7256607e43b646bb894205846ec46a583ee4acc0f782a48ca705847e884a08a0f192c00c84a120520b94a5385b31bc209dc0fb92b303f200ac0f2876d08de27cc1b9915322a2456c88684951b150586250869f246612840b0906f0232006457a869f0622141c11880130986375c8fc85f98a5a3ab412090d28bbf0bfc59b4507a0de19f430c858529f6577c3ea928526f6474428386411ada26da283c6191de10586250869f2466046426084b7094213541a38619003205847e98dd7111a40a428389150d7645a42f585df0ca62c9467d82030d4a182c41b88411a3a1e143d085f8911b04640b08dd70d3e0c4426084c3096e135425089eb1812080c4a2888d122a177a4a2c61d0232130425083470c324e6cb5285951f362512604c2831dad2456b25836f0ce231fc3708555122927ae25085938c32191a283d4eb201e314c48a41618d3e0c4408c84c109420064a5381612052190464085932522549c9348b370a0d164e25094a70d3e0c4408c859313e60dcc28384571c01164e27c844b089a5b420b0c4a1294e046426a80190b2618cc2a881610aaa27aa491cf05128916561b989f3245a1a7c18881190a0e584422892a7229a1a242ca4593990218641a3869f0622302449194a70b2627cc1b9912104923a8a2c9c9231062130426186190b2608740f79527224e09247564593868e00546fe9479128a164c77f4c09854a2f060fb8ed68bbf2f042ef91c325dd2f065e0877910821a945f7c6890d0a302a5e0d2f3260a2efa491c44d1246176a508c99b22a91356250811909aa02e405e84c31a891356250811909aa48f4160c4c1019e186431888ff0c960b8c95982c11b1116562ca8f2090af05b48c444f78686186495b88c289ab128408c885709ee135444644f790ae128430c80191d3213da42bc4a1023200645f78af510ae05a417f92e12611215e2508bef02322f0400c8af500262844957885697df17aca3a4b37a0520a343b64169867e00a40099439232609a40b480d09423375c87b86a510821e845f78b371812072c50883829813047c6484befa1ee046425086a5106a475400c8af5005241bc0098a112c22496c30e85551fce2fbc32588312b7615125f7c01915ea004c8378fe7005240a40b5846f0a9928462f3865890af577c10194fb078e) (ReplayFast.packedGroup 6 0x4674210919899bf10ac20c91ac87a3337c1e88d18983f394c60849219242307c1a9835517750f461e683d119fd337e1e783d119e130563088c1499b7151c2a686c12b6933260e58a549943156469b44a189423b9a64fc9ff06ba284a2bbd4cd047215da64ec14924092f2640d93ed087310e45e4843d086210dc7614b51a8ee49c4a778b50991308a450649859e3e261420e8d0688732f2421c843308563b8a21ccec90872467a5e4cbc9191210b42178ee699133b8421a91bc9903154c1f44c5dada638925a0cb4122f92dae5b5915c981330247374b3f967e35fa629c86507452cfe8278b3e989b31342dc85bb22dd313686685b721b1097e12f8e750b6e3a02611d0ed21ce105c87c4c09a19a108c8684bd39be63bba5e4d1a1233a10ec762426f85ce0e3c13792ea97832f04a6a8e63047a421a5e0d0c3272641b25dbcbb7047a3ef25dbc13f1f592daea0e8d7884bf16e412f4b55a0ca3ce413e90b0815302a411e90e7083a43b2432c0bb0196076a12dc25b10c92d4693894e096834c6c7584b258ce619bc5a849f393e62c9421d842d1d492c96758842f22c529766648b248ae315c452e8feb1d552cfe28f8509152d2c967589179084645b2576cedd270e4e7256dc2591729297674f84171d49296e06792d694b306f49bb8d9c940345bc86c85bb230127ce8bc8eab086a45824a2c3e7112124562668151076a152a47cc47108fa3daa44fd1871e8d225e28e8cad2462473a3eac2d50dbd1cbe3048a5c8cc32afc08f8b928557020c03f82aa8beb1e54737437586ea17d452d45078b02187c83544f98c323c5a268c6711e0a1a1c36f44138c162d5218bc6c50d865a5a189cb31172d09863598914844b153c2974151899a5ae402c409d844a054404e850b152908961128151013a142c51a42278d121a8c41b8771166108961128151044d0946306860b1439089e00786b3044e183472942278d12003c3518945106d08960a8869f0626089c04e800f03ba08946118251001e072c8234251823e2962112c6890d4620dc0ee869f06261acc20982250d821b14729860b140a46fc0e58d1b04061982113c00f013a054411386b30d3e371c3058e52844f003c2a982258d66140c276904f09a20f84b2141518a4202760078151013a2f4c51d822504a22d32112c151013a28ec112811715a908960a8809d14763c5408d8bfa813b054400786890d4220dc3b884f9013a04ce5988a26813b054427c8a61001e1a2435088350ef620dc3b8809d149e0d344f9409d867e003c34486a1106e1dc434f831702a213e4530809d09aa1f5430d9305040621043d08f4b03ba1cba04ec277001e1a2435088350ef620dc3c28173013a293c17d834d112e5afc099822706162b6c112940504c1027644c800f0d121a8441f87f9013913e628384f902a2003c34486a1107e1fe441b8771022e4c14101820f261e1f541608bc08a0f13e40a8811715e113e627c889f001e1a2435088350ef620dc3b8815111f2003c4f98b310a0d23e640384f9801e1a2435088370ee21a7c982820311f20c5c27c48f9801e1a2435088370ee2046c0a88f1509aa345a44fc00f0d121a8441b877102a2227c5988b6a913f054444f8c9f277a046c64644d5841e4c120a8c15109aa1acc007949d0c1628c226ac00f1402054426a88f904a2045c5574a0191f2054408b8ac691f313540a889eb11f1094635388410f4220f43a882dd264a082412848f9801e201c47c86a710821e8441e8751106e1dc450092f3167e0b74128932494031a9c41b820928262cfa47ccb41001e1a9c41b87712d56201c5db42518292094226ac151140223e4007869f062e077482381c509a928060a8800f0d6652743058bc891f328040a893bd11f2182c574c11b17d123e600788f89403003c0a886a7106e1acc50087fb14bb182c5f64a018afe182410793d693e71a249829141046e56f24e8c0710f2a588a4a2d27d1439248e5008ae914b1198633090188e5f0e24330c2d9046e0a940fb9024882749f452b4151801e1cbc34f831708260544160869f2bbe185c18b892321261984869874f04660a0cb48492382a20b046f24413801e1a7c20944f9abbe13e483782308e5f080c8df4661847208dc756884b224d13e68be95d7212a435c94b89d082a31a7c18b800f128a05440ee84f9208d05460078151128a1acca4e8b2519d5054633089451e2a003c34486a1106e1dc498288410f4220fc3978785100e248c576812b039e32840a846618cc225144f98a5c928b003c34486a1106e200467e48f98d665272330c00f0d121a8441b88010ee223e467e866091f30d1c007869f062e313452e8c93128a154c47c8c08989b003c93d4c0982563f2a5e0cb01141e5a545874b258c16046c53d4aed944653cc5254aad883a3ac24f9c11715d927ae306860b168926f609d8dc1017206b46d5494582363222491cb9929e6313248ac60d0ff505769a1813b02120572446c60b156921f64728b5a89ab135456347d5965a045c54e4169804205a23b6c36725c50cc61a183308e733b1c66f46f381aa26f235dc28919b51a9603c8f0c8d0f0cac6af4659865e1ce22fcc6b31ff117ae9a6887c858f0b1c77a40c9829a03222f3c0e31aa9177e3e392488ba303ac7d845cda67649aa2cad18f2871141e1a68b5a89f313e40e5952c89f3)) (q (ReplayFast.packedGroup 6 0x146c1b59425068a1a7c2e2869b1d96171a2e2c04d174a49cc2e245c7a86e48fc0eb8d0c8b8b31fc026800f09be201c5d286052615160e88886dc8a37509434f85150dbe19941a290050aa235b226fc5c709be013426544df809a089c2c1804d09be1a245f68b4b13c227745df44df809a146c98585c509bd146e43e86a305ee20dc3b891730a3610fa2c1c69f174a407c2c1867f06ce4d3419e816d0a9e3e346b683151a25160eb2096390b0514869b4859489bf1ad45ac4227801e013411383b1876249cc6fc8d08876334043ae8df9183d089e26f8227260220dc40083b10a41089e11385f31e2a089c81693910be61864175804d0d3e59041d2852d1aae370c1218da689bf17cc113861909bd17ce11385c78d3e230c816831522ba371490b80eb27c9148683f820f299e3102285c50b0a422a522c5cfc10ac9132e5d29272844f003c026822709962e2c7ec44cb809a132c113c227174a54da113cc11044e2ea22c1d5cf171d146e08b8aba89974c0441b8771099649ca28cc643074114561a2858a89bf059c24283a50aaa19aca71834b11b1132e26a88e4891711bc221d2c5290510fe60d8c1517a10e961a294b8862f153c80d430d8a9e05bc48a425d8d621acc69c424f8c1632ca106c4c92d810816929930a82331a7c28b40a58aca3be496840639f560e92026c04d2dae0272030c4a927350136026800f2bbe0184ae6806317d22fec35993b080c7577c04e80a5205a4f14175898700c50296030804d2bbe261c118800f014a2c6455b8229041241c2052c04d0c2e577c4c3823100c233bc0079537014a08141068617013a0134b6e8eeb0232578c336876d284a1b7c3709011171a06dc0d8820904b90816106804d0a3502960528cf3163e2e5c1028d20841b261c04e820d205a4f14aef809d05d6018e118869f00c50836aef804d00c25734007820d0d4220dc3b88b3124fa2e4a106c88516fd046677585972bad0186106804d00c20462106d5df130e08c404e869f041a0bac81693c500c5083603095df001e576410688370d421a1408f8ad2841b1dc43ed811f09be57f45574061abbe261c118809d00c2003c34486a3106e1dc408f8b31041a0bac81693c5011108364468abe80c30134aef8987046202741068515049e0df4007869f00c20bac81687950a522f02030c885023e2acc0308ab4849f185cb6e8eeb2bc619b43b694250dbe1b842b19010841b0134106824e80c32214030424f801e1a2435088370fb61464aeb420d9a92003c7294061879a0182102c2290412023c793404d85820132089c0f305590136026809d0d3e40b446182eb0f2a07dc031c3151d1d0186353883f0ff220f43dd88370f96225c25e94910886122c0ce806100ca1d1c34486a3107e1fe461e817b19590136026800f2bbe147492985f2809b2d340268b43155e2d1444b81c71429013600786890d4220dc5a6809d009a30f430b85c7001e1a24350883f0ff252442aa800f087e394a026cb4d062e013497c811714350136aef800f0d121a8441b8771260a081410686b705ea20d43bd88d3107e1fe441e875105b22b9c4758b85156a08a41278117022656f41868063009a0b0c0d288e90dce4a9426585830cb92b9eaef874f001e2b9c44b860b17562afc114817b1e852d3600788852c72184c79648858d1249dc59843f789c64c5218bc00f2bbe0c5c1fb85f39b7a171432786851b55171635188370ee245cc32d930a87ef027430b831707ee003c3538837187a17142e3d41324423e322e2c00f0d4e20fc3fc94910aaa003c18b83f7293a10fe35986b525ca2d6a1fbd639062f0c5c28e9252809b08a441a877b107a20442e3804d07ee221218bd253001e1a9c41b87711b8e20f440895df062e2e145a2868504522e0402683f90b8a17cc5c34317801e1a9c41b87711b8e182c5a6800f0d4e20fc3fc883d0f76027441b87711b8e32b40df860b106a1decaef8bab045256f41a583a1173a0c5c1e3843e9b8f184c3068b3117e136f628e83ad1ca62d0a6d5ce530a3a2f826acc3ad1ab2378c2118de89b4b1b141564c3d875a52722cdc1b701a10296052968d0b3523963078611168921f661e861316b1104e43e88e50825189628686249b3f274c9128ede9b1b09048614d8b84b6116c1444d89a0924c626bfd60d232135ee9c8938b055135e625484a70dc535b691f8fa91e2135a68338e75046e3a526afd43d299d35563a78d9898bb3174a4e471fa79e1c7a31cd3e127bd0da61b4863898bb317498548fb8c3202ec17282cf112920362f1857f11f620326a2d2e1027606b443b4d3daaf634623c1c1cb0f0534ce6998c070d22304a699c6930d2a34ca697cb9f011e33e268ecd370a0a348a68dc50517f9345e07d84c49a2b3fec7084d0793820164281924c9a070fe47444cff82d64b721e8c3d1213133f60a494c08fab08bcb4987d499f71b548204b5d869a2d72675c6b50d66318a110d1e304421b7a66fc3e3112132762b08544803b158c00e4bcda4f238fc09f8f8297172e2c5e64c5d8d0a1a246974c218c1e1ae22e4d3cf0b912f36680861317510ce61998379066606d419c4bbd993a317257ecaf9282e2bf2464c0cf2b2d17062be85c11192167a56dcd2315b63122481c903179a0d745de8c20909b1ac4af5481d909a207466f919f083e466a426d1a9109a) (q (ReplayFast.packedGroup 6 0x28ea374c62f1546226480887d10c9a3ba430393cb153911e6281925106964e742aa87db0fea1f8c3d0856f096e192c16c949f0702298216dd22b0fb613243588f3f0c0e469212ac179020601e402a849f056e1ba20ecc70b08f2126403e80d703b21c5c0e9820704aa0b6c8ee488b894e222a5b9c6730cea0442592c61927752bee03d940294d738b40ebc1d701a1264e10788ca930314c4b79852c919708245d348258d723ccc985480ba4aa03623ffc68f061259c4412472b85ea08a49508b308deb161434c8e652236033c16a92132ac11b3ea2e88e71d81092e1148b3105ba092a2dec12b01b1167e2de8e2e864f183485a4321867a0d9c32686470742407c6bc863729490c5e101804c81b3036457d811714d5036606c8c6d062e5b5c665424f86ba0c8206cc31719960eb42cf8cd3199e0c9c5b986cf197e4ef457d81cb01b23344127887281b3333c06c8ccd075a1a14007824f26151b3e367811f15f51b3e1938b73062e309c66545ff85ba3522193cccf0c1a09dc18b8ccb01b233342c0859f19a60df44c083ad17ba027417a8cd120c218741938c31100e2bec2f2c1cb10e50c9e30683268b3f0364666859f0bca49645ee45e581b2232c2f2872b0d9e216440b80d9199a333c2c0824f0bfd17962f28c3101b2232c18b8ccb0dea3a5c395c35517b91bd6129820305b209e45b9861b1bb5179606c88cb062e332c17b83530dea1794367820310b2217c3c287a1113e59e49918afb04a60b6413c8b730c364eea37ac0d9199a167e30f8cce862f03642c8828919a633342be8ccf0c12083c2f1859f0ffe202c2838bdc81b303646658317024a334218bc0d91996333c30486f50c320eb433d8cb3105649041078993216630c418b8cbe8deb03641448cd319962dcc5ee95c30ede4b6c6678db314d630c4403811715f503665ee80d90c6653ecaef82030dea41bc95994730d32334400791be8deb2f7406c862f19a61a3c667861d16e61bd46188db306ba53a237acb73199e1834aef94fb00964a1caef94fb009603643178cd30c2e18c42c2867d13024a0c17e9213164a19e434c8cd1001e54da06cc98101b250eca7d86172bbe334c02582030e565aec37a8eee8e572f7463695510e550366665812519a21a6411a964f19962f741448cd3041e333c30482f52d762dcc10d95c320fa1dd43b7876525b636cc618880715f60364145808f1965036616c82490c9653fc4a9893303ee03626a4c209050d34e60089338913f1e843c6889e9a1b085c2e64d09967e5bcc28b4215842e08540164d018066019a677cea3219209048ac4cbd8e7a3cfa503ca09142621f45034ca58c2e3294322947d095e477c8da4c9f993e32f4769823f1ce932f6124823d21e1327e89f8e95048242f24fecc9f13f932b675d8cad0492090485d4cad9d2208fc7384ca18c2e55cc6504ca390ee0d0c4cb4ca188de579c25786e2991356b48da85872b76116a63ec05500fa125c38a4c778d8224cc3264c4ba4961a5c8984c41a25e437c11e8eb6971f08245c748f1809601244784271900e09c261fd2ff08b530f6a4686290c89307e21c862916a12e365c6841b086a391a60ac167297219ac90d47598eb2484a5f8ca2904b229425f7c04720164ed48fd94b897db06ec0854bd181764c5a4ebc4171c6d127639287ad09f612744eb9022979b00d4033800501ba40aa5d4d3430276004c05c91f8968b2d145d48bab046e35a42798e0e975739742798e0c9753419c121823d29b12e5e0d781b12a3d2e4eb65814d20c6052c705476b8ed651fa5a2cb4509e63e5c8108e12971b41442148e44971707dc0444b878c823dea5c2d4832b752e0664489fc8227186408949dd832627740c84b5b89422d6c0a0814d1c2608fc7074b5b976e39ec11f8e9a894312840a0814d1c4913a6a8e84e882274e44089807096b34d2c0b88ef90a992d3605d93fe969749d4b6f91f2968b35a48404b1f9ea20a0c9284aef979a2ef44378249047e04f47074ae79c9604fc7c542e185c2103c05e8aee957f3b749c386dc9087210c9fb4abba29e28a255bc4b5272d2ad6866849d21a9144e63a8c8f194e32642898cae942b0f8461f85a891b323641cf4997932e22524eec1ab04c9261e30b867d07310ef676e8913081e0ef42a249478b0217e2493d54f0d8a152a48ac4cd0cfe4a6463e46678cce4a2c2d448eba49e30fa474cb39023e348a472cd1f023e2cd246cd3670739234e1448c768b3b1674aba8e30912f156434686b12b5e251c42948938d6256ba446c6b50d66293a3dec3cf0f7a1fda442c57d27551e5e358879690fb328c87545138a261a2c1fc85591e01215e62590a4906b32846a54801836e3be229dc2590a76425a3e5c0cb019a18ea3ddc76d0dbd1d46015954a8e8f086c11346e7862a3712109c68904261972092c00f0dce197410181250c1246fc5f846e7801e197410191c08d4f0a2465e465d844e027232cc211011e3cd22e4c5910b9113460fe84d082a3153c0a845f3a0b61aaa194c3290cb1148e30d852283530b0c0d444f785d613da2e3c0bf10ad17161be89268a77084429d451b8d1a224a26fc1971bcd132e02d861128e9089e113800f09be1a7c265861905d6507404d851506d64044b5d44cb809a132c113851b009a003c26f8807174a18bc3028bef2615146e113800f09be) (ReplayFast.packedGroup 6 0x5da0acc19b033243248b58fa281d70a0481287e721a203ac2b690d282130e1c7fa40eb850240940848fa30332017c0a1804f00621f9c86880d311ce4334248815901da42e407586ff258242c40fe847f00fa01e48678ff5021a364a23fc03100be0a0481288e7219a056407690b9009e04247d181990fce434424880d3028603ac37f92c1216211fc34390c881d7017c075447f80be0a0481288e7219a056407690b90fce43442488143009e179c37d80ea821300c4084934082870a0401886750ce202e46d7810b02850a0605d80bd01e239bc05a938d10b504b601886750ce219dc05d8daf04ee09ec096426da0ee433a096c26d216103ae737874d1346137c79c40318062434c0968f3901d605de23f9024825b05dc05a80bd151602ec38c9025271a42e40968e6f0e9a20b4140866882ef05dc545482d825a39bc018814d21a51c6601890d308ff1f9c12ac56d21a104b601890d30fce434407880398ada4092018ca8b0fce4344069812d219a2a7479c803101e2409401c90cb08fa00ec4eb87d30f821c1c44c4039806203c481280f321722a7479c87e721a204b48668a8b01a600e423990cf0a823fd40cb825514fe436201cc03101e642e454e8f390fce434409690cd09221d34069847f20ca279401c447f806211540798a8b0e9a1f9c74182890b4e1932018ca9d1e7204b48668a8b017a02ec05a8e6f02b240949c6847f1d1e40943f390d109221d3406989e5016a02f405d938d217200c40698719012609dc13d8173216207749ac8e39277d11fe5458a9d1e7205de3f390d108e6433c23e890b2195056679c8e6f00621f9c3a681bf105a03f454a87090e6a1d243e182d913461bec03b87e721a2124402a80d3113211cc23f90cf0a823fd40bb819703a605643df834f26f1226606980931c86226254ec0e901da1f8a4adc34b06fe179c1d1895a952b40940a48e6e825b04b42e5cf3901d2137e07689b6825b2a2c47390cb0e9a1f9c86880d308fa2a5485c80f7204a2a7495f90d9025a244c0e690ce825b432c3f390d108fa435c54580b91b5e172c74194410a7e003c7fa8cf929022fcc26f812d1f452a7681291af0fa52a5654587e71b5e02f416c8a95089e26da54acedd1c12173c3254a8b8fce434486a856b204a03c407b87e294ff11f486583b5262120b63a686ff10590a0613b828104f641947be90b08e9b1f9c86880bd082a1d34869842b083e432c9f790cc91332264867474d8fce434405e8a7f21ae10b43a690ca94ff1f9c86890cd0842435a3f1c7e3217129a673790cd14c310a486b4a3b886a435a472c43d21ad22660bb88818a823fd242ec19d033643546a790c890b74ebc85c482d8292268a3f3c0fb217203d43f1cfdf1cdd1e0e7fa8dc11f4515ce8bf93a289fb0c5446c420184023f9a23ac09d1956305c1a68c62844b15cc472867f09fa11d41128c5e8ae711d462f941b1a3e046c55244758ae611d46538c13069a2cd40e587830706054c3cf87f91a0e23923efc6b50d721e34366820323ce4f4c16c825316491f661a188948fa30d9c6f096bb09525a92374c269055111d623a84fc8ae713f461385728cc732c46f045739a7e341430783808a37184c41544fd975a304c68286131a8e1accaee4475954a37c408d8d1e8703083c366436b96c62be408b8a6885b72b5c08f8bfc82672d145e0408d8ab2451c875400d8a4e140c54a88991516003425b84510982023453f866309fa2aac53085730a3648fc1e98a3b153a0d74a7d8617236a293c3238675067a37ea006c503152a0034555813309fa2982099c6b11bc228ec5138b310ef21dc474386b8801b04cc1e3852715162a542648381001a18bc5308aa31bc21a4451d8a271662047c3ba876f141e2014403820b149e2a74b60857b236904ce2938a8b152a140c91585730fc62aac3bc800d14c237840998a3a811b149c5458a951132140c04682db155600345cb8b8714c20dac6cc930c811b29fc2258451096e033405c80cb0a4e2a2c54a88990a060f4c54e94fb0c2e2ebcaeb91b5154619b49ee84750f9619040068b9714c23b441b58a3b036e366411493b5011a283a23ac89920c2374c55584750f2d13f60068aab0ae62a5428184fd096e146c1aa8a3a8ae7149c5458a950a060b6a27ec00d1556149c5458a950a0613f493a86e889fb0f1c2ac868d0c3a43ac42d885d0fce1fe427e94c70ae60fd450781bf08b61f4436086c30c32521a3e8c3c72c3216c4374ca9d07a629fa006c899001a198c1c0862f0c6e18d43748a9d23e6185c02b87d1078e116c61f83bf23691f461c086351132003433186e9153a47cc8148a2714fe184c30b837d0a4e2a2c54a84c90a0619ec91591a51102223494d8f4a8dd30e043178aa30a4e2a2c54a850314fe11e62be85e31da90e062938a8b11322a54281906108f20e0453f46638a4e2a2c44c8a950a06130c53f901120c211e41c0cda91539003634b852715162a54264850301962e5c38b81bd036a0dbc9ce9469149e223451d8aa305f61a541c0845708a218f453f95b3153a575c64491b503fe446c2bd800d103e11d48f243818d2a0bec1a584c90dd20e041e387990f4220b4331857b236a2a7238bc5630dc10e061be838307023d2c16c945f0c991ba63178aa30a0648ac3f187a10fb21dec3ef880506961ba41b78a4f1e06)))) (q (q (ReplayFast.packedGroup 6 0x24e13b804b04f64cdc8584039876a5412005d0d101b600dc085809321a600e4865842b09ba44740a18709001636ea01cc09321a6434401b8039219e11cc24781d3086e435a01cc09321a64344386809321a6434401c87051b1e00c41b88719810a042c4d18541034306847fa47058126434c8688037219a107c24881d308e6433c1da95e721a21c3486941fd89221d22049c1fd21a2036c01b8719219a113c0c590cf08e6024c38287a314fe02cc47380d3204929fe227818b219e434483b90ca8e33434401b84910e32432c3a4c47d082e074a38cc1fd0062115403941fda1a200dc0858e6f217e432c0fe89a30e321bec2398731219e021439490cd0e9243542a08ff503c606848124749821615ac24e837f20491ca6223818a83fb43440fe8e6e8ddb01dc08580310202069c95296cf055e1c9c77f870720ea40920d0c1790206068218dcff502f239bc06a81030216432c85f80c921a2434c6ad944d1346068637d86fd0e621c1c0ab81790062068c0d090d5219212b49f2910706350e9e018935f2d325b8a0ecc199020201440bd803700fa042c0188db1021e1c9c394920f0e0e4a743a49075024611dc26b90cb008a114c1f59699074e43540ec86ec905b128c018882d14fe39ba416ca8b219a128c0188a9d0df61c043d6874b105a05cc0bd8f39155736b4957482d821600c455290cb21ae18ac86c864110ba279485c92bd12b620b2552c4a3006235d254ec0dd006643340858a6100cd2a56955815695172a2c7378ff5094600c42628415070d2a2e251803114ff115c26249df82ea040c08590d313be4b1c73789e321952576081819712b9279608582cb05ae42e44ad90c893c70ed402284532a09277e2b690d101ba15a406490d5219607ac8668427070d257639a815692b7038c9bf493f8456581c9634937889e01c244cc00f1519216e21890d6806b00d40a7482d836a4322379d2851cdd0dc66308e6e863742c437990b882ab067c08587250e621efc8968155055e0d6c18d837121911fae224831e8fcf4a1486547e38dfe1d369a490d68e33268c06a900c8e2332542f18c92869f129c01a90cd00320144085803101ba06644d99349026a1bec62687310f7e353c15790c901a20d3c0db81551fe90fee737810b134626dc4e992cd1e7104c63d6872507f6002c098470fa1a6159e2b390d08e1b159c86a470b8062277c15a90d9227643221ccce6f02161bfc4d18f39073226da343ccc9140519a6a2f93e88bb34d7ca2645cb8c2e49d4a2084b5287e4d1226fc00508e20eac7d786fc897f5a64820447f8fd614921edc42709e60a0638889a28217042c14043d78c8242e20a4c40b2199042e0a490d11266434c085902502823e8c8fe85510216409486981411f4647f401881ad1f1e0f5c6e0819087334dd44e942a19b5e0a841cc89b68543012401882a113c63a3a0a4c14907af4e4414043a3a20e192a1bfd1851f450a06140837f1f4505261408fa302920504869414985023e8c0a490cb252e0dfe09f8e6e863b547c296428182164614812426d88e6074a0fec43b21ad074e06d89e5012505260188149082a10bc0388e6e82933ce423e810b204a05240fe80bf281e074c13241fd821640940ac847d01b607f40b989e5223907f6085902502b211f406d84bf0fa61c1c88e810b204a41140bc8ff483a743240408083269a3fd4858831d126d05263f18f3902920044009804320ca435c2cc80eb1dbe11f401d81d303fa43343d4844f07b6137486941fd82164094384911d02e605e46e88ff483a711f401d810b204a0fd41d48d7707ae31343d28fc70f5a43546b184fb02ef4cf47d14159892a124c86c8fc721a9042e085813d1f45052601891f8828711f449f410b829239bc018814b0216434a096c031021745949a090d501d6115c0744105a7223ce2075c071006300c454540e98ad64342069c56b21a900c6018874d0fce4344140902502b203ac86580d31cde050c5e680350df61bf4398870701d23fd4085911d21de041479c410b8502409407481751fe903a607590cb0e9a1f9c14080d3028639bc5e686fb0f4643442a0826c81a70a0481280e91e7205ec07590cb0fce43440748f39025a00c4140902502b24474382873101a645ac56c8fa327f63fd2069c7e721a203a479c80eb21964474385874b01e642e40968031050240940ac86750ce2034c05c8daf21920e8c1bf8aeb03a6042c7d1812b158d04b607590cb050240943a687e721a205cc0968ff502ee03cc07490b91e7200ec23e911d0e1e1f5c86e90d91c4e43241d1837f056a257463488510ada1244869844f219905de0968ff502e603ac8658031050240940ac874d0fce43447378143179a00d485f86fb21de3ce4398810581da42e41bf90c922d6055c0828fa2825b05cc07590cb0fce43440968e6f028642fc2e5412d82e603ac8658281204a1d343f390d101a603cc07490b91e7211f488e812d0e1a1c3c37887d721ba436471390c906fe4f1a075c031050240940ac874d0fce434406980eb1cde03cc07490b91e7201dc0bb90d311ce11548668055092205ec0fe8189006e04b4048870512b61efc86482b71c4e43620fec281204a03ac73780e91e7205dc869817b08aa239c07980310cea19c43a681fd21ae176457f948b189907f685c902521920e8c9b041778502) (q (ReplayFast.packedGroup 6 0x512c15790b915f6098c76c8197105103ae028825521a502ae86984150856107c865831f2199014686a805101d602ac0978159020e3022097d0d501d600c4b4c40aba1aa03ac0189699021643540ad8e6f0066037403386fb0e621c9437f80ab0072433c02890cd092e015403e81591e7201240bc8fa30202066409787bf02ee06dc0de8ff521920d6c88b4179a1aa02ac0ac8f3900920144866810b02b639bc01980dd00ce1bec37f81bb02ee065c6e08ff482ef01fc01c90cf092e015403e80310f7e0abc38580d1217212d486c8afb275a42c20adc0ab01d600c4039415982f6002a096c0d701ba17d479c40ab806202ac25380eb098902ae01c90cf01d6432c05587d321a203940e641078f2a3ce2055c039219e00c40558105ad324342075c0eb082a00e48678051219a0ebc24b805500fa042c018845108aa434473790d701ca00cc033801907321bec39a87ad0e4a0ff4626913b2192066c2f38d512162006c0db81bb1fea3e8c0818175222e26cc779812e81d7105401c90cf00a2433424b805500fa042c01890cb01d6129c22b8e6f21ae037409a93490032313437d885d0f7e0abc06881b703763fd47d18175069d03ae02890cb0072433c868847101ca43344eb87d301571f0483b40518072433c085803111ce432c02890d101ca02ac20a844f1cde001406ac7030fae0732055cedd287e239c448852880a312c49ad40398072014481280ab1e7205ec0058d5b01563ce4028902502f6002c416803881a7042c43340ab815639bc7b493c501a601442a085511bbd02ae05590d101aa432c0698051204a042c00286fb0e6215040f18ff481a7014481280ab01a6434206dc12d1f4502ae02890250072356c416405181aa432c01c810b006236bc0288f3901b6128c6f69235219a115c02a8e6f21ae03ac157810721b2549c626862b093e11ec09a80ab0209041e251863d25da2aaa082ce6f0f621c5406f90b926ea2722075c03901b6128c91a84151bda433406a90cb010a042c0188dd50ab6438c86a8ab51fea3e8c27d810301d6408a06dc0d521960214085803121a2036c737804f01c2001437d8731020a041c86684ab21ae46147d1815901a2375477f8195035e43547fa929f2192124c572835b02b50566085808521a2036c08390cd0956244c8c28fa301aa432c73780050dfe032c8688e6f01c2013c0188177219206949b2815926da3544858417785ae0e8a083c37f0922041408580d52196036c73780050df61c9437f80e1009e00c481190d50a8237547fa82af00f2067c38a410581fe04040bb40db820a014601c80d500a23fd40bc800b1266021418d405181aa432c08581071f4604042a090d500a2036c8668ab5204613ec39687b70566106c86b40db9ab600e2028c039020e3e8c2a090d5034e0404028807701aa432c085803121a2002c06d81730342124c86684ab03163bfc20a844f055e4a541fd41a1882e12440a1d02309f603ae39687b70565035601c810b01aa3ce439490cd01d6434400580db02f605e48128ff5016639bc6048d010df6041c7d1849d06e1041e083933c81d72a9401c40d5876a00e4085803100924abc0b980d51cde00cc075841508a2434407080670dfa4a740a183f109ae048c08081030f05050e01880af20de364c8ef804900624abc256965e81d7012401892af015e0ed41f593bd1f290356024803123ea00e606a8f39028601040d080eb2196112401c40eb845605cc0758ff505f243540d1810321a6042c96393810e3908ae06a8f390286010401892ae8343035479c8143008200c495782f921aa434c866814301d63fd4081810b02e624fc86589e30acd050e17c90d501aa3ce486984631b5e39bc0a181a101be037486890b9204a56b49ba90cd084e08ac0c38185281108ae277810b21b6197486584dd08fe08aa17cc2f9002e579a17cc90b219603ac7fa810301aa3ce4869810b00624abc0b992c70e3a1cc417c90250ca6055c0cf817685f3434c0758ff50206042c963872112b903ae07583708357041c9a040eb81d61c3a0d0ce6f01c2050a075c0d51e7200c425180eb02e62aaa075c54121aa434c0d081ab01d5068629e89c10062035479c90d303424abca7f90db27b6004c865865d02e2137458e833f2575068606a8f390a824354869817f01d715a481240d581aa40940e990d511020354812817b0016257439089de81ab434c042810b01d639bc17c90cd084e268c0d0846301d603541b842f988c603ac06a90d51cde363c38c40eb81d60eec38980eb04f6432c25590d321a2002c23e817302f23fd48fe8fa305f20dc62a090d485f3036c24984f10dd909ee0188c6081d703ac869810b082a09ec25b89e32196435c26e82f91f4647f4357935d11310be686683a909ba01540df803700ee042c0188db1020213cc1b890d503621204a4b83ff01623134b6793f500361c9c39682f921621e9c3f681e707b23874292448189ba00dc3d787a707aa120492f4371860e4844115427ba1a6434400581791fea150438641d38ad2434a06ace6f01aa050e86990cf0286159a084c1ad0366042481241439cde00cc08580310946131420a80670df61eb44c690d3219608acad690cc8127002c379800b0216268c42286fb0f5a024c85c864121b226348678143219a11141d984a52a7e47b20a1c3af1ae5) (ReplayFast.packedGroup 6 0x409403e810b2d9e408c27990d521a606c40598e6f181200cc03382a102aa1bea003c00701d2001c0ce8039219e042c00490cb007e0144049806f082a115c2258e6f219a037403386ff18f901be03780510072433c00490cb075600fc0038499033a042c04a90cd025a31f404887b10dfe1f0423383cd00ce07b404f8e6e812b00c49af409180a200e486780070932067403e8055025a4cd2037c009219600fc08580911fea040c0ba806f024502469a580510012432c01c90cf000e12640ce807d0216024404a8f39015602b4737804f0fc61c52056c095020d02ae06e85f4812b014400490cb0072433c0038499033a01f406b817b08ee034c04a40918102002404880ab099a3c62048c009006239bc2ec8090815700248658039219e042c3ca8f3908ee29da049d0d30ad2001a037d50303c50146003803101260144737806f013e2e0c866409f800e13bc27d80db21a501be2268457219a13bc8694051815a0abc00490cb007e00e486780070932042c028809f082a019c37d80ab00de4332055c4150062112c25290d321ae0c1c00c8fa30212034204fc009219628ec00490cb000e00c404f935f2199027e085803f015a019c37d8039219e12641fa806f826a12747d1806f2172190462690d6812702b400490cb012639bc04f8a3b01b1027e00490cb007e00e486780070932042c20a80670df61eb415990cd0896074a049c0931f46027c07f810329323fd204fc0931f4601bc85c809f21620af432090d8813f024c7d1806f21720abc00490cb000e00e4867810b0106190486c82c3219206e441990cd013e24fc86994df1e7211dc86b9075097218aa04fc17302f6487c79c406f80620ad415882b7219242c486c808300dd024e01c90cf0012432c003810f00a239bc0ec8f390f2a040401c90cf0932042c20a844d02864332028d20f0e0202b400490cb02161d32004c009250a39bc86b8429029100260048ff5010201440d986f3012300e486780070932042c018804f0066037403386fb0f5a1e8c6b882af01a212a425290d9219a0ebc4d3862108d50146003810b1f464a14737803301ba019c37d849d029100261c386f2800f00e486790d5000e125c24790cd21a200240f590ca801343540288039219e001c24b90cd091e434424d90d90012434c0488e6f0066053c380874b0dfa1e9c37d87530162123401884dd07560f5423b84651e720e1c03f8ff5036e006c0688d6b2162279485c81731db24f6c8324091a1aa014401c90cf000e125c866848f21a2113418f90cb012206ec9fc8029026d024686984dd0072433c0858fa302021e540ad8f388013434c20a831f10b6432a003c05121aa001c00480ab21a1002602890d3000e239473787e700a2434c42d8007800e436404890c90336014486990d50072433c03e8031013e39bc01980dd029e002438082b505761d2c85c801b012606dc79c856d1fea0a3c868817501925a74865409f800e436404890c900a2434c86a8039219e00c40718105013e0ad415d90b9003635f40db90651fea040c0ba80eb250a435c86585990756387c1ec87ab0e45041602890d321aa00e48678055219a041486887eb219613742388176820b015486690d303d611349fc90cb292613744bd40e381ca038c082409fa1aa001c86c84b5012243240cd805121a600e4867807d00624bdc3df86f10e8a024c79c807f008205640b98175013e3fd413b81b701a20b2c9db90b882b3066c01c90cf00fa1efc3a2810b12b615b4082d0b90c824342049c19b021605ec0ac895b07ad00260278008806b109486b400780a243540188007082a02ac082400781224324161819b00a2434c01c90cf00fa001c737804f00660374004d295029d001e00390cb00a2434c86a80310ada434425384530989001e04890c90586066c02890d30072433c03e810b078e137401a8e6f0012001c02a90cd02b63ce4049817708e24f14868935d089a25ea0bbc039219e0eac01f948e82b711dc3c740098072433c03e805121a60244864819b058600d4737800901263ce406b8477012b46bc99a4093882a1e52004c039219e01f402890d3012243240cd82c3006a39bc86a800901ca035c07190d11e7242e486b80930f4a1eb431590cd089a253a049c039219e0eac1ec859926ea4192004c039219e01f40cd82c3006a39bc1d584dd007e042c38a93350f261c843d492cb0e8a0f5423b8f3900824f147b4817304ee256c96390b900124eb46b390b0806b013c21980dd252a00d2048c05121a6435401c90cf006206f407584a7257242c404890cb007e13741d580931cde013c21980dd006a1bf437f87a707aa11dc79c807f2276436457d819703323fd40d58fa28127014486980912196137486a8039219e042c018809321b2025489d8f39010211dc3c7812f82063fd2049c091219600fc86a81bd006203ac25392b9216201440df8039219e0af40499143010201fc7fa818913ea3ce4431847710a1024e85882bd0072433c2fd861d21a6432c26e90d70862024c866844d106213b466240938c5616dc313409181d61bcc075805121a6024421381488123037401990d5037a00c407584a725720144869814f0dfa1c1c0978f3902f602445aa809321ad04be37d87530dfe037402781bd0062129c95c90b1069600e403f969d2276222c8a1827721b2))) (q (ReplayFast.packedGroup 6 0x6e60dc8c3303a63364a7286191ced074e35d800f260220dc66b927d19690736a0c86bb17be0d543478619075a555c94041b997be29b435d811b19821dfc06c41ada9f6577c76083b30de90186146864700c219320b4c1ad20de0baca0e861b03663ba457a96bb1bc212a48378b6b283a186c18a958f0ebe004c25482eb068621dc0b4875b22e106ceb5d8de109522d349a59235032e21dc8f087d106f506b66f08b6b0c3653ec18a840b1d81044eb7681128357545c05088c28353138c1f441a78d3251cc2d641a58c2e28540e841a3867e0b9437441a18cfa536a0cfc209255a45ca0cec3cf0c1e17b410785a309a9066e11a861729f63b0422383b30dea53120cbc34305d624646f04185862e4c120bccb4f16ba2db20bbcd2f164d0576007822482b7416482a841d1ca105662a4858309a64c420a7c561095e41020a1c2110d9904d62938135029e050c0ad86190cfe05620adc527026a080c160820f153d05662a7901b0d9a29420a1c1350a4e050c55441558d62582a0a1c527026a050c55d8a9f2772053e09a852702932aa43058a80826b003c092813502870f844484135842628da098c6352022158c768412f913e1ae2096c4cd076d048e8a2809c821f391c09e8e1a821719b4afd4109927a22c2083d6d90b55041670b89f4820708ec6fb41019e6a3d0c11c8e0681ff182c36640eb919a1912074cbf916622e42072c581064d038e1b2893881c3009c60c40098622002206fcc4d25a503760f88b28807b083c01e40dba28a4baa06bc9932129035665781cb1679002600080090449034eb07815c81930d1462940b38d1a156426485050d6256bc3cb8849109a214c0cd80e50fd2125416185d309fd02c606680bd01864802056c0cd017a033c0618cd481570cf41348363066d027e1148000812f47cc9c58617236a58641df8c3e8097012c1f68527080d025659383f91605024eb0992a326d9024633985a509d501beadc8d1c80d75174a628ec100964fb2033c66d2c9d00ce2c0861f00650156658902923e5013e1aa8e9680830b6441c403d8412288a01cc2330d36522201acc9b258a585a019c60d04b20bec1274031806200cc7768243215d00ce12482451cd100c68a58ea1048e422a005c225138e001a004c79b1401001e6129158800b02fc0db8b73005900060039025006200248658001000a11148688039219e11cc79c8fab0766012408580351cde105401980e100ce1bf494e81731f3e3fd4081812309ae002a018c10b006a39bc00284150066000400490cb088a434407080670e061f5c01c88a1219d002601e90d3000a105401a8e6f0066001c8128039219e042c6d784dd09be434486b824720ca00c437e89a307f63ce44db8047001100c601e90d309ba042c01a8e6f0072433c1d580050066105486b824720ca001c81280310f4e4a741ea84771e724f6c0b9817f025e4b1a01ec005082a00d473780010072433c085844b088e434402090ca800b001486880950001001601c90cf007a432c01a8e6f0216001437d87a320ed00f600083b3242637cc9458001006a102c86889b721b2000425890d5006a39bc07085b3009e001c8128039219e01f401e81a9219100f61c99469119100d6000827b007a434c01a90d10072433c865803f0856137481d403d800200c449b403592664a14000844d094a001c81280351f4606b48874035a1a6432c26e8039219e0eac01f8001089a00c486b84310f2a3ce423b83d50f4a1c94183969921a900060039025230a0002005c5d107e100068668007204a00c47d18035000213ec27990d521a647bc0b993911e7224cc0054001800200e486790cd007a1c9c3e08e4280a30cbcb63403d8072433c8668fa3000201ac0f68415075e125c01a810100aa001c812807d021600c481189b9232a43547fa90c92732419401e805108d21f0c37581e721624f942b0882080a300c4040913b007236bc028406b820200e486783af092e042c0188daf0f5e1ecc3e0920f08d2408c4dc919521aa3fd4864808122760146a25853f10420cbc36c8638806b3e8c8668039219e042c7378033006a29a402881ec806b39bc0008fa3219a13ec86a8a61006600e486790cd092e042c01a90d101c24bec0334041800a038406a4035800e40940d890cd0072433c0188ef921ae390c00c87c320221ec462689a680033e8c01c90cf219a36bc00090d1006a432c23b8f3900822fbc4e940518f661edc9078703273e5b3a020c1010072433c24b8007204a042c02093c51f3e01ac0b98ff521a6067c20c84f3258e04c438e40359f46000486890cd0062014479c806f1cde114cb4c90d5034e001c812806f1cde02cc86984f30072433c08596cf0e5a1edc01a81ec80df00e4867810b00de0f6c869406f8072433c0858451074e298414040519f4600048688039219e433424b8007204a042c6d790db2d3a05fc0c381851fea067c02890b9250a39bc01980df00de434c228923509520fcc2ed90d723e21ce2037c42709e6019c09886fa80a3436c0248009812e4bb2000c1010072433c86683af00aa001c812807d021600c423984711e72432c0248fab015e3e7c0b981871fea067c00480e101ce39bc85c80b3051e0a5c86990b120ca13cc00081e727e900260cf810100122a543934009833e12dc0808039219e433424b8055000e) (q (ReplayFast.packedGroup 6 0x4a343a8936301110dee00b928f0aa62d441f483b903664a24b6e41d986fe1abc2d980d9081e0dec2a99603068a212cb72879502260764038928f2dda03d41c88f51002a308c0c482290e663cc45a4437f8b660364207837b0aa61b041bf91b9226a307a1bfc5b301b2103c1bd8c8116a10dee1a2928d13a22d444e083e886e31abc1c8838f1782546c9738b9281930d247a882330e9e03221adc34325750d3e08d812b1a4213d462343499ea21d3c1ce4327a722010c6f541ab846a0bac81681ab27222f02190d517081e0bac0548e211dca13ec767431f9fde484a18dd107259d0be61048b988233142c35981250232003cb21804d0406209482783e10a06013434f86070c1a59bc6bf96f3042e161c04b93cd098647e216bc14d05ae050481742d7829a532212bce9d1fb906665cb92d8807f39ec7628e211c0600fc0cc82572a2208a42e242bf845228ca11dc2bf05ad08e617c823b04723a3217cd0b7048e39aa16bc9fb0396286215fc1cf038e2ac215ec2e50c6e191a11bc2f52c520d54a5d82370ffd0abe43b8deb25264aba150c5090f2d05f616b817d14a60abc15b82630d321aa45268a2b1492156417a822905421ffc7a8874f209a344c4cd42a1a20629644bf904a84c7098c52282bd02fa0a8215eca45149a05f452982bd0c3e293a15ec2b7055e140c0be8a53057a12dc25e80410d562924523887d078e0f4c52580972bad0af60be8a53055e140c0468a48855f0adc5158a49046a293416b8229055e292c30b904d21fe142428280410be6291a157c2b71456292411a8a4d02fa294c3589125099227045234263949605f452986b105ae489c522417d948a293c305888d02fa27fc15b82d710f617945208a2b2b4a57745258a17057e50ec0f6c5f3036505f652781ed02fa29320f6ca4910f607b4a1d8a4a83db15fc35982b70d2e0b5c11a82bd0a06291444e8ed50fea291ca4886ab008105f652485510b0216cc35982b70d2e21ec34882af02fa00ac01484d304c6292ca4a904903da285c179860d05f217cc1ef83bd070a0f1217cd385148d098e015858105ae21ec522826300820be409a9428855f16041578a4b148a0b5c131804119be0be62ce8a46855f25145238a450b021acc157417d8aa20be40be94950b120c6c52385050992285c30686b32bca469218dc589056e1a5c33d84cd240e5b720bec551056e05f41f98a1682fb292c16b817c860f52d423742f990f6204a16bc2b705ae0be452585f300820c1c2f48a4c862f194c1a4430785f2292c43d8a4528760a86aef8a5304060a8452742f985f217b402042f9856e0b5c3aa85e314990b5e5248a4705ae292c527888d148a0be45268581055f182c2828617056e132433d887b023e27fc1578a5320c2187461383a5142e290441791a504120b743b28815051611dc2fe42f9948a21eca1d95df14a6080c150c2af05410b5e52385e3149a292415b82350a06132444695b314890af62aa855928d2294a15dc00f0d450ade5248a511c6620dc3b882b714960134101930514550ade0928a50856704d429842b18afa135410785e328610abe30b82af14a2007c158861d0c3e2f3c3228a4d01f655847d294fa8563182c0f38a4885430a8412886cd0c2e1acc50b89ff148a221c13082d910b2191c30e90eb14910a8630b82af054229444ff8a4524fa047c52385f3008229242848f3e85431accb318a0525e61dbc3b891d50f32482c52b96bb1462187415042af855e182c007865d040646fc51842af917a1a0c007956680830104538404fa3ce1b3435c82d904061e345b282a480830abc1d6804f0c3a0104158861905660a240dc8a750c12187c53782352d7619142818a55096e512400f8a028567013c30e82af1106418493a8a750c3e29bca7d840b2ac10106158804f0c3a0abc441833f068e0d0c06c8a4314aa01040dc90610d0e167c53a4041867e290c1a18a550d86013c30e8591041e0a2453a80410c8d013e027828914ea0acc52a81b90c120eb43fd88592aee28ba159c04f051229d415882eb068618640dc82af145e203453782351bc2140c25b808d01b10ac61598a1a809f03640278a1b056229d430683ad0df10ace30683ad2bba28ba027c2af009e074c0d9404f855e1f1461382b114ea29bc345906f0c2e509c52a92450d0e077443782d9009e28ba158c88328760ac450d81b314aa0abc1d68a670c1621cc6138686836741bc30b81b285630abc34b8883287629bc2c090610c6a185c13b82b114aa0c9c521832124ba528480f42b186fa183413b8883287629bc2c082af075a21cc2fc868704b2201c52141a78b0a069a157ca73001e220c1588a75051250ec5378685055e1a8a158c00f26020abe41b927d14cd0a861ae95c8852f1324a92415b971a056a033c0670b51042e2088b6b02150a060e7859e84f725a497940db8c5a036a131c5e10f790956256811c849f184c6884069819a01a2122c51f2d2908ae07c9698842731fc69941fd80be15da0f6c67d1b1107ae20a8bc883cf1ac437c4069819e01a20f1c0b518ad00ee01d81fc83b3212c7ba807083a7185c0d641cd97ce06e40e68a2f022e2b2430b811b17b6366c5dc80d925e614343b88f3e839b185c92282030412577c2d58b43209a16244e981b3061d06e60dc8b7511520eb4afa41b9839a31bc0dc8df11981) (ReplayFast.packedGroup 6 0x563c12ec11710e1095e08b824d823e2222122c55107e507ae13b880683b30914b1687f683572c440e58c82833f2c0c5f28c751d6a339a0caccfd15cd053699f82ac827b027c49540c5862208947aa809f17e502a630c82eb1945017e403912a806318bc565402583aa366200bc235004a51b400b807110963594ac54017818a02a4a3686af004a4e44193902d002e270402f850d006247e400a813d0d821b0c0a685e31386064c403839b04e63cc408d8b90829b04f436186c10c0e0094062946d0062005c4e0805f0a1a4e44193902d1b0a51d43ae8193100e06fc0f58459096e4b2209ec0c50152270433d813d0bc60e94a3a413d938219ec1d289c2818b009430b946d018902a600b805f0a1a00945d480a902563f6a062d1b9248a00c49ea40a9804a0c9c00b805f0a1a00949c8902d13c242aa02fc0252722017c4e080a928da00c46c293d5018a40b421f803d020604cc2f1824d21564274114927e826728e455380d31449040e51b8aa11446034e35895dc818b36141cc40a9804a35940ec8040805f46c487682411d9d00964e080250c2e492c8dc866d020e46d401795d303660862017c025249619b48da83c70c2e041c8dc82030ce251b44e080170d5e0f747759453098200bc05480c5266e036c0be92f30eee1dc43f0922b1e7e2a3a062c169004902a60128617237200fc82683aa805f00fc34f850d005d00fe9a18d450ead00be26091b523da3bac30b8107209a164405480c526ea0baca12803f266e036c01740c58c2e327c32384ef09e6095c3e58ef881530e6c9df8c9f09de13cc12b402f82fa130420a837d05b2190491f8195005e031408189a3080602a2062d05909e63e42054c2410be2409c2db9030807f03142798f651e7a09046ff402f806e0bdc0bd951121de35240cf825f154500964e080170d5e0df401f83e927524d0c069802f005600941d9823108be02241d5839b05ce0bac01e89492d3a0eec0808037015100be35789c1007e0fa400b80d327524d0c1be83f1002a00440178049046240b4080808907560e6c173803d12920eec054840b20720ed2054c41508be32c40bd819521de2eaa01fc9c1002e0dac1dc825d2c062d349a58efb04660b5c099821b282a0d6c175803f17260dc45db822b285a310492889db1c4239ec190830517cd00fe10d827713822d3411980171df6580c0208321015208ac4a78e4d0aa200fa099c6af002e0dac1dc825d1df62d3411982d71382580c0d581330736053460f813d00810b5e357875116a20b5c020425d8d5e0dac1dc89c1249619c406993cd08ba00ac1b0808907560e541c782eb26d210fc01e833304b90eee26d8e63048241b21dcd343027600a49e6934a86d7270423083b9028210e41b543b988c2270421c8de10436580c02081b9041e3e7409f8e62829b278401e850d02990eae1d586ae86c308d41b043b58ad2215a0e3c03d038e4dc209ec13d1f390eae5c9839b16b50e9e8a28334874744144e14103a1fa382a080c101020637d41208f268207091c0814399a7aa4dba1b0c233019e0d821bfc1b11f910976366817c83fb14242868040829b04ac0fe8e2082834d0c6a28013137904f609589e1027a407200bc23506fe1abc00b825d029a0e6411483272a364d0ca8b814117260e8c1cd83a6828309740a6821b002e0eac0a08a09023e37ac54283e309d10e661cc8a34864f0c9c10d414d802e0eac12e83b50772053408b8b20829b083c2f18117159e2c24114860f049a053485543b9822e2c8a126c5e304990ed65048a9314f22a442f1902d0cb2288212ed24b0cda5b7435783b50eae4d0ca8b82030282492c33680170be651b41d58617236a36841dc82d907362e4c5048a791442097444343b9937e2d6c02d8a09011e29e21dac141249619c41d583430c360bac8f98d45283a2bd4b5d82a909820b4467f80548757005c1da8231075608ca1dac017076a4b349ed93b507710b5e5c9839b05ad0ed600b83b521b601242cb9247077302ec05e8c4a876b1abc9c88141002e0ed41cd8088876b4f34014949326862e4c86343af841e29ea1d5c01528150ea6050907b1ea24baa1d3c14d176d0b868e9811702362b320a5c6930e55050600b81411412047c4e08a84828303641bf85e9002e01941cc8229074e5b9403882e11752359405d80f10466308c0a581411f010e9e1d18231004e4d0c25043a39cf6052c0a08e3d230a383a1ccc117159d0dfe00b8b23022e2a4a17cc5a70435005e11a801715260e641bf924b0cde08d400b8c0305ea3c542a98e7909ca34a417c83c720d234c21ccc017046a33dc60180d9070e154c946819d1a510e1e549837f8236343a16bc2d717810be610782f883b30764b7282e11039076640d928b0871051e7a88d5481a71d4420393cc802f154400b4031817602f426182ef2261005e0ec924b0d2e19bc2d98345251a034caa383f30436201c0f181eb2b4e190c31e84c106fe4efc00b845d011200c405780a1070e3cc46cb81470bc62a421c3cba10c3e2e7200bd1f9002e11bcb34437f868a36647a89487011107ae925928d07e6086c1a295470d2e19bc0f181eb0056005c202823123f23af41bdc643011107ae48990392cd107662d981d906f6076400b928f0b6600ac01280d925163bec26781ea86f7005c947802b046203641a2867b06f6))))) (q (q (q (ReplayFast.packedGroup 6 0x7ae33e861728d609140f586a4848b14dc08e41eb8c2e006c007867d28d601f403b853d1edd071600d800f009a01d403c80771dd62bd49ed816f1e1d060e00d82eb0d3e01d445b851503a20d8c1b286628303006c30b817f0302037402641818036003c03e807b223d05fe1c292f082cb20dc3c291150ee2006c0c2890c803b027400dc01b003a060c0b2801d02fe09720b2c20905ba007403b807b050a05940e2818110e905963b2879d2649007600e816505ad060617a807700f60b741048dbe82cb00740bf88a702ca01d403e8077099a153c0c086970bae231474c86ab11764ac423d83bd116a184c25e83f9090e35bc9114181803a236c00e801b116605fc45388c511761564346861310a60d54455417f83d6006c122818112620cfc174817e830309142eb8165030209340f5867b003601e403e89af03961cfc3a1874124821ff43cf9305023e0e241c1820305b20d2ca8f8555298e140c4e0893b067e406c15685390a6e44647f64181848a060412b424d830209340f58957067e0914174811f137509360b28697048a07ac33d801b0bae09342a7901b128224c44d7873d04c6143442a424d848a047c48b424583d60074457833f05d2007416b41eb803a091416b801d030207ac12288db222a1e140b286971382140c42a886a848b07ac39d89ae83d7007400d88b30307045c43f4181803601e403d8181030607ac4a6896d132a47fc3c541eb8302091488a801b1262060c35881eb0c1624d2122c1810306006c03e807b0f121e2c40a87412316550423d8245135e24c2122c01b048a26bc4b3424580f201ec30d82448307007403c807d00f622bc46781830c321e2440a918b2a82231c23d8245a98a080c7bf4183803a006c03c807b115e2654459418183020cfc0b2801d0306233c95d86190a9e26c44d7873d138a141479f4183803a0cfc358816500fa01ec0c181eb118a22ec2ac92bb0c322644182847b0a0a3cfc3ed952f1c620f1ca7d88c683d743cc4d74183803a181c3058f8d1176262c4c789af0a0a32f20c0c33f003a006c45986191f1a05fe08f895e82cb007446a801b12e626bc3a1899f13da1acc30586b8803b0074494801d02ca241400e8173088201f403d89ed29ba5b544ea4165803600744b981eb12a20d34642401d80360914403801d0642091403c807d00ee0dcc0b282af12ae24341aa90091ebe06040c1807d00f647c44a18ba5129a15fc891416580f224c44bc8911104e1e3442f910b12c5007603c81650aaa093c00e89311222209c99090fa803b09140b28555049e0934190837302fe150400e807900ee01ecb4783531efe1a2c3478f070406084423d8f29298a246a126c07900f6093446f424f848a0c844bc890912ae093c3cc87852229093e16e95db114505fe1908245049e091403c807b02fe238ca58893082ff0c840b2854100f201ec0bf8373121a0d547fe417f80f201ec1a983731ff9059603d816504e209cc03b8f4902fe40d41578931039e21e2157c245064209c403d82af00f252c2157c07900f6238c46f824d121109c6190824504e20c9c157855911e50abe122832104e20c9c157855912810abe122832104e20c9c2ac807900f60c943c686b1055e2712193c07900f624244ab86b5064a1e344f882af8c1a1ae2138c321048a0abc2ac824f92120c9c4ab416584e60c84122867b00ee1ab48f1837704e2032c0b285430d7e1a6409b891308f60cdc127836106d63cec2df8f5c86d71b2c4bc8957069a24ba1b0cf611ece3bf427d8902866f1544794818127d109ce122833704e209cc0678766866f01e403d900300f201ec4be82451b2a400433d856b1fc6175c97643218cf61a5c19094b509150c86122869700f201f403d832104423ffa190c245064219ec0c081830bae1b1a190c69700fa01dc03d82211e890abe4b189cd06a62502127cf411eee16fc7b1424d91ba1a3cb47401d92622434af889568037006c00e82af049e19ec12685d7074a21aa182c5510a9e22fa126c33d0bae0932157c11b049e0cf433d82af05d3175c7c642af8bae045c1d288be849f0c8412788af022e21e2127c24f1f75095e08b88a2849f095c12789f10c16269212bc607174a0bacac783432d76378412b8f05002a05343ad82ae84af0bac1a188c3276a0aa2127c607049e0bacb5d8de120de2ebc2918f05276a372a127c607002e140c127860d222a1e1479f89c4849f181c00b8503222a1e1479f88f2803b007446a855113da093c4a891150f1220548c5928d13a9093e00e88d50aa20d1400d807900fa201c0b380ab066221a44f7866b1b063f0425687e4803b006c4fb86b1003a241412b8849023e1f3c4da824f1121095e4828613133d007608f8df11369006e12b801b12a244543c487cd003a235408f85d7136a2244127867f0a9e4864482424f878e01f4127899e803b006c4a891150f12205400e89d5231627b200ec3450cfa0c1200dc33d06ce3c4c1b088d502ce252c889801d066e1b7c00d8f5905d10d862eb8f8d023e26d212bc25706420d841b5811710e90dae1b085d7022e0dac43c91152be61e1a1b5c33d049b3e341264361864e22bc1b388ab10d6231434a812b0e561e0423d4327a22a0bdc8ba8786864319ec1a283058bae52e212bc5d70cf60e9412b88a706863e3416bc8bf023621aa12bc2570a9e) (q (ReplayFast.packedGroup 6 0x301a09ec02d027a03ac062805f0c2e199c06c95190a5200bc11c83ad001e08945bd8be50b7616d42db8209016d08e602380eb018a00b411c413d80be00b420a942f2a3214a418a813d22f908e6afc891e827b003c2f4822482630c5c06890110c8e0b2436f404780be185c2d892890b5219b4a3f94210eae4124023867d062e15ec10180eb018a00b409e830d074a08e417e84c302621eea17ecd17246a036432393c10c3a0bf2186c6170b5219b418b96e900be16c4a10800726a60c32103cacf15d62ae41038b2285fb0eb4564833715fd04f630b85a90cda0c5cb74805f0b624a24a3f94210eae4124023867d0ce615ec10180eb005a47cc322845b04b6187492980d9075a04f4370854d2cd20d2c0da923f05fa0cdc5e391a3159104f692986450c3a0c5c18d82d902920d4494d818902a604f21a8c2fd075a0cdc5ec8b43110e2b2219bc229016f1a4417a93050eea1dbc408877b016d0bf657f811f198504f609e833705fa2ddc6a48c34866f2d7c6a48c1c85fb0eb417e8bb92bba2d4a17ed2610bfe2d0a09ecc3717c633749308c7281d7185c09e85a90cda03aa09ec045250a48948f940eb8cfa16c42d4867313b101ce9cc80730b59037e0758646818b185c8bf805f284d01f6016852c80bf1fcca1d4007a6a60c4404e802d0c2e413411280070cde19b48da93c301be1b541a84007a6a6027430b904d0622089409e807d00be3f5401686df0dc2187431b8563196247cc0768057018a3af41e383dd07ca4f0c281800705fa33ac23a89472b022b6a17ec6e10c2e1b7c31b85631962384417e82b71b8204dca408027124d017e30b904d013a00b41888225027a0cdc02f8bd0866f0274016861725fa191c80b9011036a15242a8912a861b00b42949519061a003cb5e430d8c2e495c01695190a520edca1d8abf0cfa3f5418686df0dc218dc2aa833723e603b402b8d591036331c06c8cbb099248ec47c91a4866f12dc37085551faa5464895929b19d648ea186cfd524ae5464294834b061a02ec19b86471c460d46b34912a866f0b6446680571ab2206c8f38c74861b4bf4870402d805a0cdc16096f30ce60c34086867d1cf207743ab89d9063202749a182b6818b027406240fb8c8203ec36f86dd0592230444540eda6ea03b405785b0866f0c349ec426da68e09b218bc63523661852186c10d26a50a16188822500fa000414283f904522f92142cdc91f8625645f28bf3050a5872016c66d2de61a6c30b9283187a16ac08385a90d2e043404e822511823e34186802d03de0c44aa28cfb01bd0c361868316821b185c7e2889107be043433786710cda16ac06e93030a9e3e340a883370eae385a190c6170641043644883510c2e3f141ef867d284a50ec2a78f8d02a23b2ca3583371c2e05ac91f810d1382009c323864d0b4a18dc117895286a30f8430b812c866f185cad5838d194104361ef81510a9e36d4765810d23be385a193c88b24010c96983841329390c86b7696e50b5d0c1610d865c85d33784a1696ba81672094327865b25a9006e00d80b285af006c37242cb80361c6a15bd1b700e90ace8b18aad22d90abe03e82248533183c67c4285980e14245f24273896a4efa138c33d12ca0cca12ec8c91b39095e2f185c08217185c085424f931a4d12126c611042250c4982424b91fa51a2122c69728d218bc4b5423d898a5a6490e4239882a089e2958b50840f17a412541ffac5e38c20f5d03f13510716837861703fe3c141728646830717b4ad24181830208f412490fe830336348a44165848209243208fa080773f5c03880f101ea45e43ca8f5b22da5b948b193470075057e73f8ed30b7e3bb20abc20f1a85053e34b8315022905262b08563247d0456a12866f073e0e7407b811505ce328409086e30a9a18d477f41158d360d240008697022a371410d822704520892090c5612719045634d86970cca19c408a88ef074a181c090812518021e445df4121844a303c6db8bc2822b1a6c1ce839f0d2e04841128c0f0bc6083c08a8f8d05324252090c0f7037e04946008ad12742047c2aa8bf70dc601640a782cb1dfd04565fe809b823601d203ec09f180d01ee30c801f112901e6253859a80ef0d140af818c80eb01dc03a8a631be22a0455486b31452146c9208b31147901de8958a8d155201d4531834500ee28a4403817d150215449468a9f157614ec03c8153167501de6138a9f02922a045468aa90d6620ac3ee8e31152d01d603b807b056e01d454f912b184e017a03dc077151a44ac08a811f024201d454f8a81155201ec6138a2880f7006c35a860b10561f7435c878d0d9a2a3417b889b212e4f8c103835102ae2a5c28b873524560f2437540758b2201d203cca290c1e2fc4404935480eb2a0454f8aa900ee01d454640778566270203ac20f2165007630b82032dba16242d891b9284e2ca411c84552489006e00d801d0d121a0c03a401d803a0aec00d4075803a006c03a8125125e246ca1d924308f5007600e883702ca1d8403b807b00f237c403e88f5174a3f3a03ec8170ec201dc03d918b030101e63c28079024a006a03cc01b00ea01e403e807700f6060c4d5811f118e15440b385d728d63574242866b1b06360425688ef0bba048c148809a830744544a14181a0f224020b2c1650302060c0e2801b009a185c0f58291032d) (ReplayFast.packedGroup 6 0x186c14a864d094e191c362801d0cfa24b44c680370cf21b544cc4037806e085c8378fe6806f186c14a86471c4e05a41a3864d1ff60a7c00486c520de09dc04080c10032049c31788c1294608bc339892d250a508c4d68bbd10de4f044df8cad021200dca88834d1159007600e861b0cea16ac14a93e7094e19dc362892d131a26643238e270f0200be004816926a6008604e80fe803b0124010943b0c3619d400484d10b5605a433e802f1af6015433a809d061e007403a89811b9d015630d82bd0ce20c5c0b4935300aa027418881b1056d0086004906f00420c02024c675125a00240b4867d24de3a0c04a8d85005e0c3c33a8671082200240b489811a120514508402f8cea19c45f64009830a002401781230cea0122091c33f20de3f042c58ef9096212d47fb8e7c812b06c41398ef924e900be0048185067e41bc30d8e83005e049c57a801300520bfc32992af0bbe3f040d18326805f0cfc0c28009005e048c30d806101860252091c4bb0bb612d42c540958012061474196990c360184066920080c33a0cb4c9344805f0cfc30d84b10aca162c05f86710cea0bfc57a892d28e6199a004c185067e05a430d80090b5624b4017804900c251cc3388699012a0ecc9098df327f2033c325828d067102561888001067e203c2ed8631166e02544db823f23d64a1481b4095807626da030c009005e012430d85ab030a0cfc0b48667013a0254091928302c60184b28833282c70c44294951912aa0892091c33f0c36041c2d580610b2902560b4802f030a2324b5290911192131493a4049a0de08c430d8107125a0cfc83792b503ee0ccc2ca83b30ba900be004892d07ba186c08385ab023a061419f906f02d200bc68685c711f60de2017c11d1ee100260048675005e526c19f880f02de2bd2017c1850cea1614004812302d219b42c3867d0ce641741348d87008a593c017404582d20272017c169081e0cfc30d82250b9a085c2d883c7008a0f9c02485130a52546415682d92152058c40d84b71e5e0254017416381b2156467341238cea0024a4d833f101e19b40c2816315ea23aca3d81d0801306140b488c90cea1614336867d2c2e16140c2833f0cea37ec407866d02d2186c32382ed058e048cb278008836701e40db9200830b061433e852f0cea19b40d9949b0a721b820d9c61b0cda0cfc33a880f033a3b2c2c285870ce6309c1b78e232052336c8f9816f042a148a0cec6470dbe273c36e41858c360af483792b3125a06143178eee830b186c15e906f184e4acc19f8f8d02d24d4c04e8311044a027c16d40ff844a080ca8b8311000208a45e18bf301fe305a0c0c8951e0a0054957814c82f30c544214101801e09aa062cf15005901f6075807d013a089203ecd3119ee182c359807d1a52031468785f301b203ac64a8ff3152501f609282250202186403e8b23068e007a03eccf70c1e0494112867b01d63254601810103964834627807d0a5d04f61aa82f50f421de437b918c82032e6c0758c9505ba2a4c08087992bb504060808d290ee213546014101952603ac64a8b9b05ba001c69a95db0d621e84a158cf681d706046948101002e03ac29381b3027903ae08080eb1a6a300c3588cf702f236e45cd4179830205e469441818302040400b80c51a1e149c2f680d8830334c409e81812b4a34a20c0c10103da05e209ec10101d634d4698813d0d6243045cd41799a1e0d0c759811f0aa22c8a09ec2f51805040611281011a52300c10981850ef2210415d4101824a0892075c0eb01b204046948c03033a33da080c01d01d7005c2938386818b046c549407d8a9e047c687405f815a519a023c04726a6017a023cc91018a01f46458c8d192246ec3458047109903162ac8c8680fb1f1402fc09d191d011e3058c78803b510400381b3061d001e03e809d018a017c016813d02020074003834b00fa011c1e380c5005a05e43ed922b03022f2c5a380eb17f505e60808007069601f404e80c50f3205e40c0c229000205ee9a9831082f34d4c5a795a917a9040603e809d00be4d4c112401d80fa017c062809d26a60072075c2dd0c1a4eca00ec311055d001e03e804701d6185c0f980c500be00b433e8179100e05fc3e3944f000e199c1db95d32452495c594813706661b142a285551a2a08e434b8d4d1292040400e80d902f6081a00ec05f018a01f40bc817f000e185c3338047005a48a492b8137076e07ccae98b2906661b142a2855504721f1c4038d15013a04f4075867d0302007211cc09d1faa0a120c0d2292ba6513c1e386970cf235342bd8949020205ec0c08ad316322ccc34a8b0d09921acc4c141818d220fe46818f01159900760bc817f000e185c01683b703e6011cae98b2906661b142a28555245201f492b813700be199c403944f0f8e031404e813d01d619f41d69253050a1a5c92886791a9a18742bd810101120b641a8801d04fa2d7c8ec8ab2800f01f402f86172bc6001a0bcc05f018a01f40759353013a0c441128cef000211d40bc822917aa17fc5e1413d8a0651b41888239000101f60238617005a01f434b924b285e0c5c2288eeb0eda0c748f99425029101f603e813d0c2e578c023805f278603ac062802d1d7a0bf400782250a2e00bc2db85bb220239ec320818082cb3e9c70785b702ca3eca17ec51703d108e611282291a36))) (q (ReplayFast.packedGroup 6 0xbe1b385eb135207ac78440218076297200ec01d006600bc6f880210daa200c32e40218232003c019801d024a014c350883f0ff2008401788c1029215542b784b70c9218143038fb6805f00cc2aa801d001e00bc09280532c82564c35081bf107e21dc3fc86db117100ce092801d006e054c02c8033001e197410191bf15a2047c5fb4037804200740928605001e00dc34081190cba080c01f8fb6806f0084092801d0dc20d2c007865d006e080c01fd1bf0e5e303201bc6050d721e340078e530a022efa019c55102b2151a017c01d060900861b387c7067a1a7c18a814f1c310076007800d0d3e145c296869f03d100362a781a1021900160ee8d608007000c00380050c2e066c0069275266612d431d400d8c2e007401b801708a2066c0018007000a3be43e5864705b216a433980c7191207cc2c481b7124e19b42bd84c1005e080c225867d074a3ae42f9897f209a00344e18bbd00aa090409f8164801b003413192f304a235243b781331442008450f401d8006001c002801d00661a644708b4a806700740028003000e185c92586cf16963be406587cb01bd007600b852b003a000c00380050c2e3a0c87083951f1900760028003000e185c208943f0b9619bc33684a70b52042c2a78048800b00dc002803f00c1001601b861703364134002800301da00740e1898716ce01843ab803300ce1044000866f1702329408240678c2e19f498a4033803a00ca030c061006e005c30b85b108a2019a019c0370c2e070c030819b209a17cc00b85030006001c002806b00e600cc1a7407380e63cfc3b8811b17765aac5a3407382362ffa035c0370c2e070c030819b209a17cc001800501d600cc5f58b490412184c03940338c2e19f498a809e803b000c30b81f3006e01840cd8017000a0bbc00386c5006600bca10923f003a45140b68334803b01ac019803700c2066c00b8003000e00bc944801d0be600141018617209a0b9c237863b268a0e8c22885a90ce615340a992370ab203ac6e98073082620a47bf835d0bee3012039c6cd02fa046c622406badae00da019c061098200cc033c0030c2e00dc00280612dba19b420882e72792005c2d88455033641342c6403380c2130493a861d000a00dc30b819b209a17cc00b85030006001c9c58097078e00cc14d838f14b646dc403800d140e094408f8001057e04ca019c0370c2e1b1433e83a50c2e01842608005006e033400180dd03e64bac0cd8097078e17cc3ab938b040649d4259861d209a03b400b8503000e0b6446c921702e21aa4019800d140e098c6a4811f143d00ce1708bbd006648dc4e1835d1952046c56f403398563c6c91b930f00b6270c0198581045202dc570406180c232948204061806e017e295801680ab097c0af40378c2e019c01b80050006584c18786af08a2345a01bc7c5000a000c93a80072dbd00be30b85b108a24d12002c005003f005cb4440058006001c30b864d0c8e12a449981f3000a3ba422885b129f616a43ab8f1d273619b40fa96a50f9604dc2089427061e036c00f8345072e4f040178cac803f000c30b864d0c8e12a4003800508a253ec77485a90cda5a943e58411061e0e8400f81da805f2bbc4fe40058336000c0038f4e8007000c33681692c9d000e002861b0b56000c14a81690c9a191c25481d326a62d3431d40058c3616ac00182950c9a24b40b4968a800700dc017800902d2186c496906f00aa4d4cb2783dd06e619bc34c942700be49d464d8005268a336c8e380a3000611541668ac5023e2482001d64f08be1aa4001800080bf186c0b4892d001200bc01b968b00ab041c33e812d23d248a41f5806b12c21a5c5ac927523e6017c2a687cb02e100de30d8169006e551cb274037925a138c0b49688805f186c00f40038006090472040218d22083200ecc9b089649d2005c005001241bc0b4861b013a0c440059529046215cc11692b529f651a432589c7131a455c886915b22a217ec41a400b805e085c0b4800906220274002906f0c3619f40108373138e456400c8c271fce002c00e8215006e3e14652854d0a8a05ac3629029038a3ba444a40378b0a05a4188803700e633ba01bc31122b200041768160803b4a0c895400b86e6002c34e8e61003900860048169000a51a4010802f82d20024188809d000a41bcaef8fcd046219cc3368587003a1b846a981b519b50076000822506e6271c0059159193616e48ad4005801241bc02a81bb036e033405f802f006e007430d80951ee614d40028217015a01840888af4815b19f42c28699263102560b4809d005e01546138169001241bc0658275037a033401b801d0cfa0254056822f0d3a0c44b0b800a815b41bc30d94fb21b6102c15492b31f7d0256017805502d2002483780cb037a06c405c809529f6577c4e38311256633bc9cc84551cd9025601780550c3603349a24055805e186c2b28ef9016100be3f78009038a00dc30d8563005e3f3415582a50cda0c5c8144005837641bc30d8fcd0b62161c4788004806f00240b4861b0d8a0d1c0e280372bbe3f342d886730cda015405690db05460bb43208095017e0672056c61b006e3f3433681690d8a577c2d8867300aa4f9c1768563012b528c09840558092033425380ad014901261278998806f186c14a864d0c8e129c01b85850da600dc2c2802e806f) (q (ReplayFast.packedGroup 6 0x83c9d5416f87a60f3c02386ab008105b6001816b813a3262062c0c50349017602e844282cb0174589416380ba39820b0c05d0ed5057e02e875882bb01741d2415980ba18e20a7c05d2971051602e821c827b01741c5413980ba155a099c05d1d5d04b602e91da82530174704412780ba3532091c05d12c1045602e8328822301747f2410d80ba21a2085c05d2629042602e946a820b01740fd40ff80ba522207bc05d281103c602e920681db017436340eb80ba19e2074d53d1801039e17b8c6681bf045c59740db8a1a224a05bc20f171d017e02089f30566129418f4045a52245fc0fb92b3043202ec3ec4021813a0074010805f003a1a7c005802100a60744020850f001e014ca7586a1107a204405b866101b6047c02240b78a1e003c02994eb0d4220dc3b88b31124a02dc62e811f0c1a2b5206dcac3157a141c5574045906e1dc40748045016f2fec1308b46808b20f440888370ee2003c029822906262cc42e1866080430074022802d0c2e02dc2c295df29f6027400794210eae223c0f7832128e63bbc2e7863123be008474190408043017402090e1098a00841fb881a816f0074022804d016e19b448a40b7803a185c022802d009a027406080dd250630f4007820329d601042d490e1016e09c4615851d064902de02e838f11a202dc271917c81830bbcb704045808a007205bc01d0082140c06080b681b34c8c13c9678803b02743a3804101ae147432e8203003a049406c8b071821036632e8203024a414c41b877101b2047c9828df117ed036632e8203160e2b4206bc05d068a1864a5c40c1809a4e6407a8138816f2d046358425087a3a9a058c571008102b63588094814b0d4c02740978c22586a039c05d0a5d01be005802c80cf072c8ec843724bd017ea7d95df02d257e202ec05d00bd01862dd815c80bf04a433d867f0a2d017633d831480b303dc0ef404180b2017c02e8041035a06e2020c05900ce083c020801700ba19ec06c852b00de0e94030807317ce2b245dc827b0c4901ce08b812b160a13d456e406f80b2019c02e854f0385019e02c87c500bf01bc03381b900e601840378ce117c2017c63883ad012b04f435c40738c1e32da02fc07300be0162039c06f17c20184670805d01b201040398edb1b3630d2039c06f022e2bfa037c059000606e42f183ad283238d2033c00300b1018602c80030511017636186c100b2019c0378591051201845be805d11a633942ff8c3b0082201c039406180ba0254634809500de2dbc1088cb9241230b4403806115ed0256037820f0b22086c02e86c10c0e0eb4417882b1c6a1b343b292410bc61354181865f05e64eac1e98097012a190cb0980a50516221c23e8477214211bc785802b185e396457e40a580de2d0a04bc3d3078e01bc02e889116e20b7402340958c0e016404a9085012e420c23b8f2b051653fc4038b52812f1b0433d8b8509463c2c34c80e8812b1b0430384b708e211f43259083051612bc7858b7080bb1b0c02c86c125761b0c360805900ce01745bc80950b220a2402e8be319ca570c17a868f0ede1dec18585bd008102562c8828900ba2f8c672835d186e201c5808061822e010202ec6c10c0e016402e800306b606e4107804103720eb417b92f320d251143b787630f0e20643bd80611686146c5ec4061837215fc144806104b236cc83c860308ee1a9a030c2f716fa0d74405405d80b20104360800306b60a240dc805d100e0184039c1171609018602c86c106b6181c06c804125be016402080170a060eb40308ac90ab20f0202ec57f075a2ee45a98c2d18761a3c17a84d500ba1dbc61786ef098e4b0a037c6c300b21b0495d40679ee606e202cc07300de016400783ad013a0df40338689040901ce037800b037101be092805880d70ad407382d680cf073400e8bc680c30eb4aee405997ca01645bd83ad1976184c3b982f522e62dea02cccbb00b2019c2a8834723e206e4307806080cf016465d8b0318720eb4671800b0c160a2408f86b919ce331c44f8df118e901861c08c3880b3338c004828900b2339c63a806102ce15444f785551976182c1d687fb10b240cc5f24061801201641448b03023e331c9728555033d016630c80591be212146c840598c3205a41758289014a06c40714055a112212c733403b8076014e00e809c809715f42c08d42807700ec34b803e80771a5c01d8d1900961a5c08f894b165d012e34b811f18b2012c4c992670d99012e34b8b2f0cca186422094b8807700ec34b869b044a012402584c90562183c678404b8d2e1a6c11282990561012689286b7056100ee34b869b044a15f401d8bfd180e178c76a8bf28077046434b806f0d2e00ec01fc00b000d00ee35986970d36089469e820f0bc6568201cc67705724b14b5c4033806a0d9c19e803924ba00cc81f8367067a00d427e4039806a0d9c19e80391eb21b7c019c0330a2900e61b3903f067a13f201ac0350cf61a5c92e8b971e2638ec1b392511eb2219401c837f0736509400182e90436022201ac003007e00ec01a8edd04560a249fe825b0d2e005c33d8fe907d225c4270835e806b005c01f803b0d2e19ec58f942528820e44928961f006a01249c787510096116c31b82a680931a5c7ab8b97011203c4808403faa3e0e44a20403b8f020e44a1f40378436035a019c39b0229) (ReplayFast.packedGroup 6 0x29c31784c510622f3c6cb88ed037a08d40cc866908a208ec6f740e1814e1e04125862f043605ec0708acb05a63b7a070c17b008250fc139800f043617b484a40a78d3618bc053949f2c9d029e16c87810696029c11c800d0d66182ca1291e70439029ea348149014e507ca1d82630c5e1e04a34914305c60b2434d824b0242158402b821b04e60384110800d001e047400683c708b656b418c907281c31e04070831125ce09d2053c2d9049651a402080ed287605242b090290252098c00782730f020d2c05386b30262083408982870272068a098c3cf023b15fc0a740ed8c5e02d406184c50c8a006406180b50f02186430b876d26a6003400782592b450256204813100ca0cfc30c809501da0a94172833904ba19dc196811d0a9904c619f8619012a03b415282ed055604c2076c09506960194101800d0012025c359816f01d905e625e804082df0cfc30c8c1481db003c08990b302d102a61888274812b0254076828f065e05bc004833f031e154c032834b001a003c04b82d90d66479c054413186de00ec098416f8012025c07682ed05b20034359832b067e0d2c0328619022605e4020818102de578c1b6416f80ca1acc089800f0ff6479c2f1885903760894368816e83030024007800d0d6638d20bcc00d0012003c1e788230bda003a076c00901da05ae020800f030600320b4c047234602ca0a7c6b32755044e0d5931f040904060668631159503b60068009001e15fc304832f059e020c129800d0bf2187432588310986222c4f740df86223b7a028c29100a102a6023820502da083c0ff4095835e02540328264812b186404a864c8137186479b4095835e4b64032c01d04c20d0c30c801d012a5464299811301da01d40208169190209c40328ec4803b0bac30c864d05d6026c07c801c81370bac04a86e7013602a40bc810c8153296c94984c481370254175861906ce065c8708b6901de40b204ad6bb012a0bac30c864d005f0d0ca0e82eb0c321304261875f10ee00944cb818104d200bc9cd4025868603b401281871e123db204ac14f0c3217bcb5d8633283a378426080d105d60d0c0c0914501c644cc99483a7023a19dc2a6406785420102026c00b001a1acc00786091e2a0df44178805242a15fc04a804100ce14240264095801a002c00786090d6620bc40280950a06581409a4095801a561c931406b8d661fec42c88490ff21ae43d081b903f606ac102820721d61b4444985590712188c1ac850900d615d2033c20702d603740338e4e809b21243fc9435292206aa006c09500de026c0f4800d020201340f681cb03b6167c00481a4812b025c006809b03d2040412780950151003e00780de829f003c0a740e7801e039a025c00f009500de007803684eb003c15b4075801e01d20d5c00f035505de007817681ab003c06a4225801e0892139c00f132509c600783d084db003c2e4426b801e3de2131c00f24cd0986007912a84bf003c220425b801e1af212cc00f1395094600796a8849f003caf44245801e3f5211cc00f134108be007892a845b003c46b422b801e25ba10ec00f12e9085e0078c50842b003c6144213801e2fca106c00f1711081e0078cf8840b003c64141fb801e26720fbc00f162107d60078ac083db003c59c41e9801e32aa0edc00f1a6d074e0078bfc839b003c5ca41c5801e2db20dfc00f176906f600789068377003c65741b9801e342a0dac00f18cd06c60078d3a835b003c69341a5801e318a0d1c00f188506860078bc2833f003c624417f801e2d3a0abc00f15e5050e0078ae2824b003c59e4119801e2e7a080c00f1a9503760078b268167003c58e40a9801e305a04dc00f013637c4037c00f182e003c0068bb12bd23f54aee400d801e029c0378cab001a003c04d40a7801e055c06f804d261e025c0538c6325e61dd43b7880525b634ac112869b28d21e0460b834b0646054c2a784cd0a960174af340a7801e01bc65583670f0208941588c16812f003c38f406f809a4c3c0078c1700de10240078bb1005a003c17a80df24ce025c10895c30cae1dd440285a1013b0f1c448406f801e0134474806f001e013459c81cb18c6305c38f920c809b003c02680531e2a348a026c00f009a026e6918053801e026a026c00f1faa2ec409c8c63018a050c06f402183ee08c47a88f9a803b0c549e8400f803a02740b4801d014e014c1ab804d0232080c00793070166008420940a780421acc00780a7260254dc41b878508260dd44f540a780a62ecc0804021900e027400e800f0c2e008420a8eeb009a029c1f780dd04e20d8c8a2836502fe32c424691f3071e0e4c7ad935722ee09b48bc401d860a014c00e800f076100760cf8053003a046404e800f260220fc3fc865d024a21dc05481bf255215e416888a4824b0d0c94988fb255213da00ec09d283a007434f81250c3a3e2426084c3228a1b9a092c65d040604940079301106e1dc428893051801067e18280d70139062618a800082e70f7c30b8bd2828b106c2148e73047e3a4a094c697048a1e04a34862f05a604440a281e1096204a2028c2a900a2062206fc07502e6037a0cdc367266105ce0cd814f82e6053a0cdc19b100e31620cdd26711961b320a7c4410c32053a0b8c6c11b4905b664b816d192631ec359816f0e22489a0b7c57f0d66183c0b5869902de)))) (q (q (ReplayFast.packedGroup 6 0x2e405440c38ab20bd40959108817301e403b807d0006001c6a08a9b1db6045c62a941b165502d62f18c008153000c053801f88a2007a053c07900ee302a050c08322f102662ac81fd298d010620b804081271084020408b883a0102041c42300810206217804080ff10ec020407b8852010203cc5e9008101de2f6804080e710b402040618836010202ec4350081014600a88f08047000c011404b83aa01da01fc00703c500ee00180c4806f001c8984035800e0742019c74f179e397a018c0311266005a018cd6508ae5a22016c00f0afa09ccacf4007800e00d200cc15b00810046001800a800f0044003861900e60174322864d0c6a40a41b7854f00a1001e0168007007619c433780110a9e4b9400c90150db21b5432582e301e60792016c0310022001c34b803b005a00fc337854f25ca006480a86d50c9648fc3a7804a8033095464e40078062001c00c80370d8200cc0994037861e104401b822500af178c0074019ac8e004418b864d00c2510c95180570062006433b80c300c2001c9a9804a80c30044326964706ce407c92e82ef269a06ca025c21b0622274a00cc03102c2004400c82c52606001c10d80310faa4d4c1398311211e42540308000804700ac00a808b1fd100660119647002200c4119800700321b7492e86150dc20dbc025864d00ae0c3c02cc21b13a5012e003821b0062591c119863f061e3b7a00cc0072c8e008c008880700320dbc1b386db0c960164b0980570056009c00a803102c204dc6c58fe907e21aac05440198dbe012c3618018809700ac00a8333022a464a00cc0110c9a001cb23833d05e24a8c07980231c22009c0188161026e362c7f481110151004600880310032591c1194019802200c4050867100321b0c72d4019802200c482640118272006419f801106de01e49a5804b0c8203ec37186711f81012e19f861906de002405c80310c8e225430e825300f6547c025407b8c3a00c436a86ab00970894006804b012e17e203cc01106de014601d87168033004403c801900a21b1480a4051819601447be808880f300441b786410dc6190c05f819d0ce202e40658078803300441b780b9019602fc00c86430c820674371867100f301e419d8ff101250066008836f00321a5c92580c72a3d01461b780cb21ea06dca91401980220dbc06580510d8a43d40db80192a4501469a5845708a6201c1b780b9019602fc00c80510dc201e419d867709ca0982028c66f09ca00ea00cc1eb01963df406f40118022591c337803b0a9e3e1c5a6401180620044658804100fe006430c818500e60204870864701f203bc07a861d0f6a05c4129820300a201ec112800d001e17846af407b8406010401886972496547c76e8139035201ec29c808280a301cc30c90e101de05c410187b504a60cfc0a686470c3a03d407c8185008200c436b809513d20cac9258aed0106029c028807b80f633d404c40a792e2049a04cc099128e2caa04cc0e51abd020e020808307d22612041c4e3130902069c18641170e0254371407f86ce00cc4d48d79247d00669a9801880f72c3c5968b3315e207645074019802232c40208031044a0034003800f0bc209ccad140118102020c03f80b50032066c02e88070022077c03d821d045a072c4f38f2480f71a5c92584571a7101760c2833f09f10046041808103362334008403f80320894006800f037a08bc2c0824c8023004401180890406087c001800d037a08bc359860d107500e6180858f01d500d601f8697000600c476580a70072017403d80e101da15440828113006a48fc1a28147043638b4a4394370986192c07e86db01320804b344113a6a600fa082d425280103b601f807b0d2e1aac436803f0d2e01ec0708ecb01da130c8089251286e4d4a076c10501c200fc03d811101da192c36d9353006a1942076c0e1007e1a5c765863f01da4942088d2010bde4d4a082c0e1007e01ec02e86971d961b84b0493eb0abe03b4360945081c300fc34b85631d9602fc05c8ed126a501ee01f8697249600c401f869700723b2c001807b01c249442af80ed0c962c7c10d895281db48fc98e40e1806200fc34b852b099a017482086db00f618dc76588c10006153c2a5812d14d64d4a061c1050fa901ee01f82df0185017634b805d060d00e601f86970062038403d803902c618a203dc03f00f60bac9a9407b81c200fc26180a700f60d0c9a9403981c200e401f8003008208f41f480f5044d03960a28c9e81c300fc6f09352807300fc34b800300623c54266854f05be04b41e18547007236d2061d42f007d029e01f86971d96020c0ac822127be133430c8267014e547c2b1853520524fa49f380830d2e32c4a3d40a7807e1a5c11093df010607c4b2786971d9650dc81680ef1bc101be17b82f5034100fe0188225007e068c10980a7013e0c44032820d16621dd43b788050ef6082c77b800f069600b4037803b27e20392053c03f0426068c01882250e9e0a0c1188f51004e00ac36f86e3001a00ec0a88153131219549308f150a2a2d8201fc03f001e083c007860f006208945d1800f09aa4bcc0d04085862a14c459f9092806318bc0538781010a5094125836900620d9c34d94690c96129c4b5815f03c20442042c62f014e1fc42c980a70c5e192c07080230022087c00c80c3016a021403f80830102) (q (ReplayFast.packedGroup 6 0xc01cc0b9014d007600e8890806b0204041919a803b00142a9834527d2001401a801d0aa60d1400b94590a4e4aeca0d803f015e064c01c864b0c6218cc06f4039931a12fa01ac005000600d200ec01d0aa60d141cd8fb8806b001400b85271fd225c400e86a909c2506c016c12300710036035800d1d4d007600280170a4e50fc94594410aa60d144e88b6b003a003407b941b2bfe2d349748d12801b01ac006916c803b3ac4753801f00d50046a1f8004801f3a8c84682432241003603f91668017427c045909c8013000c002c00500160022002c00d000a08140068005038a05b43098007037600ec01a40058022153c266802d2562001c006803b003a06e400781bf0362035409281fd02f2023c0029448803b00b401d804f048a001c0228011013a0072027c03b00ce0194027406782f20832032c02d007600343098207035607dc04c953b0ff9013e358802d00761fec3fa804f001a00b435c87a100764c940bc81aa809f046404c81f4807700442a780092de60244160402d802200ec004400f800e06fc30981b8801300b40338007001e0034027860f04c6081c004806c809f013c003800d001201d401686b100ce001c0e7806f01b60192027c02d0d62019c03a807b1afe013cb02407b80ea019c01686b10d721e840e7932500cd00b600888910022001c006802d037e00240da8085024a003c0dc860f04d613342a7806708020b6442487cf0e8218640b583c700f6021c7c393e70c9605348b8407b9c9201ec244402d84ee00b4042c00701c206d4135800f0f7206e2037d63b00cd01b60d1828100e9019e0068007037608140338009042a003c35887b880cf003c0068205000e06ec35881c500ce038410a94331841019e006800f040a001c0dd800d02ae071430786b102da079c30e8067096e0844585888680cf00340ab81c5001a183c0b685590d62497c0e0822b0392079c34688530586023c42487cf090e126c16587c928ae0f2c6108769109e23da032c1b106a6085a01ac17900cd00b60038125037e06e4047802d001a06ec06a803505ba221a01ac00d0022153c26692b1000900b600381bf0422003a006c00700190076358806702ee5152006c011003a00b401a806504e6086c036833d001a01bc82080530a9e13344cc80850ce219d407f8ab6810b18b419e80530b1618c447f81010e6e0ccc1c7907280df56b42ae85d51b4501b604a806d04d601bc8e44065806a004400e827304360212022c1b900ce081a01ac02d0c2e004400e95df2cf600d4a7d8585020e01143ab94731dde03b4337863123be019204ac011003a0912036c011003a00b40df811900da59ec30b95df03fa080c79f827f02fd01b6008801d001e1ac41068c210ef213540bf40658a9e44f2016c065014200b400380110c2e02541f083e703e65b742c480c1284e01b487089d304de025a050c02d0022185c04a83e112ee0c840768097805a00440038617012a0f8401a80c121c2004430b92830a9e133402689870216028c13a409591220042016c011000e093c00e8263044a003c01685e30449014e065926c809f156408c40118022025c032826101c2014c04a819e80371ac4264868d0ddd0046027801b0142004404b86b5108e4b6ca09879905ee001c36680a5035a03640e640a5812e1b3435a88490fc2211c96d94130f320bdc00382970362036408c401b809e001c04b826101c209ac0cf81b50ff6046c42c801a8143014c003800904d6013c04b81ad033e09440528168809f001c0dd86b1008e004404b922f02d9004602780a1038a011c00882048143001c02781bb0d62025c05080e118ca0852050c25b009f001c02780e10142067c0d682f706a6029462d81cc814b001c0d68353012e1f7a050c007009e038404b80a10c320d1c052801187a6004400740a584d606e405281a28143013c04b800701c209ac08d87fb10b20f1c05094470d9a039c00dc01b042d028610195d704e5013e0278007012e031c35887fb10b2046c08f80dd024a006eadb801a809f013c0e680b3012e001c0d686b10ff61e640e59324809f001c04b800904d6013c0d6819f025e02ca027c00700120394003800904d6186404b80c7023e0d4c12f804e812f09140088096812b0314366407b82a6118c2a5406b80d601ec0498eaa80d70284758404d8a96579c2a34009801201340778095001e0034304806b02ae02cc056811b00360372035c095001e0034304825b015a047c0e9404d81de0024007800d0c12093c04a84cd0a9e0134424806b02ae05b43fc862509ce140c09a81790f2d03be0dd804d012a031e06381ac81db153c08440eb800e562a072c143023e067a070c095100d037e0ea81d6812b0024007800d0afe15440b3834104da025419a86770a96118c8cb40c7823e049202ac055214e020c84f40c584120732054c0a920ae417c03d8e4a815302a404180931ca102a6723807f20b101e603f8093021d015e34c85850baa3c8c075401f80ae007c34c800724963c8c271898d0a9620042a7854480af015c22889c080af015c03b800e80af007cb3d8b4d2bbe4a1402b911b02e6176c32089f880af007cb3d803521b64d2c30b95df07ce4a14003806504321d5c0f78189047e09040b98eef1df204dc3208e9d137e43140bb401f803e089403c801f044a0f8402b401f803e) (ReplayFast.packedGroup 6 0x224200bc00b061d00363078be88017001400b8503003600a417a801d0016047c181802d0ef21dc435886b90c0e3cfc013400b8016006c00c8b1b000a002c00d801900062c5c00e802905ea00348344019800a000c003802905ea0034005801b002e00643548503023628245058a13140e132434a86b10ab2187440f80491e0215ec9be8a0c803b00141018003003a0092014c01b00160b82006c005001a0bac00180070016006c01486b105c2132caee805a801b00340038028801b002c00d82e1000a000c3588005002e0034499802f0016006c6f0864d0c0e577408f94b2805f0014005801b000e000c6f088611a4a1ae43bc82e109aa51d2016c0070016006c26c40298036002c91b400d800a002c00c801b002e140c014802d000e000c17584cb001a48dc01386c102a900b6002800b0036001c00182eb0996016c17080d32ab500a6002800b0032006c00b8503001a001c00186c1106248dca3a864d0c3a12dc046802707a6120a012c01b005a047c9b8401b8036046c002800b003600940018861005a001c4038c2b0d9a2d5caee8bba804b001400180191bc25aec01882eb003a546c9d2802507224b9c577402585d61864b5d8de1004a21da00dc0050006001c00d800b005e28cc5438a8f041e183c35886cd2bba05f40148a1e805f00140018007003600bc3ba8777100a1f8406b8005002e140c01e843f02060f4c932402f800a000c017803d25e6201c0be402f800a000c1a28017001613e46f096bb05d612a400e820325e605f401780df01c632c4295402fad763784319802f1699007600282eb1bc200c45c588c28037007400d80050006007451883af25e62cc40be80291439006e002800715061ac451882f50006002c53b8a7b002e140c3b7877114f23cfc00d86070c3215fcaee8a26803b001c06b801d100e30ac08d80050006002c43095dd16fd00b600580b68053057436083430032059c014818d032219dc149948480531544a518167009602ac198854b009a11b406840198022006400589c305c2027c00880c8804f002c58a8a8480474d445e2401f881a02c200cc005287e000c0038345002e140c208814116d61a0400c801f087e008c014802d004e225c553402d800a002c00b8503112e2a3a014c0050006001c00b8503112e2a82013c005002e140c23c4023801628845428a9900fa2a44358821107a6221200fc00516d650fc00183490436007c03e809f01d202d484a401f800a50fc1a4800116d6000c10d800b003e278484a811b10c22fe45fb85bb0b72095a00fc21b0016046c09580b71f310066003800b00322a0c08d8cf280330014005943f00061ac400c8a7714fa10fc53c8a7b146213248d3884680330014a1f800b003a006408d8ce8803b002c57440198016046c0958ced02962dfa006c00d0c0e002c17080070c3248dc069805a801b001409e810b0386563c00582e12356016c17d8007246e1a3c1ae8cad04460c24300877c801737c400280170a4e00745a68005001a005c293800b00320074205805704365094b7286a909c203fc2ed802d1ad6022200ec0050032005c00686a90016149c00e8dc1268604ec9708027002600a43ab80cb25663ed40d38164803b001400580170a4e0034b7286a909c2007400f839b10ca509401180ff0111007e00280070032002c00b801d000a149c00f818b11ce410200fc0052dca015c054821b038e007c01a8077213e399c04190a6806b306c081401f977a01e40ca40198016007400f803521b6006201acde1003f001400b852700164a2c00696e50d52138400e801f017e00b4011803505b20e6c0548003007100d600f80cb005a033401b402d800a005c293934a803f001400580170a4e5b94271801f03860ea417c837b000a005c293800b001a138c0e182f9067a4a2cb7286a909c2007401682d926d60e3c05480350073071c01c8054806b0f7c1f391cb0a4100b600280170016138c0e182f90752001400b852700165b9404440238eae03c4447401f800a002c00b8527001a1aa42708009004625c4016400d80160074006944f000a003400b800b09c600741a193e9053a018a006c00d0033001400b800b09c60d0c001861905d6026c0868050801b0014005800d250a007c001821b003a3ac484a803d038e04fc8af9046801b001400580170a4e5b94a1f928b0019002e00280170a4e002c947893300e2212c7eb8015017602f400c84eb23a200da00cc005002e149c005884b18ed002e00280170a4e002c33686990d522dac00c86c10d8a16a41a48058803300ec02f400b800a005c293841100160cf400c83950686000c5e7821b12a60b5426680fe8033017401f400b8a9e001400b8527001600d40c5804f063d002e00293e90082002c00280170a4e0c7c0048b4d1a2e043431e821b008a0222005c005002e149c00e80cf242e12942548019008a176c004810d0076086c0e3800b1ccd0106002801d27d2010490b806100d21462030c005002e0104293805d806a062c027c4b12081010600280170a4e010401f4045800a08cc07f8673225101060038005002e149c5a6934b246a345ca55403f82be00d601a803f008a467a01fc03f00ba01847664035806a01fc03980931d7d00d601a8ec900823b4a022d1ad01163b8a01fcec30482091c12490e521364a4489b403b800a))) (q (ReplayFast.packedGroup 4 0x9c020809e801f00540058019005a003c002c1cf000a006c00a80350046046c690402385ea002c00c86930452027c72a874f2a2e00841a680231c29003e0038aa7013e3d443a79517004200e4007402d805a00be0038a3e805b006c01a811b0057001c5ff401d8ab2007403e800117ea007e08d8a34800308a41aa803f0001005600c8009002a086c78a803a802b002c00489d3046608c40678b4d00563fa400f400b8032006c4999391002a03cc0058645008a154401e400b8d821b0c0054015803200b400d802f002a08c476f402f926603ac8fc402d80124e44021821b27160d1c7154019803600dc01a80190012001c0088037005a46dc01980011702011c101821b0c3234b40be8039005e20a40ba903c808f274c019c02d236e001c0088f510e9e0a0ca8b8231001e07e40198038807f3d443a79517001d00de008802d13860b84114800100823d441199237007e40f401b8046807f48dc1708355007d011e02982d322ad0016a2080048017002c4ee40458016480a020cb1f000900fe0058922807b0fcc002403bac02001201cc00b133500de005890e806b149c00240318016011a017c00b06e500b600581dc8053002c53240278016297a012c00b145900360058bd680070014001800d17ed0076005816c80371abc0024019adca) (q (ReplayFast.packedGroup 2 0x600a800d003600d4003800300022a2403e80c30009000e00d80350a0600ac51986b100065812003c00f00fa007c000c00b0002001a007c00d001e08dc003400f823600bc08d86b1003613242818009146e56cc518400d8036005401a800b003a001e00d8015006a003c0188023000e0032011c11b0052) (ReplayFast.packedGroup 1 0x5c00480012686546c0098011123a367a000c0110032006c00a8035001a0004018800305ea046c0138023013e08a4364802100721ffa001c11b0049)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38731 : (runProg 6 (evenMask 217) (s38731,get4 s38731 0) p38731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h10 h20 h26 h28 h30 h46 h48 h64 h76 h84 h90 h91 h102 h107 h109 h112 h116 h117 h120 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s38731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,Z7338,(R u1 Z3 1)⟩,⟨Z859,(R Z4738 u76 76),Z859,Z859⟩,⟨Z1790,(R (R Z5475 u91 91) u107 107),Z1790,Z1790⟩,⟨Z2743,Z6725,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4002 u76 76),Z7515,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R (R Z4857 u76 76) u102 102),Z1088,Z1088⟩,⟨Z1943,(R (R Z5604 u102 102) u117 117),Z1943,Z1943⟩,⟨Z3018,Z6817,Z3018,Z3018⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R Z4239 u117 117),Z7629,(R u10 (R u1 Z389 1) 10)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z4998 u117 117),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2213,(R Z5742 u102 102),Z2213,Z2213⟩,⟨Z3355,Z6919,Z3355,Z3355⟩⟩,⟨⟨Z686,(R Z4480 u107 107),(R (R Z7768 u28 28) u116 116),Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5259 u102 102) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6246,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z7189,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,(R Z7409 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4775 u76 76) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1824,(R Z5512 u107 107),Z1824,Z1824⟩,⟨Z2838,Z6760,Z2838,Z2838⟩⟩,⟨⟨(R Z295 u102 102),(R Z4046 u76 76),Z7552,(R Z295 u102 102)⟩,⟨Z1121,(R Z4893 u76 76),Z1121,Z1121⟩,⟨(R u7 Z1997 7),Z5641,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6838,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u26 (R u10 Z460 10) 26),(R Z4352 u91 91),(R Z7688 u28 28),(R u26 (R u10 Z460 10) 26)⟩,⟨(R Z1469 u30 30),(R Z5023 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 Z2261 48),Z5782,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3415,Z6940,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),(R Z4548 u102 102),(R Z7813 u116 116),(R u7 Z719 7)⟩,⟨(R Z1656 u128 128),(R Z5284 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2585 u58 58),Z6370,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3619,Z7216,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R Z7447 u28 28),(R u65 Z62 65)⟩,⟨(R u20 Z980 20),(R Z4813 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1843,(R (R Z5538 u102 102) u117 117),Z1843,Z1843⟩,⟨(R u120 Z2914 120),(R Z6783 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4084,Z7583,(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z4935,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2062 120),Z5666,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 Z3207 126),Z6857,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u10 Z550 10),(R Z4387 u107 107),Z7718,(R u10 Z550 10)⟩,⟨(R u126 Z1536 126),(R Z5209 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u109 Z2336 109),Z5856,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3456,Z6968,Z3456,Z3456⟩⟩,⟨⟨(R u48 Z762 48),(R Z4603 u107 107),(R Z7852 u116 116),(R u48 Z762 48)⟩,⟨(R u65 Z1703 65),(R Z5426 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6470,Z2634,Z2634⟩,⟨Z3663,(R Z7248 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z3895 u76 76),Z7483,(R u20 Z157 20)⟩,⟨Z1046,(R (R Z4834 u76 76) u117 117),Z1046,Z1046⟩,⟨(R Z1870 u116 116),Z5580,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2947 57),Z6801,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4200,(R Z7603 u116 116),(R u7 Z341 7)⟩,⟨(R Z1206 u56 56),(R Z4970 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2164,Z5701,Z2164,Z2164⟩,⟨(R (R Z3260 u125 125) u128 128),Z6874,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4434 u107 107),(R Z7743 u28 28),(R u109 Z629 109)⟩,⟨Z1577,(R Z5236 u102 102),Z1577,Z1577⟩,⟨(R u109 Z2441 109),Z6043,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3528,Z7008,Z3528,Z3528⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z4702,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1752,(R Z5449 u91 91),Z1752,Z1752⟩,⟨Z2669,Z6634,Z2669,Z2669⟩,⟨Z3713,Z7294,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,Z7364,(R u1 Z15 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R (R Z4742 u76 76) u107 107),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1797,(R (R Z5480 u91 91) u107 107),Z1797,Z1797⟩,⟨(R u62 Z2777 62),Z6748,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z261,(R Z4011 u76 76),(R Z7520 u116 116),Z261⟩,⟨(R Z1101 u30 30),(R Z4863 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1949 u46 46),Z5611,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3022 57),Z6823,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4251,Z7639,(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R (R Z5003 u102 102) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2247 48),(R (R Z5749 u102 102) u117 117),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3375,Z6924,Z3375,Z3375⟩⟩,⟨⟨(R Z699 u74 74),Z4510,Z7782,(R Z699 u74 74)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5266 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6302,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,Z7196,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7417,(R u65 Z32 65)⟩,⟨(R u20 Z926 20),(R Z4782 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1828,Z5519,Z1828,Z1828⟩,⟨(R Z2849 u56 56),Z6764,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4062 u91 91),Z7561,(R u7 Z302 7)⟩,⟨Z1126,(R (R Z4899 u76 76) u117 117),Z1126,Z1126⟩,⟨(R u71 Z2013 71),Z5646,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3107,(R Z6842 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z499,(R Z4363 u91 91),(R Z7694 u28 28),Z499⟩,⟨Z1481,(R Z5028 u107 107),Z1481,Z1481⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z5802 u107 107),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3425,Z6947,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),Z4566,Z7822,(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5302,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u116 116),(R Z6394 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3635,Z7221,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,Z7455,(R u65 Z68 65)⟩,⟨(R u20 Z989 20),(R (R Z4817 u76 76) u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1848,Z5549,Z1848,Z1848⟩,⟨(R (R u120 Z2928 120) u128 128),Z6787,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4103,(R Z7588 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z4954 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z5671,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3211,(R Z6861 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u10 Z557 10),Z4404,(R Z7728 u116 116),(R u10 Z557 10)⟩,⟨(R Z1547 u90 90),(R (R Z5213 u91 91) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5865 u117 117),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3471,Z6979,Z3471,Z3471⟩⟩,⟨⟨(R u48 Z773 48),(R Z4616 u107 107),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1717,(R (R Z5432 u91 91) u102 102),Z1717,Z1717⟩,⟨Z2639,(R Z6543 u28 28),Z2639,Z2639⟩,⟨Z3670,(R Z7254 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3974 u76 76),Z7495,(R (R Z188 u76 76) u84 84)⟩,⟨Z1051,(R Z4839 u76 76),Z1051,Z1051⟩,⟨Z1894,(R Z5587 u102 102),Z1894,Z1894⟩,⟨(R u121 Z2952 121),Z6805,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4210 u102 102),Z7612,(R u71 Z361 71)⟩,⟨Z1222,Z4981,Z1222,Z1222⟩,⟨(R Z2186 u74 74),(R (R Z5708 u102 102) u107 107),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3320,Z6880,Z3320,Z3320⟩⟩,⟨⟨Z637,Z4450,(R Z7750 u28 28),Z637⟩,⟨Z1588,Z5242,Z1588,Z1588⟩,⟨(R u48 Z2461 48),(R Z6063 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3534,Z7022,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z823 1),Z4707,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u102 102),(R (R Z5454 u91 91) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u20 Z2676 20),Z6675,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3722,Z7299,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R Z7386 u116 116),(R u65 Z20 65)⟩,⟨(R u26 Z882 26),(R Z4749 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1816 u107 107),(R Z5498 u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2790 62),Z6752,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z268,(R Z4030 u76 76),(R Z7525 u28 28),Z268⟩,⟨Z1108,(R (R Z4870 u76 76) u107 107),Z1108,Z1108⟩,⟨(R u7 Z1984 7),Z5616,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z6830,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4319 u91 91),(R Z7649 u28 28),(R Z436 u74 74)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5010 u102 102),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2252,(R (R Z5757 u107 107) u117 117),Z2252,Z2252⟩,⟨Z3382,Z6931,Z3382,Z3382⟩⟩,⟨⟨(R Z703 u74 74),(R Z4531 u102 102),Z7788,(R Z703 u74 74)⟩,⟨Z1638,Z5272,Z1638,Z1638⟩,⟨Z2560,Z6322,Z2560,Z2560⟩,⟨Z3610,(R Z7200 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,Z7422,(R u1 Z36 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z4802 u76 76) u91 91) u102 102),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1832,(R Z5523 u107 107),Z1832,Z1832⟩,⟨(R u120 Z2857 120),Z6770,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4068,(R Z7568 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),Z4924,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R Z5653 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6846 u28 28) u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z515,Z4371,(R Z7703 u116 116),Z515⟩,⟨Z1490,Z5046,Z1490,Z1490⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R Z5807 u107 107) u117 117),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3441,Z6955,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z740 71),(R Z4575 u117 117),(R Z7828 u116 116),(R u71 Z740 71)⟩,⟨(R u1 Z1675 1),(R Z5308 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2612 u116 116),(R Z6411 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3645,(R Z7225 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,Z7461,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4824 u76 76),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1855,(R Z5557 u107 107),Z1855,Z1855⟩,⟨(R u57 Z2939 57),(R Z6791 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4108 u117 117),(R Z7592 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R Z4960 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z5678 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3234 u64 64),Z6866,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z571 u28 28),Z4415,(R Z7735 u28 28),(R Z571 u28 28)⟩,⟨Z1556,(R Z5221 u91 91),Z1556,Z1556⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5998,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3512,(R Z6990 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u48 Z778 48),Z4676,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1726,(R Z5438 u91 91),Z1726,Z1726⟩,⟨Z2657,(R Z6554 u28 28),Z2657,Z2657⟩,⟨Z3689,(R Z7276 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z3983 u76 76),(R Z7499 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1073 u117 117),(R (R Z4845 u76 76) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1925,Z5593,Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z6809,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4215,(R Z7616 u116 116),(R u71 Z365 71)⟩,⟨(R Z1229 u84 84),(R Z4987 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2196,(R Z5715 u102 102),Z2196,Z2196⟩,⟨Z3326,Z6903,Z3326,Z3326⟩⟩,⟨⟨Z646,Z4462,(R Z7754 u28 28),Z646⟩,⟨(R Z1600 u91 91),Z5248,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u48 (R Z2476 u46 46) 48),Z6078,(R u48 (R Z2476 u46 46) 48),(R u48 (R Z2476 u46 46) 48)⟩,⟨Z3564,Z7026,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z843 65),(R Z4719 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u102 102),(R (R (R Z5460 u91 91) u102 102) u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2687 u56 56),Z6715,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3754,Z7308,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3805,(R Z7401 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4771 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1820,(R (R Z5505 u91 91) u117 117),Z1820,Z1820⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6756,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z284,(R (R Z4036 u76 76) u117 117),Z7533,Z284⟩,⟨Z1115,(R (R Z4875 u76 76) u107 107),Z1115,Z1115⟩,⟨(R u7 Z1992 7),(R Z5623 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z6834,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u10 Z453 10),(R (R Z4334 u91 91) u107 107),Z7673,(R u10 Z453 10)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5016,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2256,Z5777,Z2256,Z2256⟩,⟨Z3388,(R Z6936 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4539 u102 102) u117 117),Z7799,(R u7 Z710 7)⟩,⟨Z1646,(R Z5279 u107 107),Z1646,Z1646⟩,⟨Z2576,Z6350,Z2576,Z2576⟩,⟨Z3615,(R Z7205 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,Z7438,(R u1 Z41 1)⟩,⟨(R u20 Z973 20),(R (R Z4808 u76 76) u91 91),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1836,Z5530,Z1836,Z1836⟩,⟨Z2869,Z6776,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z320 71),(R Z4078 u102 102),(R Z7578 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z4928 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2032 48),(R (R Z5659 u102 102) u117 117),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6853,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4382,Z7708,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1498 u125 125),(R Z5052 u117 117),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 Z2325 109),(R (R Z5813 u107 107) u117 117),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3447,(R Z6961 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),Z4586,(R Z7835 u116 116),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R Z5419 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z6427,Z2620,Z2620⟩,⟨Z3654,(R Z7238 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R Z7472 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z4828 u76 76),Z1032,Z1032⟩,⟨(R Z1865 u116 116),Z5575,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2943 57),(R Z6796 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4118,(R Z7596 u28 28),(R u7 Z337 7)⟩,⟨Z1182,(R Z4965 u91 91),Z1182,Z1182⟩,⟨(R u10 Z2140 10),Z5696,(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨Z3256,Z6870,Z3256,Z3256⟩⟩,⟨⟨(R Z623 u45 45),Z4422,(R (R Z7739 u28 28) u116 116),(R Z623 u45 45)⟩,⟨Z1563,Z5229,Z1563,Z1563⟩,⟨(R u48 Z2407 48),Z6015,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3522,(R Z6996 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z805 u76 76),Z4690,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1736,(R (R Z5443 u91 91) u102 102),Z1736,Z1736⟩,⟨(R Z2663 u116 116),Z6602,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3707,Z7287,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3995 u76 76),Z7508,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R (R Z4850 u76 76) u102 102) u107 107),Z1077,Z1077⟩,⟨Z1934,(R Z5598 u102 102),Z1934,Z1934⟩,⟨(R (R u121 Z2964 121) u125 125),Z6813,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4234,Z7623,(R u71 Z369 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z4992,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2204,(R (R Z5723 u102 102) u107 107),Z2204,Z2204⟩,⟨Z3341,Z6911,Z3341,Z3341⟩⟩,⟨⟨(R u10 Z657 10),Z4467,(R (R Z7761 u28 28) u116 116),(R u10 Z657 10)⟩,⟨(R Z1604 u91 91),(R Z5254 u117 117),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6098,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3570,Z7173,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z851 65),Z4732,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R Z5468 u91 91),Z1773,Z1773⟩,⟨Z2732,Z6719,Z2732,Z2732⟩,⟨Z3762,Z7326,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3778,Z7340,(R u1 Z5 1)⟩,⟨Z864,(R Z4739 u76 76),Z864,Z864⟩,⟨Z1791,(R (R Z5476 u91 91) u107 107),Z1791,Z1791⟩,⟨Z2744,Z6727,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4004 u76 76),Z7516,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1092,(R (R Z4858 u76 76) u102 102),Z1092,Z1092⟩,⟨(R Z1945 u46 46),(R Z5606 u102 102),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3019 57),Z6818,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R Z4240 u117 117),(R Z7630 u116 116),(R u10 (R u1 Z392 1) 10)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5000,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2242,(R (R Z5743 u102 102) u117 117),Z2242,Z2242⟩,⟨Z3359,Z6920,Z3359,Z3359⟩⟩,⟨⟨Z687,Z4490,Z7770,Z687⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5262 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z6270,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3589,Z7191,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z7412,(R u65 Z29 65)⟩,⟨Z917,(R Z4778 u76 76),Z917,Z917⟩,⟨Z1825,Z5515,Z1825,Z1825⟩,⟨Z2839,Z6761,Z2839,Z2839⟩⟩,⟨⟨(R Z296 u102 102),(R Z4047 u76 76),(R Z7555 u116 116),(R Z296 u102 102)⟩,⟨Z1123,(R (R Z4894 u76 76) u117 117),Z1123,Z1123⟩,⟨(R u71 Z2007 71),Z5642,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6839 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u10 Z462 10),(R (R Z4354 u91 91) u117 117),(R Z7691 u28 28),(R u10 Z462 10)⟩,⟨(R Z1470 u30 30),(R Z5024 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2262,(R Z5784 u117 117),Z2262,Z2262⟩,⟨Z3420,Z6942,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z720 7),(R Z4550 u102 102),Z7818,(R u7 Z720 7)⟩,⟨(R Z1657 u128 128),Z5298,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2586 u58 58),Z6374,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3620,(R Z7217 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R Z7449 u28 28),(R u65 Z64 65)⟩,⟨(R u20 Z982 20),(R Z4814 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1844,(R Z5540 u102 102),Z1844,Z1844⟩,⟨(R u120 Z2920 120),Z6784,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4086 u107 107),Z7584,(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),Z4936,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2075 120),Z5667,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3208 126),Z6858,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z551,Z4399,Z7719,Z551⟩,⟨(R u126 Z1541 126),(R Z5210 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u109 Z2339 109),(R Z5858 u117 117),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3458,(R Z6969 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u48 Z768 48),(R Z4604 u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u65 Z1704 65),(R Z5429 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2635,Z6518,Z2635,Z2635⟩,⟨Z3665,(R Z7250 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3898,Z7490,(R u20 Z160 20)⟩,⟨Z1047,(R Z4836 u76 76),Z1047,Z1047⟩,⟨Z1871,(R Z5582 u117 117),Z1871,Z1871⟩,⟨(R (R u57 Z2948 57) u58 58),Z6802,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z4203,Z7606,(R u7 Z342 7)⟩,⟨Z1210,Z4977,Z1210,Z1210⟩,⟨Z2173,(R Z5703 u117 117),Z2173,Z2173⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6876 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z631,(R Z4435 u107 107),(R (R Z7746 u28 28) u116 116),Z631⟩,⟨Z1581,Z5237,Z1581,Z1581⟩,⟨(R u109 Z2443 109),Z6050,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3530,Z7019,Z3530,Z3530⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4703,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1753,(R (R Z5450 u91 91) u117 117),Z1753,Z1753⟩,⟨(R u20 Z2670 20),Z6639,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3715,Z7295,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,Z7367,(R u1 Z16 1)⟩,⟨(R u20 Z877 20),(R Z4745 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1813 u107 107),(R Z5494 u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2780 62),Z6749,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z262,(R Z4012 u76 76),Z7521,Z262⟩,⟨(R Z1102 u30 30),(R (R Z4864 u76 76) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1950 u46 46),Z5612,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z3029 57),Z6826,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4314 u91 91),(R Z7641 u116 116),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R Z5006 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2248 48),(R Z5752 u102 102),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3376,Z6925,Z3376,Z3376⟩⟩,⟨⟨(R Z700 u74 74),(R Z4515 u102 102),Z7783,(R Z700 u74 74)⟩,⟨Z1633,(R Z5267 u102 102),Z1633,Z1633⟩,⟨(R u121 Z2547 121),(R Z6310 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,Z7197,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,Z7418,(R u65 Z33 65)⟩,⟨Z943,(R (R Z4799 u76 76) u91 91),Z943,Z943⟩,⟨Z1829,Z5520,Z1829,Z1829⟩,⟨(R Z2850 u56 56),Z6766,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4063 u91 91),(R Z7562 u116 116),(R u7 Z304 7)⟩,⟨Z1127,(R (R Z4900 u76 76) u117 117),Z1127,Z1127⟩,⟨(R u71 Z2016 71),(R Z5648 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6843 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z503,(R Z4364 u91 91),(R (R Z7695 u28 28) u116 116),Z503⟩,⟨Z1484,Z5042,Z1484,Z1484⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z5803 u107 107) u117 117),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3427,Z6948,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),Z4567,Z7823,(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R Z5303 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2608 u116 116),Z6398,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3641,Z7222,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7456,(R u65 Z71 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4820 u76 76),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1849,Z5550,Z1849,Z1849⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6788,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4104,(R Z7589 u28 28),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R (R Z4955 u91 91) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),(R Z5674 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3231,Z6863,Z3231,Z3231⟩⟩,⟨⟨(R u10 Z559 10),(R Z4406 u117 117),(R Z7732 u116 116),(R u10 Z559 10)⟩,⟨Z1553,(R Z5216 u91 91),Z1553,Z1553⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5871 u117 117),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3472,(R Z6980 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u48 Z774 48),(R Z4618 u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1718,(R Z5433 u91 91),Z1718,Z1718⟩,⟨Z2651,(R Z6546 u28 28),Z2651,Z2651⟩,⟨Z3672,(R (R Z7255 u28 28) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3975 u76 76),Z7496,(R Z189 u76 76)⟩,⟨Z1054,(R (R Z4840 u76 76) u107 107),Z1054,Z1054⟩,⟨(R Z1897 u45 45),Z5588,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z2953 121),Z6806,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4211 u102 102),Z7613,(R u71 Z362 71)⟩,⟨(R u120 Z1223 120),(R Z4982 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2187 u74 74),(R Z5711 u102 102),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3321,(R Z6881 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u109 Z638 109),Z4451,(R Z7751 u28 28),(R u109 Z638 109)⟩,⟨Z1589,(R Z5243 u117 117),Z1589,Z1589⟩,⟨(R u48 Z2463 48),Z6070,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3546,Z7023,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z825 1),Z4708,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1760 u102 102),(R (R (R Z5455 u91 91) u102 102) u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u20 Z2681 20),(R Z6682 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3725,Z7300,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,Z7387,(R u65 Z21 65)⟩,⟨(R u26 Z884 26),(R Z4750 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1817 u107 107),(R Z5501 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2792 62),Z6753,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z269,(R Z4031 u76 76),(R Z7527 u28 28),Z269⟩,⟨Z1112,(R (R Z4871 u76 76) u107 107),Z1112,Z1112⟩,⟨(R u7 Z1986 7),(R Z5619 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),Z6831,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u26 (R u10 Z446 10) 26),(R Z4322 u91 91),Z7654,(R u26 (R u10 Z446 10) 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5011 u102 102),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u48 Z2253 48),(R Z5759 u107 107),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3384,Z6932,Z3384,Z3384⟩⟩,⟨⟨(R Z704 u74 74),(R Z4534 u102 102),Z7791,(R Z704 u74 74)⟩,⟨Z1640,(R Z5273 u117 117),Z1640,Z1640⟩,⟨Z2570,Z6326,Z2570,Z2570⟩,⟨Z3611,Z7202,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3854,Z7428,(R u10 (R u1 Z37 1) 10)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4803 u76 76) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1833,Z5526,Z1833,Z1833⟩,⟨(R u120 Z2858 120),Z6772,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4071,Z7569,(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z4925,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),(R (R Z5654 u102 102) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6849,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z519,Z4374,Z7705,Z519⟩,⟨(R Z1495 u125 125),(R Z5047 u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z5809 u107 107),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3443,Z6956,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),Z4582,(R Z7830 u116 116),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R Z5309 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6418,Z2613,Z2613⟩,⟨Z3647,Z7226,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,Z7462,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z4825 u76 76),Z1023,Z1023⟩,⟨Z1857,(R Z5558 u107 107),Z1857,Z1857⟩,⟨(R u57 Z2940 57),Z6793,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4114,(R Z7593 u28 28),Z334⟩,⟨(R u71 Z1172 71),(R Z4961 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5679 u107 107),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z3235 u64 64),(R Z6867 u116 116),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z599,Z4416,(R Z7736 u28 28),Z599⟩,⟨Z1557,Z5223,Z1557,Z1557⟩,⟨(R u126 Z2393 126),Z6006,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3517,(R Z6992 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z779,(R Z4679 u117 117),Z779,Z779⟩,⟨Z1729,(R (R Z5439 u91 91) u117 117),Z1729,Z1729⟩,⟨(R Z2660 u116 116),(R Z6559 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3690,(R Z7281 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z3990 u76 76) u91 91),(R Z7502 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1074 u117 117),(R Z4847 u76 76),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1928,(R Z5594 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z6810,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4219 u107 107),Z7618,(R u71 Z366 71)⟩,⟨Z1235,Z4989,Z1235,Z1235⟩,⟨Z2198,(R Z5716 u102 102),Z2198,Z2198⟩,⟨Z3333,Z6904,Z3333,Z3333⟩⟩,⟨⟨Z652,Z4463,(R Z7755 u28 28),Z652⟩,⟨(R Z1601 u91 91),(R Z5249 u107 107),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6082,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3566,Z7027,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z845 65),(R Z4720 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1764 u102 102),(R (R Z5462 u91 91) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2720,Z6716,Z2720,Z2720⟩,⟨Z3756,Z7314,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,Z7405,(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4772 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1821,(R Z5508 u91 91),Z1821,Z1821⟩,⟨(R u126 Z2816 126),Z6757,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z287,(R Z4041 u76 76),Z7541,Z287⟩,⟨Z1116,(R Z4889 u76 76),Z1116,Z1116⟩,⟨(R u7 Z1993 7),(R Z5624 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3055 121),Z6835,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u26 (R u10 Z456 10) 26),(R Z4347 u91 91),Z7674,(R u26 (R u10 Z456 10) 26)⟩,⟨Z1447,(R Z5017 u117 117),Z1447,Z1447⟩,⟨Z2258,Z5778,Z2258,Z2258⟩,⟨Z3390,Z6937,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4540 u102 102) u117 117),(R Z7801 u116 116),(R u7 Z713 7)⟩,⟨Z1649,(R Z5280 u107 107),Z1649,Z1649⟩,⟨Z2579,Z6354,Z2579,Z2579⟩,⟨Z3616,Z7209,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7442 u116 116),(R u1 Z42 1)⟩,⟨(R u20 Z974 20),(R (R (R Z4809 u76 76) u91 91) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1837,Z5531,Z1837,Z1837⟩,⟨(R Z2877 u117 117),Z6779,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4079 u102 102),Z7579,(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),Z4931,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2035 48),(R Z5661 u102 102),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u126 Z3204 126),(R Z6854 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4383,Z7712,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1499 u125 125),(R Z5053 u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2326 109),(R Z5816 u107 107),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,Z6962,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z749 71),Z4587,(R Z7842 u116 116),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),(R Z5421 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z6434,Z2623,Z2623⟩,⟨Z3656,Z7242,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,Z7474,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R (R Z4829 u76 76) u107 107),Z1038,Z1038⟩,⟨(R Z1867 u116 116),Z5576,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2944 57),Z6797,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4119,Z7598,(R u7 Z338 7)⟩,⟨Z1184,Z4966,Z1184,Z1184⟩,⟨(R u10 Z2145 10),Z5697,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3257,Z6871,Z3257,Z3257⟩⟩,⟨⟨(R Z625 u45 45),Z4423,(R Z7740 u28 28),(R Z625 u45 45)⟩,⟨Z1564,(R Z5231 u117 117),Z1564,Z1564⟩,⟨(R u48 Z2408 48),(R Z6022 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3524,(R (R Z6999 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4694 u117 117),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1738,(R Z5444 u91 91),Z1738,Z1738⟩,⟨(R Z2664 u116 116),Z6610,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3708,(R Z7288 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3996 u76 76),Z7509,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R Z4853 u76 76) u102 102),Z1079,Z1079⟩,⟨Z1936,(R (R Z5599 u102 102) u107 107),Z1936,Z1936⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6814,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4235,(R Z7625 u116 116),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R Z4993 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,(R Z5738 u102 102),Z2207,Z2207⟩,⟨Z3351,(R Z6915 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u10 Z663 10),Z4473,(R Z7763 u28 28),(R u10 Z663 10)⟩,⟨(R Z1605 u91 91),Z5256,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2507,Z6183,Z2507,Z2507⟩,⟨Z3572,Z7179,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z853 65),(R Z4734 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,(R (R Z5469 u91 91) u117 117),Z1787,Z1787⟩,⟨Z2735,Z6720,Z2735,Z2735⟩,⟨Z3763,Z7332,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,Z7347,(R u1 Z7 1)⟩,⟨(R u26 (R u20 Z866 20) 26),(R (R Z4740 u76 76) u102 102),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1792,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1792,Z1792⟩,⟨Z2745,Z6728,Z2745,Z2745⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4006 u76 76) u102 102),Z7517,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z4859 u76 76) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1946 u46 46),(R Z5607 u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3020 57),Z6820,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4247,Z7631,(R u1 Z398 1)⟩,⟨Z1358,Z5001,Z1358,Z1358⟩,⟨(R u48 Z2243 48),(R Z5745 u102 102),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3372,(R Z6922 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z692,Z4494,Z7776,Z692⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5263 u102 102),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6294,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,(R Z7192 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R Z7413 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z919 20),(R Z4779 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1826,Z5516,Z1826,Z1826⟩,⟨Z2840,(R Z6762 u116 116),Z2840,Z2840⟩⟩,⟨⟨(R Z297 u102 102),Z4054,Z7558,(R Z297 u102 102)⟩,⟨Z1124,(R Z4896 u76 76),Z1124,Z1124⟩,⟨(R u71 Z2010 71),(R Z5643 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6840 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4356 u91 91) u117 117),(R Z7692 u28 28),Z493⟩,⟨(R Z1471 u30 30),(R (R Z5025 u107 107) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2266,(R Z5785 u117 117),Z2266,Z2266⟩,⟨Z3422,(R Z6944 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R Z4551 u102 102),Z7820,(R u7 Z722 7)⟩,⟨(R Z1658 u128 128),(R Z5299 u117 117),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2596,Z6378,Z2596,Z2596⟩,⟨Z3632,Z7218,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R Z7450 u28 28),(R u65 Z65 65)⟩,⟨(R u20 Z983 20),(R (R Z4815 u76 76) u102 102),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1845,(R Z5542 u107 107),Z1845,Z1845⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6785,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4087 u107 107),Z7585,(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R Z4952 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5668 u117 117),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u126 Z3209 126),Z6859,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z553,Z4400,(R Z7721 u116 116),Z553⟩,⟨(R u126 Z1542 126),(R (R Z5211 u91 91) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5859 u117 117),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3469,Z6976,Z3469,Z3469⟩⟩,⟨⟨Z770,(R (R Z4607 u107 107) u117 117),Z770,Z770⟩,⟨Z1706,(R Z5430 u91 91),Z1706,Z1706⟩,⟨Z2637,(R Z6538 u28 28),Z2637,Z2637⟩,⟨Z3666,(R Z7251 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3966,(R Z7491 u28 28),(R u20 Z161 20)⟩,⟨Z1049,(R Z4837 u76 76),Z1049,Z1049⟩,⟨Z1874,(R Z5583 u117 117),Z1874,Z1874⟩,⟨(R u121 Z2949 121),Z6803,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4206,Z7607,(R u7 Z343 7)⟩,⟨(R u120 Z1212 120),Z4978,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2183,(R Z5704 u117 117),Z2183,Z2183⟩,⟨Z3318,Z6878,Z3318,Z3318⟩⟩,⟨⟨(R u109 Z632 109),Z4446,(R Z7748 u28 28),(R u109 Z632 109)⟩,⟨Z1582,(R Z5238 u107 107),Z1582,Z1582⟩,⟨(R (R Z2452 u107 107) u112 112),Z6054,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3531,(R Z7020 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z811,Z4704,Z811,Z811⟩,⟨Z1754,(R Z5452 u91 91),Z1754,Z1754⟩,⟨Z2674,Z6650,Z2674,Z2674⟩,⟨Z3716,(R Z7297 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,Z7383,(R u1 Z18 1)⟩,⟨(R u26 (R u20 Z878 20) 26),(R Z4746 u76 76),(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨Z1814,(R (R Z5495 u91 91) u117 117),Z1814,Z1814⟩,⟨(R u62 Z2781 62),Z6750,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z265,(R (R Z4014 u76 76) u107 107),(R Z7522 u28 28),Z265⟩,⟨Z1103,(R Z4866 u76 76),Z1103,Z1103⟩,⟨Z1977,(R Z5613 u117 117),Z1977,Z1977⟩,⟨(R u57 Z3030 57),(R Z6827 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4315 u91 91),(R Z7643 u28 28),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R Z5007 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2249 48),(R Z5755 u107 107),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3378,Z6926,Z3378,Z3378⟩⟩,⟨⟨(R Z701 u74 74),(R (R Z4518 u102 102) u107 107),(R Z7785 u116 116),(R Z701 u74 74)⟩,⟨Z1634,(R Z5268 u107 107),Z1634,Z1634⟩,⟨(R u121 Z2548 121),(R Z6311 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z7198,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,Z7419,(R u65 Z34 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4800 u76 76) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1830,(R Z5521 u102 102),Z1830,Z1830⟩,⟨Z2851,Z6767,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z305 7),(R Z4064 u91 91),(R Z7564 u116 116),(R u7 Z305 7)⟩,⟨Z1128,(R Z4903 u76 76),Z1128,Z1128⟩,⟨(R u71 Z2018 71),(R Z5649 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6844 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z509,(R Z4366 u91 91),Z7699,Z509⟩,⟨Z1485,(R Z5043 u117 117),Z1485,Z1485⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z5805 u107 107),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3430,(R Z6949 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z736 71),Z4570,(R Z7825 u116 116),(R u71 Z736 71)⟩,⟨(R u1 Z1669 1),Z5305,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2610 u116 116),Z6402,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3642,Z7223,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7457,Z88⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4821 u76 76),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1851,(R Z5553 u107 107),Z1851,Z1851⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6789,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4106 u117 117),(R Z7590 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z4956 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5675 u107 107),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z3232 u64 64),Z6864,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u10 Z561 10),(R Z4407 u117 117),(R Z7733 u28 28),(R u10 Z561 10)⟩,⟨Z1554,(R (R Z5218 u91 91) u117 117),Z1554,Z1554⟩,⟨(R (R u109 Z2347 109) u125 125),Z5963,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3503,Z6986,Z3503,Z3503⟩⟩,⟨⟨Z775,(R Z4619 u107 107),Z775,Z775⟩,⟨Z1723,(R (R Z5434 u91 91) u107 107),Z1723,Z1723⟩,⟨Z2652,(R Z6547 u28 28),Z2652,Z2652⟩,⟨Z3675,Z7259,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3976 u76 76),Z7497,(R Z190 u84 84)⟩,⟨Z1070,(R Z4843 u76 76),Z1070,Z1070⟩,⟨(R u109 Z1908 109),(R Z5589 u107 107),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u121 Z2955 121),Z6807,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4212 u102 102),Z7614,(R u71 Z363 71)⟩,⟨(R u120 Z1224 120),Z4985,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2188 u74 74),(R Z5712 u102 102),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3323,(R Z6883 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u109 Z641 109),(R Z4455 u117 117),(R (R Z7752 u28 28) u116 116),(R u109 Z641 109)⟩,⟨Z1594,Z5245,Z1594,Z1594⟩,⟨(R u48 Z2472 48),Z6074,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3550,Z7024,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z827 1),(R Z4715 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1761 u102 102),(R (R Z5458 u91 91) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u20 Z2682 20),(R Z6710 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3732,Z7301,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,Z7398,(R u65 Z22 65)⟩,⟨Z897,(R (R Z4769 u76 76) u91 91),Z897,Z897⟩,⟨Z1818,(R Z5502 u91 91),Z1818,Z1818⟩,⟨(R Z2795 u56 56),(R Z6754 u28 28),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨Z270,(R Z4032 u76 76),(R (R Z7529 u28 28) u116 116),Z270⟩,⟨Z1113,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1113,Z1113⟩,⟨(R u7 Z1987 7),(R Z5620 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z6832,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u26 (R u10 Z450 10) 26),(R Z4330 u91 91),Z7661,(R u26 (R u10 Z450 10) 26)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5012 u107 107),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u48 Z2254 48),Z5774,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3385,Z6933,Z3385,Z3385⟩⟩,⟨⟨Z705,(R Z4535 u102 102),(R Z7792 u116 116),Z705⟩,⟨Z1643,Z5275,Z1643,Z1643⟩,⟨Z2572,Z6334,Z2572,Z2572⟩,⟨Z3613,Z7203,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,Z7431,(R u1 Z39 1)⟩,⟨(R Z969 u91 91),(R (R (R Z4804 u76 76) u91 91) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1834,Z5527,Z1834,Z1834⟩,⟨(R u120 Z2859 120),Z6773,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4075,Z7572,(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R Z4926 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z5657 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6850,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4379 u102 102),Z7706,(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1496 u125 125),Z5049,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2322 109),(R Z5810 u107 107),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3445,(R Z6957 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),Z4583,Z7831,(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z5312,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2616,Z6422,Z2616,Z2616⟩,⟨Z3649,Z7227,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R Z7466 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1024,(R Z4826 u76 76),Z1024,Z1024⟩,⟨Z1859,Z5572,Z1859,Z1859⟩,⟨(R u57 Z2941 57),Z6794,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4115,(R Z7594 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R Z4962 u91 91) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5693,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3254,Z6868,Z3254,Z3254⟩⟩,⟨⟨Z620,Z4418,(R Z7737 u28 28),Z620⟩,⟨Z1560,(R Z5224 u102 102),Z1560,Z1560⟩,⟨Z2401,Z6010,Z2401,Z2401⟩,⟨Z3519,(R Z6993 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z787,Z4687,Z787,Z787⟩,⟨Z1734,(R Z5441 u91 91),Z1734,Z1734⟩,⟨(R Z2661 u116 116),(R (R Z6562 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3691,Z7284,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3991 u76 76) u91 91),Z7506,Z194⟩,⟨(R Z1075 u117 117),(R Z4848 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1930,Z5596,Z1930,Z1930⟩,⟨(R u121 Z2962 121),Z6811,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4231,(R Z7621 u116 116),(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z4990,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2200,(R (R Z5719 u102 102) u107 107),Z2200,Z2200⟩,⟨Z3337,Z6905,Z3337,Z3337⟩⟩,⟨⟨(R u10 Z653 10),Z4464,(R Z7756 u28 28),(R u10 Z653 10)⟩,⟨(R Z1602 u91 91),Z5252,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6090,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3568,Z7031,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z847 65),Z4730,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R (R Z5464 u91 91) u107 107),Z1765,Z1765⟩,⟨Z2723,Z6717,Z2723,Z2723⟩,⟨Z3759,(R Z7322 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3808,Z7407,(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4773 u76 76) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,Z5509,Z1822,Z1822⟩,⟨Z2825,Z6758,Z2825,Z2825⟩⟩,⟨⟨Z290,(R Z4042 u76 76),(R Z7544 u116 116),Z290⟩,⟨Z1118,(R (R Z4890 u76 76) u117 117),Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z5638,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6836,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u26 (R u10 Z457 10) 26),(R Z4350 u91 91),Z7675,(R u26 (R u10 Z457 10) 26)⟩,⟨Z1461,Z5019,Z1461,Z1461⟩,⟨(R u48 Z2259 48),(R Z5779 u117 117),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3412,Z6938,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z714 7),(R Z4545 u102 102),Z7808,(R u7 Z714 7)⟩,⟨(R Z1654 u128 128),(R (R Z5281 u107 107) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2581 u58 58),(R Z6362 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3617,Z7211,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3862,(R Z7444 u28 28),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u20 Z976 20),(R (R Z4811 u76 76) u91 91),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1838,(R Z5536 u102 102),Z1838,Z1838⟩,⟨(R u120 Z2907 120),Z6780,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4082,Z7581,(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z4932,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2041 48),(R Z5662 u102 102),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u126 Z3205 126),Z6855,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u10 Z547 10),Z4384,Z7714,(R u10 Z547 10)⟩,⟨(R u126 Z1530 126),Z5056,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u109 Z2330 109),(R Z5853 u117 117),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3452,Z6964,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),(R Z4598 u107 107),(R Z7844 u116 116),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R (R Z5422 u91 91) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2629,(R Z6442 u116 116),Z2629,Z2629⟩,⟨Z3658,Z7244,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R Z7477 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R Z4832 u76 76),Z1041,Z1041⟩,⟨(R Z1868 u116 116),(R Z5577 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2945 57),Z6799,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4195 u91 91),Z7599,(R u7 Z339 7)⟩,⟨(R u20 Z1193 20),Z4967,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u10 Z2151 10),(R Z5698 u117 117),(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6872 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z626,(R Z4425 u102 102),(R Z7741 u28 28),Z626⟩,⟨Z1566,Z5233,Z1566,Z1566⟩,⟨(R u48 Z2411 48),Z6038,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3525,Z7002,Z3525,Z3525⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z4695 u117 117),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1741,(R (R Z5445 u91 91) u107 107),Z1741,Z1741⟩,⟨Z2665,Z6614,Z2665,Z2665⟩,⟨Z3710,(R Z7290 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3998 u76 76),(R Z7510 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R (R Z4854 u76 76) u102 102),Z1082,Z1082⟩,⟨Z1937,(R Z5602 u102 102),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6815,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z386,Z4236,Z7627,Z386⟩,⟨(R u121 Z1279 121),Z4996,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,(R (R Z5739 u102 102) u117 117),Z2210,Z2210⟩,⟨Z3352,Z6916,Z3352,Z3352⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4474,(R (R Z7764 u28 28) u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨Z1606,Z5257,Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z6194 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,Z7182,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4736 u76 76) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z5471 u91 91),Z1788,Z1788⟩,⟨Z2740,Z6722,Z2740,Z2740⟩,⟨Z3764,Z7334,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3782,(R Z7356 u28 28),(R u1 Z9 1)⟩,⟨(R u26 Z869 26),(R Z4741 u76 76),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1794,(R (R Z5479 u91 91) u107 107),Z1794,Z1794⟩,⟨Z2772,(R Z6729 u116 116),Z2772,Z2772⟩⟩,⟨⟨Z247,(R Z4010 u76 76),Z7518,Z247⟩,⟨(R Z1098 u30 30),(R Z4862 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1948 u46 46),(R Z5608 u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3021 57),Z6822,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4248,Z7637,(R u65 Z424 65)⟩,⟨Z1361,(R Z5002 u102 102),Z1361,Z1361⟩,⟨Z2245,(R (R Z5748 u102 102) u117 117),Z2245,Z2245⟩,⟨Z3373,Z6923,Z3373,Z3373⟩⟩,⟨⟨Z693,Z4506,Z7778,Z693⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5264 u102 102) u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2541 121),Z6298,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z7193,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,Z7416,(R u65 Z31 65)⟩,⟨(R u20 Z922 20),(R (R Z4780 u76 76) u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1827,(R Z5517 u117 117),Z1827,Z1827⟩,⟨(R Z2848 u56 56),Z6763,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z298 u102 102),Z4055,(R Z7559 u116 116),(R Z298 u102 102)⟩,⟨Z1125,(R Z4897 u76 76),Z1125,Z1125⟩,⟨(R u71 Z2012 71),Z5645,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6841 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z496,(R Z4362 u91 91),(R Z7693 u28 28),Z496⟩,⟨(R Z1472 u30 30),(R Z5027 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2282,Z5788,Z2282,Z2282⟩,⟨Z3424,Z6946,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),(R Z4554 u107 107),(R Z7821 u116 116),(R u7 Z723 7)⟩,⟨Z1659,Z5301,Z1659,Z1659⟩,⟨Z2605,Z6386,Z2605,Z2605⟩,⟨Z3633,Z7220,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R (R Z7451 u28 28) u116 116),(R u65 Z67 65)⟩,⟨(R u20 Z986 20),(R Z4816 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1846,Z5546,Z1846,Z1846⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6786,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4099,(R Z7586 u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R Z4953 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6860,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z555,Z4403,(R Z7725 u116 116),Z555⟩,⟨(R u126 Z1546 126),(R Z5212 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z5864 u117 117),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3470,Z6978,Z3470,Z3470⟩⟩,⟨⟨(R u48 Z771 48),(R Z4614 u107 107),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1712,(R Z5431 u91 91),Z1712,Z1712⟩,⟨Z2638,(R Z6542 u28 28),Z2638,Z2638⟩,⟨Z3668,(R Z7253 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z163,(R Z3973 u76 76),Z7494,Z163⟩,⟨Z1050,(R (R Z4838 u76 76) u102 102),Z1050,Z1050⟩,⟨(R Z1893 u45 45),Z5586,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2951 121),(R Z6804 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4207,Z7608,(R u7 Z344 7)⟩,⟨(R u120 Z1217 120),Z4979,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2185 u74 74),Z5707,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3319,(R Z6879 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u109 Z635 109),Z4447,(R Z7749 u28 28),(R u109 Z635 109)⟩,⟨Z1583,Z5241,Z1583,Z1583⟩,⟨(R u48 Z2459 48),(R Z6062 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3533,Z7021,Z3533,Z3533⟩⟩,⟨⟨(R u1 Z817 1),Z4706,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z5453 u91 91),Z1758,Z1758⟩,⟨(R u20 Z2675 20),(R Z6666 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3719,Z7298,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,Z7385,(R u65 Z19 65)⟩,⟨(R u26 (R u20 Z879 20) 26),(R (R Z4747 u76 76) u117 117),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1815 u107 107),(R Z5497 u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2789 62),Z6751,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z267,(R Z4026 u76 76),(R Z7524 u28 28),Z267⟩,⟨Z1105,(R Z4867 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z5615,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),(R Z6829 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4318 u91 91),(R Z7646 u28 28),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R Z5008 u102 102) u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2250,(R Z5756 u107 107),Z2250,Z2250⟩,⟨Z3380,(R Z6930 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z702,(R (R Z4519 u102 102) u107 107),Z7787,Z702⟩,⟨Z1637,Z5271,Z1637,Z1637⟩,⟨(R Z2556 u117 117),Z6318,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3608,Z7199,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z35,Z3840,(R Z7421 u116 116),Z35⟩,⟨(R Z966 u84 84),(R (R Z4801 u76 76) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1831,Z5522,Z1831,Z1831⟩,⟨(R u120 Z2856 120),Z6768,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4067,(R Z7566 u116 116),(R u7 Z306 7)⟩,⟨Z1129,(R Z4922 u91 91),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5652,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6845 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z514,(R Z4367 u91 91),Z7701,Z514⟩,⟨Z1487,Z5045,Z1487,Z1487⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5806 u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3437,Z6953,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z739 71),Z4571,Z7827,(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z5306,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,(R Z6410 u28 28),Z2611,Z2611⟩,⟨Z3644,Z7224,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,Z7458,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z4822 u76 76) u117 117),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z1853,(R Z5554 u107 107),Z1853,Z1853⟩,⟨(R u57 Z2938 57),Z6790,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4107 u117 117),(R Z7591 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R (R Z4957 u91 91) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R (R Z5676 u107 107) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3233 u64 64),Z6865,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z564,(R Z4408 u117 117),(R Z7734 u28 28),Z564⟩,⟨Z1555,(R Z5220 u91 91),Z1555,Z1555⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5990 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3509,Z6988,Z3509,Z3509⟩⟩,⟨⟨(R u48 Z777 48),Z4675,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1724,(R Z5437 u91 91),Z1724,Z1724⟩,⟨Z2656,(R Z6550 u28 28),Z2656,Z2656⟩,⟨Z3677,Z7262,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z3982 u76 76),Z7498,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1072 u117 117),(R Z4844 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1920 u102 102) u117 117),Z5592,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2956 121),(R Z6808 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4214,Z7615,(R u71 Z364 71)⟩,⟨(R u120 Z1228 120),Z4986,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2194,(R (R Z5713 u102 102) u117 117),Z2194,Z2194⟩,⟨Z3325,Z6901,Z3325,Z3325⟩⟩,⟨⟨(R u109 Z644 109),Z4461,(R Z7753 u28 28),(R u109 Z644 109)⟩,⟨Z1595,(R Z5247 u102 102),Z1595,Z1595⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6075,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3563,(R Z7025 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z840 65),(R Z4716 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R (R Z5459 u91 91) u102 102),Z1762,Z1762⟩,⟨(R u20 Z2686 20),Z6714,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3753,(R Z7305 u116 116),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,Z7399,(R u65 Z23 65)⟩,⟨Z909,(R Z4770 u76 76),Z909,Z909⟩,⟨Z1819,(R (R Z5504 u91 91) u117 117),Z1819,Z1819⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6755,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z272,(R (R Z4034 u76 76) u117 117),(R Z7530 u28 28),Z272⟩,⟨Z1114,(R (R Z4874 u76 76) u107 107),Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3045 121),Z6833,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u26 (R u10 Z452 10) 26),(R Z4331 u91 91),Z7667,(R u26 (R u10 Z452 10) 26)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5015,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u48 Z2255 48),(R Z5775 u117 117),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3386,Z6934,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4537 u102 102) u117 117),Z7798,(R u7 Z707 7)⟩,⟨Z1644,Z5276,Z1644,Z1644⟩,⟨Z2573,Z6346,Z2573,Z2573⟩,⟨Z3614,Z7204,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3859,(R Z7434 u28 28),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u20 Z971 20),(R (R Z4807 u76 76) u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1835,(R Z5528 u117 117),Z1835,Z1835⟩,⟨(R u120 Z2860 120),Z6774,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4076,(R Z7576 u116 116),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z4927,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R Z5658 u102 102),Z2030,Z2030⟩,⟨(R u62 Z3181 62),Z6852,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4380 u102 102),Z7707,(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1497 u125 125),Z5050,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2323 109),(R (R Z5812 u107 107) u117 117),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3446,Z6960,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),Z4584,Z7834,(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z5418 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,Z6426,Z2619,Z2619⟩,⟨Z3651,Z7232,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,Z7469,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,(R (R Z4827 u76 76) u102 102),Z1025,Z1025⟩,⟨Z1862,(R Z5573 u117 117),Z1862,Z1862⟩,⟨(R u57 Z2942 57),Z6795,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4116,(R (R Z7595 u28 28) u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z4964 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R Z5694 u117 117),Z2136,Z2136⟩,⟨Z3255,Z6869,Z3255,Z3255⟩⟩,⟨⟨(R Z621 u45 45),Z4419,(R Z7738 u28 28),(R Z621 u45 45)⟩,⟨Z1562,Z5225,Z1562,Z1562⟩,⟨(R u48 Z2406 48),Z6014,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3521,(R Z6995 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z798,Z4688,Z798,Z798⟩,⟨Z1735,(R Z5442 u91 91),Z1735,Z1735⟩,⟨(R Z2662 u116 116),(R Z6566 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3696,(R Z7285 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3994 u76 76),Z7507,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R Z4849 u76 76) u102 102),Z1076,Z1076⟩,⟨Z1931,Z5597,Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6812,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4232,Z7622,(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4991 u102 102),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2202,(R (R Z5720 u102 102) u107 107),Z2202,Z2202⟩,⟨Z3339,Z6906,Z3339,Z3339⟩⟩,⟨⟨Z654,Z4466,(R (R Z7757 u28 28) u116 116),Z654⟩,⟨Z1603,Z5253,Z1603,Z1603⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z6094 u116 116),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3569,Z7035,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z849 65),Z4731,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,(R Z5467 u91 91),Z1768,Z1768⟩,⟨Z2729,Z6718,Z2729,Z2729⟩,⟨Z3760,Z7323,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,Z7408,(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R Z4774 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1823,Z5511,Z1823,Z1823⟩,⟨Z2836,Z6759,Z2836,Z2836⟩⟩,⟨⟨Z294,(R Z4044 u76 76),(R Z7550 u116 116),Z294⟩,⟨Z1119,(R Z4892 u76 76),Z1119,Z1119⟩,⟨(R u7 Z1996 7),(R Z5639 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z6837 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u26 (R u10 Z459 10) 26),(R Z4351 u91 91),(R Z7676 u116 116),(R u26 (R u10 Z459 10) 26)⟩,⟨Z1464,Z5020,Z1464,Z1464⟩,⟨(R u48 Z2260 48),Z5781,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3413,Z6939,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R Z4547 u102 102),(R Z7810 u116 116),(R u7 Z716 7)⟩,⟨(R Z1655 u128 128),(R Z5283 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2582 u58 58),(R Z6363 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3618,(R Z7213 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3863,(R Z7446 u28 28),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u20 Z977 20),(R (R Z4812 u76 76) u91 91),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1839,(R Z5537 u102 102),Z1839,Z1839⟩,⟨(R u120 Z2908 120),Z6782,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4083,Z7582,(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z4933 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u56 56),(R Z5663 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3206 126),Z6856,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u10 Z548 10),(R Z4386 u107 107),(R Z7716 u116 116),(R u10 Z548 10)⟩,⟨(R u126 Z1535 126),(R Z5208 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u109 Z2334 109),Z5855,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3454,Z6965,Z3454,Z3454⟩⟩,⟨⟨Z758,(R Z4602 u107 107),(R Z7849 u116 116),Z758⟩,⟨(R u65 Z1701 65),(R Z5425 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z6446,Z2632,Z2632⟩,⟨Z3661,(R Z7246 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z141,Z3886,(R Z7481 u116 116),Z141⟩,⟨Z1044,(R Z4833 u76 76),Z1044,Z1044⟩,⟨(R Z1869 u116 116),Z5579,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2946 57),Z6800,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4199,Z7601,(R u7 Z340 7)⟩,⟨Z1196,Z4969,Z1196,Z1196⟩,⟨(R (R Z2157 u46 46) u58 58),Z5700,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6873,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z628,Z4431,(R Z7742 u28 28),Z628⟩,⟨Z1574,Z5235,Z1574,Z1574⟩,⟨(R Z2427 u45 45),Z6042,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3527,Z7003,Z3527,Z3527⟩⟩,⟨⟨(R Z808 u112 112),(R Z4696 u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1746,(R Z5448 u91 91),Z1746,Z1746⟩,⟨Z2668,(R Z6622 u116 116),Z2668,Z2668⟩,⟨Z3712,Z7293,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3999 u76 76),(R Z7512 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1086,(R (R (R Z4855 u76 76) u102 102) u117 117),Z1086,Z1086⟩,⟨Z1940,(R Z5603 u102 102),Z1940,Z1940⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6816 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,(R Z4237 u117 117),(R Z7628 u116 116),Z387⟩,⟨(R u121 Z1280 121),Z4997,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,(R Z5741 u102 102),Z2212,Z2212⟩,⟨Z3353,Z6918,Z3353,Z3353⟩⟩,⟨⟨Z680,(R Z4478 u107 107),(R (R Z7766 u28 28) u116 116),Z680⟩,⟨Z1614,(R Z5258 u102 102),Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6219,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,Z7185,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z856 65),(R Z4737 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1789,(R Z5472 u91 91),Z1789,Z1789⟩,⟨Z2741,Z6724,Z2741,Z2741⟩,⟨Z3775,Z7337,Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38731 ok38731)
