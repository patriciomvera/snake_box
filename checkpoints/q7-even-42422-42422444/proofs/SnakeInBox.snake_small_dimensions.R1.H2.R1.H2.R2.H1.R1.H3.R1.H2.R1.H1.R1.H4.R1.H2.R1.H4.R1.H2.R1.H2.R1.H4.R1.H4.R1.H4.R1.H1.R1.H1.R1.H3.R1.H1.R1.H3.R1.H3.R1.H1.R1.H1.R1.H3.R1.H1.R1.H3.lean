import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s41137 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 855785094336987158) (lf 90117)) (node (lf 29140078338083) (lf 100065759117336) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926681115941660810297348) (lf 109963645616186) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 125909316706469) (lf 1130494776270176282) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 221195) (lf 3359083) (lf 855780690921766960) (lf 221195)) (node (lf 102266259734690) (lf 9150422815860589019164) (lf 102266259734690) (lf 102266259734690)) (node (lf 8634058124478226456770) (lf 8855491107652069310536) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856929895) (lf 134702926594110) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013723795) (lf 918828887084204043) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 112161729380396) (lf 3557187603) (lf 3557187603)) (node (lf 132506252353743) (lf 131956025983066) (lf 132506252353743) (lf 132506252353743)) (node (lf 958549) (lf 828743704423596040) (lf 958549) (lf 958549))) (node (node (lf 12416393365) (lf 14228185172) (lf 12416393365) (lf 12416393365)) (node (lf 16711688377) (lf 8634031088580233429044) (lf 16711688377) (lf 16711688377)) (node (lf 12691900403601361141784) (lf 1130525561388253192) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326221) (lf 666609715362562060) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3342663) (lf 792718201510559770) (lf 1335431)) (node (lf 12148056197) (lf 9150485864056349065240) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182341) (lf 128655343566906) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 1103478676735262756) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 774704907479523460) (lf 3424627) (lf 936856486981271620) (lf 774704907479523460)) (node (lf 130303739076749) (lf 8634031075386093895708) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323595) (lf 123158993305676) (lf 130306155323595) (lf 130306155323595)) (node (lf 1076488969238724782) (lf 138004682702958) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 83418980840616371454885892) (lf 1080962875676033076) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11363716796102272647188) (lf 8634112148975479734316) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8855446076609772716176) (lf 9150621013826612281444) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1693419988264583256) (lf 693629115311538184) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 119859250954395) (lf 1035953267681312868) (lf 119859250954395) (lf 119859250954395)) (node (lf 35738356211759) (lf 9150611980239078457396) (lf 35738356211759) (lf 35738356211759)) (node (lf 1126020317460381850) (lf 1103486371706159116) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326231) (lf 792710504929165324) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 7231979450987862016036) (lf 4630814725)) (node (lf 12282355879) (lf 119856968712216) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852103) (lf 125357211287616) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711983305) (lf 101166210785318) (lf 16711983305) (lf 16711983305))) (node (node (lf 1433745) (lf 3506557) (lf 882809985267433534) (lf 1433745)) (node (lf 16040452263) (lf 9150638988642703196188) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 119860995244116) (lf 5436465223) (lf 5436465223)) (node (lf 16174948529) (lf 134703328460868) (lf 16174948529) (lf 16174948529))) (node (node (lf 117110136283269) (lf 12483354682) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091751) (lf 9150404814656219037748) (lf 105015777091751) (lf 105015777091751)) (node (lf 48933972369429) (lf 137999045009434) (lf 48933972369429) (lf 48933972369429)) (node (lf 140754267570412) (lf 101164197281800) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 6375596059) (lf 16107044871) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 9150485880549023481910) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556818520) (lf 1103473178103300116) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162407) (lf 7674755338759085572108) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3318163) (lf 999900283486847014) (lf 1122439)) (node (lf 1515685) (lf 8633850931400998748188) (lf 1515685) (lf 1515685)) (node (lf 50033081278531) (lf 8855392028460266979400) (lf 50033081278531) (lf 50033081278531)) (node (lf 16040943843) (lf 1130534359494672422) (lf 16040943843) (lf 16040943843))) (node (node (lf 14026940557) (lf 1080947482513244184) (lf 999906875724726340) (lf 14026940557)) (node (lf 132504104607919) (lf 8486322023603420708908) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 8855491114249139077204) (lf 1712209) (lf 1712209)) (node (lf 2007251) (lf 138002265997386) (lf 2007251) (lf 2007251))) (node (node (lf 12282175639) (lf 13422878792) (lf 12282175639) (lf 12282175639)) (node (lf 106115288719541) (lf 8265042163909842763828) (lf 106115288719541) (lf 106115288719541)) (node (lf 135254830104726) (lf 1130500272620437512) (lf 135254830104726) (lf 135254830104726)) (node (lf 3350935) (lf 1071931485487415304) (lf 3350935) (lf 3350935))) (node (node (lf 123158188490904) (lf 9150359763266782461976) (lf 123158188490904) (lf 123158188490904)) (node (lf 6644359235) (lf 9150593966940080570422) (lf 6644359235) (lf 6644359235)) (node (lf 15504023779) (lf 1130534358286712852) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 936849887495585812) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 101165136805910) (lf 155659)) (node (lf 10773132750418740527108) (lf 9150422813661565763608) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289283) (lf 8634031091878768312378) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003074083391570215076) (lf 1130507970409906202) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 80999653353768227677749252) (lf 3506539) (lf 96762929397808) (lf 80999653353768227677749252)) (node (lf 128655344124066) (lf 7822320292945868685340) (lf 128655344124066) (lf 128655344124066)) (node (lf 1053962173263995074) (lf 131954818023496) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 13503521126143666798638) (lf 16845832262) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7748434236364146507923) (lf 1008900883591462956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 9150539918246993887276) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353741) (lf 9150612004428334268512) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007253) (lf 8191020976244990836744) (lf 2007253) (lf 2007253))) (node (node (lf 50029725442067) (lf 1053962166686400523) (lf 50029725442067) (lf 50029725442067)) (node (lf 1531963) (lf 8412697181293080428596) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1130484879725854732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3244363) (lf 936849887898239002) (lf 1597603)) (node (lf 125906229502117) (lf 9150503878454858579992) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 7822320312737077985344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711999717) (lf 1103489671851704356) (lf 16711999717) (lf 16711999717))) (node (node (lf 918828892453707908) (lf 3424633) (lf 111063023042630) (lf 918828892453707908)) (node (lf 4228259887) (lf 9150566931048665137180) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871693) (lf 9150611993433217990732) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317723713584) (lf 1103492972131467326) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 99516339626131) (lf 12080021515) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 9150638997438796218412) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 9150666049822886068324) (lf 6107586627) (lf 6107586627)) (node (lf 17249018103) (lf 828753600028393480) (lf 17249018103) (lf 17249018103))) (node (node (lf 15944730714125) (lf 1117018060974129252) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405495) (lf 9150639001836842729524) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913153249393756454942) (lf 137998105100300) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244315) (lf 101164465569804) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 3227993) (lf 8781505953182282924068) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 8855446045267516456984) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 128655746220096) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040049) (lf 1130511269750145062) (lf 2040049) (lf 2040049))) (node (node (lf 1695919) (lf 100064618266635) (lf 936853181466984510) (lf 1695919)) (node (lf 62126769446957) (lf 136349911810076) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989323) (lf 8855446078252865290324) (lf 6375989323) (lf 6375989323)) (node (lf 958563) (lf 138002265882694) (lf 958563) (lf 958563))) (node (node (lf 7822230218758660702340) (lf 1026926274868150283) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015642841255) (lf 8412553066105004310580) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308436063486623764) (lf 1130480481410842632) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248952545) (lf 855758700689211400) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537345169) (lf 16643981323) (lf 10537345169) (lf 10537345169)) (node (lf 141300197744825) (lf 112162400469046) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490641) (lf 134702523645972) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309863) (lf 828744804740546580) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 8781505954281794551846) (lf 79791760533807327459983364)) (node (lf 1450121) (lf 7822230220953321111580) (lf 1450121) (lf 1450121)) (node (lf 99740291233317385855918090) (lf 9150566955237920948296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177963) (lf 1103489672657010736) (lf 16175177963) (lf 16175177963))) (node (node (lf 1450129) (lf 810733698323546123) (lf 999913472794427462) (lf 1450129)) (node (lf 106114751766673) (lf 9150422824656682041388) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192781) (lf 131955623329876) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 1130525566220091472) (lf 2023635) (lf 2023635))) (node (node (lf 13745439023113) (lf 1117004866834595916) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 109963242962996) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 1130507969201946632) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 8781587002582412951560) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 7822230218754297856024) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 9150611981338590085174) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 1130500273559961622) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 936830091722801172) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 936831191234428950) (lf 548883)) (node (lf 12148056227) (lf 8265006119719660945432) (lf 12148056227) (lf 12148056227)) (node (lf 125907840344261) (lf 9150566947541339553850) (lf 125907840344261) (lf 125907840344261)) (node (lf 65428391780391) (lf 1103492969715548186) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 112709673787525) (lf 3309935) (lf 882809992917844030) (lf 112709673787525)) (node (lf 164929965760524) (lf 7822338307344378200092) (lf 164929965760524) (lf 164929965760524)) (node (lf 44535388921869) (lf 8855392030659290234956) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090799) (lf 134704134553680) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29139004497941) (lf 1080958476085461003) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 119858310889516) (lf 12282388627) (lf 12282388627)) (node (lf 123709085524113) (lf 126458870415456) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147447) (lf 7010438362724686807048) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590831888008332066826) (lf 1026943869403299936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325107) (lf 119858847760436) (lf 12819325107) (lf 12819325107)) (node (lf 1558297154224209946) (lf 1103472078054785036) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195157) (lf 828747003226963980) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 828753601907441700) (lf 1409359877)) (node (lf 1368103) (lf 8412670144302153367576) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8412670166292385923136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175128777) (lf 1130514568150859812) (lf 16175128777) (lf 16175128777))) (node (node (lf 253963) (lf 3539321) (lf 130854232637510) (lf 253963)) (node (lf 7449600047) (lf 123155772080156) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 8855491109851092566092) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194321) (lf 134702925807678) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516339658901) (lf 1026920779659116598) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098977826827436180) (lf 136350985551916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14295916691) (lf 128658296356966) (lf 14295916691) (lf 14295916691)) (node (lf 2056411) (lf 8191102041038283653128) (lf 2056411) (lf 2056411))) (node (node (lf 156132597465100) (lf 15436144742) (lf 156132597465100) (lf 156132597465100)) (node (lf 864796144299327662) (lf 136351522422836) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321435) (lf 1103496267310956556) (lf 15101321435) (lf 15101321435)) (node (lf 3391773) (lf 1071957875780075532) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 828759099599880230) (lf 11074183301)) (node (lf 12416589991) (lf 125354526933016) (lf 12416589991) (lf 12416589991)) (node (lf 14027399365) (lf 8486421118188385828936) (lf 14027399365) (lf 14027399365)) (node (lf 1925227) (lf 1130514568285077542) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 810731504870522904) (lf 909831584239665214) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 8633886968994110799916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449862223) (lf 8634103163766457532500) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 16845045830) (lf 974899) (lf 974899))) (node (node (lf 30238650343447) (lf 12885426187) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322663) (lf 8412580087702768582708) (lf 135802505322663) (lf 135802505322663)) (node (lf 134154714497220) (lf 1130485978969063432) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162371) (lf 8781505937789120135176) (lf 3162371) (lf 3162371))) (node (node (lf 15100780689) (lf 8412417942723020161048) (lf 15100780689) (lf 15100780689)) (node (lf 17248559289) (lf 8634031089679745056822) (lf 17248559289) (lf 17248559289)) (node (lf 140752589668560) (lf 1103489670777962516) (lf 140752589668560) (lf 140752589668560)) (node (lf 3457325) (lf 828752501322055700) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9731907717) (lf 3391845) (lf 91265371258918) (lf 9731907717)) (node (lf 12550791341) (lf 8633886960198017777692) (lf 12550791341) (lf 12550791341)) (node (lf 129206509478091) (lf 9150593976835685220424) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175177957) (lf 1103492971191943216) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 954848888546885643) (lf 999913472794493008) (lf 1543675923)) (node (lf 16174817457) (lf 8633977040986658373676) (lf 16174817457) (lf 16174817457)) (node (lf 101553901283135817486237712) (lf 123159932829786) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056371) (lf 1130534363252768862) (lf 2056371) (lf 2056371))) (node (node (lf 1261056275853262868) (lf 1026937272333533268) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 16711622839) (lf 8412634130898297126964) (lf 16711622839) (lf 16711622839)) (node (lf 48933972287513) (lf 137997836664840) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 5534689831825006821388) (lf 3227913) (lf 3227913))) (node (node (lf 1351843) (lf 8486313005409049673752) (lf 1351843) (lf 1351843)) (node (lf 55530505150531) (lf 128655075131446) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442787) (lf 1130514567211335702) (lf 15772442787) (lf 15772442787)) (node (lf 3440955) (lf 999880487445659668) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 999881586957287446) (lf 1204357)) (node (lf 125906229436579) (lf 8265042148516679974936) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571875973) (lf 9150611983537613340730) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911075) (lf 1130525562596212762) (lf 16040911075) (lf 16040911075))) (node (node (lf 95118293049477) (lf 3457393) (lf 104465953390654) (lf 95118293049477)) (node (lf 11611185293) (lf 112160655638556) (lf 11611185293) (lf 11611185293)) (node (lf 1495239061920104460) (lf 119860458373196) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1080995317913796782) (lf 16845832280) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 29139004465157) (lf 954862086109429812) (lf 29139004465157) (lf 29139004465157)) (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 131956428636256) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023655) (lf 675614716802023432) (lf 2023655) (lf 2023655))) (node (node (lf 120409073885339) (lf 1053965465221333003) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126004372998078618) (lf 9150593965840568942644) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 120410684874907) (lf 1103478675124649996) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 828752500785184780) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 909828290805055524) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 116558433779736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 119859653066816) (lf 1646665) (lf 1646665)) (node (lf 1892553) (lf 1103512761596231716) (lf 1892553) (lf 1892553))) (node (node (lf 647199) (lf 3391869) (lf 114361558040656) (lf 647199)) (node (lf 1433767) (lf 125354795368476) (lf 1433767) (lf 1433767)) (node (lf 1062962225558880396) (lf 131955086458956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177937) (lf 134703328313412) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136316053) (lf 12214919222) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307581975) (lf 8043600170231632674868) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 9150666053121420951658) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 882806691161735176) (lf 2056429) (lf 2056429))) (node (node (lf 10537312397) (lf 1117021359509012586) (lf 10537312397) (lf 10537312397)) (node (lf 105015844192430) (lf 7822320307239519846454) (lf 105015844192430) (lf 105015844192430)) (node (lf 123160269373646) (lf 1130534357749841932) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178789) (lf 909804095509413900) (lf 3178789) (lf 3178789)))) (node (node (node (lf 73735) (lf 3162463) (lf 101166210400294) (lf 73735)) (node (lf 1368201) (lf 128653061865496) (lf 1368201) (lf 1368201)) (node (lf 114362699776136) (lf 112163608428616) (lf 114362699776136) (lf 114362699776136)) (node (lf 199018786078794) (lf 137999850078246) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 5436219409) (lf 1008889888475185176) (lf 936856480001867844) (lf 5436219409)) (node (lf 106114751783085) (lf 7527091331768779194412) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972619) (lf 8634112170965712289876) (lf 14966972619) (lf 14966972619)) (node (lf 13651122103079349665842) (lf 138004682096710) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10256632915856673923078) (lf 1026930675263766600) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653869361651925142) (lf 105565196386356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967005335) (lf 1130493675550572552) (lf 14967005335) (lf 14967005335)) (node (lf 3252619) (lf 909801896486158344) (lf 3252619) (lf 3252619))) (node (node (lf 15101075609) (lf 7379472332187444281368) (lf 15101075609) (lf 15101075609)) (node (lf 4765294659) (lf 119858981978166) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 1130514567077117972) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 747678907909849108) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13490069641) (lf 3539301) (lf 909828291610361904) (lf 13490069641)) (node (lf 15772115117) (lf 100066027552796) (lf 15772115117) (lf 15772115117)) (node (lf 120410416439491) (lf 125357748158536) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676909) (lf 134701986283568) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 1116978478555529244) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 8265060173910305767468) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 9150621008329054142554) (lf 123709085573325) (lf 123709085573325)) (node (lf 9224480056518695862450) (lf 7453115184498247565320) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893321) (lf 1080980467862077524) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 8043735278220454035508) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769369) (lf 1130517864806744072) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178765) (lf 6493920523659648335884) (lf 3178765) (lf 3178765))) (node (node (lf 15235080355) (lf 8264961083723387158552) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 7379562422871689527354) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603345245797105700) (lf 1130534358420930582) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3162431) (lf 747680006213517334) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 101165136658454) (lf 155653)) (node (lf 55528894275619) (lf 7822257240352062128152) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713432342723) (lf 9150503897146556252218) (lf 112713432342723) (lf 112713432342723)) (node (lf 15906676933) (lf 1130500273828397082) (lf 15906676933) (lf 15906676933))) (node (node (lf 614411) (lf 3391851) (lf 855780692129726512) (lf 614411)) (node (lf 128654538801314) (lf 102265050841116) (lf 128654538801314) (lf 128654538801314)) (node (lf 981897982156300482) (lf 9150639012831959007304) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856897071) (lf 138001461477438) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161207443) (lf 954857688062918700) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 8265096202707324796972) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556937) (lf 136354072559706) (lf 123709085556937) (lf 123709085556937)) (node (lf 958517) (lf 666607516339306504) (lf 958517) (lf 958517))) (node (node (lf 12416393353) (lf 14227767307) (lf 12416393353) (lf 12416393353)) (node (lf 136902151184537) (lf 9150539922645040398388) (lf 136902151184537) (lf 136902151184537)) (node (lf 12691900407449987383320) (lf 1103512759717183496) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162383) (lf 7453151215494289850380) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3457353) (lf 855785094605422618) (lf 1597575)) (node (lf 15369412773) (lf 109961363914776) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167502018) (lf 9150666026733141884986) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805726941351) (lf 1130500274499485732) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 918820095555379332) (lf 3252619) (lf 107764488273988) (lf 918820095555379332)) (node (lf 1062946280693858444) (lf 9150539909450900865052) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724082829) (lf 8486529206778466173004) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 1130511271360757822) (lf 1974385) (lf 1974385))) (node (node (lf 86321931657363) (lf 1080962874132037643) (lf 86321931657363) (lf 86321931657363)) (node (lf 1387172460461588500) (lf 9150620983040286703660) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1728595) (lf 126459138850916) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 8191047997842755108872) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 981886983818403986) (lf 1053967664244621323) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738356211743) (lf 125356405981236) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826911) (lf 1130507969470382092) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 7674638245168773726220) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 855774093852000292) (lf 9463472261)) (node (lf 15503581351) (lf 8412724187497681911832) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 9150620994035402981440) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040037) (lf 134702523793446) (lf 2040037) (lf 2040037))) (node (node (lf 1695889) (lf 3539325) (lf 7674728344649111994430) (lf 1695889)) (node (lf 16040583343) (lf 128653330300956) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 8412724220483030745172) (lf 6376005711) (lf 6376005711)) (node (lf 141303419117745) (lf 138001863344196) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6641530511650192507012) (lf 12482723851) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091735) (lf 100067638165556) (lf 105015777091735) (lf 105015777091735)) (node (lf 46734814781461) (lf 16845832309) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018097) (lf 999900281473581064) (lf 17249018097) (lf 17249018097))) (node (node (lf 4228112407) (lf 16107044875) (lf 4228112407) (lf 4228112407)) (node (lf 21475369008) (lf 109963377180726) (lf 21475369008) (lf 21475369008)) (node (lf 193520556818512) (lf 1130494775867523092) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211559) (lf 909804096448970764) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3342687) (lf 1071957877524906022) (lf 1237127)) (node (lf 1351817) (lf 9150359765465805717532) (lf 1351817) (lf 1351817)) (node (lf 58829979639883) (lf 9150539933640156676168) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 134702523875376) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187977) (lf 1116976279532273688) (lf 1071964470836396100) (lf 1187977)) (node (lf 12953460909) (lf 8633895976193365557292) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412361) (lf 9150639019429028773972) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007219) (lf 1103512764146368586) (lf 2007219) (lf 2007219))) (node (node (lf 12282159251) (lf 13422362635) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 8412616116499787612212) (lf 12416639157) (lf 12416639157)) (node (lf 16510501014) (lf 134702523547656) (lf 16510501014) (lf 16510501014)) (node (lf 3416479) (lf 909801897425715208) (lf 3416479) (lf 3416479))) (node (node (lf 123158188490896) (lf 94568200896536) (lf 123158188490896) (lf 123158188490896)) (node (lf 13624713411) (lf 123157516910646) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 1130488178931875862) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 101165002588180) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286731) (lf 3506497) (lf 855766397270605846) (lf 286731)) (node (lf 10773348923200854310916) (lf 102264782405656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 9150539925943575281722) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 1130511268944838682) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 3539307) (lf 999895880608301104) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 8412616103305648078876) (lf 1417261) (lf 1417261)) (node (lf 1053962173398212802) (lf 136352864600136) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13503521126143398363182) (lf 134703731900490) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1220629) (lf 1008900880973791243) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 116559775957036) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 125359358771296) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007221) (lf 8781316786604770230280) (lf 2007221) (lf 2007221))) (node (node (lf 50031738724379) (lf 14630469639) (lf 50031738724379) (lf 50031738724379)) (node (lf 172627486793778) (lf 8486484157588052852788) (lf 172627486793778) (lf 172627486793778)) (node (lf 50033349713947) (lf 1103464381473275916) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 8781316788803793485836) (lf 3293455) (lf 3293455)))) (node (node (node (lf 873787397950718084) (lf 3293515) (lf 101165405241370) (lf 873787397950718084)) (node (lf 125905692565637) (lf 112160387203096) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 109964048269376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023753) (lf 134701180829732) (lf 15504023753) (lf 15504023753))) (node (node (lf 139275) (lf 3449251) (lf 114361557975110) (lf 139275)) (node (lf 7449485359) (lf 119857237147676) (lf 7449485359) (lf 7449485359)) (node (lf 130306155323589) (lf 125358016593996) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317723467824) (lf 1130514569895690302) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 117108525670547) (lf 900819990092513334) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098979476296319140) (lf 128654404042796) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1745107) (lf 131956697071716) (lf 1745107) (lf 1745107)) (node (lf 17249018041) (lf 747672309632122888) (lf 17249018041) (lf 17249018041))) (node (node (lf 156132597514260) (lf 15301927012) (lf 156132597514260) (lf 156132597514260)) (node (lf 106115691405487) (lf 128654940913716) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913153249393756454942) (lf 909804098395127820) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277083) (lf 909828289194442764) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 936838887815823396) (lf 10000375941)) (node (lf 12416508069) (lf 9150593950447406153752) (lf 12416508069) (lf 12416508069)) (node (lf 48933166948361) (lf 9150666030031676768320) (lf 48933166948361) (lf 48933166948361)) (node (lf 1974473) (lf 134701315047462) (lf 1974473) (lf 1974473))) (node (node (lf 113261375783046) (lf 109960223064075) (lf 104459510792254) (lf 113261375783046)) (node (lf 62126769446929) (lf 7822230229749414133804) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731147) (lf 9150593983432754987092) (lf 7449731147) (lf 7449731147)) (node (lf 958547) (lf 134704133701702) (lf 958547) (lf 958547))) (node (node (lf 7822230220957683957892) (lf 1053947873035026443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841239) (lf 8633913994989921583156) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308434414017740820) (lf 1103463281693196296) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17248952513) (lf 7674701293364533772296) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953297049) (lf 7379400274593406222360) (lf 12953297049) (lf 12953297049)) (node (lf 12953575601) (lf 8265096208204882935862) (lf 12953575601) (lf 12953575601)) (node (lf 15101321425) (lf 138001058529300) (lf 15101321425) (lf 15101321425)) (node (lf 3326247) (lf 8781343814799604269076) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 882796791127900198) (lf 9740205138888510980100)) (node (lf 1515657) (lf 8043591149838238384156) (lf 1515657) (lf 1515657)) (node (lf 99740291233317385788735498) (lf 119860189937736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726117) (lf 1130511270421233712) (lf 15906726117) (lf 15906726117))) (node (node (lf 1712273) (lf 864776894657298443) (lf 1071971067906097222) (lf 1712273)) (node (lf 132504104607917) (lf 105564659515436) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 136353669906516) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 1130534362313244752) (lf 2023603) (lf 2023603))) (node (node (lf 48929945346069) (lf 13690830859) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288719513) (lf 7822338320538517733428) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526963769429) (lf 1103489669972656136) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 999873890375893000) (lf 3383707) (lf 3383707))) (node (node (lf 3422855203) (lf 8043591147639215128600) (lf 3422855203) (lf 3422855203)) (node (lf 15235375299) (lf 125356540198966) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 138001058545686) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 81369766608916) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 82469278236694) (lf 548899)) (node (lf 15369281699) (lf 105563317338136) (lf 15369281699) (lf 15369281699)) (node (lf 112713432342661) (lf 119859250413626) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808136231) (lf 1130514567479771162) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293082253) (lf 3342703) (lf 104465953243198) (lf 95118293082253)) (node (lf 164929764360204) (lf 8412634117704157593628) (lf 164929764360204) (lf 164929764360204)) (node (lf 42336231399437) (lf 9150539935839179931724) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 138002669437008) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46731190542357) (lf 11543085067) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824099) (lf 8486511174787770613804) (lf 12550824099) (lf 12550824099)) (node (lf 132505178546321) (lf 9150639026026098540640) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986798647) (lf 7231799291609604079624) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897410068490) (lf 1026943867054456843) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 8412724202890844700724) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558295504352788506) (lf 1130493675819008012) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227925) (lf 7010456379322219577356) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 747687702794911780) (lf 2483101701)) (node (lf 56628540203047) (lf 8486457120597125791768) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736542807803314182) (lf 9150539929242110165056) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1974503) (lf 1103496268921569316) (lf 1974503) (lf 1974503))) (node (node (lf 385035) (lf 3187075) (lf 936859785516154954) (lf 385035)) (node (lf 1450159) (lf 8486529180390187106332) (lf 1450159) (lf 1450159)) (node (lf 1062963875027697860) (lf 9150639015030982262860) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194289) (lf 138001460691006) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108525703317) (lf 1035927978913873974) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098979476296204436) (lf 7379517383576880857140) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1794259) (lf 9150666050922397696102) (lf 1794259) (lf 1794259)) (node (lf 2056379) (lf 828759097586614280) (lf 2056379) (lf 2056379))) (node (node (lf 10537361557) (lf 15435874315) (lf 10537361557) (lf 10537361557)) (node (lf 105565935583414) (lf 8633913996089433210934) (lf 105565935583414) (lf 105565935583414)) (node (lf 123710025195727) (lf 1130517865075179532) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 7674701295563557027852) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 792724798580326438) (lf 13221666949)) (node (lf 1450151) (lf 8855473066865280729112) (lf 1450151) (lf 1450151)) (node (lf 114912455598217) (lf 8633995070778330677320) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630363545429098570) (lf 1103496269055787046) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5435957261) (lf 900803497418096664) (lf 936853182003937342) (lf 5435957261)) (node (lf 11216124835161333678096) (lf 9150395803058917769260) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027448523) (lf 8855464092651374805076) (lf 14027448523) (lf 14027448523)) (node (lf 811091) (lf 134705073340486) (lf 811091) (lf 811091))) (node (node (lf 84022336846697872777953286) (lf 954873081225707592) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 8486367063997741006900) (lf 135802505322647) (lf 135802505322647)) (node (lf 134154714497172) (lf 1103466580228128776) (lf 134154714497172) (lf 134154714497172)) (node (lf 3187075) (lf 882780298453483528) (lf 3187075) (lf 3187075))) (node (node (lf 15101075613) (lf 8486204919017992585240) (lf 15101075613) (lf 15101075613)) (node (lf 17248559281) (lf 9150539923744552026166) (lf 17248559281) (lf 17248559281)) (node (lf 1859683) (lf 81371712765972) (lf 1859683) (lf 1859683)) (node (lf 3506477) (lf 738671707447132180) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10268778629) (lf 3424613) (lf 999890383050162214) (lf 10268778629)) (node (lf 15772016813) (lf 9150395794262824747036) (lf 15772016813) (lf 15772016813)) (node (lf 120410282221763) (lf 123158724870216) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177933) (lf 1130514568956166192) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 1026906486007955484) (lf 1071971067906162768) (lf 1812111379)) (node (lf 16174686353) (lf 9150485875051465343020) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461298487312) (lf 8634103167064992415834) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859795) (lf 5460866824533992112136) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 1035944471588290644) (lf 10268893333) (lf 10268893333)) (node (lf 136901614297241) (lf 8633995059783214399540) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426865689) (lf 1103492968507588616) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260681) (lf 5682263784414951669772) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 9150395792063801491480) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021443) (lf 9150666024534118629430) (lf 55531042021443) (lf 55531042021443)) (node (lf 8634112179769926238370) (lf 1130517865746268182) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473723) (lf 738672806958759958) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 1071939182068957206) (lf 1335429)) (node (lf 12148121765) (lf 8412616101106624823320) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 125356808634426) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 1130534358689366042) (lf 15504007335) (lf 15504007335))) (node (node (lf 112710479093893) (lf 3482023) (lf 1071961177267748926) (lf 112710479093893)) (node (lf 15906218125) (lf 8043735265026314502172) (lf 15906218125) (lf 15906218125)) (node (lf 1495237412451287052) (lf 8412724216084984234060) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8855513644349823500462) (lf 134705074077790) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801187861) (lf 1008905281637974068) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 8634103141776224976940) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855378520966094717072) (lf 136354475212896) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577781943) (lf 8191029983444245594120) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073868947) (lf 1117015861950873696) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868874) (lf 1130500272888872972) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227927) (lf 828753600296828940) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 936849888569327652) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 8265123213309972791320) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535120453701) (lf 123158187999296) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712081637) (lf 1130534359360454692) (lf 16712081637) (lf 16712081637))) (node (node (lf 647215) (lf 3416479) (lf 1071971072872398928) (lf 647215)) (node (lf 1564847) (lf 8634112140179386712092) (lf 1564847) (lf 1564847)) (node (lf 1062963875027648652) (lf 136353133035596) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057660081) (lf 138001863196740) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516339626117) (lf 12214255627) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 8264961099116549947444) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569875) (lf 131957099724906) (lf 14698569875) (lf 14698569875)) (node (lf 2105589) (lf 101164197134344) (lf 2105589) (lf 2105589))) (node (node (lf 86321998758028) (lf 15704580202) (lf 86321998758028) (lf 86321998758028)) (node (lf 1581121) (lf 8043681236124437119030) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1103464382010146836) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 936825693676290060) (lf 3195173) (lf 3195173)))) (node (node (node (lf 188423) (lf 3211615) (lf 909828290939273254) (lf 188423)) (node (lf 12416589989) (lf 9150666008041444212760) (lf 12416589989) (lf 12416589989)) (node (lf 1663051) (lf 8265096218100487585864) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1103503965637296166) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731940489) (lf 1026904286984699928) (lf 107758045675588) (lf 9731940489)) (node (lf 132503030849709) (lf 7822239236948668891180) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714443) (lf 8855473099850629562452) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 1103496271471706186) (lf 2023669) (lf 2023669))) (node (node (lf 10256632915856606773254) (lf 1035937874518523976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 7527172400960118521908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716375) (lf 1103473177297993736) (lf 16577716375) (lf 16577716375)) (node (lf 3293443) (lf 936823494653034504) (lf 3293443) (lf 3293443))) (node (node (lf 15101075601) (lf 7822194189957278826520) (lf 15101075601) (lf 15101075601)) (node (lf 5033730115) (lf 8412724203990356328502) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 1103496267847827476) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 828759098391920660) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13490135177) (lf 3408231) (lf 936849889374634032) (lf 13490135177)) (node (lf 12550791331) (lf 8264979100320919928860) (lf 12550791331) (lf 12550791331)) (node (lf 129206509461699) (lf 8634112164368642523208) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906480301) (lf 1130525564072607792) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 10470088732) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 8486421102795223040044) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595533) (lf 126458467762266) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007157) (lf 630578720528236552) (lf 2007157) (lf 2007157))) (node (node (lf 12416393367) (lf 1117009263874179079) (lf 12416393367) (lf 12416393367)) (node (lf 16711622837) (lf 8265096207105371308084) (lf 16711622837) (lf 16711622837)) (node (lf 66526426767385) (lf 134699301928968) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195149) (lf 828743704692031500) (lf 3195149) (lf 3195149))) (node (node (lf 1466531) (lf 8412535036313332006936) (lf 1466531) (lf 1466531)) (node (lf 55531042086981) (lf 8633941019886220738618) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604253569890156580) (lf 1103472078994309146) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3244351) (lf 747680007421476886) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 909828289865531414) (lf 286725)) (node (lf 55528894341157) (lf 8264979098121896673304) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111478853827) (lf 112162668904506) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369543845) (lf 134702523695130) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3441003) (lf 882802289893998640) (lf 1155085)) (node (lf 128655344124076) (lf 9150449837458353291292) (lf 128655344124076) (lf 128655344124076)) (node (lf 1053955576194228418) (lf 128656283091016) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61030076833839) (lf 134703329247300) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013756563) (lf 954857684640038923) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 8486457131592242069548) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 8486529217773582450784) (lf 132505178579145) (lf 132505178579145)) (node (lf 2040053) (lf 7674512142180183867400) (lf 2040053) (lf 2040053))) (node (node (lf 828746454143238280) (lf 1008926169741606923) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 116560312827956) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 1130534357481406472) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 7674512144379207122956) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3162443) (lf 882806692369694746) (lf 1335443)) (node (lf 15369281669) (lf 8265060162915189489688) (lf 15369281669) (lf 15369281669)) (node (lf 7822338331541218279556) (lf 131953878499386) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 134702523777060) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 918828891648401540) (lf 3375481) (lf 999906881764573252) (lf 918828891648401540)) (node (lf 1433647) (lf 116558702215196) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 8634103159368411021388) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856716849) (lf 134702925660222) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190675) (lf 1116991672695062580) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740181) (lf 126455380754476) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107603027) (lf 9150639028225121796196) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583256) (lf 738665110377365512) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 119859250946194) (lf 1080989263955099748) (lf 119859250946194) (lf 119859250946194)) (node (lf 11732417495893935505438) (lf 9150620987438333214772) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690034719) (lf 1103489670241091596) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162395) (lf 855785093665898508) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 7674701308757696561188) (lf 10000343173)) (node (lf 15503646887) (lf 8486511163792654336024) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964745) (lf 126456722931776) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876169) (lf 138001058676774) (lf 1876169) (lf 1876169))) (node (node (lf 1433735) (lf 3383707) (lf 882809986475393086) (lf 1433735)) (node (lf 1450033) (lf 9150666010240467468316) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 8486511196778003169364) (lf 7449747535) (lf 7449747535)) (node (lf 9445818464107209818288) (lf 1130534361507938372) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7822122132367603810436) (lf 954868683179196480) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505339063) (lf 7822257255745224917044) (lf 135802505339063) (lf 135802505339063)) (node (lf 48933972254741) (lf 16845283398) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018081) (lf 1071957875511640072) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375596055) (lf 16643981319) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 8486421108292781178934) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457315920) (lf 1103478675661520916) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227943) (lf 6051207677487115059220) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3408225) (lf 7231979452087373643814) (lf 1368199)) (node (lf 12416589961) (lf 7379508363183486566428) (lf 12416589961) (lf 12416589961)) (node (lf 99739700883462732043010058) (lf 116561655005256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772442827) (lf 138001058758704) (lf 15772442827) (lf 15772442827))) (node (node (lf 11879456905) (lf 10201653272) (lf 111056580591686) (lf 11879456905)) (node (lf 11879686289) (lf 9150404810258172526636) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 128657088397396) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056439) (lf 1130534361910591562) (lf 2056439) (lf 2056439))) (node (node (lf 819738705199775878) (lf 1053954470104891403) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107974297) (lf 8633977045384704884788) (lf 101717107974297) (lf 101717107974297)) (node (lf 16510599318) (lf 138001058430984) (lf 16510599318) (lf 16510599318)) (node (lf 3449251) (lf 8191264170624869285896) (lf 3449251) (lf 3449251))) (node (node (lf 123158188458128) (lf 7379508360984463310872) (lf 123158188458128) (lf 123158188458128)) (node (lf 14161584323) (lf 8486529194683838267446) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 1130493676490096662) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 1071957876316946452) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3522881) (lf 882787995034877974) (lf 548875)) (node (lf 10773348927598900822020) (lf 7379562404179991855128) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182403) (lf 116560715481146) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365607) (lf 134700509741082) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 936845485422542896) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 8633977032190565351452) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 8486457149184428113996) (lf 1679437) (lf 1679437)) (node (lf 132507192090855) (lf 138002266783818) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 29138736029715) (lf 1026915279751708683) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550856883) (lf 8412697176895033917484) (lf 12550856883) (lf 12550856883)) (node (lf 132505178579089) (lf 8634112177562782056544) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023543) (lf 6124994647185017716744) (lf 2023543) (lf 2023543))) (node (node (lf 50031738740763) (lf 14630838362) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 8634058110177997701172) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 1130485979237498892) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326223) (lf 675616914617319436) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3342667) (lf 882790194058133530) (lf 1089541)) (node (lf 125906229436549) (lf 8043735262827291246616) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167501956) (lf 9150503900445091135552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892581) (lf 137999715713060) (lf 1892581) (lf 1892581))) (node (node (lf 253969) (lf 3473785) (lf 12348751942) (lf 253969)) (node (lf 4228243495) (lf 8412724189696705167388) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 9150621000632472748108) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194349) (lf 1103496270666399806) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136283283) (lf 954863185621057590) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296319124) (lf 9150666019036560490540) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14698586323) (lf 136354743648356) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284664) (lf 7674593206973476683784) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 156132597514252) (lf 15301640203) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115691372719) (lf 9150666023434607001652) (lf 106115691372719) (lf 106115691372719)) (node (lf 1576312652513787934) (lf 1103492968776024076) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3326235) (lf 936849886958714892) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074117765) (lf 3342681) (lf 90165859631140) (lf 11074117765)) (node (lf 11208532105) (lf 123155503644696) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852041) (lf 131954281152576) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040009) (lf 137999849930790) (lf 2040009) (lf 2040009))) (node (node (lf 1187857) (lf 702645113813434392) (lf 999903577189695550) (lf 1187857)) (node (lf 11215908654132681342992) (lf 8043591158634331406380) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 123159530176596) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 138002668585030) (lf 974947) (lf 974947))) (node (node (lf 7822230220957885309060) (lf 1116998269764829248) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 100617327796375) (lf 9150422829054728552500) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308436063486509076) (lf 1130484879457419272) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17248821441) (lf 855758701897170952) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100780697) (lf 7822122132363240767512) (lf 15100780697) (lf 15100780697)) (node (lf 17248559295) (lf 8412670160794827784246) (lf 17248559295) (lf 17248559295)) (node (lf 17248821471) (lf 1103486372243030036) (lf 17248821471) (lf 17248821471)) (node (lf 3375405) (lf 6125057704176870785044) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9740205143286557491204) (lf 3539297) (lf 882796792335859750) (lf 9740205143286557491204)) (node (lf 828759099600830600) (lf 8412526031313100505116) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 113813212455107) (lf 8412724213885960978504) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726093) (lf 134701986136112) (lf 15906726093) (lf 15906726093))) (node (node (lf 14027202705) (lf 900805696441352220) (lf 122052099637318) (lf 14027202705)) (node (lf 132503030833297) (lf 7822320301741961707564) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750363153) (lf 8634085152666482901082) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056419) (lf 134706147213400) (lf 2056419) (lf 2056419))) (node (node (lf 48929945346057) (lf 1008922873824018516) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184567) (lf 8043699249423435006004) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332377) (lf 1130511267736879112) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 1071931485487562760) (lf 3178761) (lf 3178761))) (node (node (lf 3422871587) (lf 8264952076524132401176) (lf 3422871587) (lf 3422871587)) (node (lf 1017928978064244931) (lf 8634112154473037873206) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504007331) (lf 1130507970141470742) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 999880487445512212) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 999881586957139990) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 7527172385566955733016) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377215173) (lf 8634085135074296856634) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400242012121219142) (lf 1103496268250480666) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112710479126669) (lf 3408241) (lf 909831590682116158) (lf 112710479126669)) (node (lf 11879686309) (lf 8633995046589074866204) (lf 11879686309) (lf 11879686309)) (node (lf 44535388872717) (lf 116561923440716) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994799) (lf 12348989528) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 29138736029701) (lf 864790088797028363) (lf 29138736029701) (lf 29138736029701)) (node (lf 12550824083) (lf 8634085127377715462188) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353681) (lf 128657893703776) (lf 132506252353681) (lf 132506252353681)) (node (lf 2040055) (lf 675614715594063880) (lf 2040055) (lf 2040055))) (node (node (lf 102814874558611) (lf 1035951068658057312) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325083) (lf 8486511179185817124916) (lf 12819325083) (lf 12819325083)) (node (lf 122610245066955) (lf 1103473177566429196) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326229) (lf 7453178237092054122508) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3178833) (lf 792723699068698660) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 8855392002071987912728) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736546106405347334) (lf 116561118134336) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16711999689) (lf 134701180977188) (lf 16711999689) (lf 16711999689))) (node (node (lf 385031) (lf 3219847) (lf 111063023157322) (lf 385031)) (node (lf 12819243183) (lf 8634103132980131954716) (lf 12819243183) (lf 12819243183)) (node (lf 936861435992506508) (lf 128656551526476) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303419363537) (lf 1130525565012131902) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 99516071190661) (lf 1080963975187660854) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 7527091336166825705524) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 131956831289446) (lf 1728707) (lf 1728707)) (node (lf 3113076) (lf 792708307113869320) (lf 3113076) (lf 3113076))) (node (node (lf 10537361549) (lf 1080992562489983082) (lf 10537361549) (lf 10537361549)) (node (lf 105565935583406) (lf 9150422830154240180278) (lf 105565935583406) (lf 105565935583406)) (node (lf 15101321423) (lf 134699570364428) (lf 15101321423) (lf 15101321423)) (node (lf 3490077) (lf 855760900920426508) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 855785095410728998) (lf 13221798021)) (node (lf 12416508041) (lf 126454038577176) (lf 12416508041) (lf 12416508041)) (node (lf 13490495625) (lf 8855355999663247949896) (lf 13490495625) (lf 13490495625)) (node (lf 199018987479138) (lf 1130517866820010022) (lf 199018987479138) (lf 199018987479138))) (node (node (lf 3288473609) (lf 954846692946640920) (lf 8781587032269226901566) (lf 3288473609)) (node (lf 11216124835161333661712) (lf 98967589650476) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14966989007) (lf 9150611997831264501844) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 138003608223814) (lf 811059) (lf 811059))) (node (node (lf 10256524826167014998022) (lf 981894678989979720) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7010591510958326464662) (lf 8633941016587685855284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098995421161226388) (lf 1130488177992351752) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 7674728314962298044424) (lf 3195139) (lf 3195139))) (node (node (lf 12953264273) (lf 9150287705672744402968) (lf 12953264273) (lf 12953264273)) (node (lf 1153027620231119024) (lf 116560447045686) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913040483) (lf 134700107087892) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 738671708655091732) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13490004101) (lf 3457381) (lf 936839987864404006) (lf 13490004101)) (node (lf 12550774947) (lf 98966515908636) (lf 12550774947) (lf 12550774947)) (node (lf 129206375243971) (lf 8634103157169387765832) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177901) (lf 1103496269726875696) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 1053928083772227612) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 109962706092076) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461298454544) (lf 9150612001129799385178) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 828739306377019400) (lf 1859763) (lf 1859763))) (node (node (lf 84122774184073) (lf 1053958870097805396) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 9150503893848021368884) (lf 12953526453) (lf 12953526453)) (node (lf 66526963769417) (lf 1130514566271811592) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 6051198665889813790732) (lf 3293449) (lf 3293449))) (node (node (lf 15235063971) (lf 98966247473176) (lf 15235063971) (lf 15235063971)) (node (lf 46734412161093) (lf 131953610063926) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 134700241453078) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 738672808166719510) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 738675005982015514) (lf 1597573)) (node (lf 11611185285) (lf 8633977029991542095896) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 126456320278586) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 1103473179177041956) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835717) (lf 3539313) (lf 107764488126532) (lf 112711552835717)) (node (lf 97318390243469) (lf 8412670146501176623132) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920055308) (lf 8634085144969901506636) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1080995317913600174) (lf 138003608961118) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 83417800140907063963435012) (lf 1026919680147488820) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1387172460461703204) (lf 9150611975841031946284) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8855446076609906966672) (lf 8634112179761805312100) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023607) (lf 828747002958528520) (lf 2023607) (lf 2023607))) (node (node (lf 102265051635858) (lf 15033491552) (lf 102265051635858) (lf 102265051635858)) (node (lf 35738356244535) (lf 8486529193584326639668) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126021967331868826) (lf 101164465954828) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277079) (lf 747674508655378444) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 101166076330020) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 8634058094784834912280) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 8486529200181396406336) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175112393) (lf 1103478676869480486) (lf 16175112393) (lf 16175112393))) (node (node (lf 81605370723245044590002182) (lf 3441021) (lf 122058139484248) (lf 81605370723245044590002182)) (node (lf 1958063) (lf 126454307012636) (lf 1958063) (lf 1958063)) (node (lf 1695823) (lf 8412697198885266473044) (lf 1695823) (lf 1695823)) (node (lf 17248952529) (lf 1103492972534120516) (lf 17248952529) (lf 17248952529))) (node (node (lf 117108525670533) (lf 900822189115768890) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503578646) (lf 8412535051706494795828) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1744981) (lf 136355146301546) (lf 1744981) (lf 1744981)) (node (lf 2105581) (lf 909828288926007304) (lf 2105581) (lf 2105581))) (node (node (lf 2080595991) (lf 15704342539) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 8265042165009354391606) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018385) (lf 1130488178797658132) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227941) (lf 76971720097804) (lf 3227941) (lf 3227941)))) (node (node (node (lf 319495) (lf 3244383) (lf 936849888703545382) (lf 319495)) (node (lf 1450149) (lf 131951596797976) (lf 1450149) (lf 1450149)) (node (lf 50032947060803) (lf 8412670170690432434248) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906726091) (lf 1130525563401519142) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187981) (lf 1035911486239457304) (lf 999906875724578884) (lf 1187981)) (node (lf 12953460911) (lf 8043600165833586163756) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 9150621005030519259220) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 1130517869235929162) (lf 2056437) (lf 2056437))) (node (node (lf 100615582834835) (lf 1053952273028038728) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 7822320306140008218676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16510599378) (lf 1130494775062216712) (lf 16510599378) (lf 16510599378)) (node (lf 3318163) (lf 74772696842248) (lf 3318163) (lf 3318163))) (node (node (lf 105563586494608) (lf 8043555118842196099096) (lf 105563586494608) (lf 105563586494608)) (node (lf 5033746499) (lf 8486511180285328752694) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 137998642118676) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 882806691967041556) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7379382255801213173892) (lf 3424615) (lf 101166881636400) (lf 7379382255801213173892)) (node (lf 15772115119) (lf 8412553052910864777244) (lf 15772115119) (lf 15772115119)) (node (lf 129207314800843) (lf 9150620998433449492552) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855504637150434525356) (lf 1103512762401538096) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161191059) (lf 10469212171) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 8633995055385167888428) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 9150639022727563657306) (lf 123709085573321) (lf 123709085573321)) (node (lf 991349) (lf 6051198663690790535176) (lf 991349) (lf 991349))) (node (node (lf 101715094462601) (lf 1117009264881107028) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614280857) (lf 8412670159695316156468) (lf 136901614280857) (lf 136901614280857)) (node (lf 12691900407449987481672) (lf 137997836812296) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3244301) (lf 7010429357724455305228) (lf 3244301) (lf 3244301))) (node (node (lf 1859747) (lf 8633895965198249279512) (lf 1859747) (lf 1859747)) (node (lf 97926090784102505085681668) (lf 9150449853951027707962) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603345245796859940) (lf 1130493676758532122) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3309887) (lf 792716002487304214) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 936849887629803542) (lf 548869)) (node (lf 55528357404677) (lf 8633913979596758794264) (lf 55528357404677) (lf 55528357404677)) (node (lf 125907571876035) (lf 8265096210403906191418) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 138001058578458) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 42334217805837) (lf 3457387) (lf 936845484885590064) (lf 42334217805837)) (node (lf 128655344107682) (lf 105563585773596) (lf 128655344107682) (lf 128655344107682)) (node (lf 1053962173398221003) (lf 9150666034429723279432) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 110620845065368920025317422) (lf 16443179078) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161240211) (lf 981879282806915083) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 8634031084182186917932) (lf 12550840499) (lf 12550840499)) (node (lf 114912724066449) (lf 8634103170363527299168) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007269) (lf 666607517547266056) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 1053962168632688730) (lf 1269787) (lf 1269787)) (node (lf 9150449853405433594008) (lf 8265123228703135580212) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 52232909905947) (lf 1103463281961631756) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 666609716570521612) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3195211) (lf 101165405093914) (lf 1597587)) (node (lf 99517413499013) (lf 8855355973274968883224) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 136351925076026) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175128805) (lf 1130507971080994852) (lf 16175128805) (lf 16175128805))) (node (node (lf 918828892453732493) (lf 3408249) (lf 1071964475802632260) (lf 918828892453732493)) (node (lf 3288719399) (lf 8634058096983858167836) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 8855464088253328293964) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723713616) (lf 138001460543550) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 117108257235091) (lf 12080701492) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 8855491092258906521644) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933395) (lf 128658162139236) (lf 5704933395) (lf 5704933395)) (node (lf 206716307144792) (lf 738665111585325064) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1286173) (lf 1080989262411497483) (lf 1286173) (lf 1286173)) (node (lf 11732412989545260630046) (lf 126455917625396) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1576312652513886286) (lf 134699570216972) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3195163) (lf 882806691430170636) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3178841) (lf 855774095059959844) (lf 11074084997)) (node (lf 127005875298467) (lf 8634085116382599184408) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852101) (lf 9150639008433912496192) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712081609) (lf 1130507971215212582) (lf 16712081609) (lf 16712081609))) (node (node (lf 1695879) (lf 83571943604235) (lf 8781532989073698357310) (lf 1695879)) (node (lf 62126769446959) (lf 131951865233436) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302214727) (lf 8634085149367948017748) (lf 5302214727) (lf 5302214727)) (node (lf 974965) (lf 134703730999366) (lf 974965) (lf 974965))) (node (node (lf 7822230220957885309074) (lf 954868679756480523) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107859607) (lf 8264979113515059462196) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308436063486623812) (lf 1103458883646619656) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249018049) (lf 7231979435594699227144) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375858207) (lf 16644104312) (lf 6375858207) (lf 6375858207)) (node (lf 12953575609) (lf 9150503894947532996662) (lf 12953575609) (lf 12953575609)) (node (lf 193520556769360) (lf 1130500273425743892) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260711) (lf 6124994653782087483412) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9739988966106397196292) (lf 3440993) (lf 855775194571587622) (lf 9739988966106397196292)) (node (lf 1515697) (lf 7527082315773431414812) (lf 1515697) (lf 1515697)) (node (lf 99740291179273090748661770) (lf 8634058121173113978952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234498250) (lf 1130507971886301232) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14026940553) (lf 810733703893778460) (lf 114355115524166) (lf 14026940553)) (node (lf 16174686381) (lf 100067101294636) (lf 16174686381) (lf 16174686381)) (node (lf 62127843418185) (lf 9150666041026793046100) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 134704133767248) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 1080976069815566412) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 9150485879449511854132) (lf 136901614297269) (lf 136901614297269)) (node (lf 135254830104726) (lf 1103486371437723656) (lf 135254830104726) (lf 135254830104726)) (node (lf 3482023) (lf 936823495189987336) (lf 3482023) (lf 3482023))) (node (node (lf 1335331) (lf 7527082313574408159256) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 8634103147273783115830) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 1130494776001740822) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 882786896731209748) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 882787996242837526) (lf 286739)) (node (lf 11611185315) (lf 7822284261949826400280) (lf 11611185315) (lf 11611185315)) (node (lf 117111747322053) (lf 8634058113476532584506) (lf 117111747322053) (lf 117111747322053)) (node (lf 65428391780423) (lf 137999044624410) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 999895880608448560) (lf 81000834017453136196747268)) (node (lf 164929965760548) (lf 109961632350236) (lf 164929965760548) (lf 164929965760548)) (node (lf 44535388921925) (lf 8634031101774372962380) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090831) (lf 114361558278224) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 29139004465171) (lf 1053936877918584843) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282388643) (lf 9150566939844758159404) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353737) (lf 9150621011627589025888) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121147495) (lf 828744803935240200) (lf 8121147495) (lf 8121147495))) (node (node (lf 85231410240267290920763402) (lf 14630469643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 172627285393434) (lf 9150566944242804670516) (lf 172627285393434) (lf 172627285393434)) (node (lf 1558297154224275482) (lf 1130488178260787212) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178773) (lf 675616915825278988) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3375437) (lf 84668301492250) (lf 872488965)) (node (lf 8412526040113556504708) (lf 8265096191712208519192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027628456416746422278) (lf 112163071557696) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16712081639) (lf 1103492970386636836) (lf 16712081639) (lf 16712081639))) (node (node (lf 647185) (lf 3506553) (lf 122058139484230) (lf 647185)) (node (lf 7449468967) (lf 8634085118581622439964) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323533) (lf 126457528238156) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248952559) (lf 1130517868430622782) (lf 17248952559) (lf 17248952559))) (node (node (lf 86321931657349) (lf 1008906381149601846) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 131952938975276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916739) (lf 9150639029324633423974) (lf 14295916739) (lf 14295916739)) (node (lf 2056427) (lf 747672310840082440) (lf 2056427) (lf 2056427))) (node (node (lf 1279038238836817932) (lf 1117019160485757030) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911309487) (lf 131953475846196) (lf 105015911309487) (lf 105015911309487)) (node (lf 1576312102422429726) (lf 1130514566540247052) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3375389) (lf 101164465717260) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 936838888352776228) (lf 13221601413)) (node (lf 1368229) (lf 9150611964845915668504) (lf 1368229) (lf 1368229)) (node (lf 12101460473106039095364) (lf 136352327729216) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1117024664420122824) (lf 1103492970520854566) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1140957193) (lf 774702707851493400) (lf 1071961172301365310) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 8486313016404165951532) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731143) (lf 8486529211176512684116) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 16442392646) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 12886007872) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 102266661453876) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112149942421) (lf 1103464381204840456) (lf 117112149942421) (lf 117112149942421)) (node (lf 1157561459784024256) (lf 8191210127429340741640) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 12953297041) (lf 8043483061248158040088) (lf 12953297041) (lf 12953297041)) (node (lf 12953526449) (lf 8486457137089800208438) (lf 12953526449) (lf 12953526449)) (node (lf 17248821457) (lf 1130507970007253012) (lf 17248821457) (lf 17248821457)) (node (lf 3440941) (lf 6493992585651732906004) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9740205143287027277830) (lf 3375461) (lf 936839987327451174) (lf 9740205143287027277830)) (node (lf 11745468579) (lf 8486313007608072929308) (lf 11745468579) (lf 11745468579)) (node (lf 120410416455883) (lf 8634085142770878251080) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726061) (lf 138000521019440) (lf 15906726061) (lf 15906726061))) (node (node (lf 1204243) (lf 954848891969896476) (lf 130849266401350) (lf 1204243)) (node (lf 12953460881) (lf 8265042159511796252716) (lf 12953460881) (lf 12953460881)) (node (lf 101553310987325458780586000) (lf 9150593986731289870426) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056403) (lf 138004682096728) (lf 2056403) (lf 2056403))) (node (node (lf 48929945329673) (lf 1008922871206674443) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639129) (lf 8265060178308352278580) (lf 12416639129) (lf 12416639129)) (node (lf 66526426865737) (lf 134699301781512) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 8781650052977196253192) (lf 3211529) (lf 3211529))) (node (node (lf 6644097059) (lf 8412526029114077249560) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 126456051843126) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 137998776188950) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 936830092259754004) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 936831191771381782) (lf 1106053)) (node (lf 125905692565667) (lf 7822320290746845429784) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111478853765) (lf 123157785346106) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219110) (lf 1130517866014703642) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 112711552868493) (lf 3441009) (lf 936853188446388286) (lf 112711552868493)) (node (lf 11879686285) (lf 9150503880653881835548) (lf 11879686285) (lf 11879686285)) (node (lf 1495239061920104516) (lf 9150566957436944203852) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1080995317913796814) (lf 16443179096) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 46732801155093) (lf 900818890580885556) (lf 46732801155093) (lf 46732801155093)) (node (lf 6863008549520194945170) (lf 9150593961442522431532) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8855446076609906966728) (lf 9150666047623862812768) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16712130743) (lf 7674521149379438624776) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407060603027) (lf 1053965467167572064) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824091) (lf 8634085131775761973300) (lf 12550824091) (lf 12550824091)) (node (lf 122610245001371) (lf 1130494775330652172) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 7674539165976971395084) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 101166076182564) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 9150539907251877609496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736546106338197510) (lf 8634058116775067467840) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040039) (lf 1103503965503078436) (lf 2040039) (lf 2040039))) (node (node (lf 385055) (lf 3375485) (lf 1071967774337515594) (lf 385055)) (node (lf 16040468655) (lf 9150611967044938924060) (lf 16040468655) (lf 16040468655)) (node (lf 1062963875027697804) (lf 9150666036628746534988) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507191877809) (lf 1130534361105285182) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108257235077) (lf 1116992772206690358) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307680295) (lf 7822239241346715402292) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 136354877866086) (lf 1728659) (lf 1728659)) (node (lf 2105595) (lf 855785093397463048) (lf 2105595) (lf 2105595))) (node (node (lf 86322065875085) (lf 1080992560946429963) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935550638) (lf 7379562420672666271798) (lf 105565935550638) (lf 105565935550638)) (node (lf 14967070927) (lf 1103512759985618956) (lf 14967070927) (lf 14967070927)) (node (lf 3522845) (lf 7453367388276404027404) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3539291) (lf 882806693175001126) (lf 1105927)) (node (lf 1515687) (lf 9150638986443679940632) (lf 1515687) (lf 1515687)) (node (lf 14027399305) (lf 9150503904843137646664) (lf 14027399305) (lf 14027399305)) (node (lf 199018987479114) (lf 134701315194918) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 5435957257) (lf 954846689523597323) (lf 1071961172301512766) (lf 5435957257)) (node (lf 11879702701) (lf 7379517379178834346028) (lf 11879702701) (lf 11879702701)) (node (lf 16040730831) (lf 125358553464916) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 134706147213382) (lf 679987) (lf 679987))) (node (node (lf 10256632912558071889926) (lf 1008916276754251848) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925158) (lf 9150449850652492824628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134154714382484) (lf 1103472077786349576) (lf 134154714382484) (lf 134154714382484)) (node (lf 3227907) (lf 882780299661443080) (lf 3227907) (lf 3227907))) (node (node (lf 15100747921) (lf 85772107743256) (lf 15100747921) (lf 15100747921)) (node (lf 1597507) (lf 8486484158687564480566) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 137998641971220) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 828753600833699860) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10268844169) (lf 3506533) (lf 101166881488944) (lf 10268844169)) (node (lf 15772000419) (lf 9150404801462079504412) (lf 15772000419) (lf 15772000419)) (node (lf 129207314784459) (lf 9150611991234194735176) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 1130517867491098672) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 1053928081825431563) (lf 10134659219) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 7822338316140471222316) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 114912858317001) (lf 125358956118106) (lf 114912858317001) (lf 114912858317001)) (node (lf 1728691) (lf 630578719320277000) (lf 1728691) (lf 1728691))) (node (node (lf 101715094462613) (lf 1053958868151468043) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703129) (lf 112162266251316) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287234073) (lf 1103496267042521096) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326217) (lf 6124985642184786214924) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 7822239225953552613400) (lf 1368227) (lf 1368227)) (node (lf 55530505183301) (lf 136351656640566) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603345245797105732) (lf 1130525562327777302) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3522875) (lf 828753600967917590) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 828753601236353050) (lf 1204359)) (node (lf 15369347237) (lf 8855337958876459368472) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311429) (lf 9150639005135377612858) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 1130494776941264932) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 3359091) (lf 909834889216999492) (lf 112711552966797)) (node (lf 130304007577741) (lf 8486457122796149047324) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082885) (lf 9150593979034708475980) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317645164718) (lf 134706147819630) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 83418980732527781374738436) (lf 1035926879402246196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1387172460461703188) (lf 125355869110316) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8855446076609906933904) (lf 8855473108646722584676) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2039929) (lf 693629114103578632) (lf 2039929) (lf 2039929))) (node (node (lf 119857237680274) (lf 15033171979) (lf 119857237680274) (lf 119857237680274)) (node (lf 35738356244511) (lf 8634103146174271488052) (lf 35738356244511) (lf 35738356244511)) (node (lf 1126021967331803290) (lf 134702523580428) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293463) (lf 828759097855049740) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 1071957877390688292) (lf 4630683653)) (node (lf 12282290339) (lf 9150566928849641881624) (lf 12282290339) (lf 12282290339)) (node (lf 40136939708425) (lf 9150611986836148224064) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974501) (lf 1130500274633703462) (lf 1974501) (lf 1974501))) (node (node (lf 1187975) (lf 3473789) (lf 130854232637528) (lf 1187975)) (node (lf 12819226791) (lf 8855491083462813499420) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 8634058127770183745620) (lf 5436465227) (lf 5436465227)) (node (lf 17248952497) (lf 1103496271069052996) (lf 17248952497) (lf 17248952497))) (node (node (lf 117110136348821) (lf 954865384644313146) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957911) (lf 8633895980591412068404) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972369477) (lf 136355548954736) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007277) (lf 936849886690279432) (lf 2007277) (lf 2007277))) (node (node (lf 4228112411) (lf 1117024658043895920) (lf 4228112411) (lf 4228112411)) (node (lf 21475369022) (lf 8633977046484216512566) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457315920) (lf 1103472078591655956) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309861) (lf 999876089399001100) (lf 3309861) (lf 3309861)))) (node (node (node (lf 581639) (lf 3277151) (lf 101166210547750) (lf 581639)) (node (lf 12416491657) (lf 136349643374616) (lf 12416491657) (lf 12416491657)) (node (lf 58829979623499) (lf 8634031099575349706824) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 1103512761730449446) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 11879456909) (lf 1053925884748972056) (lf 936856480538820676) (lf 11879456909)) (node (lf 16174686383) (lf 8264961094718503436332) (lf 16174686383) (lf 16174686383)) (node (lf 1071978771065200842) (lf 126458065109076) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007267) (lf 134703731114058) (lf 2007267) (lf 2007267))) (node (node (lf 10268893331) (lf 1117002667811340360) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 8043681235024925491252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14899888278) (lf 1103478674856214536) (lf 14899888278) (lf 14899888278)) (node (lf 3326211) (lf 999873890375745544) (lf 3326211) (lf 3326211))) (node (node (lf 123155772539024) (lf 8264916047727113371672) (lf 123155772539024) (lf 123155772539024)) (node (lf 5570617411) (lf 8634085132875273601078) (lf 5570617411) (lf 5570617411)) (node (lf 6913024067) (lf 1103512760522489876) (lf 6913024067) (lf 6913024067)) (node (lf 3326257) (lf 101165002440724) (lf 3326257) (lf 3326257)))) (node (node (node (lf 106507) (lf 3457383) (lf 7231979457584931782704) (lf 106507)) (node (lf 15772115107) (lf 8633913981795782049820) (lf 15772115107) (lf 15772115107)) (node (lf 129207314768067) (lf 126457259802696) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 1130534360165761072) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 864785690750451723) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 9150503889449974857772) (lf 3557187619) (lf 3557187619)) (node (lf 132505178595529) (lf 128657491050586) (lf 132505178595529) (lf 132505178595529)) (node (lf 958565) (lf 6124985639985762959368) (lf 958565) (lf 958565))) (node (node (lf 10268876937) (lf 1117009263874179083) (lf 10268876937) (lf 10268876937)) (node (lf 12953526425) (lf 8486457135990288580660) (lf 12953526425) (lf 12953526425)) (node (lf 12691792317210304249880) (lf 1103503963624030216) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293453) (lf 7231790286609372577804) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 8855256894083166552088) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9150485882748046737466) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789637) (lf 1103473178505953306) (lf 15369789637) (lf 15369789637)) (node (lf 3326271) (lf 792716003695263766) (lf 3326271) (lf 3326271)))))))
set_option maxRecDepth 524288 in
private def p41137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f12938c3f722c5495e8998ed494a748c45299256a4df02f4045926d8f0622cc3bc5263809e029292bc7330e5e0aec1429257242d294e52980630e661cbc15d82850512485c00d80db24c549ae068828d059d49a602180a0a4cf1ccc60e526580c64984931c17900f9498602180450375294e52992428ea700bc3ae806b046e1db40098753102e10c2529d23114a6495a927c4d3249d39ae26584cf1d911d8641080bd0ec21e323aec7c10f921d4c3ae876d103e39aa92fc7870179495e399872f05760a141dc8299068609b291ac0bd0f061e1c3a987590eda206c735d23500d5294e91886e50dda18949138e6b0e721cdc06d84570d8a495c529525d9146206a66dc5b90ab9294e03d8a530dde1b7413584550c9a15446998cdb0ae63a6292bc43924b20aac37786e50d4a3b3426792570ab9496e3e48861103d496602e805f1c99495e03187331caa3b3415d83b901960cd426c823b1dba1f241ee875d103e10c292ac23724a7079c144525188ae01f2927c7310e5e47ca923c3dd086d39ae9219231244e491c71f82af00ba1ccc39786f10dca0aec1428299076a0ee41448369066a006c01081e701ba0d6c136823502f21f2403e875d0872115440f8e6b1cde0f643098430a49b0094144524b80ba1ccc397823503ce492615d8288a48f133c73752458dde1b942ae5243a42e47d2001c0670006054a168c2d10179490604482cd247f1dec45a87d8a47b134c0655237a46e02f291dc8a30f3548e64518786a46f1e248b4815285a31e2c16887dd8eba1f7291ac007086148ce06c80d51af148c615f922aa45f06e48eb522d91661e5a900c05b2401476e03380bd23b61db23d5c88f0f5548ae399872f03ee0a22914c3350776487a913c2bb24063a82912c2a700ba1ccc05e91e10f0e0eec3ac83b30f8a0cd411a51f9a3f21f02911c2bf06b548860da9204a43f0b348b98234a43b22cc3e0521ba416485a90cc8b50f4d485e39c87330e5e0a8c15d9212a42b0a8c909c1f1051148464598816a41f02f43c38759103610ba906c8b50f09482e3999209856a481e1e583b4a40b1ccc39881a0a3a71bc4372806300ca0d6c8e952038e660f1c1da520181ea47fe05e87870eb21e6c0aa51fd81ee05923cec79d111e1f1a8fdc15300ce1e5c8fcc8b30ed947de45a8790a3eb1ccc8f3c72f23cd47ce2518486a3e344cc77551ef8eba1f228f6c5d70ca61dae3b58880910722ec44151eb8f9202f43ae878aa3d31ccc39891e2a3cf0aec14251e5a2663bc28f1c0ff0349478616691df817a47763eb91db91661e0a8ecc0d9059a1f5c3a98783017a130476c51d7809602828eac4cd1db1474e39980c50771474639991cf81820ee244cc6a90ecf1d9c44c51cd844645da8e5c7330e6206928e4c6ef0dca158a8e3c73305860ed28e2c709081e15428e1c7090e5916fe8d885be8e4b152442187250ed31da445751c182c20d6a8dfc095097546f61f784baa3771c3c3905121914e1d8e3b188b9224146468c887eca373229c3f1c8bb0fc546d638591b48ecb22a43b28807077946de07581e2a36b0c1419651a98e6a170c8d488b88ed71dac45bc8b70e6946ce38b87050e8e0db439651b1a33e21928d7d15d0055200e3b58802a3571c1429591aaa35b14942c7437d82620df28d5c13f0aa51fae3b58803077d0cf61df833d100623143f5437d8e0a0c1c1be832c907f20fc3b288bd917a1cd28d4c8bb10c9469e384852b0266154a3f2c7e5077e1d9440351a5863e457e39a915f0fc9468e1df91a1900a467e3b188b90e69467637e8722a3371c2418381390659228645086d8a33322ac41f484f909e23143d7519790aa21ac3fa5195918a213a8c9c84f23232314452518f8e660e64189828285eb22ac3f242e185ea0b84065518d8d5a1d028c5c025004e17ca8c4c1fd057a0a0a8c3c2bb0501461615c8282a30719dc20d84b2a30319b423b84b2a2ff16fc290c8a91156219a28bc517018614828bec019004e10928bdc39903e245e615d8282a2ef1c2c1ba832aa2eb05cc07b8142a2e71f0445987d6a2e3030c2dc47f991661fe28b7c0c303bd45b603080e302fe01f28b5c81d22d3223c3ce5167860e0caa8b2c0c70055458e37f85fd22c31cd4439915f915622f28aec1f303ea1be28adc4d909154566071817903b9455e26e80caa2ab1b9c3798560a2a712fc279515181c605e40ef4859916621628a7c173229b03dc0a2514b817e078a8a4c5cb228f135428f51458e5e1ccc610514381d20bda8a0c4ef227f205c45988348acb1594374855ea27b173c3a0513b8b921d0289ccd750b12360289bc1dd03be44d63a68740a25b0f8c89651338b9644c626a85b8a25f0184073845300f944b624f912b89a6120a894c5350a6e1bdc37091250655449e39a83bd117222ec4025125845a086401550ff917a1d943f288b90ec6229c87f51238e2215e439251218dfa1cd288fc6e10e81447622f858d22371cd44279119918a22da88bc2bd050944560fb8280a2271bf439185f92223229c438c8bb10e1443e39a87d1113622fa886c6ef0dc2442e33d8740a213117c2c9451189fa14440655107820e067a882c6fd0e221c92881c52f0a6200aa880c6fd21ff1c94368831ca1fb0b2435550fb86060e741c550f983ee0ae412450f785920a3a390c6fd0e4143d627384eb193d) (q (ReplayFast.packedGroup 6 0x4c3e39c872f0e660a1414480cb03e24c3a98bc059088610d298ac02301954c4e28680caa6230374065530f81c20a8a986c7330e5e0af414480290e62136c245530b80b21cbc3998edd25820af406b930aa563135c39782bd25614c2e14484431ca207c41568e31260702f40199302a49f36e49278eeaa6131e3405e530791461d5a982c0bd26071e0c459876d00d54c0601a843f00d54bfe94c8838a46b016491a52fd8ec210d2735ce6b1db2131c77252fb8f0602f28eed1dd05a54be61738284a5d74bac15782b11c8d4bae73082ad1d6d47ae8f58236a2e708ec8b982d2a45748ac3e44c138e621ccc975839d18254bde3988c38a5e7016497952f5a5321f6a037c05900dd4bce0198066a5e3182c35052efa5ba38ea976c6e50dde159a0d1c02f0062365c0d18dc2a3f7187c350400380b2000c43087c9046a003c00291fa800701643ba879f0005475626891d4a47348e411d52eb8e622f62974c73325cf0ad41dc5213a4761ea2906c015017a48343aa4e238e5e1ccc9098e22a5bb07c496e52e590022082971c72f0e660a5c14252e1856e1acc34e526da4da02f296fc80707854b763978733052a0a1a96dc059019e022403492d9a5321df296bc73325ab0ad41da52d385660a22960c72f0e66474a3f7c8bb0fdd499641d925390021e02915c8610efd480e9058e02900f22a440351d383ee0ae4144475b90c21d6a391c7231bdb1cd445388bb11711fb635b869c8e4b1bf429285730e491da63b488428a4314842e047eb8fd61fb2454c8ab11511e2e3c580bc9bc738248f48dec907b47a4703482b917620f23e0c2fd063d0e7e41592c123a61f041cf4dbd89ba159a5fdc6330d412ece1358d688f831f048f48ded00b6399c398872f0e6606940d09221004a009c07c81a71b46373c03f80d1006e02243bd88b50f0a1f6414480c9054a0af424582cf1d6e3aac35284cb1d5e02f489981c51d691f068f487370e722fec5d992d50f820f549108d4184c20a8a5d9c6f10dca2eca5fdc6f10dca1b745d9c35f048248aa1cfd1d31c122fec1cf86dd87764b4c8a2439f8e6e4b048e98e0917f61f041ea837f06ea0e7c06286dd0e5e1bbc15c8e01175629645f883391bc6059407b8bb31b791f0639787330f812fee1cf91d30de21b94120835706c60dbc6a091450dba1cbc3778bab14b20bf41c787ed118a1f8418f810b1767045c2a98ce4873f48ac1cf8e008f834b4c5fd439fa582474c39b8231073e0f541b4837f0e5e2fc48e98e090e5e1ccc19c89bb1bc649340b2439fa28a474c5d980631c024b047018e0910561bc437292d306ae0dbc1cf80cd01aa03640ee81e51aaa385c2889264873f4b4c19a805d05521cbc929839f24061f243e0886111661e2c3eb82cf0d464b5c4de80bca5af1cbc25e80cb0d3a03ac70d84c51c2d480e02e872f0e66480a929c05d0e5e1ccc96c5203a4a608d25d9ce011c121bc4372872f0e66378c1af833925a62eca8e9c733256a0ed4960882b25ae380c9188e01054e01748fa921714a64ad439787330776480c8e980dd0772032c19a84d71c2e036496cc2cd0fb60a2445181e70f8a08d296bd2b50e5e1ccc967d24d23954b0641592c1256a1cbc3998b2b05c60ed2960d1450de21b949678e0925aa0b8c969826725814b563978b2aa5a71cbc969839d18914b4e3978bf0a59f099c96752d1877a200e40187eca59f47a439792cf05c62caa967c72f18921bc43728359228a1cbc741839d17e120ae4159144a59b142436252c98d461a62415c28b23ea20aa961c2fd063b1c0c18e482ba59220ac9618e08a5930a2c96492c58e5e4b12965c1f1050d4b2619a882b0e66382495a83b890570a2c39b872f0e660e6c4158335073a26ec62492c7050e0a1401281f7056638041ea833906fe05946f152c78e5e0a2c962c733050e4aee01291ca90570e6c145872f0e664aec8f4882b03ce0a1a961d1e9257520ae14587310e6e1ce43978733050e0a1400d802903e207dc06080c9054a0acc15e848b1bfa38047018e1b1c260a3402e82350106132c6c787c9014a2184246882b08ce0f6c70584ad1c2e1b143528d3aa583094c1ab52bf84c2381a95ec2671c0d43fe87f8734a5771bc4372872f17e20d6412b835ea573175488941a38e621ccc0d152b78e621ccc01780311b46373c0d1c0f9036e068a95ac2c3056a294a917c0dd245d4ace39782c309ae4ac6358869c8f231e4445a876ea27344e46aa52a78e5e4a9a957c0eb255b135c06552ab89ba16e2954c0db24d1480e1619202a54f1a84319869ca54b018c1a18164a547060c1e380e303b9489615d87330e5e0a14144828b03ce4892950c3bb05a54a7e45187c4a53b05a40a9529b81aa03446a4529991461dc2941c05d25051d6602d8758a52f036405e5295918a1fb2770c4451dc14a4e1f184baa52303540689233249e3522947c0c909154a36399928b85760ed2944c7310e5e121c6d484a31d994a1e1b783b28eb302f43c387590f36056a942d1330ac145b6022916ca50700c40334a53a462294c15d92818e661bc4372920306b60ee2529d231244e1ccc52982bb07720d0c74486131c8949fe72886131d9149f691f808ca4f722d43bd51dfa3be0b3a93cce010c26383a93bc73101b244cc72a51198db21cd488c889ea4eb45842fc527381c201340505239a472) (ReplayFast.packedGroup 6 0x228c40d8785116a1e9c3c188b3106a1db40df80c3088613040c4808100b21cc4397842f07ae001c008848900d206442468167034e13bc2dd81de9043136c0df80c90886130404080590e5e1ccc8a280bd055a4c2c1ee92e3050a10bc6cb828b104212449299234a28b01643c388a3103610bc306c1bf01020f749854189a48a18340c480d501ae12049059328831b1cc48994189831248c40c64189831206349058a52831b06343068ea6831306340c492e1228a39bc8b9c2a71c994516306818925c206347538ee180b21cbc39982c3076a0ee434e86a107760cd4351860b1cde45cc7264c25817a1e0c3c388b311461db440d8069000e10ba0c6c18d1dc218349228c2514a612063988480984b06340c48c249d8b02f43c187871166228c3b6881b1d8a10ba612c60d248a1cc495382c3090344cc757418da582110c2608ee10e6249140c485b90b7618340408059227e3adc6028c25031a02f499e8480984b1b943768625184944fe2218059057a44fa770c2531dc144fe260872f0d3a1a84351860b227d3b863069245228a1cc4899920b1d5d396626780591cb20f5c1ee926724fe3b8421a52678e621cbc2454e59899e01642178437088a184c72c51458c1a06249708eb7228a184c9058e46a28b01640c492450e6216e42dd860d25c23adc22191450902133c37286ed0c4a02049919266a27f10d489f84f48903133c398872f0f061e1c45988a3106a206c277842f086a12341eb848124fd4516221860d03124b8475b84cf0e6249142dc85bb010201641ee842f102e206c45988a3106a1e1c277845f228a4c8e0c680bd054a0abc99141898c1a491426e81891d4e294c06487330c1a4c9c0c4c60d248a137426a81891d5e294c06487330c1a491426a81891d5e0ed41e28e92a67b1e1c451881b1c93110c02c8e48a65b02f43c388a31036110c724c3dd085d0626960924509ba06243068eb709b212f406486ed0dca1cbc3998625050a0a2c22e818d184b499c3098c251c7d1176602808100b2117473986a523bd301615582af1c7d0626960860d248a137475b84d909aa1bb437286250312392460292e30c1a482c6d14c058e72021424884b71809392693f9266980b1ccc6024189897a02040c6818b265a3924971860d248a137475b84d9097a06246cb532d8c1a491426e8eb709b212f47288189855e0622724c02f07ba1244045877d1146206c7244db389aa3b32306d2450c1a033c06b80d51b664ca639891331ced36ce398913325c636ca944d2e31b7149f622484ee9d87111421f8ec29a8b1cc46a242c18e5e0b02927c1bf01024cb28f8c0591d8b001c0354ebb89aa13747754e4980b24ca2306c1bf248a0204398872f0e66183426c84870916123401483e31c924c34144828705660a2c7628ed91cde3aec2628035251249f499e4ec5899e1304762924f260200d496c808c9c931cc426c872f09160f8c1eb802300520e6c02c873325824c3414492eb056602f43c187871166228c3b6881b260239247168e4c9c9301642178437087e184c724460da48a1cc48f8860d098a132c8998edc8c1b4b043065329888610ba306d1f1056206fc0c493291d9249140df80811c9a162c1588059017a18340628e2d8f0e228c3e2878311661f5c3b682b100b21cbc3998e6f267a0a2c143802503ce07c411a8e2d066a0ce49798def02ce059299ec2b10e620b3c3528d45a2663b32306c72f0e660a14144828b03ce07c43c388a30f8a1e0c45987b9056201646a28e2d0066082411b823505f61832994c2b1010206fc02c80bd0f0e228c3e2881b08ba394493f8237002610da22ec08100b202f43c388a310360f7422e9329085d4cae3c188b30eda01643978733051207c470f803300d64ca62228e5888bb0f7402c80bd0f0e228c40d93288313020402c80bd0e5e1ccc15992dd25c60a14144828b03ce062422e8ec89b2703a4065445d8f0a22d43aa878311661de404080591c5a36a4019845c8313020402c80bd0f0a22d43aa878311661de46c9803323f639446cb83dd031147ee02c932a9b271e1445a87550f0622cc3bc808100b238c46c983dd005e06260c48088a3e349148fd87311dca4cf425f91f0a67b4b041cd92eb037e020402c80bd0f0e228c40d8ed9266b0f7499a8eef888a3bba99ac059085d4cbe3c388a30f8a1e0c459876d258239841cd92eb00b21cbc39992ef056607a49798289046a059c0108025066a0ce40b28df8a3f71cbc26e932f05830b048fd532fa65e4cdc99c9334a6770ce40015339a6723b2425f92b11d994ce626384c125623b7299bc2a9055a38fa99ac4dd037e020402c872f017a1e1c451881b0f8a4cd4999d33324ab016439787331c9a0af492a533589ba0164397930b07ba10dc999c60b26630af4350530ba5624c2a997c4dd25c31cbc970532d81ea0ce43ac532b8c2647aa612c7370e721ccc27086a50d8a3092971c2b325c54ca6309843688bb48d4044845d0313062400a53279d4e0ed41e28e88a6471ccc723932307694c56398872f09a603b498a848aa64b099c7505323878a391275bd2271d6d4c0602c8ed926023b1291ac02f0119184630992348c1b18443069118a63f12fc02c83dd263d4c8602c931f888610c298ec28b24c5366e06a80cf1b354c6e41a84f0a61f1cbc399828900424c3a98cc0eb0195))) (q (ReplayFast.packedGroup 6 0x22cc3eb87310de21b943978e2d1daa33fc2d586810b760b4c1dd8c1306be0d5c0bd81e4904302f43c188b30fae1cbc399882123d60cd40f38c13050e0a2c16648178ee21cbc3998816904f1b9460286ed0c4a062439888271b66391a413c2c1180a388c040805925d602f43c388a31036209c7308e5901924caa413c1890c220b046028e271c46020402c92eb017a1e1c45187c50f0622cc3eb87710e5e1ccc724930f0182209c35191df05a60a2c6098287066a079c11a48278dca1bb431281890e621e9c0c482c11c4e020402c80bd0f0a22d4413878311661db43989301225a3b941ee84511c3d39261608c051c464bac3b8872f0e66032440bc289102e0a12713c6e50dda18943988e550f4e3baa711c1bf09023b42602d2b11809387e232848d0a3530163b882c10e5e1ccc72a8eaf055a0af41448285037e205e0f3828b18091dc63088e6f0c221dc40c492c10c191dc630882c1256239da160c2c1098a130425f8ed9261a3b2222ec2bd0d390b0640b84e10c221cdc39c845d0d8a0b040c48770980b020402c80bd0f0e228c3e2818923c208d419a8c128ee31dc476c48178c220b04737445d85821ccc22e82c30772205c1a08e88902f1844737881722e63b8240bc08109ba393476a81c12449117696082c11dde0b04753808100b20b0422e82a9017a1e1c45187c5102e1cbc9994817810201643978733019213747688e4d1d4e0ab405e878711461f1492a860b0d321a8c8ef828b050911763088e6e8583138430881890e621bb437287370e720b04362845d2462489c31287710f4e38fa22ed2c109c2184439b873905821b1422e8189010201649758817017a06fc75b87711ccd205e3c388a3103639223b8c6a51c3d183637286ed0c4a1cc471f87a71cfd0b0622e844303121cc439782c105861a74350863118d50b0622e82c10e62183476885b90b7644fa306c6110ee2183499b82a71c8d183622e808100b21cbc05e930d057a4bc430647718c22399c9868ef088bb4b0422184e10c22062439b87390ee21b1440b845d037e3adc70f86a5180a399a70fc7311a01301602c8e3f228a184c3ae445d8c221dc422e8817a5d63014913445d8e72184439780c90e661dc4142828903e20a8c14580290102016405e87830f0e22cc451876d106a206c40b8e1f08ba4cd47724e1f88861cc43978489091a129c27886a52601205e71f8e231cfe07a48fd47718192184402c873309ba1dc405b81c11da2397473d83b507720eec19a80c90e5e1ccc144828503ce0a2c90f47718e66032471383b50776136c2218611010201643978289050a07c4145923926060a9c7288e1f006601ac3b687711166228c40b87db263e0b54964c60b25914c0e064861100b239cc71183dd0066494e035924b8eda22cc40b842ea4731cbc0648733076a0eec142828b00b202f43c388a30f8a47848a2c0c90e660ee419a924b1c7d389e26d80c90886184404080590e5e1ccc14481f11de2391c7338e27054e4c0a778c4430c22020402c9337228a02f2777c1bf1d4d184696086109da306fc0e08eb48c1b1e1c451881b263e4c843068eaa8c23482c3084821a47202f2308c61110423abc0c48ed10fda3a9c75b932f1c8d1fb639782b70fd93b4630888211d5e391c0c487310dda1b9426b8ea70c4a36ce3d38eb6904318440c48821097a36cc9708d45099e39ac77582b3262936ce25e8db323aa3bc426793289b6712f49704821a48a184441081bf0102016497092eb017a1e1c451881b1b6639646a24db380b23b6477792529043062439886ed0dca135426e8ebb1b664c2c72a47a78c2633ea308ced10c22391c3d3818910424b8475b8ea7265f1cc437686e52617184c3128cfa9043062404084dd09b23a9c75b8eab0c260f74410931ea5fb206493fc8b5104d18463088ed1897a130426292e11db118463d3861125c24bac76851f18566032a768c73125c202040df8059017a1e1c451881b1c921e0c45988350b7216ec3978ed1089a13bc246927f090e3b22724c0590886494a308c1bf0f4e020402c84dd09b24bac05e87871146206c3088e4d1c923942308c081037e016405e8785116a209c3c188b30ef2136406481890e5e1ccc308844325fa3b22308c081037e016405e8785116a209c3c188b30eda137426c81890c223b2493f91f108c9184604081bf00b202f4308932e8f4f4c2c3d3818925c24ca299fc2b31b254ca639886ed0dca1cbc76c862519f633fc4c686811a020acc994533d80b202f43c188b30eda01ac00291eaa6531cbc399828505db0bb4065532781d2077a985c7a71d4e1e9c02c818926164be2991c04f01454be606481890e621bb4372872f0e663b643128cff19f61a0497c8d00a61706fc25e80c901021cbc39984db1d92393415680bd0f061e1445988b50ef2209c97ed27f08ca001c97182851b520a2c046527f89224b8c6d447a78102016426084430f4e4b8497592fd1d6a070493f52fd8f4e4b8497584430982020402c81bf24ff02f43c388a31036494a6cbd2e31b2d494e217843507ae0f74933927f1dc91e9e22184c1010201643d38eb51c8e07049298eb725d6184c97e5253819213040c480810e5e136c75583dd10424c7c359c60b0d661a62410c819116a209c232849125c6368a3d3c4c109c2020402c81bf10424bac26f80bd0f0e) (q (ReplayFast.packedGroup 6 0x6fc040818d25d61ccc39782b30512008497186f10dca39ac3a9835f0f361f143598e511be23b746d780d3249d1ace39c92e3096e4b74159872f0e660a141458289004202040df86b30dca1bb4312925903ce1e5c413883d04ca391241ec739096e0ce46f98d8d1bde12443098cae904f4b8c413889d1b2e20f472a48278e621cbc4138bd6913b184c7668da9107b12445e4482797da117c5e24797810237e4775928925de3b6407a87968f3702040df875325d91ace7359259016e35d435987c50f351d4e372818d1cd64964399872f05660a240128021050a0a2c97192dd0de249143e2875304ca0d5c3f6c17902c91f1607687a789aa032a3cdc6e50dda189405b87311aba36146b891390f4d06360c692e08f2f0f7401c849101a6023400a93070ef91d4e05b8d750d6702dc6ae8d791ab2352415680390922034c308d26d0119120616e80ca83470b7c065418d89ba49120c4c2691ad102e62c48e9c816f4b0405b81a30172120452940b78346063405680b70172062402c872f0e66380470191f505760a2414583b50772079c914418d817248c40c681a301724c34529418da58202e437886e5031a18448f4875325ae4ba41e2835a8c23035405c81892405120605c91e905864a020c6c0b9031a4ad48f49281017106360d181891c06384c7008481099212fc70c818d1c2d12060c48e130106489405c41a38172062437886e50e660ad41da83b9078a20f41ad40b983121cc43978733017238240d2802703463aac24580c91c3d068e05c81a32582391a0d1c083031202e46f18e090e621ccc0d280f91b9e05a490281a70c221d4c95b92830ede22d43bd81a3038a3ad424092211b46124404541a38c2202e40c48de31c121cc439981a501f2373c0b4875325061db4459879701de01640aa40b9a582068c0c480590d6602b405c876109b2499c8e483d707c647a47058e0f1d8600d492946b38c224cdc39881890e661acc7378e0f1c9a03548f481a501f2209a359c61103461cbc39886e50e661bbc35991e9034a009c24584d90acd1ace99b930d0312016470d8e031c0249e426780d50d66499c1f18e0b087e4cf43ae800b046d1ace0c484d309b21fb470b41a3a582351472c91e90346070c6f741a38c221acc6a292eb1cb21cc439981a501f21d4c8f4889d0d664bac3088d451cb247a437886e506be068c26484cb097e301477541a3a58a020c3988733034a03e4077875323d2016405e87830f0e22cc451876d0f3639746c787c50346379c7168dc28f8b020c02c80bd0f0e228c3e2878311661f5c3bc828b03120e7c16791e10d02304c8f5823b08be00140f48339011a379414c8d8c9b1f01646f48dc71c4e38fa6a2d2c10c221acc9758d450dca1bb43128e6b03121cc439b87391c36380c7098e010c26363c3b091330d8a385c3528d349b1f184c04181891c06035402c91eb03d24afc6fe48279bde209c6eb4d45a3d2472244ece511be23764413c33902d2000a3a9d2211b351ace35982bd254d1ace30884dd1a8a062426e876109ae209c25e80591c06384c70b8e0f0552020c99646118c220acc70f4611a58218443598e5905661d4a308c6b30e621cbc3998611091600a496946118c224bac37286ef113a47a42b1489d9cd6062402c8e1b1c02384c30983dd25ba10dc6fe881f03d221843e482368ea71cc43998e488d67094c0c48753113a0324398872f0e661acc6d9489d81920624398872f0e66135444e8e168d671b943a980c903121bbc6c793150d65363e0c487610c224bac06487310e5e1ccc44e84bd0192062439787331c363804709808325c60a246c781e7019e47ea3a9c753019237da72ec0591bf237847138e609cb3062470747538c221d4c39980c90e5e4b3a713c339253935168f492ec8ea74b040c48e1b0562110c06b84bd1c02184c0c4805925c61d4c6c747ed8312386c70086130dca1bb431282b101ae12f402c8761136602f43c388a310364c5a308c1890e621ccc15b87ed104e18447048eaf034a007c6c981891bc638243988733034a03e46e78169256e016425e84db1d563a9c1ee8e268c234b843f681890dca1bbc26e8d450c221ace3598e169a8b0adc6fb46b3a3d2159a308d2c109b60adc6a282b70e621cbc399889d031213743b084bd0fda209c15b872f1c020ab435986109c93069400f8d929c5b05a40334e278886492c0344e23a4221db23f6c4d70fd9387e0c487310e5e1ccc44e8e089bef0624398872f0e6636ce44e8e0e9a8b0624398872f0e66384c44ed24d03491d860e181c71bee47a470c461180b2020c3b0931e8c1b0f04406880f113a43f2160c89d101e20341e1418983120b0406a86111a8a4b043068e6e9a8b094c16080cf1b2e184494481891a8a4cbc9944d458312184439886ed0dca18943d392f88c230b0406b80d51a8a135c3f686109a8b0b04413c0d701aa39dc1338e928b57304c97b42c18b561cc441391d5058230142679256980b1cc48f242c18b5647541608eeb1dd2133c6a248278b561dc698693388c2339dc15e930e8b5718442d58a530b560b0c3b882c125661ccc1dc8335076a0eec02c872f258247d41448e550516079c153921e902f038405345aba582209c75388271c9a209c1608e230102016460292eb017a1dc43088189102e208406280c11db21e24447885f0f06) (ReplayFast.packedGroup 6 0xe414688ba9af303ac28c4d759066227a6b8c7c722d2056a462c51f1042146a3fec04b03721ff2461c71d06bd0d7638e835686ab0d54375835c9183496c21848bf81ea056a45dc07f2481184603f8610916b01748f5475d80be1d72413c063104d22ce06b927c8b5f13442d748ab855a493a451c4c9248d228603f92da91371ccc8bd489389824c82448c07f246901ae02c806a80cf0164033406d80b201b2034c05900d117ee37f85fa831f02040c7423580ba08d2046c07f0119023e03f808e832302040c841938102064a219c05f086510c602f8430811301fc04444678106119a217c05f085d10de02f8436886b017c21a423980ba08e211ec05d047908ee02e823a82b7016c0ad415580b605520abc05b02ad056602d815882a7016c0a9446581061192234c08308d1022e03f808a911f13a424b43218e060c8218fc703063d0c8e38183228a9b1c042a6454b8e02152a2a4c7010a9111ae041846a8e4f1bf439345478e02151a2fec6ff0bf917de37f85f68bf31bfc2fc478782f61e1a446c8ab114121f6455887c8f4722ac3d14873915621ca3d8c8bb0f611d5e45187569093228c42447bd91461ef23c9c8a30f2521ae45992fa8ea322cc3a8482591662232407c8b310492036407880c8fef203c3fb47e9901e1fa23eac80f0fa91ede40787b690d321ac434485590d62152421c86b108520ce43588328f6b21ac3da48879136221a43fc89b10fd20c644d88309047226c4114875913621d236cc8c50db1220646288809003200444948639002218a426c801109920ee400883a902b200440a486190c222423dfc8610f7d217e447885e9097223c4254755916a1d52409c8b510251eee45a87ba8e6b230c39a489f91821cd23afc8bf0e691b6644f86d8802b1d7c00a47578eae00523aac75500291d463a880148f831c0c3e04d6d8e2a470a6b4c0eb22910cbe385832e86631c2c198424980ca09221ccc7330731154e38485528b3b1cc42ce459f8e62167a2d0c7310b41166e398859a82cb018c0b2407d80c201f2304c7070c11155e38485568aa31c242a845558e121552333c72f0ccd0cb6385832c86671c2c199432b8e160caa396c7050e5916ae22d85aa8ec306fc3b04d658e16459a6b0c06521f1357605b8d849ab302dc6c04d55816e35f26a8c0b71af1353605b8d709a9302dc6b64d45816e35826a1c0b71ab9313605b8d50982702dc6a64c05816e35525ebc0b71ad12ece16192ac938319dc3a048b980c605ec0b2489d80c605cc8fe483d8bde00aa3e8c7e711361f42416c0d525052086257913c8ffb037405180a10ff7077c3e481dc8fdb018c3f647c98e9a442a3d2c67b09651e6e91d87fa8f1b16e429985a08f0b21843fe477fa0b60ce4802477b900220b22d5d20b0171095628284b2817b22cc3d240b9817a3a3405c80bd1d0502e696080b9030e1bc437291e9017a0d641cf87370f360f5439892210e721bbc3c685ab250a12da05ec79b017247a405b80bd1aea3aac7398df104aa097c99b805b1ca238c419c81e9046a1f24430877f244248146d781a70eb701fc068828d0072022205ec26b01791d4e00a875b0f9102f605b8d69010648140d981a7244247a405b87311ac2354494d8d491a9a0aa402d81c3006e4b1c044877b116a1e143a980bd1af213248998d809037009c215479b81721cc439981a5004a1cbc39992d28b571e6c2d5478d8f1a37aa3ebc0b71ac91e6e22f8bc88f1b0ce4722478780ca0d1c0b240b9a58202e23c1c02908551b760ba8562831b057408440b98172381c05b826b1aa90626024912e817302e47418183816e2eca05cc081031202dc39881bf266e02e49229133030635d47288e731dca3b7402e84c501b21a9405e878311661f5c41a818d0f36038c03081dd03ca49842dd883c831b4a8473941838172062439b87390e62491489986c50b464cdc0df80810de21b944108bd7099622740c18357031a1e1c36e8e451a863a4c22f805d01b21a943a987350f0622e445988bb106a21948a984f10b8211047444787989a1a947494183831202e49228731226620845eb889d09961cdc39c86c5266e06fc04080b70f0e357493b8e5500c2038c0c186a503ba079493085bb00fa10e427a883b10021e344e087528f0f02040df8189266e02e49228bd7113a09ac02e84cb0e6244cc91980bd0f0e228c40d80b70e6244cc6bc805d099635c41ee8613086211046be489d913a39925ebcc051d4120f603e843909e9208639b873122664cdc0df808107760f5441084cb113a09ac05b8d5d246635e402e80bd0d4a47722c5c58b223120861dd8731226602dc6c28e7f1cc23bac071825f097e03645eb883d1b720a2c93481d3104216e2602c0b704d636125ebce3b01a20a3441e489d816e09ac6b0483d9cc201748f0482180ba1cbc39980c91d760a1414591d88ee3496c11bc05d046d1ace39c872f0e66485414240b9816e02e46ba826b1d1902e639c81890e5e0af43998285051207c415180dd00424cdc0df80810ee2032c26b84dd24b21acc410826b01720632413c1790c7201f2410c733057a1cbc142828b016e357489c923310424b248ef46b3816e1acc6b0479b83063a323cbc0e300c249423c4c78901791ace3598e7a8ea712fc94b46b38b1209ac0c6c6f10dca1cdc1ab83d50b55062695e80b70312)))) (q (q (ReplayFast.packedGroup 6 0x4fd637e93f38ad645ca9f8c31f27df1fa44588720a48f491c2e053ed8bf24fae43a87e6a7d30bec18f53e786fe0dd40a153e58e32158a9edd3db063d4f8e37e8734a61f4c3c39a52c3a2be4b0a922c6fd0ad6227c45e884324894f8622f8652a7bf15b49eec5250a914f6e08581baa7b3175c9ebc45f0cb14f56292856d022e4f4e2a48845863e1fa442246198c321be29e8c75f0ece1a9a9e7c8870fe54f363af93cb90ea17da44cc8990ebd4f264438654a78f178437c53c58e2249e29e1c5dd27831dac32a53bf8bae17e29d3c7e9274d4ef64579104a7770bf48d253b98a6616829dbc02f00d24b6444853b58e161d0219ec71106060e7419e53b38a4a4ec692888bca75f20fc2a353ada33e22529d5c6fd22e54ea638a87470e594e9e458919ca74b05849d1c52b0ac54e86381919ea73f22dc94a838a83f707ec9cec1fd0df14e6e076851ca73301740f48750a72f132c1ee8613086d4e5604184c910d54e4e0f48208a7230ddc9c7c13506654e361ca819ca717428c22490b8a7130acc14a938783e20a029c2c04700f94e0e1fc9162a70317f49bfd11123394df60318564a27f14ac89f537b8bae17ea9bcc0551c594dde6f69104a24f0b24893517ba2f619529bac76711593b7676e842ea6e73e1c0b68f70a6e305a40b78ffea6df03ac06e8f84a6db13042218eeb08694dae017849101154da62c48464a6cf01440a45365818207929b1c6eb26c31bdc2b1418f837a03d40c7535f82f6158a6d4cda90ef94d7696c80889bef00fc6fb535b8576032a9acc44b26af15142bf4791889615143c88068a6ab0cd41db5353856a0eda3c8c791023d4d4608281a4a69f1d543b7534d81820eda8ffc05b23fd4d2e02a802aa69317ac38d86f8a68f030c060869ca68b1a941695343872a0aec1d85341872a461a99ec71706ce1cb206fc0df01494ce62ea85f8a66f0dec196533582620cb2999c21b06554cbe09c837706594cb63a38740829b03e40ce4147829a00640a3532b8e0622da994c52d23894c8615d83b6a63714b42a853178cd21d0298ac0e10a394c3e3db81aea6171c043af53078bae470c2fb930390e62212980c7310e814bee3a18740a5f31c5439652f78ad24bc641f854ca5df47d48a9442d8e061d7a211c423003a10b2976c75f0ece1aaa975c0e101494ba602784a707c61092971c2fb25c31fa418e52dd8dea182288dc70122354b6e2968552a5af35d424d52cf8daa17da964c82b10e217dc3698546a58f14b42aa52bf80fe47f295ec307066148c604f9230a56f027c959c1990375195e45b88810cad4ac638e8566a54f1c741ac52a18ad61c8294ec4150aad4a6e1118332a52f1d342e852938e921d02944c75f110e1962942c52b0aa50cbe182832ea507106c30447f18fe20bd43e0527d8e3a05841ac52798dfa1c8a93bc5e30ccd49a61f78550a4b31c740b08560a4af06642ce5255a292219a929c843115e1c82928d1990a91493e36b838ea49b229c39049c18e0e2702925c74b0e81491e43288671056491645485490d9e1c82920c6cd0bed48e609e8554a46b179c2f2802aa46715ac2a383ef246312ec27085c6a45335d424c52278a5a166a912c199244314cc2ce42ed85b60bb290fc6db0e81201e40383bea42b0744065520b827e0cc2901c1330aa547f61648290a3f7046c0d751f58f6e1cd28f5c70323d322dc17e9295071d47968ca9138a3bf1c243a051dd85fa0e3a8ecc1f105054756041807f22ad470e0419144a2f722a444251739bda1c828b3c2e307a9455e2748498a2a7020403f81aca29322a439051458bae196289fc13f0aa544e62928592a25f0aec1ca83b8a1f3017440f925d23de497c0058236a10b020c265886aa00b121c949848a9c9b03ac7264fa3a4f62062778c0d7019e03547d14eef88623bae711806a8f4f03ac3d34ee980b6228c8b5815a9dcb48b43bc4ee18bd2199a76ece2300d13b6621f844521093b5602180a29d9b03fc3f64ec98b6e3b0e299859a9d7703fc0ce4eb78cf612e275ac17702c9054e0e1833902a53abe302855308553aae29985b10b353a9e07c81b303393a863b6806a9d3b0f2c0f24e89806601aa41ec5f110793a0e2f986f89cff0ad417b4e7ba5ca10ba3bfc77f212939de1e987409cb314ac2a84de38372396214fc29f1bc5223644688510b1939ce0f492f323f208d2737c305065539ae2e581e49ccf00bc22484951ccb01a4730d2d9011539761e283b09cb305cc0ee4e5580c6032a35dc6c30d761d02728c0cf005e019a726c5cb03c5392633987409c8f05140a680fb065538fe29591c49c770f642174e318d1e032a716cd9b0851389e26e8df29c3f0d4c1a586f89c330b0c8ab4e17817a0642705c4950115231670480dd1189382635e86b90e81381e01484269c0721ac98d4dfd804a08ba6fcc129042200aa6fbc545023d37ce161869e9be336143c74defa2be0c726f5d15d045d37a694c806a9b1f03542268d8e9bcf1c2c38283868fc31b643f04de587b210c2410c0a31042078a6f1c4af0149376607b81649baf06f407a81549b9f19b43a04dc7a2c217ea6e1c02502020cb41174db98586032a6d9d1950b1936a694c80669b4703ac0ef4d9b87ce0f9437c42a1809a0a8425880a49b2f07044354d8f8d4a13142784d8d85860eda6c2d22d02a936061538d7d81a2) (q (ReplayFast.packedGroup 6 0x259e78384411e09138e03085bb1ba6138c4b38f069ab3207492e916924be00240aa49678b76259a271c5bb2906138c06380630aea15a44be85650b7251ec96d49679ba6520c271947b0872356406380bf00c23d9c6bd8966a8f715d42b4857711c625f409c9485124a1c7449b85c328f64fa2a5bc6f30dce158aa5ac01f002e4ed40a44dd389c6374c2228f1b23b552ce93f87c2a9630ab499d54af84ce4232a52c237066a43ca8edd483138d438e86f940b21c5374e6e9948323b615d42b4857712fa238c09c9485124a1c74381893728fb457c9f451db89c610e46ac80c7017e439c767947ca2ff1c64a42506ba4960792817c74b289940b63f183229ba7138ca41902d1ba615d42b4928512f9374e6e985bea05b138c2228d59087210fc6e8947f1fdd374601180170e121c1c2148dd0a01b50243a04f6b805e476a4b3c51f2812259a78dd17f0e4d269621f90a092cf1af43a044e380c23c6c2718f3b089a42b2455c63f084d138e7b78449089a3c6c27184e509da13ac21c8f6b02ce52946ac9483017e01940318023002e077c0f281b307a20f1c4b3902f0e121d044d28427201a41ac86088ab2059259e38387410cee19c44b354a59ed63dbc2268f1b00c652940b49012a94b3c6c7b789b5889a3faa4d2c673136a26fc4d285d7289e1c9a817c023002e52ba7b5cf6f0892113478d84e509da10e40118017294a3dac81794af8852436a7b5c0c71ed652b696d85b8a05f40bc224844d21b540be22685f50c0a01940318017202641c47f5904d006203c40f492f30eda1dbc916927b0f7605540a9820b037a432c145902f078e51748a58fbd034e022aa55c4770ccd52960c088e49edf520c7b785750ad215dc4be88e303024a127b7cf1b00c23d727a7c5970b713cc633d809f09753c6e2758f1b0882520c4df8727114e1d8c4df4f1b89da13942718441088652943a586af09d63c6c7988f4f00ca01847974f4f8a6616140308f4f0b2e3db47b28f629e9f031403180611ede159c309871d0e320edc7a789328a4314843934f6587ba4e5c97e84649e6313ac27684e30882110ca52874b0d5e3c6c91080c500ca018c0308f191e5e3f1c790871d11560edc7a64f238e024fea78dc0c700ca018c0308057004616e47988f1b1ede0abc30994ab1e4602040de930925ca2004343865109164e5c7b254ab818e16e403080651e623dbc309806329563d3ca5685670e3a1c6449954ad80ca018c37486f30dee18941af8932a957007c1ca81a4a94b5294030843b088611047ab54a987ba1192900c1bd2401529e0118017294d5296011801708725294a53c63f0851529621c949f0e121d046acc0c700c21cc42dc8d58a947229c3f1831ca7434e8439354a1840a17f2a4fc023002e19cc3018426a93b525479d4935926a24ba3f2c7e50f813bbe00980051ddd26d6339866d1369526e17d9412a933204c3b754978baa17da49ac4eb1269525622184492139524e3b69211085d3e8e7d1808aa923008c00b86030851523e33c8740a91b045c2a64f6b80c23dac22190ec84674bcc3b6823310d5522e38a9484a91301940308441089a3caaa43d2e1267152060308f6d0c263d7297ad2f5059d43ce031901721ce0ce430990d31b1a43ca7e3c0c700c652042dc4f0d80ca018c03094871e1a05bc7e3548780ca01840b6816b1dfd521603193a2a9074df406380630b721c54a40c5330ac535c66b8823ca813031c05f9408a8ff02fc063947d9c12147a7a7c06300c23c6c19c8f4ea8f70bd443348e788be1262466c8e7119951e633c822925bb4b74195547780ca018c182835aa817031c05f940aa8eb1dcc40e8443085e001c034475d8eba08daa39c30d073151c61ec843d085d51be0f4946d855e08daa35c551029137a62778de9107151a602180db00f9519e00e80230052440c2aa5465818603043505463894e51861f18482a8bf03cc0d48190832716240c943a7838e0ac41d348bf837a22faa2ec0dd036a0282a2dc53507d61be2a2cc0bf07c6014c015545788de3b22a2ac42100a21822a29c8070e4d14462e8937d0a21514604f867b096d197e26d865f07d612122c7c58f0fe9214e443885293a35144a2989d1022e2a72a29c111023628c2a28c9ef14da044c5be48cd919a235408d88d091cf5144473811711dd514608981111231513e45388710bed163e42a858e909f213c0d6544d8e661d02a25c52b28931c7437c54478e2e51161b8872ca8871b54190544187f250fe2eb85f6a7a71b3c36893d2a87b0d948da543b87ee17da3f3c7e710ea17e436686d5233a46e419047e78fce22b419086d1233950e62b4943787f24b222a1c6d30a8617eaa1ac8950d5550ce23b84b8a86320cc43b542f810e50b63af8831093950ae38e855ca59f0bd443992cf063d50a639e8471096d509e185812d0661223e6ba888ea84b1a042ee8652a847101c20c802a9037006440d5421809e02a2961c7032585507e7949057087e416244bc873112d50762eb85f925c34b8443c541b85ea0c72a0cc21b0665505e3888722a82b1bf42ba9172a8271c4c2ee9118a8230fec8b1540f89ce1a9aa06c5d50dfe4462906c3dd2419502e358851ea8131ae428f5407a3621702a02c3fb0bed500e4218546a80319c43a053ff8ad64ff637e93fba33e4fe64538726a7ef1c849d0d3a1114d) (ReplayFast.packedGroup 6 0x1d0219dc0611af635547f69015018e02fc835851e85433fc403082a11ac60cea150cff1054210e4781806106771f5c21c833a904703c40aa44e3838a0552150c08d087e1114851408d8542023474380611a9a10e4769833b9fda51fa046c2a1089e10e406380bf00c6008c00b826709c602349b89089089a421c45580611a9a410c7d080cf0062123419d876f00cd0cee06780631ffa01948298031003e49ec0458261034e06a481a90211e3e39cc9c683392101023621c84e31e06113c150803100c23534011801701aa3e340b480f1011a410c4b382a7105a1db43b78775243a47dc3dd87dd04c2208c0f48e73046e0cec3058f2509623d7c21485f504160834381874107a21cac31f8eff22e626fa7afcf25017e005c29e841b023e069c050828b059a0b3c1dd86a303ba0e143274f25817e008c00b80a3084a069c7924da9893e44b496d8424811b3e340b480d5006210e46d48967105a1db43b7922d24f61eec1308823011a3eec2268fbc811b07a40118017011a0a34246820b0bea109a6d4c0c7017e008c00b88ab093e12340b480d51e0600c40308d4d00ce1db43b7922d24f609846d482a7011a3efc7048d68811b0084045808d035243841458f5f268240727dfc0571f7e3ee40e293949f1b035401880611a9a10e40319013089a05bc80880670ede1dd493d87dd20863e347fc848d011a0a341308ff29ff3018c0328ff9054e031c05f8023002e146c21386a30c0a0b3c1468ff2a0873c0c462c0c711891ef614681e9054e35f482183bb0efa1ef494f9393046a0c6419a8386a0870a340444f5f80c63fcc82180f102a5138e15084e31ebd4cee1308330a3930b241e144e39fda138a8aac1d903a60dd446644e389c610e406380bf2812147c35e80611a9a1d027afcf5f089a112c86c4f5fa1b611248734f59838652c2792c53d023d3c7e00f82a7055a4e3484042a180c2113c79d82a11eb93bde2e6937c854310e4150853d00c215147a994910ade15a40308d6f1a9a1d0482580611ebe17346f8d48313350a8603080631e2a05ac085801f22aa37c477b82a11e3e06d40cf42a180c2018c78a816b021645546f88ef71ade353405f80170542028c050867b00c615943a083d10b9a452a150c06100c63c540b580f1037a05543cc91f7243237c477b80c7034e047c0c8803f007a3d4c79294631eb216247af80bf054201846b78d4d018e1d042e685b89be301840318f1501e2472478f81bd1be243c28e4c03700c2018c78a80f100ca3cac00f819f034a069c08f878f245a054c1ca8f48a2ab018c96d85650b62520c4b6c96d0aea25f2878c0370352047a876c6f30aa943a638c8566a1c30a3404650dd878e4c82866c8ad0e4d423e0f482348ed31da439347a180c645522d6c7a110c616b2845c6f70dd6159a839d0731e76112c84e5073888a10f479c50718ed2151a227c44f2097168c9be5033a33a46e418f4ff19fe23b4e76984451fdf110c85c4ed3a15a172622690aa89c73b3c2258eb8889f3fbc22785c909c53746102832327d617f22e4c439087e111478485c91da63742784cf031d813b4e222843f016e10e43a090150b9643826e8c445087e110c05b84391dce437c3a0949f0c063c24a48444f889e138c7f785c9016e10e40318023002e3b4c6e8844b089a436485590111d9609840b6904b03021d041338603210e109c33d84b1119e0a347dd4dd1816e10e485690e71d9e11246e890da9da7138c7f785cb1da522ae455851aa02b031c05f84ab293e146a7cec71d27493bfe4a2856f0c8626fa4a2c945059225e24dfc9bf059225326d4c0d500ca40cc7ce8033051a36a44484ed38b9202dc21c80c7017e43b4769844b089a437477f90e88b9340548399071211e1724133908aa11f099c843844d211141ce221844520e61724a5790b8a0e742f4133908ea02b405422184450b9a173c878501580ca41c480a90730b92259a838d0ad215e11342e490aaa02b4334153901501aa41c4130904ca0e305b4226907103864cea838c74d018a41c41db836f11c94336153901501aa1d3406290cd02da1134739833506720edc838501580c6404c80a844d0b924042866c5cd21d941c686485c921993fbe271844f087201849be8fe71fde3fc48388f5d1eb6111c7a985cd00c235bc6e850719fe201849be8fe7087241c46bd8f6708763d5c2e68dd0a0e33fc4030937d1fce10e4220843d1eaa17340308d771ba306046e88741293e180c7844dd18046005c6e84ff180c23cec7a084411e7d3fbe2718fed8b964df27f4c6750e813f9e03191c89e171c449d393e89e1345fca45864e9e07008c00b87090e0e10a277fce090e8212ac28d4dd3a7de1f026e8c429084a19dca5a49b58da20c7a271c4e31339259e0329071291241ba411d04d089a412a227c96700c23c0c22789b51fd1113e4b38fed0b96138c4b384e10872031c05f94831336147c31f863313222654227856f250a25b2227d48313361c3c39088ad1046113c1f783f90aae25b24b3c967087e10e46e98eff1ba20184609947e9dff11142218fee9ba710e44b3843f088a110c7f892851fde37440308c130b923c147f3496789c601847848dd308723bfc4b34dd380c2374a77fc06100ca3bfc031940b1e16184c4ca87190c4a3c1e37985629e0b52443a048a58e421b644524dd38b96))) (q (ReplayFast.packedGroup 6 0x19724a5c6d30b25243e0cc859e91af197438188d68cbb2404041807f136e197433889a3040a0a4c3e9883309360fbc1fd8e5912ed243604091dc92170304061828300521212483c4dd057a032a482c703010618cc4d988ff8bba4a2247bc6130c4a26ca478c67d0ebe020c44386590bba18b44d948d78cf219d479789a68cbb26dc33a890e852324a44c9865d13320a4404088ff12021c0c03f91d51216074c4a488f68cbb24a43818d751252264c47f82911202475448581d3125224044c988ff0cd601fc041849b05224754485865d03b219bc246814703b6029c4c289d107f623c408888d68cbb020c03f890109360fbc33780810aae1544917852d189a19747ca48ff8522168c48087030102020c03f88ff0cde25bc3af88b71062465424d859107de0fec4c4931b12ed23fe47f82910b4624043818081010601fc7af92bf121a1d7c45b8831232a126c2c883ef07f6241c98d890491ff0a44381894b0cde19ac88788fe93273e3c4944949a3ea06b247fc07f11fe264c4a44f8f85223e3c48589010e061cf4041807f0ebe20c424c84e10ba13e3e48091d5133320c42164993840a0a4a4c2c08300fe19747c1490d92de2434335890e92df19e433789a292172404041807f133219bc335890b1326081414987cf0f9a1f4c17a91951066126c1f783fb12de26142aa810b0645261604080830a4614b42c989849f1b066476c429192020a443b591c3122619e44d6476b8e061daa148c7030106195c041807f221e0a4435292289203240433b896a92cb443c1484901935a1c0c7c689010cde19ec4b24f8d80fe3dbe1028f6d85263d7e3ea8f358e061cd2480c703120219b479a4f4f861a0d5a79acf2f121d25964b28f2f8ed6470a76ed42b113930966128001001a3b72793c0f70032009c94284289e4b1aac9ba87269e4303543ae4f1f8dee0d6a78dc30707313bbe1ec84328d37136c15e86630d351d76777875c9e3301440a54f17823627942b789f29e2727344e5856f13a93c2663f868119090a5614a889a95172d8c62e811b15153c1663f83f7195d32b666e83fb1959378e0178de29e0717f444b86a88f3b1e740ac4eff83d20ab411a4ed581b63b5277bc04501ee05d40a24ed98a5a1672769c5ed00553ad63a586c488cb0f6c24784649ce716d490a4df183ee46126f1c0cf26ba019a6a7c1070b320692626c1b3220d26fe06e8de292db13647a749678cda17bc23a8666929b1d247f44935803a0f8ca2d830528d51a6607b833f1d691a5e34b80c90d3124be3dd87c291b3013c05048c9888e125401d80d309820f64a38881924ba204c41c83fd0ada13ba227c04908aa01f2150c70f05410cee17d911885431754a27919c816f184ca36408d818e02fc032806300c210e4227808d054202dc626833b088a00c421f84431ff6403c80b904304ce3e3c7ff80cf11921464a05848d2036184c1308ff521c248aca3748c980c602dc046844f0676111421c8061189a110c80b843f201e40546fa904b2276406219dc06300c2042c21c8f19088210f478b8f13202a0cec9be806300c2353c626913a918f1c6432748c5836a028a455c5250a8d21b643285c6905b1f0c11a468b82164a122e2d1b10b8d0d7e2cb819e84b70cd49a141538a4a41c205bc08d04b6110c22280b7089e0a84a57806520ea05a407880d5105a0a9c3b6922d243a09840a9904f21a639cc0f483c7294902de7f6904b011a0d7c6f8825b088a113c0b4844301e20a84032948311c61714436880d016e41d41bf894d04ce4234416876d245a054c1df40b78872111421f8f09016e51fa1afc0c7017e10e41af851f0d46113c12d8169011a110c21f844500ca1b044558ed920da438c41682a7099e184c3b688250d1522ae21c80c7017e0d7c28f844f02164a14a53435f889e096c0b4808d088610fc22282a1021610e403190df0aca168c4558f1b06be2362455c0630aca031ca56435f80ca41d4011801708520dfc1b7862d125e43cc4ca425b889e042c12d833b011a096c21e844100c20d7c7aa844f087201846a88d770216018c2b292850b9a3c121afc44f04b6042c7f6833ba50a520c4b685690ade266a12dc43900c2023412d8f6708763d5c4558061089e0a84078833b011a096c7b384c1126a3d341af80c526aa0a84046825b00c23d9c22780f1067613041af88c9017e078c46281e5118e015c91b81c51ede0dbc49748c780ca018479782a7118d232603088c8926b018405f835f03c623140328f2f00ae0ab419c81c3246e232606c88c784ce3cd2462c07f01023bec0da8f2086bf01940308f2f00ae0f3c1e38f351e9a0a9c06c8339038648dc463836b1191096e0308d7b1aaa10e406380bf1fda147c12d874b2019096e21c80c7017e113c19d8fed0a32123428f806500c23cbc07882a103c6069c1af8efb006e23143cc879f24f647bc04580d11e6a1adc7b6948104b651bc79348c580c2019479780c502a6055c9aa8f4c86bf01846bd8d550872231219dc0611af63554150808d089e10e405f816706763d5c21d8f6706be3fb40f2435f82160f44806855722a90cee030844f02ce35ec0328f2f1aaa0a840858439017e0cec7b3896703ca0f441e38f4d06721d0421c806500c65244a4f8553126a1ba437b835e92cf10e4455c44f021622ac9429490915701846bd8d551dee) (q (ReplayFast.packedGroup 6 0x4d149a053558e2a15729a2c48b07d21ca42ae53418e0a513253dca7b25d94cfe7fe932d8e02403a987c7150df1455655f811b19c1275e08d811713ad3ad60d68eb522a94c360158315260714dc37c4eb589b613ec06182e71d6943862eb90e128813ad675a86c50e92078a97dd2c9114d45561739154a57f382425d5155835a122c1f1802322aa0a64479850d097545560d6848b00460a8c1389154a5371bac2ae5277a7163d0245dc2a9117548ae38292faa3872d1c8d8d00f17553ad613882eb1d6a122c01183e32362470a8f4c74b05d609841ea51c3a62612ea8d8c2eb1d6a455604b80ca9d6b13ec26d8eb4835b45540d651898ad615328aac47308de027c91291550376167429d9189054607c402889baa313461499f5155a44a11bc2398197013e4554151918505ca47c2503c117140d461601080c5051145560f8821d1375448e382932ca22b014415150e1a60619620d6c1ad244140863408cdea02b07c4304500f9ff22e8a7f9c2e3054529ee69d84eb190926ee14480c5005526467fc8d2c91eb015425d47f1882612ea361c41f071f08ac30441ad88b6061c0d689910e8a1b0c1c787030fe2403c7df88f4871f2d1c22d838f17551b0e53d8275033611bc239845b0d861c0c4dd88fb13023efe08d873525121fa4603c6d5063d29ee13a819b08de11cc49386c29323264453d873108b6061c60387408fe3339461087f115852b16562811b19cd305617a831e980f1c1c3818c071ff21c0c8f48c1a980f1c0c8104a7b932211bc239873108b61d0453d827503361b0a5a7c5090ba129ee383870321c226ea4c8c18708b626445d58a7b071e2d1e37e870117050e3e39a92890fee1b541c78b4e94f7061c22d86431f7e3ff24cbc2eb1d6926462cc846f08e61cc40cd82750e823fcc361c8f30056142c04b9014835b061c22d81ad0d8626445a38703182a29ec38191e9117a4a244cb8c06968f116c5a38b7b172e1c0439a92890fee420636a838e982b331c5578c150fe3046c3f8499188de11cc4c8899d04ea066c840802b2023107c25d499188de116c8088703132223cc8878cc7155e046c38188bd05ea404c0ff8322a21f3fe4685501188b6404281ac7031ff222f49448cc3155a265e17a86d514f926464cb891b206a264253ec11b063d1b0e0d68a7d0d8641aa879c7010236410a878c21f0c1141d63af8887284a2e9a810d1e918411fc617e87f1071d405e8fa81aa9f771cd43af87f7110e3eea361d02108de11cc80b908120ea02fc28f86c320d9438e0468916a10309d40cd88f3005603b411582a2a0eb4084237850726fa23ca821d15f0645405e13a819b204211bc239845b202e410c83a50539ff2335a80bc27503364084237847320a6420428f80bf202d42362b4856b18ed421e2b4856b19054206810870104ea0e5c2cc846f08e61cc422d850711e64204843870d211a43867fc89aaa11b1c049f989b8a10f1cec37c86390be5420639d86350be61ca437c50538b3211bc286905311e541d64799017a02e00aa838c3f926f54086810906aa0db087c151506b9d761592810c275033612ec2cc84732042107c015905380c6157a476c08d11d9408625d846f08e6408413a819b097611cc209937d0055413e0468952a08724644ba8971206b1c0c7fc50218852005c02a901311e5406627585c494fb40642cc873114f9407600c819c91eb1c0c47a501b8c961a6a80cc1ad0b3211bc2398731033609d43a08ff311e600ac80a901781da0874151501589760154809c2e505453fce36d8ff2835b11bc23984a7013a025c0d6501197263fc45cb4a7ba3d229ea479c271019506b614c8187035a23cc5c2900f8e0647a46064bfb857a2fea53ecebb14f9403638191e918113ff65be8b811fe31bfc7fc48f388b6066c13a802b12ea24643818ff912e21e8430441ad853202140c381ad0c1223cc7f88ffc9fff190c3a74ffd8e023fd447a4ff18c1207f40cd87a1005523ce2e9818708b61c049448ff0835b021447981ac9ff70bd48cc854914ff1b5c18f4a7d8e821b6c2b048f5a3d22a0a479c701030e116c4798ff523d229fc7fc8a7c91e71c040c3845b04e2032c47a8ff511e63fe62eb928891eb23d47fac70102364c3a7f9c0630acd06b63808085030e1cd43db81ad14e93fc64a48a709fd31c445a14fbf8e0222dc94a888117563eee32c86d50bae0e3c5a44fa1a33e229c7c7d10516853db62b4856b16cd37a606b8de89d5f01547574df9844237e26e1c0f71b8522ee06888ba9ebf035ca3a4f2f8a664962774c0d926893a7606b936c9ccf07147744e1b81d23a72709c0f321e1383e01c90e0832707040c94e0b8e12512a700c033272531360698e0a936f0ad46c949a781a6399a413c0e3104d16be0e385ae9147017c45148a1805e2282232c4bf08c9268e1ba929a853f038414f4891819e224247bc0810106384c70792c11c024c3470d86ed0dca23da4ccc6fd2245264e335927692231d1497c490b826250f21c1c38327512416330918892030ae488a48d792162614052465da21e0a4a148c65d0cd20a4433589a7125219bc488820511ad23c6026822e91af01fc7b689108cbb24a4148865d1202123438188d7120a23c24c4c487090a00a41f49257050d261600d801d12ef0a0c0648484920b24a4148890492df184c3ae4905920a) (ReplayFast.packedGroup 6 0x4ac01551978916134c25d4f279c7e15442b2841d07c63c9c0154a1b8aea15e450d5193a4aa170288ad1930b2526ee2a980f9137600aa7ddc1ff22c526ee1f185508a8714b4239846f0b3a150c8c28fbb013e065c88789bb03e209bc6c982a2a21f107491c4fbb8a5a16747dd852d0b3a150c0ce5053910a21cca1f500d8dfa1bfc5d04fbb81f2154a4aec7092601150e237847308b625742a14cf3811a25824aec52d238a522c4ae8cbf8836154261bc08d12bd2576365895d1ff202344ac495d811a2572479c10b03551b2e37e87031249150e0cd82750a5a23cc0158097083a12ec2aa80ed222906b60d686cb013e150c60381a5037632fc9b381490546006c9694c07804a009c947828890a7061c8ee4629804e00740a445438d9606b422d86290e06150c8878852954f15ac39348538a8618a4381845b154e301c829885319d5301e399912319d52a9e2a1862904e2116c61b8aa7201a214c0e68d031f761c0c52f81170cb2301c45e4aa78a8618a4138809f08b62a9c7dd87030cb21b5436488bd030e0bd49ed4aa78e062a9a61bc5430c52027c83687332246465a2a1cce50c52150c04f845b19fe33cc68a8703233e229c3938573039a2962283c5070195150e2a18c3710a634f2806c275013e2d2c80648538e6609d4138809f169649444298f312467134c98c4b4b80462d2a918c1ff1fe5150e31482750e66150c672873308b648c49198d3d24a31c143a28740a4671494381809f08b6344c45e88b72332465489c81870376042c38a854b07de3cc42ae84d3271548c604f8cf38e0622f445b9199232a44e40c381bb02164f7c52c8cbf82e6159261bc733224634f24c3c5350055150e3818cbf19e633f438291230e8230dc3a28ced233e22f4402886510e646644c3854307de48c22a1c09f0a9a151c2a181ff0546319e16283c2930f261c2b4856d18ce28f42b2935502be14d4015848b0826134c79851b1822e1c928cbc45b13231c0c4c850f1a5be1c8283ac7490ba140364298f3109a6122c1f590f09f77149404f845b110a22248cc88552272061c0dd810b0a960fbc79884d30916008c98c4c0f8e2246725c4c3ef287d2b1e0e481488c5309d4399845b0fc21c1c3a08ac7175618a43a28b47176251f45c24b49a272042c0c381ba8c53027c5c28701172214945a4862917622e6c2b587f528164a22563c7330e0e1d0404f924b0e922b1c20588531697031c2454ac78e0e027c95f4a7d87d6122a429c40b083e122c01580c3032a06ec09181e48feb229c457882b10d248ca3f0c45b1ffa1c048d846cb835a1f8422d86cb0e06214c3fa8b4b171229f4563919f0cae4a2455288a70d021b3455e86290c562b24a3d8a8e94fb1c0c36488bd2512062c17a86d514fa30325c6c7190c492e263818ff924a21b240c58c1a96971c0c22d8aa716961c0c8cf92891a0633049a288a70d9a18ac390856f18d52d2e3818aa70c524d12553cff919ed1fd63f086cb154e2b0c22d8c21031647743fa885522724032553c1ad0fc21b2c6078aa7197e046c4a5c7032775214e381845b0c7e252c7fc8cd70c7e252c22d87031ff233dc55c845b0e063fe44298c1a9297252c6724b458e922d3a4a5ccff1586116c6108853831644e48cb91dc907f210c43b46cb8fc206b422d883f168a2de45348b8103161b264a586c90d9619644298592929722dc9449195129520fe0d687e1107e18fc22d8bab0c5a2d263809075175d20fe22d8ffd0e0222dc8ca883f1ff23eec5a48b89031629b241fcb4b171a29c40c591388fc320fc22d947f0e061f846758ce5221f467c94488a70d9a467275ac537005534d638c855c8fc351fc3818eb5035a20fc887845b289e1f8469a8657233e22f49448681114e0bd436686d50e4215bca44862b14fa2a3aa44ca7d157931be2b5856f18dd34d667f8ac31a6a18b46984d3582361c3c392919d14b2229c3f1856527d205845f847e19a76340456387e10c5a34d23f0c11b0a4a1c0c2ee870f0e4a29742b2816117ea0bec3f093e88ed31da42a4544f8e06116c69e88bd25122b2417a91990ba61b4c36a811b289d520637986e70ab951fe5c2845b1d6a20fc8878b4717622eaca3ecbaf20ea467c94488a70d9a18ac5b4947b8ade1c82a3ac35928db03fc0cf544f8642152c0ff83ef0c11512e075851ea8171b34390538b8a6a122a8e1d47d17bd443e41f81ad08b6443c8e1874d2716502c38190530e0649447dfc7031f7d301e17a8c06a8172d1c807538ba21e2eac6728d2727160fbc1fc8c850a0611648ac8564a5371bdc94d51c38e661d0436d91c2a7671b6c2ae52519ff22ae28e1d10d0ab9443e8e187032766414c381910f24a22b242b5940b15714946381811b13224a2445e856b0da649429d9cce51a2a2b0c381811b1a7a15ac9d98cfea817175c32c888511521c9a950c7031ff2467c94492a1156d4fbe2b593fa936b467c45e88a705ea26d48ce52a18d9a229c95053a7a8b6122a9a0c6d3251120fe0d69341018e11b4269864304ea20fc25d809d005614dc9aa533fa3ea06c241fc45b07de4e9c99f870320a61c0c7fc8ab9107e33da9d3cbab19ca0fbc9c553a59086152a9c9c5d527994e2e3818cff158620fe08d8525107e152a9b8c04705454db644188950d4d4d1638188ff19f541b6171906c8677149419d5341835a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8e284848695b31c046818d1b191614942b493b095a315ac5ed4a9381ba0282545c11313e91f8622d8ff085e71f8417986730ce219d49128a8b1526323c5508b07010e3dbc6684a9d85f61c0c6f74a9395161f8417987030ce2335c791867516152a2e3f08b8494d32bec9d28ad88fc30bcc33986710cea116c91287e1152619cc33886750e0229a4568811b15c62a72534cca5173e2a2c58d47e188b6235c3f04845908a15323f0c2f30ce2489455c8a690fc23fe4043811b0e024cfa534c2f3244a29a43398a9894d31f847fc82f30ce619c408d8a68a777513c43b532d8e0251f27fcd32d0e02116c7fc532d85e619c433a8b1e972b1c5c1b683568fc3116c179867126591b662ea870f222518ee17d87130db116662b58b9485e716645a287e10c761f84179863d08b64eec3818ce5199a33ac632875f282a221c3668658a7770bcc5c24ff5914e1f8c18e86d522251f863f082f30c4d341e17883d498df4fac1914627970a3fd467242f38b322d14179863b0fc2166417991c318de2b243138d06a387492c23781990b3a1bcc37b889b0732182415d841f0506291c010935a98df16645a28c6e9f7f1c6c1ad4c6f98de1ede08d87b698df31bc179863b176131be179845b2386046c98c863d1f7e31ba9d7c5332855470e1798701117a22a45cd856b2376189c5d3500f8e3a4f1a530c873288118be38093ae85e74eec17987e12386403c9128a7114c22b04102862f07f2191c54649cb822e272a9ddc2f30b32470c5a292252775495692a9104a7774ffc55751c385e6116c7f8922515712b1e3258b68948f025456381ba85e716643f082f32776291c8e154118e02457a8e1c11b0e02403c571873324562ca2807c73324563492523ca47168a491408d870123853cbe6f8900e948f046c92293190ae62d147978a46a7770bcc22d8fbe8f6f1c0439a87b7277606aa9f9c11b0e0226d2807c3691e9d0bce8078baa83470bcc0d1500f8e02116c80753eda7da2daa9d9c20505f650729d2c71325c71bfc39152bf90ea50fa950c70f2339487e3818f229ffb2e147fac7031616335c791c205251d18be38088bd10e617ec2ea862f1575341e3808abd15621c3c9f94c318ad64fda5b9c20516d70bec18e4afd840a2624791854526f52b8e1029042953b046c3808afd16360fec8af889f27d2210c571854b0a4650aa534c7010e6a1fa45344a8b810e4eec7fa41b1810e06c2534ccab1313081419149778bae4f3247fc8730bed235e3808ff88b331f8431f859911fe235c4bb9225154125de22d89770e962a2c7f88a9c92ef116c7f88703153a30c44c481990e6a032440683bf0736463a46bc7e112ee18fc4c288d708b62dac5c08a6916fa26240cc85d7228a11e426981bb110a10ac0a4817f10e650ec22c8b5c91ff16643f0863f1a0e1c0c5b9870308b623fa683c45b0c7e16647fe4b73960e323c5b98cd091ff3fc447f4aada5c61cd2549ca7114c22a5455a820528212a2e0cc944d0dc21672536c30d07520e6232bc71b1e9d16663f0863f11ae37c422d8649152616643808657158232cc692819903760fec2ce810b113e148c9d246579ff24a2432b8ab70ba6177433f81991a0e34822ccca930fc218fc6f88a6d244a166454a8ab507f60a845568aba8b33116c32492a10b3129b622d8a6d244a29c2536c7010cae4a247fc867f0ba629b454581991a0f1894374859c95271f8454986490e0218fc22d8d07243e2ca46598b731a49487e08d873308b648ac3808ff9163a32a481ac735010e1edc0d84d078e024afc5688ff90c5e2a2a5b9c2050cbb021c32e4a9388b61f8431f8b73034e487c2ccc73308b648842cc90350aba1b6c38c87410e9232746838a931a1940d681a874927661d0290fc45b16e61c046f88733243e2b463808ad0a43f3fe432b928917262a2c33f85d30e92487c3124977804a009c4bb4b73a48a1c04a528ad195a22e7c5b983fb25af021c96b54a5a48a4cb2a51c04d0145527e9f58320a923175ca0254898ad64c62a3fc11b28fb227c8af831f10861b5c2a55189913e210c8c4547b81c2028a922c11b2489513e421854ca8170fac2f947e18c7e1f829e9c39b07794eee0c39220a717134c26d86c4a49714ec0cd859c91ff467c94488ff114e1b34667862f233a3352559c4d309092ab62998d3495270fec1504a8b973e23fc5ce47e188b61f842998a8b15263fc46724a938e06334447f8d35199d2a2e29987e10e0606b4925845b15163fc4549855d0db61c54a268749155a0fec39a889f0fd2210c5598ac10ad62aba559c11b14ff29fc2a54aad996615ac64e4a93a6aa3fc454983fb155a046c5614aad8e064bc2549ccb3268a2a52545c5330fc206b4925845b1516157436d87150e3251343a48a931a4a15ac6834a938e062ab447f811b1a4249146824a8ba6aa2a4c5458d25268a2ad2545c70311fe4a2444f86d31086151c2a483f502362a2c3188ab2952732a4549934582364c669e993f6955b4a8455652df89ca125a969c6e127654afe5d08ff11751492e39981990b3a1b8429d83e904ea492ca2684850e92030c8b28099037604bc0f2528f8bae49d292ac2fb29453c9e16186c49dbb3b742b246bf89a6147a2a1c54316961c242958e3f0aba154479386e50e2a1c6425381f10c9e1d0435f82a2a473440c2a8855307c6) (q (ReplayFast.packedGroup 6 0x22a424b84e71a3226ec68d91a7149a15eca5f910511e62f8a4ddc671245523ce2f094cc893312643e7c4d90b71126618c84988f6f1c1c33b944c893347d42a184990f6e1f3c381875f0e6a22f444387e911523e342a1845b137650944798489004e0fa41f18555021604cc0b293e921d22fba479c677083623cc30481ff16d618b45f749bb97ea34fc4cc91a714b91f3e7c691f50f9e1c1c399874f0e8219dc24483eb29991ede2a18f8d0f6e1f3c8fa8703117a22a468d8c0f17c51f3e3e78ae291e71bcc88747cf883619dc5a58a6d202a032413d848b003a0fa44dd47b79f1a47d438387330e9e1d0433b94d08c831b54a0d46358f9e43da24dc3a90e3a3cba24cc49b093233943208b2b0e06349c10283f9190a22f443993391a6218d47fc46419576126632087b707c60fbc24d87030a86116c5468489152a2a8455f845b0e0623cc08d918909312a5658a8aaf25ae3272546c6410f6e0fbc24d8411151a33941f787031586321408d92f6951b1c0c663947f155d29ee38893f68c831edc1f1849b0a862a3433b91c30c821c1c33b944d08220fbc69d8ce514f61d1c84392bf19fd29ee2088c4916561c0c1648a7a8c83126c3db83e3151a1c0c3204a8da44a1222320ccc707de116c33b84a7238633b429288bd116e46648ca8b490a951266381845b113e20cc32084990a664d52320cac1152a23cc1fa864115192c9e1cd947289332ca465984e9010e126255fc703164e455455f903519612a866708b07191e2a84274808724511ede63d93ff093633943db8ac2a96b13a497653ffa44a31ee2a1849b18f64ffc38387330cee1d04a5a87471a7952d6381845b0e9e339467f88b7232a44e40c394b526a9533e16486a898f7126c68a94cf08b61c0c6728cff0ad622dc8b9919518f5533e2a1871f0e0e1ccc3a787410cee2b8aa5ac6f30dee0fa444d84890cee18228d0c703190346841e148f3952a223c55f449b91e614b424d855107de2aee69382f31655126e2a188f31f1a14b42ce81870e06116ca5a849b299e0fbc20a8abb111e32d255dccb1164e2afc55d8c80a99f4c6c47954b58a5a32fa479c8f3274314ac9d054a187c612229ffc48907d24e869aa8d3ca3eb14ac9aa4c7b8d9e34d42c9818714d923ce68a8c7b11e534d63888bf091e739641f783e30912103c29593a11a6a23ca887c41b0aaa19dc5a586f50bce0fac8bc848b01f2134c887819e98f7534420d8c7b299e122a724c70f275531ee20d8551083619dc26984bb16961bcc304804d0426440a5efc3ef0aad2f6e102938129422ad636892e08f63081454e8bde8a87150c3d894d68a872f6c5d581ad156a19cc31f8542956b1c0c31f8bdb035a349c59588bd040a0bd45b58bf10a5650aa3d8c1ad0e121ec43a4852d0b3a1ccc72493fe94e3081455647b18c9206b4296859d030e3e345ed87b1175252d453849498cea51323d8c1ad0f622524296924b25b6154402983e3090a09d48b24949835a2f6c7c6852d0b3a061c3d88703156a32cc560894916512ad60d68bdb0a5a3e342ce81870c7e4b6c2a8810b07de31ec69a8ab498f706ac63ac70323e9126e64e8aaf09362c5255dc4e5285d2ad655d82a115691ec65ed81ad0a5a3e348e28d150a5a16740c387b091e715d463a82a118f51ec669e8ac3190a15d439388a70f6223caa66c73329992f6e3248bda8643081419051a58e064692a6fc6ff12ed52be10294baa8870bd4a214bdba95e2f6aa6ec2051661536e1028a9c97b7116c31f8bdaa9a7026c20e84baa21f443c01583e3097606dc2aa5179a2f20e62a57c1ad295e18fca698ba2982b1bf460a54d98dfa4ddc5f554d7a9a206b2a6ac41b1cb152be0d694af29a71bf4934c8bd10e6175c2959268a9a312241f194cf87d21542a57c1ad08b618fca5754cd861a382aa57c6fd117a0bd4399852b295e0c3470585d325110c8645e82f510e60c84a5c85faa99715441f7937ea993444439054c78a5a154496d94c587c6530e0298426a983042c9f44c15a7ee22f43688c14a97f4fdc3878d10995f1c3c6574949810e2522a5ec7190df152ee637937a8937227c04387b51066126a934d2690bed4ffe9ff84850052008c00e89ba8937126c0d794b987de042c2aa54b58dfa227c3da88f391e64b6aa57cbeb27d2042c2a954ad8a5a529e02a80510aa906b632481aca94b1c14399830d0e2e1be280ad0150505513e38894a6932f19d44cb47658eca46720d6c1ad19d606b4a52944ea94f1c0c391537fa6fe50faa52c6330e06337ca3ec70f0e45513e0d68b84a8070fe4a208877a80621da57dc701233d0bce1029162835b0bcc0d686750ce62b8e24380c915f612220d6c649035926461fd83f918a506b60d682f315c641d20d6c991035a18fca2750158bce4052a27cd271ff31c045d58b2b1a7a3fe468a4cd18fd233420d6c63f05e6264469381ad19fe34f468a8cb50a4a15aca0ac3fb0c5d2d3e2b483f90a8d2646324899095c7134c571499193221d245a7899105e6121c9ffc4d320e94fae02a8428932318fc4c853c787ea15a495fc5250c5d229617d88a4a1ff0fec9644657848a195a652d2bf1082151a4c8c45b194a26447f887011a1615ac9fb86cd25113fe62b58f6f840a43fa668c6d1063932967f88ba297b73fc46964b9f822e4c6258dc841110e451257dc0290505) (ReplayFast.packedGroup 6 0x4d068fb8818954f1c04321934122f62a9c65d53418e022a9c6454f25992a33ac63284e50dfa15d454a93771472242c5ea4899859222625b6cb8516da3c945b24b6d8ad22db2792c45f0a4a3c945b452dfa78e321296bc04f0375494e2728a94a31f4c841cc4cc78d02533a290c1172349095632182551762148424c854704aa2d1c91285a3231e2e12290cb9b04ab09542a3863f244a168c2908d1b0e06494a290c547244a168c12a863f0a421c0c24c8cc7231f15aca034cc78e0632548c78ce88a43151c0cc852114da513c5f145218e06148466382550a8e18fc91285a324a734fc65d918f89d246a287ec3b7231d2afe299871d157d331e2908d1a9717136424245218a8e095424c92250b462e2c31e90fd198e0e6c2908703161630d48938ce8998f066431e83990dee0c4c18a918f0b42031406080c9198e2614a11851d147e05fc22c50fd8c7a1c0c61d8b191a3231a61648c809717151c91285a304aa31a45c585218ad614825c5cc690c7e32849d08c7318762c6468c84e7171531a6381849918d218fc3af8767192a31945858c3519d2139487e4c69893233325ccc8ad10fe185a5c7c4e921f92cee08b93de96730bec8d24b3786de4702599ca7b17b1151e322854695b30dac93e48c394f62f8a2a3c25515b212647b688c316762ccc5ba8b6717062e3c5d4852508be151a599cad904aa12644618b3b1eda2d1c59b8b33166b4ddc59c4b33968e2cd45cc937716652e6629283f50a8e22ac22f8843277a2cfa5b6c52518d2151a59ad37716692cde56c849911863db45a38ded220a2cda59dcf6d16de2d8459d8b9916f62db45c34ad99186095456c517b8a4a117c792c5690a8f0fd42728547092e20c44204b6d87ea1c445b64bc988be125c2de93410b192e2e1648f2495b3126456c8b8b1792340c65d93c719152f262b58a7b17b215ac53d92bf17920fd45e14b8b89322d7c56c4b6da4a622aa5afd17b1a352b666668ceb285a29ec5ea48c38932230c7b6825515b22d1c1868733113e467c4218855114e2db45af8b8e96db149496b8549030e042c8bc801b147d2d7e5b68b5f07ea46ec31792df17154b5e89c8b7718d3117c5d54ad989322e12461c25525ae12646758703061a346c6f888c322f2006c51f810b15b128fe0dd80dd0149230e44f8855061a061c1ca94bf192e31a42728a95147e058446154d18a4618baa5fd1391976117c69e549b9be226ee1d489baa827006c0148424a5bf148c80752d784aa4b5c96f53558d9e18ba807c707201d4b7e24c870318ca33348cf857527f14b5e3818aa7a33e45ec4538aa6a2f731cc678917b0ade4afa8bdcca107ea31ca843c40b0c114046a5f8a4a9a2715ac2b78573143133be8bd919c96971c443878bce84ab19148c48255039e1c1c33b902f0f6e2d2c29994570b42147c2398c7d19dd2d2e8c482550f6e1e845a5840b19df0f3496b4b4b8cee1c1c81787a1039e4b7c3048b4b11361bdc3758ce119de463c66dc0c919b533be1d580cb08da0fb263ec6770136404212ac19904aa1e8633b801d0136107c5a442558332462424c87a126aa09541f784110c5a126c63e8f6d170a2ec47c788a7105622ac5c84c7d8e0653446758cef1a061494317941b0ad2421c17d941318f933be3818be11a1e33bca4d8d12a9a3535c9ff94d0a9af51fca68d15527ed52fe2b6857118e151fe666942d8aea31926bacccd0af228e212ac1990e0e19dc81786090c8a084c5a58d75036a405412a541b97c215a45e053ff8ad64e862b78c72a6ab1edc1e691888f4306540cc85e70bca45943d08d74a5ef22742af52df8dea179c8bc52d787320c4c7fc52298e1e2e9a8e1c70f19bd33be677852519953db67b68b67173215a45c14f6da3863db42ba8b5ca3872d842b78b7aa32f2f2c2b78bbca3131edc31f874e9497292c5108569146d234e04688d2a307008413d80ca9ff33fe46ba501581d646fa5a5c0bf169509568c19015097506b60d68254a30712e425981b50a3e03248c751558e221c3c5f74b4b818e2d2c28f84b2954302fc0f244999cb2126420684210a56522c38a8abf1ae9126689f8e591542126248dc91b1ae93e36042942c954314b47c681990b421364550511d8aea2792887c57516d1126624c8e59082a443c8d38b9b223a2da42ba857713e5447681a8bb0a21f3964210840d0a561c74a668abf1aea031c3d050e98bba1a0432a50358dfa3e8280ac46d0a3d1e862dc87a09ff303141414f2f99c20e626bacce1005633b60ca917899c30c4c18a802a998f4d948c74cb182ca159a64ec1bb01ba079263dcd3905922ca25a4d19709712b8e1598282958722dc8ca910895771c0c36891728933126429681990b423e3426c8aa10aa12abe08591a49543106c479c3e30909126624c88f315762b0c3818ae3154239646818d3d07de10546ba8aae95c712644798abb0b461c0c6508cf11a2a117c9a0911c95873964210840d0a561c542a9812b157e45942dc4abf8e0e1ccc18985e70df12aee898918291e723cc5508e59157647d46814abb8e06105420d83ef0ebe20c49d091f5155f32ec645845f25bd2a8672c8703117a22a420a87270af215d48d38a22952b15dc2e24a1d8af215d48d38a1c951b04cc2ab49bb8e3a3d3a479c7030e6634546788e5907de106c20a8ca118e61d7c45e845f1062))) (q (ReplayFast.packedGroup 6 0x444a7fed0fd0b192e3e2c6829304aa33947fe8ce506ee2d6451c8bd50af21c445c7899983fe45da2c6c2930dfa4fbc4cc41ad8ce614140d684b30b46116c2c64f8f8dfa1d7c43a87350fd2467c4538f8f14f62bf45734cb98a4a4b7a4ccc6fd186a2c2c8cf8735114e1fa44cc8b85040a536c88092a117aa15e466f8a390e322cde1228b3693331bf48cf88a7100a26645ea871d077e0e6c65c49999332462451c429386fa09541498d2ca1fb06648bc90cda44a16dc0e7918285270df41498b3096e72ec45b98bf685270df469e837d05261bfc7918bb09edf0df468d429386fa0a4c68d49778ce612ea2d2c199113635941b18f4e8527169414947d58216118a2d2c30722ee226c0d9846386ea0cb2149c97705260c1c1be86ff08c61692364c53526911696681889f108643f48e14463860e1c2c0cc8f1b113635941a2853327390a4e1be8b3106fa25dc5fb8d3d1e9e433478d8187060e1bfc0d389c51392313c681889f296a1b2439a875f1086215423187d510ea46b42d28f6f074243f419881ff05260a3c9bd80d1007649ba87ec10b02624f7c52f4f6f8dfe3dba866c6ff07363dbe8d18c4e9e9f0c1c6fec199231d2d661d483610e3a2d624bbc37d19d5081e7f885d70dfe22dc4408655099622f44399441233e22541648dfd12ca25dc355820701a631341fd926509dd37f6a7190f69be315ac6d9c6ff27f52cd637f8f6f16691de6407877896db21cc8a486cd0bf11da6292876903fe2db269dc87521991da62b583070662042c3b44ced8dfe513a65ed05329c92db65b6872699730d8c5ac48a58e22229265ad37b18ab15141914b8f8e422db688893be965f0fec1fc8c5490df36cc4374abf85f61a2c8d2437d957e0df412a8d0a957f2afc1be8d14957f1bfc1be8abf165e49a45814b2f8dfe1d7c43a9441165d2afe55f837d285a08145cd4b599be23d3a597c64d15dd2afe37f8abf251d2c7e0128cec961b1bfc89348d785f6045c18f437d86fa191e1c093a88c4f0c548bc449980a237f21bec25521fa189c24c8c4119ee0df46558d2717461c0c46b8d2b0c8e31e48bd925319ae469c52848d797461c0c8cf8895171e2c7a1beccf7060e0df48d58cbd19ad12665868d3b0c4e2c3424c8b590dfe1d7c43a8cb511ae2cbc32385c515ea45ec58548d796b2189c586849921fa1bfc3af8875196a117c46b94f90c8e17145b68c65040a0fdc9bd4cb596ee32d465c8b01040a191c9bd85c518b24cde1fc8c949a77192469d4b59a1fa1264a0345c58dfe49a224ccb0d0c4e17148d5837d16b24cdc52e8a591472191c24c5337a3561bfc45e9199266e191c9298c8518ca52d622f88d696b3192465c45c586fa2c3431390fd2356340464c8a411982191c2e284e518d52c3631390fd161a2d64a7786ff296a2c04595845f111e0fbc1fd8e59161552d637f82c929fa52d465a54fd8dfe3c8c37f8b7708be223c46b83ef1cb22e12a77d0fd161a501ea038b1096b31bfc6178c391892117c44788d707de396461a4b0d8c4e43f4a7791ab06fa1bfc5ac8c6916022cac4f18b0d161553be1be91ab185e30e46248a13186a2c362b688aa8c4f095439994e70c4e34ac586862704aa31048d0cb1f17460b248d04b0d8c4e095487e91ab18822c3466b837d060e32f638094ef14a12c365868cbd29f71c0463446278e66539c87e862729f31bfc6808b2f1a76227c42193371e462eba99bc30706fa46ac52e933719d13fee2b681171ff622f2575c2051cb20fbc8b14a95822e410a313c6ff04aa2bac54a91a70c4e2cac585875f10ea5104a75c64d15e9189e8d3837d0dfe1cd43af87d510ea189ca75820521ed53de37f94f18e6a1f5487b54eb975651043268b68a80f53ac5c84a9595d61bfc87e94f1280e53dc4f18ad5117a466454a8af51c7e2cec58554f7a9e62baaa03c307280e0deca7ac1b3065953ce37f8c68a9e31bfc5accc6916212bae37f8aeb189253c41be8b58a9e343f461c8c4915d61bfca788b599e462d62a78ca13060e46ac61a86ff29df22f48cc9337a66e4f7a55fc1ff157d53b61f785faa9d71bfc7918cfea9d31bfc8cf54e78ce648aaa72c5d70ca9538ea7193bea1fb1c140cc90fd0e2a489429985b70b424e742428307062a00741f18a3f1cb20524a70c1730ac543f60cc87050e2a14cc2d0948308e64e741868ce121fa53849b2539d8e664e748bc437386e61cb2a71c7d510f15386097809b037525961648964a9af1c0c10294bf917a0bd4439831d0daa17e2160c2c10d551836164860c952b13ac54a544f8ebe4f262eb93c88a0f13dc283533782164cda6f7c2051bdd2d96324867c95e31c04530ca61117929c65df8af114e22d9258dc117167122ae22f83fb163622aaa16c6ff251d20fe1fd88ab107e17f2a03c30711362afe1bd8d64892f139c24b4499945645ec511425584aa1264183819911363c6c15d8d6522f20f1c55f83b6a78f15dc63148098ece202299dd33b06594ef629a91248b8b1c042b685c4a74303ac0f252df8a92042c8e1c363065946261bc93348933191424c437786ee4cd22a3c4d9090d12663218547060e473424c4f258a6a1be25afc4d3090d2a9e8e193aa8933190c8c48499154e3334553864316bd2a9e24c86430a8e3c945538cff25be32d2553c643154e32646818c6b07ea15d49aad3552755) (q (ReplayFast.packedGroup 6 0xfe42a48c830216140c461889b08c60cc40d68c7a8f6333ac2d286ff04aa1ccc3d887490ce64ed46818525137222dc95f919507de0fe40d68af29373169467587b104aa19cc3a48733276a340c29286ff116e4afc90f919507de0fe40d68b668f6333ac3d889b8943b3c8c5d649b98b4a340a3d8c5250f61230e0c3913908b606d425a463584aa074c12a891106e218d42d28255163e26e446149fb8dfe18bc1fc8a709373244445c891b8b961592461c73304aa1d1438a89110e0a2c7c2e888b90b6a463c9d381b5096a0fbca6885628c6b339412a891106e218d2392c371122118d646183990b4a095438a89110e66539c3828b1f117206d42b285b522664e9c25a83ef287e21cc6748c3516161c9431a48c39186095246fc3f91669230e86e89109157340c4558cba90ab093c1ad47b19662313c37f8d3f113e210c2a4810b29ee07fc1028331176116360cc839905761632392c1ff040a2e141bd832a8b1b09540cc917903a20084065846f0b66243a285c3f918ad126e67194151965118e9e9839886271a0467642938a1613e406542558526095468584630dd61bdc189829304aa126c8d3858d14364a142a89485027a1014670458d84aa118c186830706260a4c2c6449b84aa118c186830706260a4c46144638f62126c23182550e4a0c4c149852b234e21542bc89fb06fa27ba42ac25505260c4c2c684638f62118c392c7b109360c4c149825511860a4c12a8beb06261c4412a82930f6243f41bb8cd719ee1c94528458d8b1a2e8a3d8c313052609543d886f7060e0c3446191a711bd1ec6189829304aa1ec48d38855123615e4528491b98822e8c8d093f71a56242638786331a45237e5d1858d06fa15e44fd4855a27e1ec6189829304aa169442a88c30f621c745d18cd719ee2aec9fb93d50e1e294459b8d2291872e8c3d8858c90ab1bf444f884310aa242c461856b0af228c2461ccd7197233da42acbeb0e221bf48b987b18ad6335a2d2c733033214cc6fe885522f21c7438581fa8b1b29ec5f5437d85f62aba190c55317d2042c59c431385260df412a8d2c85270c842c6830705262e5c58a830d0f610a4e190858d062a0c4c17c86f70526169446185530aa2042c099813d07de237c5c7890913be00ac2bd840515dd237e149858d0dee230c2a9813d026615442d28321060e0c4c4f6891b0af610145b048c39a0e0a4c65a858c8527230c14983210b1a0c3446f83211631237e5ac8afc91870c842c6830717350a4e14983210b1a0c344618bdf05250c862c6831506261bdc1be8321156a28f42a98551026604f44dc8a1d0af2101446f8ce0937326e452b802b0aee10146414a3d8b1a0c8451e8b3f147a0c841be8b29156a163437b8ff8947b0c842c6830706fa28f45d44ab586421634186830705262ad42b58b8117a2536c5834ab58b1a0c841498ab5167f0c34595820524aa2fc255ac58d060e0c841498a3d861a28f459f43218b1a0c3417c86f70b4a2ad41908b88971f0814a4f937a86430c84573871129952ad62d2858d060e0c5418986eb0dee2ad45c78d078b4a2f7e2c6830d060e2f7a658c547196132d617c86f7155f2abc2a94bdf8dfe3e825c7d1a70aea15e4a4285530aa2279409e840500552e262d28b891be22c2a5c4cab50b1a291e17c8a46956b163418385a5061a2ad42b58b84956b3e3c5c24a478dfe37ba190c5d706411696149858d05f21bdc37f85a5117a4694439810b171215522d2c58d060e2e3a190c6ff064116362c68b19148e14ac7fc85a48bf32ad42fc4bcb8e321be45e4c5eb1da5291e2c68a471a292d6637f8205117a0bd44398cb495fb536c5e54a478b1a169414986ff199a2c6445e82f510e62bf242aca471bf916962c685a5227e2e6a2d2c5a510aa16346668b9b0ae6462452645a58b1a34542d285d710aa16345cd813f066207fc69d45a58b4a21542c68ccd1736149437f889f26ee210c96f8be288c704fc2314acd881215522d2c58d1736169467848559ede163642a8ffd159a15e42c68b33a34e296242acffd159a15e442a858d13ba279e8d389e293bb1bfc10288bd05ea21cc191937b02162f7a42acb5917563ff456685790aea27745ac86ff0b1a469c29589e50aa2227c71f83ef106621545e489e6959b36cc7fe4a3d8dfe4dda4eecffd159a43f42c691a70a56341c5998579250a15444ee8a3d02160fbca574b33959a126c5994d3b9a7617e2599cd07159a43f45998ffc9a0f2d6456690fd17212bae1b48add8e96341a566c58d0a562b3438e8709273a06645ac8add1ff22c4256ec52b0e3a1c249ce81991721291e58f81990a6648941cc91790b4216dc1d7801b004200a42428a4701952b367fe858d159a469c6fe8aeb15ba2774388857927ed2cd6970937a959b16347fe8b59234e37f456689eb0af22cd27fcc6ff040a3fe445e4ffd85260df45ac8bb10a561bfc45e94dd1ff321cc17a8323063a042c36a94ed0aa92e3e1be8bb096b316344ccc13f066208441108ff90a5e154a452c39b23451f56108822100551da6a7a889a8b4b06648bc90cd0b491636149858d171e1da47fe849b0faa2cac5f894db17551f562b586fd0bae1f5479190348fab2c4429286fd15aa22945734769971e16341498ffd16b20ddc3b48cff1a6a2964392c7d50e491da65ac856b0bae1da45ec87111332) (ReplayFast.packedGroup 6 0x4fbe0298424a7ab0c2c1964807900e46721e0c2c907814f4e08893f0a78f0adc6c953bd80f64ece0b0818482d33f8c7a0816920114e9e48086249b0341f481e8faf1b02417a9c1c1630ac54dee0b1835aa6ef3094659533d82c2496437b92a6a6771ba4375810881b7036c05246238c461be25decec901952cd65de8b34977710845dd532981fa06ea981d21b01714b860298148a5bf065c09181baa51f0c347924dfd9bfa313a937c02b032a3cba934c53507d949561868b669e4b1c7479242db85460b6c14452298d220acc36252258b62488290fc40d28cd479e38c9302a39332d40f251c3832a04a40dd51ad8e6230948c151a1a3ce02e28cbc13103c9320637e8c8093cf065c4f3518985660a128c1c533289145ee1598280a2e740f47d7828d20f9452695f8d02989b00ec6265111860e0cb2880c5b9285543f607f816486ef0c1c1bb50cd87c600aa808c4890bca0f8c304480199d6404468d47ff8d1220043ff503585d60a8a808cd3d191632ec8bd8d029ffb13ec3624fc7a4ce02e27d0c3e909052ef68cb857517793e3e3838b6d0e0e32cc9de4f6f87364a9a5a3c703168d3c8e7e3937c9e071bd4a5b9335065a04a40b24ed397161572739c2c30d4137f6613839d17ed37c6182835c96db0c14a24415396da054a5e0c53b032e2f046f7cb8b0b412f062cd859d090a065c8b24bbd97722ef42b58bc09bc71c6c61286f898430e746104d3b806201a2683c8810ca932e61ad81030df132d606083b499671c749814ca58d220a02641c129005531ee577856b15d9316e184830b00552eee2068bba98ab1bf48aa9172984b0c3c6124a1d80ca031450e4c2f95e62c5c2b48b08984b0c440154bf589aa14625efc1b70f192f6e5ed8a170af2316a5edc5730ad628625ddc13f1775292e8088a4b278e332a5ddd42706620c240154ba9827e0cca4cec981138e15ac4ce4b898e3a14dc18886f89703440c015812b0aa52cce5998b73a7fe51fa5b6cc2b185e0fd461a4b678e3a47025b2c16106a92d86098833296b350ac5aac71d0dee0d5a59ad41b17a52cce6458ceb0ad2346a0a9cc4f188a30d461c81532375282e1ce8a0a95fb017c6124ab581f603f437c4a718186079252cc1c90195230e27288c2943b018c1da835493cf14ec2ce49e3a4524672461c3f50ad2437a3f3c3ab01951636520857118d5008e00b802300c210ac22c41ad84aa074c0d6433b84ba0caa103c381122106b612a833b061a16340d687490ce614242e88549036a45e413d80211ce506b619d81ad0e120c34942852b156906b61038b2b035a0cec10388c319ca278c5d5820517b615143f349e399ca15cc4858a5891870cec103871d04aa230c4f38d38918706b419d871d040e230c4f18a1d0dfe29c45d4820529e129c64f38254943b1bfc5aa8205117a458c17a8c5493c71c7412a89e719c5081e19d81ad143a081c58582550ae607344f1420784aa29c410381cd16b1081e2b982550b76069c4858a5d0ae6081c5094a7194e2175c5c2820522261b44a0e4a71861a0d8c3b44a1d8676095450e87251661287619d88c30e3a1bfc12a89e7189e53cc50e49e78e8a51122c6c30d0b19230e12a88c313ce2cc23b4c7690655279e12a88c30dfe27766278c691a7d266640691c891871d1499e4549896e4014236915a867706b412a88c306762bf42a48af50af6279a2a4c1ad11860cec4cc825515fa1524642857b1665152612a8afd13ba2da42bd849ba34e27d219dc8c3166a126c2a48b2b0dfe175c5858ad515ce2c44388833a89372cd446181ad04aa0734538849b16b315cc5ac89f4967f2cfc2b7857313b12cfe576857b13b52b6e56d856f0ae6288a56dcc65159715ec51c4a7199ca15cc52c48c3966a230c69e8a7117612986250874091872d8459f8b351656193446186ff14c22bd2461cacb15b60bec4614b3f967e2d86942852b234e1c540958b1e95fb4ca457e4b3f966a06b43268b3f16c22eac642820527052d863268b590dfe29845b44b3f8936339259bca5f0ae2322a59ac307153a4cea0d6c463035929c659893b317ed06b653881ad0dee154c1868133062a2ca63758b1f82ca158a58ac71117e92bf62078503238a155c2978afd0e7a06e425d4b0787de396257ec5d10372456c25a4abb83321682538c1ad0e124a142958a71156b1c740d9939c955f0a346f14a9d8366463a53dc89d0ac529c60d6918f14af06cc9424a4788b6196251ec5010a2a032a4fdc2c91e05266618389989373455439048df96da22f20d6cdb3035922ae3ea832a8c6b14d4a2d83ec8a931ec412a450b87f6142a0d6c1ad0c6a09543d8830d060e1bfc45588df1a06149444f88430a92045c0e68a5e91bf1bfc56987350fd22dca455cb091706536c5e9463584aa0c3418387b10c6a19344558ce48c6b095418687b1060e0be432688c311be18d42928a47194a0fe457a46358c6a2c4246fcb910a4a32941fc8b6891872e14a0e8205161522ae67f852513f518d610288df040a2a745dd449b970a4ecc5ea41ad84aa06b431a87b1118622ac67e8525093522ae0d68635118609543d888aa918706b431a8cea8f6316c4912463584aa1ccc5b29250835b18d40d645a5965a08145d641ad835a118e0e98254835b1bfc12a85a519d61ec46238cfd0a4a22f48cf88b7257e4664402919507de)))) (q (q (ReplayFast.packedGroup 6 0x93c6bb81e31ab613040da8ea9118216849558d829c231b8436d856302f601ec7088d629d53136425395789d4b034c73284911f4538462a292d32ad601ec21c81d702ce01b43b6876f242249ec70884591d7203ac26a8e4d0a3a39940d3848d1d7a4c546d280cf01153846ab58167087201b43b686e10db6158c0bd92d302164ef436f873f08a255f406480c3097a16dc26c84dd03c60edc33381a71c1a06d48f18255051622846cf4e0da4223834732842f1db63b8c7548e11001a035c15881bf2609383602c8ecb1d8e3b5c7528e0d01ae0ac40df9084aafb1b8436d856302f63a1c03d956b02ce10e4036876d2422114431c877710761dbc93d86e10db6158c0bd810b277a4b4c38387090e7e55dc06080cd01ba03a40e4957d2afe10ac24684b7299656046d88e150352022aac0c5450df63a7426084ef0ad64e4c38387050e162e8408d8ab6aaff39941eb83e3085e130476d557d80360154abdc24904d955de3b692110872399408581e32aee3a2cabcc7070e120f8ca30842b0b2e4b5aabbc4392ae6129cabac96d037555ce9088e651d1555c60e18822a5e3035c978556baad6212c03d92d30b96059c36d86e10ac605ec7438e911ebe358aab5c6390b7610e40b3810b0b064ef48aa85d18df61c8a16fc4911bd1075eab581d70db61b84ab085d101960b7c2ae45d18e7616d428085d095532b2438287090e162ec408d8cea952f1c1c382870915822adc5548aa310de2a5a16fc2df2ad61cec39f82bd0b961b12ab7d56f1d723a14222826b1ad555be21e844b1d0e09ac6b748078e22201aab6d5610db61b84a7741d783ae55ae325956aa11b33548468d08aad71c143848b32a7670dbc9d945118b6a1442ab4ccc50af228caab3c56b0ae62912ab2caa3022e29caab1c56b0ae629229dec36f27792e4e383870b0ad6046c5c955618db61b840318562aabf12dc2154a5b822e296aaaec03f295d33be2ee868119dd556e1ba8adcaab30fa42ca848aaaaf1bfc8b05555829a1682aa7c2050bf15536aa6856f2a9d4b26964924c9c0f006c703555381aa4bcaaa8c0e303bd553e2a88a2ea6ef4ddc01553c789ba4f1aaa6c56f0a5628ba487c477121d552e2998fa085ff0bfc18f5549855235f2aa3c71d02c2158a06dc04301b555167e383e301714966295925890df14942eb83fb0bee117c4375543a50a1a7602985508bb3137434e420b851a004c00387c324f61eec707820b0bb20fc49e6554181f203f42ce553f86c639baa9ec68d1dc154ee15e92ae92df133c4b75539819e01aaa9bc2bd05114b4687d839d25a11a76161869caa6b00940a15533805e0222a98c0f5032154be0fd8280aa5b1364a30552b87ce109aa94c02f00d123ce26988f2aa4f0064a93438d86060e32a93c027084d54960148027062e366a40ad0590672424a3c0c8150f01548e3379250aa4301140a44d0581c60792667cd05199e15ac690551f801a22d600988b49e6b1fa479a551d87c62e2aa8dd46904d954661bf8adcaa2f11dc2d055158fce47c41ea4ff582720cca2fccff50d9a17e27facff523394bd606a92f500d51e0e02a8783045d544e02a822eaa23316c01581250659237e37f88deaa1f04fc8da550d8de616742d083eb1715542e398922aaa1313642415505aa0a277c2b589daaa0f2c2458b856d13c154162bc85731605216e2d481912432216a44bc6a7112e17daa81d1030aa154069c5868f0ccd53fe11194f6a9fb11fc2cd54f98a6e158a1b0c361236953de1b08e6ea6db1cc49da4653a6da194aa7ad15b0ab953ce02a90cca62b128c98a502f8cea40ba790c2a71e4153be3d3855ca9db09f41388254836f06dc0cf530580b24c123efc83b0fbd538e0e28822a9bb1334a3854db898251c2a68c2b90195399626383dd085d0a1622584931cc907f6142828103fa199aa65c0ff06bd1e460188790a96b0f343a0415b838a056aa57c3d9087a15141fe445d8cc611728edc0e109a6128c051801d0905452e82f83392131412e06a806a933b0a2c044437d8e2a0df48a589572096271c2bc899d234e2392825d1db20961c348c98956a93f133c0f488c0a907116c333544f8cc612124cdc11b27d1236e15088da86fb1c544cd837d124a1c5438e8abf126d0df64cd87190e3a1ba4a27948306fa24caa41c99b0e3a1c64a2786e9290602341be892aa9071c74063937d0b724c6c1f7841529061ba41be5483854224c2a27c0c7123e4df42dc931b07de438c20a82a11239266e4ab899b289e4df42d1870d00c6018400f8017293e072c0a594830309527ea3f88d4a907168c386947f06fe2352a3fc56b2325513e4ab899b26fa168c38685792325266e38a89c6932b046c8d24957a906266c4ab899528931c3c93c4aad8dfa2ab24abc08d0c72255a9bad3752339511603280630dea1b9c1ad53999e52184c79d4ea180664e64750534fa69e01aaa19c0a30545507633c90ed0c111d4e0f487531dfd3d7e2608f5e9dd30aac774541b813e3ada361c67b0d854a0e33b92829c1f034470754078cda50ca806c70320190dce38b874506e524d61f489348f7b033c3de423380ba08ca410c0e1104148de02d92369e2f044c78b4d5980b63562460c613118202da978c449006a01a2900c08124010ba638092f085b30ba416c80caa7ff044c9d853f7808a01f29f8c11b0f81) (q (ReplayFast.packedGroup 6 0xf8c708525981ae113427a92ff00d148ae00a8d4a953f49942784a8b87c610a2537d1ff1ab2004421749d393a62a7c08b8a6e93af275c5458a74a41b04140ce40e781ce4fda8f6c545087a285a8decbd5181a0e7461a5191803600a421451858bba4f82882c52b297943b638d8245060a4702842c5a324b141b627485c69e2f0b249684f13a20a464487d4c1582223052771c67920d9383691281de9a0f105472c47cd8dfe47b2147c28f1a0e1f326f9c4c72419354e1ee84c7086d33be10d8b60998b19d49154bd3883643b49414bb9854646148f84b97804e14e45c9c19d0b412dbe015819b1e5d296e18a9366871f19e4210838e863f0c04087831e93b7094c312497f89b637ca448d2d9112125ee38287090e162eb452d8ce69183038c9c2486f88e2199a431c2450c9d2016312864e8ba3069c752449d81ae035473a415781e2055a0f6c1e903da0c720afc49d286217f208ad211108d01e60cc8a6c802b00540af854500f2045c08a856f0df6288c31c947d14a9161e2ea85f710ea10b21f8c06d03af388c73241158e0a297a086c4a301c2134c28d40798e0a1c2c5d8870b0e0e15bc2b989e5118227ba00ac7090e162e1438287090ba2005443785d102be1c1438486fb00f100562e8815f0e0a1c2437d801500f32e4c51b40158e0a17442dd8709100a55840af86db0e761b840b7810d022a15dc2bc8c6319ce18e466e80151ac6115412c807904c63414743855d1d0a390c71283d507b2527c70c8e9e802b1c14383870919aa17544bd897f100a17442dd81d702be1bec39f826b04ae09846ad8d5703d20814a8382a30126027c0da81e51926354c1e38369272622dc27483f11ace2f4c8d493d1002a18ec2c388630b5d20162e885bb03ae057c38387050e121bec39f82c516de276c2bb857918c63354673863919ba17545cb950705c630cc1e182c1100a13842748871192617dc04f91bc972f08145c3d1612671276e0af85d10e0e1c143848a31146e15d450b863914660b14aa792a113b622c4171880d0786283a5b7c7070e0a1c241738b6f146228dcaa789da96df1c14384886f8aee15e43258c628ba35584437870902be1c146658a2f0af62f6c31c85d1198921be0af870910de28e4382870919d61c242bd8c6490df192c0eb87070e0a1c2431c8ce919ae337c5548ceb2a9e21bc5854aa983a22a5a437c70f0e1209cc6778ce483af1c24554886f03ae04445524aa982be1c24385870713a21c145b78b8713d215145544b938aea285c31c947d14652e1e0af8b6f0e12046c51c45d18e1e17425b7c7090e161c1c4e88705139a275478985450c720a844e94aa991823c5a54bc73b0a22032a460c70b0e0a27cc31c82a113e121be382870b0ae6045c0898a7283af1c2c3848b8482bf075c0af886f0c723582437c15f11820dfc08581d700f6061439d834f0ee3094c1ea415f83ae23041bf807b039618e40ec870b02be0b7413681ff0ee221bc2b58ab102362e6a437c70515511dc6382870919d62ee438486d919bd057e460956103aa1b6c37080cb02be13642ae415f91820dfc0eb807b0ee209b439d83d503aa55840658ec903ae01ec08588c103960dfc0c281d903aa55b422c805507de07fcab086df0db61cfc38586e10aba057c2d18e1903e2199c01584031c1a2a5c2b58ab11726046c5b78b9710de2e1a54bc7050e162ec408d8a969c1b458c5dcc7070e12335a3b8c8c106fe075c03d81d503960b8c1e5956d02160614ab080cb0ee210e40b384591772104c201815f22c92ee6ab080cb097a1c1c36d87090dc2206c2ae93c70b6e13640cf8d63006201b4706876c8ee31c1c36d87090e7e1b8400d802901421574ab684d92abe11620ebc8c106fe075c38386db0e0a1b84743864f0c162ee43b88d631d3a3a446b4855c97731b6c37081790ac5230677188c100e62ee4384870708520f8c13583d703ae1c14327826304b209a43058e251c86398c7438e8b03d20a9c263823724b610da5dccee304d62ee4742843d1d0d2ee67718bb904d63a125dccee311821b8c38287090df61514631826b04b22d9ca0b8bb89d7f112c2268ebe9dc7421477151e383d245061538236a10b1b6c370935e9dc73b8c0eb88c10ee2059c84287070e0a1c24742864f0846182c74384451d3a01b4748876d093e55ca842cee303ae23043b881670e0e1c14225806d0eda193c908860b1dde3a1a771c8c11f463b8c6b18d5703ae1c1c382864f0c16095c1338d5b1abe0a9c0f482370f964b946b58d6f2ade3bba771cfa31aae075c46087070e0a193c3058709084612346b1825704ce356c6af82a703d208dc3e187cb24f64b947078d47009e3b8c6b74fa384c2358a771c7070e123b8c21e84411ad635dc25684229dc71c1c3848eef086635ac1eb84288ee31c1c3828709000a00c401b803f007a35ac6a38d570c9e108c974824f04ba182c2568d6f1ae6356c6af8d77098e0a9c220877108693b5e2dd851c9d8f48444084ebda95e52640364ea98982384e8a08e649c23129c2154d83895a4c8a460c07b0872075c0b3810b0db61b84ab592d30ac605ec4608e871ac600c4036876d0ede48448fb8e651d16360c6cf8e131c0a55d4a654d8389b2037498a957708b12306969810b00f655ac21c86e10a8a38440038005006200dc01e8d6f1ad6351c6ab845101ba) (ReplayFast.packedGroup 6 0x714059801f076256942d78f85067248cc7be8f7b1f060f1445181dd02ce563a1d8cf81056e3e2c30981031ee20714059861a856f187c7bc81031ee2071430c8f73016603bc15b86230c4247fc3ac8167066a0ce47be83cb01d20ec40ca81dc8c4318647b98027004a020c3108f828c3f187cacd46618cc654da30fd59f02063dc40e28f810c323dcc0598027004a186c3098f8b0c3e020c7c182bd0c43136c33182890336122a30fc1031ee202cc0e280ef26e647fa30dd0f92a3e10da30cc103030e4ceca7c45af9f02040c7b880ef003e0334ad280cb1f0a13542698f891cce3e0a218c61f1f150b4e169806a85c3412c169c0050469057619c82348207040c0ae82bd1f150576081815d04a30acc7bc415d82ba3ddc15c810282bb1884acf959b02ba017407f8f73010202cc92f8f811a2655fa0aec103018203fc7b980b3003e02b40e081bf1f123df470c88bf057e3e2c7798f771f02344c4b741039f02040c7c5801f02ba032c1288f770166033445f936f032756144b78ef28207040c0808d891b0e18643d6815d08621a7c35180ff0b5e3df430c86631f06007c06580cd1ee602cc077835307720edc1c483bb05c23de416987d92432064c2ad8f88886318643318f830c1610c47c0461982ba16bc7be8103020236246c386191ce510c600f815d019603341288f770166131c45f936f2b0a1d747794265a4ba39920aec15d117e3bcc06a8d7082bb16bc7be815d1ef60d0c5ed415d897a09447bb805d01fe3dcc04080b30f121e2c92f93090f5647bc92e877b04ca3e2c0ae84d31f023e14309957d097a5614218415d81fe3dcc04080b3097a09447bb805d0f121eac984877b04ca3e2c92f925d018603bc00c80251f06186c144838903263e2426a8f811f0a184c1ee931f08623bcc21c879702ba01f230dcf831f1612f404080b300ba4c243bd925f24ba1e2c43086510c3616247c484d51f023e1430983dd0d0e10c427384668c3712f442f4265897a03bc01284dd09b63e047c48f830b12064c1ee82648b5f09447bb805d01fe3dcc0408101016600941cd81bf0b5e188c30d84bd09ba136c9848f811f123e0c3bd858907ba1d5c235461b8b5e03fc1cd8103020200946c48d870d42186c33094bc8d4316bc3d4810102061a846c48d870ab61eb633086f88f5316bc31180ff1ee6020405981bf04a23ddc02e80270202040c00f80cb0f524c243bd839b004a3e243d68f830b12186c328885f88d60f747c047ad8cc6167424547a98f523e242668f808f5336246c38f8109823e143d484c71f051ea634f850d0cbe156c37c4623803e0334ad280cb09ae3e122d7c0ff1ee609447bb801f1f16188c06695a501963e1426a84d31f023e247c185890b5d1d5e328861a8b5f4e5c42f85ae8c473e2c07f8f73037e09447bb805d010202cc310925f24ba3e0430988b5086d18862678f808c370e641444251868e094214ac2532ae9099623583892b2109460818101004a09246c38d890e32186c37c40b3854a09947c580250166094430f824884a302cc1288f7905525602132c0b30556565a05ac6210c4502ce7bb82ad1efa0a9c7bc80b3003e26da059cf77054e3de41568f7d054a481c1578f8b09b63e0c7c083dd09ba3e2400f82a71ef20ab47be80bb016a02cc077802700320e2467083951ee616240c987a90f5a1dec2358651052a3dd40f4875700660992956c2b7255935666ac842eab4b035cacd55a3887638ea132c2651de51ade35b851eab4307ec144559f81aa566aac0d5811ef956767778f7eab3722fc779485f90be2072128c2511ef5566625f83db08cd565e1298f789ae33de411ec2671ef5003e0e1805b067235c492f8759253e003c11e4d718012002c6b851f9a3f201aaacac1651ee132ce15f8d891b0e009408295950df232cc38c8248ab2b009415f86212b02092272ece5d1ef5564e7bd824b1ee956463288288ab1f207440f916923de05540078236ab1b47e411d558b846a47e4037534b9b364d2a766c1e9054e036426e84db1f123e0c04184c100be5614732881f24ba47bc92f8235038a070419a8f711d9a3dcaac4d5851ef20364019806b0eda4844aba8f8b09b639947c1461d8c3a184c40f91ef28dd561e06b806a84cb09947bd558588823e1a1a3c3471ef5560e2678434aab31364aac558186823dea12fd57904bd55fe30984cf24ba4a7c218957d802602daabcc0d9055e110c4b748f3893e23ca12fcef304be3deaabbd5771efa06fc0e18f731ee2532c0e8896caaef13643318e72aaeb3de415580d9088625bcab9cf772427095c7bd4797a1ba059400c8f87088211147c287971de543767bd817d82fa3d5e7798d13888a3e1a5edc8b901fe3dcc0df90dd1ef922fe1358f7a8c3b184c1ec84cf086d063e45f9213031d186630e86189497292c7ab844321bd292e21d843f1ecd28be5258bdb1a2615ec2ba8a2eaa9b15d4aa6556d814212eaab5c051028931162b98579198530766228c1d073a2fbaab0cbeb18820e7460d4a0b9402282c5094a4585422912aafcc35187615ac627550796622c642b58b0a9c070aa47014a8598662a1408d8b56a95f2fdc08d8b38a9335414a83543193ae28e29f0cc25254d4ede6568d20a46f03c491b535f83724992968c0cf276d4996025814a9c23013c38387091c21496e029814a9c23))) (q (ReplayFast.packedGroup 6 0x1c0ca5f4a958e062a52780c3f905d12e3e1f7810b171d32463818ffa88d312fc2488468965f2cbc63083f719213bce3c585f32316006c0a1479789b21e5a775c01b004a05125b1c0c103b92d6e5b18b5b07f62d72766c13b02522f22519c0531c5927c6194936693a7274c5198113023627c2519ca3302222dfa762c0dd014d39ee0278e2c9ccf1d34a264e5d81c64d6a057c8190ede10bc05780689c630e746154e2381e61e426f9c43f1af9379626493689b130a5426094929b0f014402681ba9afb3bac7324d71810637ca689c23f16cd261e07e8986996719549e7838a97b70dec9994b95809651ea5bcc0f9033d2cb606e8aff8096028a559c36723692a6e3a4885e94d71c2c62d8fc70df123ce38c8245238205849b048cb8cda52aa3e4c6db0dca1f2245fd4c90bf922e60148281050e0af44b348b586f22d82451c4e90d4d225e3399292844f04ec1134359875229b407f836906b121861ce880690bf1cbc98b46918d2238c2404cc5b06611f4620e85548f7f53dc028836086cb0c141b2927c8f5b1b3c9d847ab860a0d945b347a9843654fa3cdc67b05451e5e1f1848a844f089c95e43c185920f0440486a88f17009c00e81428f131e2454d811116f11e26089811714d51e1e5968b1709d22bfa3bdc4d323e51dc6ab395688ebb136406547578e7a0f520b4c1690eae3f240b78f0e8eaf05b40b58f008ea70aac6be46a185d60f52343ca4b08923d72311c7470ee22e52310c5d5112d187e17d93d2863b1f4418e461b8d021a9a30cd2b5076916be2078556886719e430444318e964ed21a3c793023d0cfe13f802a85c302fc80a80eb29e612da147c66d0cf6095212dc73d049712cc25c823381c202820dbc6f50dce0d5a0c9c6810bba0a3a0bec37d1e45056e26181c710d5056625394a082a303e40db410381e20ce43a940b189464bac00e8ab2802728bc7f1400f813649ba005c4710cda3b82001d5731ef6000c15382671ef1000e0018f8102b613049b74003aae6004c7bd83c7117e3bcc0588f7503d2056c066801302061db490e8235066a002c11b800f1ee2000c9a18233037a3dca005c0b11eea07a4081876d243a08d47bd801302b6033445f8ef300b2054443583c70015040e0588f75117e3bcc019800f02b603349b98066816309847bd400b8102002c7b9825b0469000e0078f7102b6033445f8ef3010202c47b9825b0005004eab9800f1ee23df40e1815b019a22fc77994b1117e3bcc9b9800f82b603a47c08f7902b23ddc153817d0eda484490e8193001e040c11b80130865003e0be876d2422064c7bc81591eee0a9c90e800f1f0a13042178013046a0cd445c8f7a832722fc7ab417d917e3bcc0ad80cd001e05f40b2816721ba01ba0bec8bf1de63de40ac8f7702b6033405f800f1b12361c19a871d02fa3e242ac8f87088a064c035806f1eea00d419f915d26963dfa0bec2a7117e3bcc0ad84cd26de561414a82e1000e39ec3e54159801e05641a3816482b33e040b3815b019a22fc77981590eda4bccac9415982ce056c06688bf1de648447bd817d04963dd497981590c1610d4267843082b7056c7c043b1806a1124ac3433f801e059c0b2833f1ef5054619a800f02ce0544aca41038c26040a0adc8bf1de6344c0ad8f851ae2484c7bb82a7117e3bccacf896f0207040c7c5415b9ae2484c7bb82a7117e3bccacf957902b6110c2608f8b0eba182c15e80cb00c63dc42d783b10106232c80d8f828b5f070c7be8d891b0e07147c48e27078b1abc8c643b180b23b121a0c28b059d0b4e22882b7893e146a14ac4432b0d097e3df877484a300cc8fc423d898210ec6f2415b9f023ddc0ad8f75047a3e2cabc959a82b70a9c02f95a5097a097c7c584db09ba3e0c7c4808307ba5614907800f038a3dc445f8ef31cca207c97291ef0eee01bc169816702b508f61628ecd2b123bca0acc00f02b21e1c7b841598eda08f47be922d0386358419a8158847b0d046b0419380660334035415b866a0592083c5e30c11040e11e8f792b3e22fc77980eb0d62135c15e953b1caa02347c0937300de388c7328f830d36198c30588f32b3902d633782a281670f7421b405b81da4ab2007cf810c323dcc00784cd098e13047c48f831f0a165c899400f803e056c7c4800f020e3e2c26e80cb26de003c0838f8b0c42056c7c482b7016a3ddc7c081031ee2016c059801f117e4f1cac28ef31ef23b140c9881f25ca47bc3bb82e102a201ba0c9cf81016a3ddcac2801f020e3e2c0ad8f89278e3de445f8ef31e42182c0818f710166016c00782b70c423b1426e80cb1cca55dc7c14107801e056c7c4801f020e3de43e28f851f0202d47bb82b7016622fc0c941079f0202d47bb815b1f12003c00f88bf0f4e3bccabc8f84801f02d47bb8f8102063dc40598107057a3e2c309800f05763df2083d59f04a102d615c815b1f1218647b98107020a040c7b880b301de00946c48d87056e0a547c580b50c42092419a8759038632cc7be42958762096477982951f010ec60ad8f89003e1e9c7c242b7803e0334ad280cb09aa3e120add5730c3e3de47c082b71f16184c15981031ee2056c1d885af066a0ce472e8f7c82b70adc7c5861f1ef218647b981031ee203bc1c48195078a0ad47be8339074e1e6c0ad43c58c3e3de40748f81056e3e2c30981031ee2) (q (ReplayFast.packedGroup 6 0x18c03081dd027e05a2a80c13f0aaa1bdc19654eb839a2a1aa71c64d19e5402e40a900aa9a3019492a8a1c973317545cc52d780a64b5aa64c6ff2725441e2969106a97f0dfca5cc06100c60612997c139265e52c637b8552900b093c40253138cce0af4a974fa181920ee27cfc4fb26253566013801f28f637e4a9f40b5816a474a3d2c7a525512dc60c591ea96b72d6c5be83f516e129be5378fad01b23e7a537c0d101a641ea006ca6f001a35627cac07f01063e522cac59509b23e82a55d0e70d4a42229bbc6ff0e023352792cf2526ed10062a2803f080152a639886f9293f14eca4f4eb5a7ca14d475a549f8a7200aaa43d0bf0d4a41f227ac4c50d4a13d22c7c58f1f11496e78c925b0c11513e2f193fea6e3145436243c9879232d26cbc4db289d1e760e183390f3a0572651c0811b2d32361c9920c98a3314464683f919452a0e067896e945b28b454152a38bde17c409b4aef8ade15ac5775261840a4b0a706c5330ac107de0c392611c1a0aec0bc92a301c60184a4381e30796527c065847d0772168429d85390dd207dc48091650cde010c9b8549f80c21f9ca54853b0a7209fca4f54a988fa1682a4fc07322c9521e0718061290e032a706d26101c6061c706548788fa521a930c18724c15276675856d1a35523e1d98ce1231d498607180611cba11f4a43859f0b42386437986f70a5a14ec29c88cb0cce19bc9308a3f005605fca9081f122ee29c2a43c5b30b3d52168b58dd6821b42fc81e90b9215a043482f52fda63e4bf4732547b86c646d2a37c6f70a5e14c43ea920aa7770fec9dd9404a86312dc46cc8d90965500604f867b16914ffe10f8432a7c31754a1d407780ee09b29e9c531028532fe65f86f325050636188818ca3ff03448ff53b18dfe0fe49c9523f82c20dbc9534f279c1e48fc93549b58dfa26d24c6cc25005617c47054981956215ac55245e18bc210ca1c6c9411272260447d898d073a0e3215ac3b5056a3c9a4ebc9d728622a940888b84a447051c6c181429dc3009c00e814a8213058c0844a87802e007c0308a868b1f1a54770438d831614942c7838c93d730944f54a7994f2046c5ea4a878296061251bc20f043a00aa516d3b1150d27ae38e922327c1157e899855e8f131e24516811b13d5157e295855e93e714948f941ab98ea06aa4eac9d52aca044c0888b8293ab28dc4ea811b13e54da69b49284a79f06ac67553b1873a29e2290c2fd0a412a666508a99248a32529cbc6650df14dd66b0826ca6e70df4a42536f8a66488475d855ea6d33a9c91253618dd61b8c37886f72b4104de093813700552ece0758bb2a55b3dc4956435986220d620aec2ad02b90b4e26982d2a20b1c248824b9788e62e5a99dc6692a012f060128bc0835b17d40d6531f898e52a2180c48f2b3103b607683009cbb018472e53158982568a677c37919dd4a7e3979522a453033ca9451af805e54e28d0c1791a09460e269931488bb136c22e50db82d6538a86cc06529a140d633a9034965b06e45964f5b83662de27a9c6692a79360e295954281c303846c149358e3a24d265cc31119710b6e33a82da978300645e04769860e1da26e1c0191b853a5639991a096db1c2c5b648c58e62460a449c669245110d606e932286830374462423d80a246ba118c385122104360f480b70f964b9430984cf04623ebc0868439086908c60f480b7243a1db474a8039052a3d04105826920f904360f480b70f964b94309823d21464a7c3ed82af03fe08c408690b5094e224c83e826d01b21a941a080da821b07a405b87cb25ca184c08687c300be0f7498f8f411ea651a2086c1e9016e1f2c972861300fe020c00689b31f5e42d4a4f862d0c6610e408690b9047a428c7aac04f07c6129c2134f53a2da05e47f19009007a03c43aa48938c2651bc90e876d1126001c14a8f529127184ca3787cb25ca224c7a9c2691e810ade26982b69e3f165c8ad4a4b857a198c8ec46e98dd23c7a343c68714961114220843d1ea91a1e3438f530896111c7ad4f53a1b211347a946878d0e436a98bd49d21554c2637e875f233e21d4453919d0d9a1b442fb94b923494b261fd856b25914bee09c9284a5ef1bf445e93ab10e61b34a1d52f3a5f61c9a354c2c70d061aa2975c6991ad94ad633a91de8c5f1d7c31788750da617da956d18d04a949f63839400a42704dc907c4170aa917062b685c0a40f10142a851f98cf6477a8f9c70127fd4706295855ca31b19eca2650f98e0e523a86ed285203714ac97b50158e124a4a343c68721cd1a863a586a08357046c0d54ffb840a521a7e4cd371a7e1a0469e4f6b8cee11cc20584b88d6f01fc02c80cf1ed50c0626b86b6841707a402e828d007201fc3e1820b24f61eec3aa875b04120c0408791a49f1f2ef423e80ca98bb1bfc3808c5c9f1711dcaaa853b028a014c02594069f13199c7c3c2bd0d3d3e1629692851f0716c476e4f8181d207927bfc56301ee2c7a7bed25d1c7531be63793389ae335c430a4f7b84da0afc1244f7986ce39ba7bbc32b0dd61cb27bac70127611a6629592850aa2014c213802707ce0f8c2b18177254a059434c80b91c153dce1828f8e9ee319b4a264f2387520c3493e41078cd6041a790cf2129d63c8a7abc3ef27253c8e2dd95068d4f1c3c9ba86a69e4315a4585478180760ff43c0808a9e1f) (ReplayFast.packedGroup 6 0x19b425b41338cde1d02063c275013e031c1f283e91d6d031e00b926f00560e5499440bf802e495c13a949e811b06cc0ee406588121542011cb2d0372050c0a380fd2389008600b813b1905007e01282750349005e0108017070200849d4801780ca097400b80bf02fa007c01180c70291018e322842a8047008403283cf00c600840468022817f008405f83750266008a05fc023004202fc099c1d326e502fe0328023027e018e12e83328047019412e817d0042008c1ba8063003e005c1999177028a1bac9d14061a39a193a011c51b002e007c0be8143017e019401082e30142008c47188f9124a0444001808712d230dc71f897d12820da458d8936804701840be88d3026601840be80650042234446a88cd079e008a030c065002e007c0be814300c1146e00b801f02fa050c032802105c6018446743fd855e2a0a19ec3d907f90186010806300c20f3c0b4417d80420764010837f067a019412e88fb018f0084031936322ed019603285c3004202360e9817c80cb271c03287070b0e00847f380c7017e191431f851b0a3e19dc89a40658b86161c270802100ca018400f8017011a07fc436814b10fe2334136861f06d2192c31c8931233a229c43888a9123a24644688921123e15cc40394970c3a1a9a454c06103fe0194136802106d222a230ec61d1fd522a68ce88a70fc64fa457d892c90ff0084031837f150d21b604681ff0b8621fc436806500c2245c136487f803e005c454408d8b86007c00b808d10fe22a60a1928490ff170c43f817c90db52fc010408d8b86005c00f814b0b0e1384010806500c60184436861f06fe0984046864b0c72233477e8fcf1f9a3f4c7ea8fc501aa0a9c0b6896f11c21a9c46e486d802e007c0a5806300c22a1c0b488cd11a2008c46a45c38b0e3fb42c380c7017e170c436864b1c7e1472436c0211fce031c05f851f2812240a2e1c95700c200841ba806504da088c2c384e10b86249c4d4897d12be15a4a1b886c8b87255c030802106ea019413681ff044613844958639126622a44ab937d0b46170a454c86510ce21c445487210ad625c499c89729257255c27080c7017e147c31989391256171a49cc5750ad6254a495c8671152219441591bb0e42256c4d089730d9e2d3a2c3c92b0b0e24e4679493d84520a8a49cc02100ca01841ba864504da24cc0ff806108b20fbc9c089aa92671c34a3b89318e221c3c31c89329257161c679892b00c211641f786450c72287448e492b8b0e33cc495802100ca0184498836904da19140ff85f9135524c6030845907de191431c893092574f142c3ccf300c224ac22c89a90c7226bc493892507de161a495c64519e5249e3228639135226bc010837500ca018413681ff2aae4ce248bc021003e005c9f349038e96477a476c74b0f6319cc8ef461f80420234827837f06d20dd4469892b122e15cc38881172362187c6e9895511da24f43d8817c867b0cf494248fb8042018c0e58a86859704fc165920a91df217c12a44318ce610c246dd4b10661235e2b98113277521fe0ec8020900f01947868fd88d9704fc2aa43c3a43a1db482543a3898210ba1d0c26125790b2e37b8554823319e48ef410f8436482a010c08d004226c431c896080af116c7554021a892271c326810f289200840468c3706f60dc449580572916413a02bd0e3011a256437f805711a6457c46b410fa89219143218c3680af00841b78021011a015c087838512bd043e0468057278a24aa02bc9390042060402b929d0aae0fbc0108379070a1b2c31c9417135e4e4c4d440578c9623ec46d8939004223bc1bc838512fa1c4448c82fb129e25e402b8aad100e4674819839d07460e8445388ad1162043c08c893f110621fc40683c312060b2c13c86450c7225d44b88973284a1a042ee82031ae1240e4a2890291f723ec32289270c72236c37f8021070a25f44d78f571519249e0108385135123ee9e289388f37027c3cd48e5a8224fa246dc8db1272239438880630aca07342d1947f12ad239601083791272236c38888e5233a229c3f193e9124d239647d811b124d236e0108385138d2296056806886fb07fc95e433d82724dca062c1312221008667994e300420cf406288e311aa04ce72c917f1a0e0fbc46d88dc818b031409988e5067a02fc03280632972078c085813112320df42b186e91e1624b2099c0bf297204cc0f140c5929e239437e806500c603144528354818b23940628aa119e652e408580631a0e39649d1917f07de1c3481982fb126324c41508932954333cca5c81391a0e39648bf891d07de2876150891e818b0314472d4e3138d0cf6a71833d138d0e362ea93ca867b0084472833d12ae14f4062d4d1297203140988063143a15944a785a3073616c47ad8f1b071928764a7880712710cf619e856b00c61594a5c85a30216491a19ec5bb1541031603194ea8047018c18c853d2912255ca7588e48043538c4e38021004603140328063143a0cd41db833d1cd7452c804433d818a287419a83b7017e059c0ee806300c205a40d9894f00ca4e8c375918f067a05b479b83391e51287649c9445299a2872011c16700c6018400f8017029205a2010c0bf02ce0794a8f870b19e63f9c062806100424df473585cd08b21d043018023221619b4141494180c601840b4433d867a2502a8fc167017e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa741978d64853b0c1438d8363048a0d5c94692d5196a0a74197c3050e360d8c122835b0e16058c36487d4853b0d8c19793f704d9015e31c8f2f27f20ef462481d925f648f460d8acb053a0fe45f892bf00ad31262b78acba5f648f46068b0b17aa3c5c0ec8c34877b18e479793111595015e5ec805721c10a763888721114e22c414e880d16560ef4624429d8fde21c4a20829c9597500c2b78acaa7f318e479793f925f650265b99403a7561b3c3888d3517aa500c5f553f98c723cbc9fe93e78aea15ec52653e38442014c1994acd959a1f42610d0330faa0cca3e8c30920661f444ba43bd859230841de53cd9a6a49e2116c37912ea08b29e5c3750dee14c49e3c52f0a354ebe20b8405206624c42a942cb84ea00aa14ecc0d21f630d2116c9c7004a146a10cc13f05961554116821881bf0a7406f458786f2161c888539184424e42686c56b1a194006800816d1e6d4e9e2028e58a40f0a9c97a41378aa6481c09b5383832a00aa5f2c7110e1e2f929bec01b041e50ca9b9cb7911352d2e9d586cf0e221c3c5a58bc5282a2f929adccd70ae629429a5ccdf0ae629525eecd110af229525e7ccd70ad6342a5bfccdf0ad634422ccc59916fd189e5ee856b179d066e0cd86269837306c5f54a31988a28c2994c13f2a020cb420b840512e94c4638c852b1e254b26964822104224aba986c6f706162c7a984cbe30ad62f52964c32b066604ec4ba52af804225d419652a3a3b23592483c309120d4a76a138eb684330864498526fa2964b6a92bd2850f16440a45ac22311694936206830920653ade3848eb6a48f04dc942520d8a56168490691289e273dfc9424c41828e000a60dcc411e26306a653c3f5194d48f61bc870b0e660c1c6b29111042208840928bc91fb148e60ea87e6a46b14dc4be5233844654fa664c67922690896ab18cc90af228d2109c225042600aa90ac0fd25c124f633c893ca3e30304064851c9fd7102c7f551bb804251ea5c4c7070e5e178c5c44e8d8b563a324bec71d270524de49b85e512f946c628684fb019546b606181e291f71ccc47d5181a3162e22518ca430ad628c28bfc40512f12bae1d48aea8acf14ac2b3515f8a563b74942514b8a5a5552894c7090e6214b437c451389fe144c06543af875e032a819c141206517b62f686f30bd604dc2a94e7b896639ec25b51258a02032a881cd83084e3962479c36f11e5438e0ed80caa19b0c341d4947514d92636397898ca09f16c49d75033825a00aa7f6c3a906d2195a7f5c96919c12a2e284879b28a23cc402a8a8a9fcf0dd4888830722ee08441108fc50e161ccc4c38fd917962ef42f4812d024a3f4a7ecc98729793f5629a8bca9fa70c1c8bb83750442226c8888fcf81f205127e6d48721713f16183837526653e9e2f491049f3f53049424f8fa39e077a7b9c2e32a363fca7abcc8b1e5f4f145e14e3184ce1e6a5fcc6930d2a032a5dbcf2f176e3cbc7188bf89e5f30041ce8bc29e4b07ec1434f0d8dfe4f32477d2b50e1223ba427c84f0b253bf61bf91669d9b14ac9844eb78a562f2a636cc77143631b275ac2d705ca032a70cc0c103c537e606181dc9bc700dc7524dd39ba6378c248848f1f4d378e84f84951f55374e7d690b3092642826dcc1a50375319e633879a993b43f464e4d93827e51ea4e5c9271395241e775833089030bbc2404017802e241a6b8c017295133ce00b949e99c3005c7924c83802e3ad2631c0172545263600b898c847b005c11e4c5b802e51ba51bc017146d04de00b813693d7005c4f54c37802e523a612c0171f1d2ece00b8bb28347005c0d14809802e20223aec0170eb9261e00b89869793005c5e44bcb802e2f2a5dec0171d9929ae00b8a6a8d23005c348400f802e003a5ddc01724792e0600b934a96df005ca79405b802e016a5a7c0171b712a5e00b8a969637005c6f14afb802e2dba554c01724692a8600b8aa8951b005c9864481802e1202543c0172a052a0e00b953a85b3005c16c4a59802e4aba51ec0172465287600b94ee93cb005ca8a49c7802e54424dbc017278d26c600b926e935f005c52c49ab802e2ef24d4c0172199268600b91ac92fb005c7b947e7802e1f9a4bcc017170125d600b8c5a92e7005c5dd4293802e0a4a4b8c017147925a600b8c248a0f005c28347d5802e1f524b0c01719c1257e00b8f2e92b7005c91c4959802e508a4abc01723e1255600b8d9292a7005c9ad494f802e26da176c01705d9251600b93109283005c90a47a7802e1e9a49fc0171bf124e600b8e188f8b005c3e24937802e4492499c0172251032e00b80ca8057005c0154931802e440a496c25d0d8924ae08889b4924f046c08989e4924b0c1c1bc9332924307fc9c04919990e315c403891918e1247e385885e8fcb04443f2491d802e3cc4919941a90ef0fec96486cd0d9e21dc2fb491989d2437a48bd0ff2499240e2b988dc91f71c2c44b48f98bd24e9a471c70b221523862a291a491bb43fc9fc48d587f65322469c3fb272523462f1870711961abc6e7433f883a0cfa467c017230209f47cf48cd884251542aa48ab81525084026810691530de46b2487f872a545a436c4dd0f1920f640693e2900f318c2858c768d4f005ca4f94fd00550cfe00b84272a2e066c19f461f8b861be230ed50d0b87005c41e4587824a146e00b88aa82fb) (q (ReplayFast.packedGroup 6 0x844127832d06161bd4375911106664cbc2ab8b6f241a0c2c0b28566a6e727949b986eb025a14ac9978b1ea6e704b40a091cd1d6e193a4f2c64905e2279294dd23925360cb291cc89d0ac92f2638c8bc90c493f1624992fc93cb0dd44f28fc529ee0c140b08f629f8b1d2c1ba89e5265e0f547e283b91f420b0c6bc86c50ce2108c1ba89e51f8a1d2c1ea8fa11af244063438f569f8b1d2c0ea83d5060e48e48888d65113a3f143a58565296e13742db933b132e4dca7e2cbf50ac93d9e01a8b0293cb1d2c1ba83d522de2794a7b83610f7e0c141d48ea71ec6453c0b1852b1c1618748804f638e3a21524f2c74b06ea0f5449e89e507713d7644e93d502c927961ba8d650e961c2c7e2821110be279277dcefb1ece3d8c7ae849125f952e689f8a2f1aa932c66588027091152a686984492189527e38c8f7e9e97527c7a5843f08924322a4fd0c31e8e110c86054958e5e17a48f38fd50055523ea308f889f4f1cbc7d3548b967e5226584857113c151d601384288acf1bac96a92ab0acd508e460906e97a304fc5e851d1a27e108a48cc517123131c66438c5709d231c2213c7b1084d3fbea5080b9242e4744a514a1f96f245e250aca1f142a13a450c4f4b9e9210ec7a54a49a7c60f8ca114a278b923fba512ca271492139c51247dfa8ea3ca2279c7df09e527961418287018203244f2542392ea508a513c4e509d6289aa43c475045950263f3918682db417c0b68ff6a0e741cca04547f8cde3fcaa3ec42324ed51de778806e918743d465b8ce71186345a7f7d0ad1fde3d02a3ad05908864172a37c2bd050141be8b683329e5b014c21446b98d72368e89e8da2934b108c4d24f2ba0de3cb42208f2aa0df1114226906ea5bb009c00e81449c8f391c199493d8182077a12fc67708164b72106c25f041908a619981351aca1c2c114893d01460304ad0483f98ca31e462c883f18d53c56018802f00053c267848c88902b205478a4f7b9ef60f52a0bd24307a93e3e7c783d4a62f35446a4843b1a99269698b9417134a3cfa5e8c40917a151563e8851a8b93172479f84411e75172622285c8a88b106c28b543783d2082c8a054338dea0fb2a11d03306595026a0490a2a843139465b5417a92a10ec79c541581d614728a6c32b065a01448a6530d8e324c342b1832b065a14dcab54f959f923e52a04cf41087e42b29f0cfa10a3d4936302924d06554f361fc862f8e0218ba9ddc11326ff17549dd53778e6243e29b8caa9269f25a470552eb8a5a2efc1f185a093631e6c798945103e201541f18b6f1362279c6034e238d8e4eaa5f6c8bd24f221cc92049fda79a27f45e6c62d1687455493c42db9c46028c16d49fd93fa49e402b915493fb4f144fe92eb27fa2d0c5ea8545136927f64fe92fb278a2d0c46dc68b136908a65f6822928f20cac09a88da95a32b445e6508790e220ac2fbc5f71db31b4c2a54def833254325f6c2290cf60cc45f686f5210d2fb6114833110121bd43614a478bae291c9bf4be786f22f9c37893329153088c45441a383461b125f3c70b0cea5064492821b05ce4ccc44b81350546388c05148db881625d210ac557275e085446d4bd18fa20cb25dfc52d1bde3b624fed3fd269e4f144fe857b0ae62efc5e88e592622341c1f78bed05422f9a9a7d3c514024ff42b993c517aa4ff49e2857b269e341c5e1534fa78a39641f792eba9be2faa941c3bd143d27a64f4856b13d92f4e5e99283252704f40958aa8a42b3cc44d494509c4703049b04c8f8c5a087c33c86451c451d96387876498bf336464793e118bd3e5634b90be94cb1bac98649cb85ce19d47114927924e272c5324a4787de291a62dc70b25251b2e62d86ca8433088c10c4e2385463584a8d4df38af6553250ec0c914390a1606782848fa31bdc3e84587860e161a477c73311dd21de2b5887692e71d249b844f581b213d210cc973043136262a792149783009c5e04c7b81023e52617c6fd26ed188e381947c86db0db4311410380ba040a170c09505c12a363998a8c985301649a74935804e24d23dec02f0f791eb638a92ea8d8f1b1c3d6428580760a1242dc1c110b52c0e2218d8895df00d46f9496f82de388a157c2af12dd18ee381863a8f2305bc3c84a0f941e30ba523ca47283525263a48948941f31ec57785751605283650785730ade2832507ca0f0af630a2624c6752029015e624805706f25064a0a821b28064ccc37586f71fea33bc3d4862d0c7250242ae85630b6a3bdc065824384860b5c136541580ae18b4624837904363fd499986f50c72108c3d486eb0dee506409a9409045a50549345409a8123cbaa0ac55d0b62151aa01c67b012e404a9fcc01d013a014c5a4529da57a0504399830725394b5638c86f50c494afe78b82a2a1db1e6c78bc2d705112b3637b83251599312602b87a90c723cbc9fe92790af61c445004bf19b3624be029842a846f24bc11b40578c5a18cc02b4b15a78a2cd2565d3af0aa10a76385852b250a360c0968bca80af0a741bc90ed00ad0a7602b871b060a09141b1835b053a53dc6e18aca853b015c31c829c80af015c58a9278877b15bc2bd8a3480af015c182824506c62d9c02b863907792b2ea7b82110f7e0d844c387bf060a1c6c1b1824506ae2f24a1585d917190ef614e8fed259653da14ec3050e360d8c1228357251a) (ReplayFast.packedGroup 6 0x203c7d790b908d242d2661c721114e21c44158cc29e0709f40ea8c249c5b1ae4174830700c2161c013837522220ddc4929391033e0e6415d8e2d13e7100ca4389f29c5b1ae4174837700c2193499788a9185e0dd46b281ff124a38b4610cc21166138b617486b91fce4cbc4548b4a998717f46614c219976197456446b985d21ae4a9f8211060a1cbc9c8870b0e3a05847838ce08d7326e46108375066650641749391045a00a435c4c21a6e6086c1749391045a00a41ba86b98d7209748c387568d73086c1749391045a00a4030807b0d72521c1f1845923e20a02174c37505d23082669cf0301710ba617481d305d2334c1088e2d04363e3c7e98221028a03e40ed832707321f9c030827d0e9a14427c7c2e919a608441ba8f8f0e9a0f5410d91869f1f09746694e2d80c24ebc9e5855099a745dc37586f72a7e3dfa174c37505d23086196836114c924fe15f83b885d326e4030893f04220ba46108e2d075a18e438e864d044604fc6178327021607fc3858f031f1e41b437985f31b3650ac2d1906f09c2141c6698f8b22c23ff2669c223185e334c1118c2f210e16fc685508783fe237a837c26308b141b649f8e2d00c2084411082e90c723c0c193870b19c13e3e49f8e2d00c2084411082e9184204a431c8f03064e1c2c2e18ce09e071cbc34b825d14a538b6174871d127e0c9c1ba8d0f849e0d5a610c2e9127e0c9c1ba871d184252f2669c5bf19e90ba617489b98c960182432c57314991ae62f78cd285d324fc10d821105d20084110898710ca095435c847f15751ae617488650e6624fc10d8e2d064e084401082550bde1ae43858221130e1be4386812902ca3e3c09f810b04460dd42b285a30b724aac3e784d524d20fbc4dc8f8b0ee20a8451849b987de26e47e68d3e937326e48c988a71a16421c6664865927e086c10882e900422194143847f1d4e4ee262ac6811a45219649f821b04220ba40108061027e3e3c716822306ea19347818c551f163e540ff8865270e030406494090eae3e22432c10b10c93156174813f127e088c7c78c5499a7199c15e938690cb11d469f8cf5197641b443288711056334a67acccb193e34249bf8d0e99a7334c67a9339149d33d6669933919ea34249ef8cd49f1f18e403049f38a0e48bc25a42e9927e0844111821b044201844c382e91fce30840a28fd30c9a03e462a89f31f17527452f49f39f16545c6818ac914be27cc6754f8b959234dc52f8d2d19d64eec65d4c5583fe315451886d90ee13b2623e8ec89a6732dc6948d3326fe339a6d1c3fb19cd308649f821118410ba649f8221042238b41ba8f8f184205140308223064e4534986906f004e1d1c39b873d021607fc385826322463e2c2f98ab50e1a0ba41f78da308b10ba617491cd241b458c69651cda70228c2891c93f04c608841088c21028a018410d8223103611648f89386a0df45bc2dc85649ffb28c499c87709ec734f4a168d2c98430dd4030812d274e3082716c25d127d334e67c93dd19b9330e2a68cd685d33154174916319a924fe1ba94f7107f299419547bfa2aa467233ed38500fa0114199406186ea0182218c2a30cde5682030c06104c641bc030c06103a619f4030837506c253dc49f8cc30c7e330c32480610cfa242c1ba950f145e1efc182871d0e1638b466194f703fe0d84964853528b606cc2d084311c121a1c41f4cc38cfa53fc33e87bf060a01841ba836102524ea46534b2981aa2bba33ec06103a60dd4030867d0de20cb4195893f8e6e06e412e94168cfb19f40308cef0cfa01841ba92c92666009c29a8b288cfb018433e81cb14ca473233ec67d0c920dd4030867d03963d5c49f8c9b94ca0cb249fc37500c2072c385813f145e10c4704947c8cfb01841ba8c9b065a0cac094813b0cfa09542e18ca70d7304ec38587150df207c44c3467d80c20dd464d832d027604fc094832b0d721c2c65387470e2a0f5471681cf03724f84891893f0a6a516c37c84b50bde19f2653c70b0c9e3f549644c9b80c2072c53246b984ba1ae257bcca719a5279666183f5193521561fb83f915ed1ae61ba806106560e0e5b0833302520cee37586f7163d01861ba83830de20cac10d837500c21d341c186f1065a48bca0b838306ea1bc419d45679cb2366c8814383870653dc38e8375060a018442a81d929ee1c74182870b02c645342958e5922ba2e021c1c06103b20e0c38586b900c20dd44888a271ead0e0e030837503b23d741c1936306590e0e030832f00a20dd40ec8f5d1222088c108898727ca193a197c375241a0cca030c3750fae0dd49d48061060a1efc1b094f707060dd4197874b0f62453c7b1432f865e0184919864e865f0cbc030c38300c21d2c339936d06ea0bc4aad89e52222159c94d49e58ce648e49558ffd0b71159e7d085b880c3159c1c180610dee1bac1858b1f272208b49ea837504be193a2b3c38306ea159c108822113ca0cb44ba8fe7043622e24f2c7190e160c9c4c38bcb024a3dfa2b3c71906ea0ccc19586f714f50e0e1ba856729ee0c1438e89e50e8e0e0c6b694bda29a21524f2c56713ca48cc327832f865e53da4d1d007212e0ce482e456786ea4ea44f28567297a268c32754bda6e64f56111864ea6e70dd4906c32b0dee1bac53d45678ace279428b862d084644022b3c9e506ea4dcc4d1864f0666))) (q (ReplayFast.packedGroup 6 0x27f46fe8f57141e07fca168d3c969716c49b74a0f985e0ccc195810b05f2391c7f3450b9a72521c2f481350422237a092c0711a721c2c285822306660cac09286f70de21bac37a8309141d142e32e89110a1634b429fd3c517d5142e038865d1596142c29f85f71e0619344c8c1ff0d8f1bfc45e942d22c621cc4c88c5e8bef27f437f88bd10e634f46759491197514fe285807115961b1c32685f703fe14fa57bcaf7045914fe37f88bd10e6458c4f993390d9a1b5465693ab0a7e3c122fbc6c70c9a01c428586ff1a722b2c199832b02160be46e188bd10e646645a58fbb0bee14fe29f83fb211a503465693c5178942366578cad0e262f1a7ddc64d21192d2e5a58ceb27ba340a363c65d1222193c285c07115960ba428586370c721bfc4fe88bd233221cc6fe8f57208a3eec37f83330656042c17c85f71fcd142e31c8071159618dc7ab850b0d8d370e37b830b2245142e0ff8dc3211a15bc28591628d8f0ba431b8f5700e22b2c37f8d3906660cac08581250dee448c45e91990d8e42342b7850b0a961494681508d97aa4f1467550719bfa15bc782d3c517a91b1e2118f5707661b1c6fe90452189370e6e1904522c5197632e92cb1e01271e385832b0dee271a723c3f90bed34e6110938e938f1bac79241358e5e0ccc19581350dee1bac37a8e468cbb19744e3807099b71bfc45e887322c64ce478249c78e2a336c69c82110442271a69cc3330656049409a83090055336e0148027003a14d4140912319b51aae23f853907d9197669c82e90cba07fc1118c2f0d5627f46fe8f63117a21cc9df8d3c8d571aac038914b0cb93d8e60c8be906064402355c65d1a721aac11181ff1ec618e46178d2d117a21cc8b1933919593ece9e28ad09ec71aac58ac63916852bde013847f19e62e4a355c65d044607fc69c8f57162a1aac57b4b2f972e271a57bcc2f1a7a22f4696887320e233aa355c6ab0cba0884108807115ee521c7d988d295ef2c541748dfd1a721aac32e83b315ed2c5635586331a722cba57bc22308461cbc7ab870b1c12098c7a546ab8cba088c0ff86ab1ec60ba43558dfd0cba088c7ab8d39076601c48a5842313cb145c46190d32186411484646ab85d219741118f5703fe34e41d9807113fa1aac8a5851708462c5486290d31b862bdc27589e4a2970884108948711be3ece2f789c691bf19b4a3786668d57558459988de8cbb1aac325865d1e030cac18482868cbb1aac038832b0dee0ccc09a8125224601ec19583090dd61bdc17486390cba1572355c32b05f20ccc08582e91a721aac31f8c2f1eae3ecc6fe8fe722022ccc7804ca987ea0fe4654504587ee0fe46494fb38c662cbe8aa8b1527551aae19583090dea1bac17c86f10dee01c41998135024a042c69c870b22961aac507ce49050d1aae1748dfd185e3d5c3558fe7117a21cc69e94411a591aae1748f57185e37f41d98e470846145c0548d2d1186467c82290d31f66430c44a8a0f051a1aac597514b8e1627f47238e491eae2c543635123972611fc1165101a73e306287ad0f518e13926083866b13524c4a723c70b290e19b498946c78dfa467c4538dc30e421b1c66b4dc3a5ee4f3464a4d3980e22b2e09c8d388677392460e407185d20cec0388d650442370a038c0710c9a326c038864b0676391c565930d1686297a723c33b1c8e088c0ff82e907662b2c986910104c640068009098a20355846fe86d91839391e038833b1c8e01d4483833305d237649868b63228655ea843d2b914612b2e532914c8cbb16e48b880c90cb9157e4988aca867701c419d82110a562b2a19dc32b06121bdc56580718abe19f403890870abe098c19594270675421e1318e46a0db3c2484d4dc3860e421c8884d0d9b8605922afcd0d1222157c18391111aca0884174906d210f051407c918ea0db157c18393331a1a0ba4385906d0e92217c5b192a2a0db157c6b282232622193a7feceab1145326e53293328e5b1d14396455f9936157c111832b0dee1bac7bf455f8abe4b746868f2d12220ba48808f5d1c9a15927f3d39f1815373e3978dce9e0f37f47e4909a9e071d147bb455f8abe34e6a58832c8abf3434174870b025a3c1c2a88f03249a227469c83b312224c442af8f570c9e2a6c4fe8dfd1fa717247c7d0d31e9a110c8654f078dee4f1a781c40928a934e6a63914a9a5f096496a4d0d85d20782667d4a91e993296385867d28d20394060843098431c547bf4a43860e22e44ba4a1b976e42624f9c6ff24e9246679789189373293c50d8a429303322c63c8c7f274a2f0a469c669194a199a451c19f231d1ae67a6843f2195197617b957a865f4efc99c8d2e85d30ba40ec832e88d3228c65443779a7250b4694432f85d20cbc1bad53f049e1eaa197c2e913720184326932f0c8a0dd419781ff0c723d8c8aa93ab1c5a30bc45b875f110221d41bb8ccf21d2349a1bbd42d19ca4ce4686437585d24e44385872f0d720c1c2c380290bde338435c82e91e061ae4174830700c2161c9c8837522223f9c2348d6503fe009c4548377124a4cbc0cf8399057627cc3268c2f184219346178b7f2a0e2604469856b0cba3252469cd0b199a234c6504e2d99d215ac68c446980c20dd435c8d6505d2161c2f78377124a19449c8807b02ce10e4716858508fe49a420180a904ba114477d94770eda) (q (ReplayFast.packedGroup 6 0xa9c7328b03103e00148f78d0d1cd608d22e4d5610b9237f2114c45909ae08a20afc2e900e244fc1d98587017228bc28b815f0bfa098c33e832b01820c2414045fd85d20ecc38586871f1e108c8be93e30bfe1094a0983e51bfa088c4fe832b0dd639222c3c0712592009c00e858719de04c42fe86490c6e1a5c23f865f834a28fa2fec0710b0e2d8496483e309b619746bc864b045117268aa88be8b0f326c385865f09b601c49648a650b920cac11183e30b0e1c642fe86b10cbb41bc7ab863584c61a1a2fec69708fe343495585648b930074014945b1ae21cbc243458787d20f8c11687150e5e1cc46584229a3e218e434f4125824a1ac428b415f8766286a092d4230d0d01c6114812500e2161c013830705d23ff40af44cb99d24084672417d82fa11042268f6082fb3da422290ea82bf0ba40388d39024a24942c3815f222200a44c38229004e0c1c451859b1c322a4c726817d254508a60af812500e2161c013830705d211cc451415f80e2057c114864d024a35940ff9111233634e44548c2f00f6161c0138029060e1ccc174870b130e2f2c32588a31d5626a423f845913fa3f2427093d106ed11ae01394b70aca49a41af918e845301c40af846b0c920494454919b084635940ff870b0c66098c1148687153627f43638c7688d7057c488846a8487319463c9161048511ae0928071115248f4327415f82be19240af864b024a01c491e88a92336108c1748d6504c626048db8b3324ed08a63998e0882bf01c4092822902bd090e12185fc845319346b288a90b0e098c28b919b084635940ff83070e661c2c34382290ba608b2121d33907f63142116c7150c6908a64f98c7882bf04940388587124a0ba40af91f1254617bc28b84510d56090a0afc2e900e204944928587115208b43278d6504c6090c2c2843904ba00a41838d61233634e40549111021607fc1eb80270e66059c385906f231e0fbc1f18d9b0e1a08a432e854d0b923f240af865126861a9c2ad877f099611ac414925d253210bca3b88148cbb15342e4955f2a0e27ec696415f95ca2f1c5f08be902be29da2e4d1631a5115369e2930888d32dfc1508d0a82bf021c274815e8453330c77d8d3328ee1db490882292956133c21742299a6633d4114854d108221d43b385fd08d108a666e8cd504521882121c027060e228a116c071247a0492114cccb19ce13a4649413588462462092c0711a72049499986f70dd61bd409a863f0c5a19e4a3c822d07c608a43dd89928453086c99983090dd61bc437b8f17045104d6038812504363fd4999830905d20ecc69c81350c921934781865d165e26444e38697048641b417493332832090c37586f70766276c36e86eb0dee17224edc17f0dd61bdc2ae91311f1d17262ae91310b91271e31b8134932301c469c81250cba19ec1169333026a1bac32486f50dee521c4b386370f7727947c4465d824a086c09a93330c9a0c24a0c865d1eee1cf414480c101922bfc5dc465d80e234e4092821b0cde4ccc37a8ff5026a08b431b8d6108461974333847b0f763b5413482a28f773ad4136465d8dea1bdc33183ec848755848de8bb72762307209ac12526661bc40388d390e1604d43dd8897045a090c327807b0a06100c22c4243824a086c999865d061254dc6978243051119760388d39024a04d499986f10f7608b438588970cba193c038812504361eec69c822d12ce500c5fc47bb826a04949998309043601c43dd82e717ce19d415182730c663b54abd47bb824a086c14582e9076601c40b38319132210e403d89c713fa37f431c87ba938f01c409a899100f6049499983090dea1bac37886f71a721c2c337822d15ee271c4ed83e3291e199c4f2c4dd0ab9276e22c913b0ab9271e31c8991824a5064085807104363fd417483b308463d5c16d89910c9e4ccc18486eb0de21bdca0c821b0e163c5c4ed89c70861276e0bf824293230ba4038812504363fd4a0c93330c9e19bc0858f5705b6108c1d989910546271e76a8b951e95264637a86eb13b60b945fc4135824a5064038821b26661bac37b813513220b9c4e391d30dba09b24e3c21b05ce34e499983092832521c1398f53049205fc1364991824a04d499986f105d21d3c471465d88061bd437b948707d90b6eab08dfd237a41c41fc854d1082210c43a88af24821c8209ac071024a086c7fa933306120a2c17483b31a72059c18c813513fa0b6c6fe865d087201ec4c887bb9f921a5c8248f51006601b43b787bb1c023584834499180e20ba41d9812504363fd409a89fd26660c2469c82db1bfa18e432ec42313ca3d5a285d0451952335209ac125043619bc09a82e7054618cc12fced526e904d6092866f26661bc4174874f2769049609286490c7e049432e82e9076601c469c870b04be225c28481350ce608b439880b913fa11b48028dfd25522f5a12fc2e900e22b2c092850b0c963d5c2118c2f07662f144fe825f1bfa26448228ea3138d2f1632e812511331c2c54d450b8c66049212fc9fd1bfa3d8a092c0711a720494285822304be08b2285c0710cba049409a8acb0a16244444c4a0fa85a458c4f98c8507f2175466c489985d227f46178fc9166234fc44c8c4e826b34e4a438135045a08442f788de8a1718dc1748071024a142c4fe8acb185e37f431c8f63159630bc45e919910e6) (ReplayFast.packedGroup 6 0xfb6a44857119ce18346194071800a09841bc8071053b29941984071800a04d41bc837b05d20c9403883ed07663e9c4fe8dfd17ae0a721f6c2e9000a0dec1bc813504c20c940388141284e100a038c38307da0ecc7ab807104510fb61928dd9231e2de42d88564826b00141bd864f000a09ac002837b05d21d3c1bc870b04ce098412b813507da11a48c6874f0e160fb423492ad257a241c6e7874f255a0e0c7ab82830182032428f868688d328bc6aa874f0e160ecc7ab81e1034e4ed46e789fd1bfa419c84190471e9a1ef47da84af0962333a1f6d29d0e9e2b34198852b07661c2c192812d0282373c4fe8dfd17ae2f2a09ac00506f60de428b83ed145e108c09a93fd1186142c86f43ed87da0012201c7331d6d0fb638c869887074b747964327809201f2185c1410abd0b6e4fe8c27189e43ec5fb424382822a1a114c24304521ae2121d0c11e8e11148624229889610f47a44071945a46f403882da84331afc25c40718226282a002c071000a0864114870b153625243b442298432192c1748071000a1c2c10c8a9b13fa24446fe83b3039a1d241148673112e142498080b917ae4b242369469200908a61748005122208a41118f5700e21c2c10c8a9b13fa37f489f83b30846142c8484229800a086419586f10e162a6c4a68f008433086403882e9060e2a748884219800a244410c82290d2e0ba44fe83b31e0d08a6002891100e24b24174807104520cb409f812902160cac110822304224cd439780050e1614d42f786f90e1a0c2c19384390782090c1c1906f07c601c4002822906564cd4196812907060ba41d9825d04c6093c0b281b903664004500877f2046402c732881d25ca45a43bb8dd728ee3c421c1cf5d1235090e6fe91bd141615cc121432780e208a41958221065a04a43978223194d0c2e2d886a6845301c4964801d0dd61bdc002822907060c9c10d830b1486197a1e0c4030cda11d428184b284871c8425488a6843301c438582190e660c1c6b29111259208840948fd4843301c410c832d02520cac11082110c5a001448882e90c72098c1d9870b292a329c4fe8dfd17ad08a62d8855c8433001403881cd14c9057e0cc853908fe1682098c0c9076d049629a930e800b00141838071266a44441748dd91e9e15948b881e4800b01c400292c880eb34b49c98d36800b00140388029024a0ba403a8287003a009c014896702be11fc09841258c660492098c281018202941e04005800a01c4014807512ce22e410d90ec800b0ba400289fd00ea0ecc098864d0c723c1a098c00500ea01c412182190c864744002807100ea090c10c86430a2e04c4a808333065607fc131868704510cce37b943284330ba44fe83b31bfa193c7e48219116a28bc86b42438c6e17ac234862d084611ec1278ba8826304c4326851700ea04c431b864300e20f8ca8083e908b6001417483b306660fb41218f4a87db0ecc7848c6518f21f3486383fb18a50cce03882e9176e1a1c121c263066508a65078c7882630f8c1f5807100ea0014098864505d254044fe8dfd185e17dc7b1413185d227f46fe83b30a2e11a47e490cf21aa431c21d8c70800b01d42f782430cce1cf497c80750bde090c333866f120200a48bd807113260a04060801d014a161c1748027078214e41f6932908722f241f7858523e2115413681ff000a458c7d9920c800b07fc1eb8005026208a22c3c64f08f700740138bc8848711ec31b83e301da0fa4397802900e21934121826306562d84375867d194a030414042438a2e01c4a80868718ba0ccc0ff824286670ccc5b08c20895320acab091bd21fe4f7464c447b80e20f8c23d84a90cba2d82254c075095211ec1f180ed0c9e41bc41f447b88f65052254c3e30bde18e4234c5171eae1c6431282590d0d049610d8cef0c96272a076c223020d01d617483b300ea049405c80ed0ce611a2076c12500ea01c425480ed0c6e1a5a076c6430b0e4f8c5e880ed0c9a10a2076c029004e0f9c20188df04364854076879a8b0f506c45c92c889530ba41d98125017201d4385874f11c6373c88b412580ea0494324807100ea049438584a9266a1bc41e244a980e20ba403a92c908ea27f41f195011bfa04943258673076628bc75984698d5e4ed2092c07105d24b2423a89fd08e6009c34b934708d218dc17483b31bfa1d3c09293b488d312a41e0d1971b7104963788bd704c60caa03ac0750c9201d432681248613305c61d839d17c5049603a864300e204948d58422824b01d431b82e90766161c05c812500e108b606080c30d3d0496385812506560cb41108129061208b496443098b861a5a092c6f70dea049203ac2e90b0e01d41d980b90e160f1203ac07100ea34e42c388b5266a1bdc9018cef05d21bd43758b6103fe04c433f825d04c615740e484dd25564b24052851d0b0a0fb41f78423087218e41148309241a38b4aaf83c12a0d0c266fe91bd22aa4fd4234422987663bec2e48ef11e2a432c6be90d0824b0fb49644075993601c4092807482bf17bc4694125a27e192c31f8423024a3d5a03ac58700e2057c114807508aa098c19586f70dea0c241f692ae8453057c32282e900e244fc31c84390b0e08a41f7881b27c610ac1f2845107ae20fc0ff825d049e001458f870d1f16421c3b8400583fe0ecc2e490cb21a2434c7a6908320ce)))) (q (q (ReplayFast.packedGroup 6 0x1c407682db0c960c14174870b236a4b747758383064a0c2c5a4804b02890de6a2d8e7a86eb1b041364153867601c4182805701da1c7c174870b06ea543c38e852b02720e2c1bc91b5025a0e840a9851b1cb20f8c6cd942b0e721cdc05c913105690e86325805687171c749b48e590c9652842b3837da51a02e21bcc1390c961bf49d5870f195e295463f92531a210dd6038833b060607fc02b81830c964ff4363935a86770c0c03880ed06670a0c11082110e5e0c14385871d19c20d6c2f781630fa90a0e127830280ef01dc065405780e20c1402b828300e2015c076953f236a0844096871d060a1c2c72c8a4919a62e02121c12d02821c2c0158d9b048504e609c91b480af01c418280ed0e160ccc38d824500ae1cbc2f48cb90d92146a199d3fd05b60c4a192cb970be62312189d44926950c2e00c8163254e27ac1da4303aa7e01c216dc37500e10a0e02b872f0bd2382a114c3e70be5088e71f864e84371b344f9420989ba3e220c1c2e906ca1eac0bec241076905c65f2927882bf0f647b3410fa4f21c3c388862681db0d8c038c0710c7e0ba4002810f01da0dec6fe956100e218cc10440ed82be01c4076874905d2043c1d9800506f634b40b8891f0ce60b6c69e8cbb0fe6221c8a293d908b63aac68141718306316a0afc07101da22644fe40ed85d200141bd810f01da27f46fe815f05d200141bd80ed13fa313a0afc15f184d054e51794c724dd03b6038864b05d2043c1d9800506f20dec0a98dfd00e219a40768f570e5e1c2c69b8171145e477c357825704d638240be8f2b0c2643242268f4882e30ba4087800506f63d5c0a98dfd0e5e05c2104d15525c5054e174810f000a0dec7ab80ed06f2054c1048df30aea15ec1f78a448413043c07682e90e5e0cec0b8c2e9021e0ecc03880050e1609ac7048f8e82a7088c60d410f80e2192c002837b02a609e417489fd02e23d3c10d807105ce1e6c3858733129a0c1c087880082e3054c10d92bd00e219d417382a3009609e4076817111f6028ca32897282a700141d08153060e0ba454e415381da00141bc82e902a6082418393310192100c26d84dd23b200941998906844731b42bd89b8842b14ac0329033250908260a980710e161abc42f415385d200141bc830700e2192c31f826102a605c447d820916c6463c88385511c0e0a0a104c8fb257a0c1c96e89070806287c2428eaa82e30014174837903c1054e3858a9b0cd20c1c23594b70cce15944b6918e81db18cc038c00506f603b44fe8d3f05d200141bd80ed13fa01c46fe81531f92309c69e8bf71a6e0c0c2ee8cb280e301c43228209000a0de41bd80ed13fa297c69e8bf700e2088c95e810b02a6322c7e48d370bba1c4c32a88851116220c3d1887d101a225430b8615077e186c19c844102e1082617480ed13fa00141bd8c4e82a718b403840ed85d203b4002837b02a637f46138c4f02bf2fdc18187eb071503b6002837b01da34fc0a9cbcd00e103b603880ed04464af402982e904fe09e41f786450c5a00141bd837902a608244d4802b081a0f9467592dd1576057a104c3ef025a03f407c917d19d6545c0afcb372291054e0299155233a22b44588767101a054c0af89a90056264c205867f299e2bd4a078b0082bf0c1c07c839907360efa0a9c05307de30ac509857b041200ac206840b25ba057c0a94209825a4d5461a4071842a27f4002837b1a7e0ba4002837b00e208a410a830b051627f47e48439063234f469b8d2d17ee1774a728cbd0e262214441887310fa225499c86150c2e186c02083d903d208243dc921107450c2e4fe8d3f07821bfc4fe8d3d1a6e2cc462793ad198d0a761898c46842b01c4174800506f60c941f6837d042a34fc6fe8d2d053a2cc210ac21504ee0c2a1f6c32505d200141bd8c2f06fa309c6278bf70e6a1fdc87d437d84522d0a192c071060e09e41f683250d96482c2028417042225e2192c229000a0dec23a8d3719d634b42ea89f306fa0ba4002837b04f20fb423a8d2d185e01c4385810b04fe008423483251ee111d61149155000a0dec617872288db28ac51c8877149911ae87e918e87db0c1c1148071000a0de41bd82e904c24af46ec83ed04fe40cc11b846a88d322f4439919919760fec76c940487db30bc5a189dd16610f064fe8d2c8667489c451432587821d3a14ecb0d189d08de2029032845318e4038c00506f601c43274135a50a108a038c00504d601c4114821b000a04d41bc82670f364c442114229826a01c4002837904c20a743858325027e04ec0948f2d07c63a547ea413585d200141bd8135043608a495e8f57076601c4198828b0d96182c18c826704ae1e6c19989fd046d0cce10d800504ce095c33782a3013225d496a845d066508a603882e9000a04d411489fd04360a2c365860b06f60c6413382570f360fb41d98f57046f37f42858f472082419483f8e0103d20a9c11b43ed800a01c409a813b064a1c2c3998bbd04ea3f62114c13b064a1c2c13b9494826b0fb4174813513fa00141bd8261257a0ecc1148f5687db01c4002832505d204d44fe837b0d960de4133825708d213846458a5f153a0ecc6fe83ed0652069c823908320ce3d343de81b91f6911a619289fd153a0ecc7ab8dfd1e9504d60388135000a095c2f48b8d0d2a1a4c4a042299bfa08a2201c0c90505) (q (ReplayFast.packedGroup 6 0x3b02094c0270252202210dc21b24f1106666b8a5126b62e7a20bcab91746335c92293451a1607649ad44078e9623ba1bcc8a7233a553c7f4437587f60fdc63243658e96217a197c62d030719140c1855f06ca1c7c31f874f06f20dd419784070cf204649bb90110c3202e2203cbcd06ca157c0c1837906ea0cbc31f86971cb214ac38e840d0a363b4c05c8a53196a39fa197c32f04a90dd61ba837983062dcc9fe432f865e1084206827512f1060e5e6855f03060de41b28e59250a360c82794a1025610341be937086f34ff42f5831283071cbc5e683790abe18fc2f58107179a00140c1840704ee105c5c48958882f1cbc87c810722fa4b842e68432880f178c335870717124b840e89263082e101c20c89a11b71105ea09904f082d060e9fe863f0bd60d9413c8645167e28340c182c9190110ce2f1872f209e50ac6dc86f7086517ae0e6855e892f503c24b867f2905157e2af8bcd000a17267ce83bc86f3041c2f183788b0f37e4a4745678f12273a219c7070866013c670455f800a49e43878abd174e4fcc66f454b932a337a257c30d247d11ee37992930aa90d96322847b05c611ec25781d306ca09548c4451b8a5625f4285c421081a4dc2258c1d9166511ee23d84af096219e415181b9250912c61b28bcd1cb21c749428421081a04ac4b48aa926e244a439c90111d2912be23d8bcd000a0ef423d84a99f3a2f3223dd3fd0e3e2ccc9fe81d915b511d600c813d1b7111ae55a925a8807137436243bda50a360c295897d02850e2e1d4924886f70da41364365979a178c1b2872f020e0de62068421269d0d961b28bcd0e3e19149fe8a2f02c2551c2b285330b2a4aac4c94377839628ba1bac5e3020e10845e6840d12d2100a1b2c66b0e5e1c1c89a436385c6072c647433ba34e44744f6433385c6294a197c43325265072195c56b19410c2e1398c24860f10d481a40e581ca0a8a181c2e90aea4f1456b42e9a78a2b7a14ec1db0d21093653c89b484873fa493c422398e6139c65042219122394210ac1e9041602da108c56b10c9064e38e86f90ac60d0c05c4183a5060ef42b98c6082fb235c2b986cd122d04e66498087161104b6397861e824b366c076410f9806117c60840a9a03a02a2076d15d1d05037e02680de80e3043c9fe4057810e325a002c071000a0c1438582e90e320d8c12283571f7e4a3436481630a350016385805706f6244409692c9000a1ccc183812517b603b2002c05706f604b4174800512224b2400e802923561c5432486430e1601c41828f79288e193439e8737049e0de46708357290232d48a3412d80ae0dec09c8d6522220844110898700e2551c1818071060a060c09680570e2a0dec0be412d80ae0dec002852b025a019428d418380e22acc02b413b90864f7202bc00500ae1c2c09d8733060e01c43d492332a7e08441108ce1030635642e181ad1a59060e09d80712a7e0884108870b060e1ccc6708363236a1c7491987a9000a0cec8c085f328162e0412d87410ce6060c12792548307088c96e41538d024f0209dc00505d21c2c09c815300e20d8c182890b28f648cca9f871d027604a410881830ce6064c8dd864b046e52e46708b8128b60de4a4084b909f62f7a0c9c0050ce654fc182836305d2316c28487490615060e174805702a60cec038953f03fe1ea49198c2f053a22f41bb8873065e348458e8d250592064a0a9d13f027301c409c8303030601c41b1871d02f904e6038953f0422085400240ed8bde0952002c13901da0cec00292332a7e07fc0a98649122219348e885170c6a3214a168c78846f0934195807c82a703b400281392a7e07fca3d810b2466364c02b8374827303b409c83071aca44449998211044208dc67980050666226c0a981390e6603b4002871d060e3594108824322210cce09c80ed000a0ccc6b242839e422c5a11bc0ed0272444418393331aca084450f8333000905f61278236827303b409c8005060a0ba45b3817d06c904e607680050e3a04e41418237800a0c148a6835a827303b409c8e59000a46d411b82112a7d04e629580ed000a0c1409c86431ada1cdcaa18e0b2a56396209cc46b01da001409c82e9060a1c2c919864f07160782235c0ed000a1c74182870b0e5e48cc2b343838a16201a1bacc2f0ebe21d46968375070511a637f8dc6882f0a04064948e88071cbc70543ed847e090414043a19b4632da1c1c89f0ebe210c43a85fb0da617542a58cdc86eb4ce49db43259612324c0438aa285b733542b68d08853b312c61f829d1885015e02b87a900e10a56015898701ee1582119ca251429015e02b923300e10506019829480af015c31980710e3a03b40a091111aca0c1419d889b01f2084438587330ed22e0472c833b00e2050407691111aca0c1444d82210422261c0a9d5471f9d0506038805701da054c16d92fb2a1e38fc38e8673060a1c2c8da8141025a0c94073823306ea102425c953f28b61b04127924306ad0dd601587d5047e0dd2192d1b5025a0504a87871d060a0ba4192840912ee54fc050824f065732d41ab4325860a146a16dc0ed00ae01c40a982db0e3a19cc18282e90e9214241958c5b061724b48e38d0e85b701c438e805702a619cc18280ed0e3e1c2c16d890b28f604a4195851b0c960c2c9da86bd06f10c2e13194b885b7015c0a986730676) (ReplayFast.packedGroup 6 0xfec67546a786ea4cda34cd0f51a2e50846434695a9be458c9c98bab040a2c82347c6ff0d1e4e4c591468f8dfe0bcc9c98ba48b7f08142df467d80a208ba123c16127ca320c12386e88b7f1bfc2df4537861e344a19ecec70679105e3978416821314dc084465f8a6a00aa099c72f026511d604c84748cbb49248e983568c6b09a4131879a8c371bdcaa14615a2fe2a1a2d7d1c527a616ba09bc931026d15e602484288677026c47a4243867627f4336872f049a090c2bc824d04864ff419d832b13fa185430d85031e5e28342b7857b13ee09e44308a028c375144238854c8c2b0cec306c1cd049917ee04d87f08487001412145798e12019489e94d304ee25e22a6c2731281025633684b70cce025400b42098412199a19dc0050bf60934195833b13fa4ff42a685791e5e15ec2ba8a1104f227e44308a048af347142d7813d04ee24c219dcdb30af217ec1268e3f250a3cbc72c810b0af615d41f7833b1ba2277a2bcc5790bf709348d3854d27f911b630f86f308d90cae002832a842308446ba45bf917a510c4f9439f8cda032423881fd06f319b423884d709650cae126832b06f216fc2fd81d3073d17ee04f874b05d640d43d8921723d10e7e126832b06f21c242df867b013e18344538871039e186c1f7839f0e5e373c73b879b04e607fc06585fb285211c42e984d70ccd0e7e438943f049a0cac1bc87090b7e19ec04f8d350c2a06ec0c3839f1cee24843cd46158216185230dc24d06560de42df941b1e62134c71f944a8c2b19ec04f8bab246240b22dfc379250a0cac12681d30c1a229c438861507de50fc1bc841d025606cc2a785bf0b86545c30d8edc8c2b39641bcc5f5049a0cac30a83790c6a072c33d809f1fe607fc30688a710e24efc5d5902d021634d40dd81870cba53b448e83ef27011836393919d0e22183232ec8710fde4efc5d5902d23ba281c6044635839e19ec04f8ff304e6032c238941b28a213dc52c896727d5189e31492e1169116fe2df8baa8c47115ca34461f88ee2aea2bccdb30e3e5264aa7857393d215cc2bc8b7a8c3719b42dc92ab10dd11b639784771196243c0cc886c86f309340e586150e3e36cc1bc9498886710cc767432b8c2a36cc30d846d0655186e12681cb262239641f782a117b911b612681cb08da15e44818ccc8c3343f40b28315073118560e9824c8c1b2f8c98485751c7e2f0a19fc33f119d17de38f92e30e224ff40388639166916661f783028487166412145bfaa9e2caa2ccd3c52a9e2b9a29fc37f00f60b8c31c93748833265c350868f03b62d3a183ce072a250a56002830711b60cbc14a8ba2860f0cbc14a8ab919ae4fcc5d14295800a0a541838ecd16ed0c1e002829506060c1c5bb89b502363252183ca67152226d42a293fc852b001414a83070499105e2f48b1a860f0c0c4da83ef0216155c085830306ea4ef44eb42958dfa467c18188a707ee278c31c8b68849b0c0c1f78e59049a0a52181c6fd17d9093693c871104990a560028fe925c5088e2ba92f682fb17542cc40b582fa0cbc05a82951a162ae4111857914a20cbc7ce853e84470cbc0028ba31956342c37e8c1514a2088c69584e9278a2fac84285be844724249d540b5a7fa05f405a8223194215d431c8c58844702d431c8419060605f49fe8295000a1bf420b83071a3231cc11183f729be34547c6947e882f4f9c20b85791445106605a863902fa4ff405a8419052a00142fb860d060f15d4183460d963231cc10292708bef443c5cd4419800a4f9c20b85790c72288a05ac41906060cbc38f85f70c9e01ec1bf80b505c60dfc9ba40b5a77a2cb405a45f78bee106414a86fd278a18347ce8bee8c1b22f44399339040a3e7457345f7852a001437e8ba7160e4e4a2ccc20513e510660be93fd000a105c2bc944914a9105e5588b9b12562932183cf9d1e5d0c0e183817d27fa105c20c85790aea192c18182050c66336a20cd54f1631105e0028b9b0aea2b1a183d035052a0c1c596855686070a540be83031f3a276214ac29502fa0cbc5e78416816b0b8c1368ff3016a1d5c1ca8a6c882f105c14a832f15724d1466b4417852a00141978ba2852b05f420b82950e3e2ccc31c862316fd0cae1958c94882f0a540be8a99082e18e446e8aa6882f0dd49aa92f718c90a56002817d05290c4e31c8598852b2e6c5c2887716ed05f60ec817d0bee0da4a7b832f082e0a5492b417d82fa17dc1b494f706260a5638e8e591b064a142028143004a03dc14a89eb0b6a438a189c17d0bee53dc197925682fb05f42fb836929ee051c31c89d706263f8a0bec4190bee0da4a7b832f0e3e05f41b4874d05c6459c0ed83a90c1a218c136460d9daa01f4a3f801b249105f630a817c883307642fb94f7065e10643259256883317dc1b494f7065e051c30689d10c96108c7ee841916b518362fb861906d253dc306864b0c29186617883690e9a19d48b381db26fa0ea44a992490d2214044cb4615865e108c0a389d715b63f447ee9319040a2154576460d8bee53dc0becb8516ee29d40be89f48bef07642fb45fda85e29d22fbcb4326220764002832f0bee27444da8b7d13de15cc71145f78bee00144eb89b48bef00144fa8b8512062dda032c52f00c917ce39793128bd700146f5455f8e5e2342081c03d0205008e025802286f353a41bc4433887e))) (q (ReplayFast.packedGroup 6 0xfa43998510817f0014208809f0cf21c1c05f84f9227a486c7e340bf843e02fc012809f0cf231f436392bf12c2065491a918e817f027c33c84b7082231f405f846f1e62106c8b28627003e06ea05fc1d10cf21c1c80293010b9a279c05f82171771104631f86c714e2104404f87070c8600143a792ad22164ddc88691c924ce1e84aa280270a2351ac6dc4411a8a203aca28941b0822147a27bc0650732186c4af44df88b6223a094c22723860a6409444198e06468a049c73d0126404a1dec67b0a0e17ec90a4359a50a2e3c72c42258e064f0436a91a4842714ac35f92b083fb1c1c30487390df106de6fe82432ac1060e76a81cd28d104ee2cb9508825b0f6c2498de5016b1de404540798e1e2e649504077803654d2039c48100ed015e01680572412076402b83ad06d200b40e983bd00f219140398213270e04ea03cc71d03b601e42f482450d9101e61b4874d00ae0eb403c81db01962444288864e80f3015c1d6836900f210640ed912480f300b402b83ad0e9a076c0fe405786d21d348b381d90d2201e400281d3077a051c38e8911005a0f54240847109b623e49c4829513aa015c7e8864517622cc41028d2c80af00141b489110e9a459c02b864e80f31c741b4874d22ce00b403c86f70dc61bd418785f322f61d5a03cc3690e9a459c38e802d12020d5a016c369074e00b40e9871d1d564332016c0b5005a19b453683a71fda2bac13e836d039e06d406584b70e5a13dc4c9864e805b29b405a8079034e0e9c1b48fed15d609f413c83a906da06cc0da89bb005a0eec0db8253049e29bc12c812d212e060c7d6412d8d321e1c21c812d1f323eac7d480031dea00f46be412d844a0a3401c812c844b40e481b8de31fa100b613e80b506d226ec03c8aeb074e3fb41d4802d036f1cb489982530eae5204333402d86d202d44dd8a6d036a069c1d483bb005a425c7d6824f04a6060e81d954920f500b63978005061a02d40e5827906da0ea413f8aeb1fda0da41d38a6d032a06cc0da89bb04fa073c06592a7036e241470580170cb6069c1dd942b049e1b840c18e7719c200b411290991f5e1ba483e42258ae628c4aa79498836f137c0d385590aa6093c12983bb0eae29bc33385c3005a0964513812d036e426c81f95491f6106de77486a50fb6089492e90b51cca42b2096cf3320ee35f483c40b5861a2bac1d383691fda0ea440a87570cca04b405a83590cce093c0db412d87520c345758fed025a0d661168ad903bd04b61b6830d06d20ea440a8757000a0f5439d83a714da061c4c98667201a1bcc373889f06b204b43da95430ffd19961d383691fda2bac13e8279103e199c33287a7096e037440d481f8e5a08b440dc66d2861205618683a915b24c9a406c71b15a51ffe56493cf1761199637986e70b3643321d3c81514da0c34406874d12da2bac22e866506d209f41d4836d07121cbc32887ff039628f47058211066a42fc7e690bd074e42623ffc3690ffd2056186836907524a9c406873b0cca0c3453688c528d920361b483a907aa1ffe12989ba874f0ac426887ff074d20260e780ca84bf18b477182e3043e0d8c12f48078dfa200639a8cd124f1195e1b886568fe7396456d422ba33a1c3c63f42178456085c015421184223e2a3f8c9a102c9041637c915d020a2dba3f7c05f0106131c92f47eb854e423a209cf3d1e86162478e404d8ce6141431e87d50826013425d43fda0aa3cdc8498fa507fa426a3eac1f1000a08ba30fc409083a25e204ac7310cda11dc30f890f0dc21bcc89d80948f77175c88488ff10a11ee634093c88f1708143c547ab876602e23d4c74d13811e8e38190428f1700145a0477f897e123c4594771845a07921bacc7906ea31623b4c01928e91cb626b869e8dd345cc45d46c785c6087c3cd46c3804a00641174695a0b2133483045ff8dfe1a521c7c94505450426383840b083e17fc4b4802b19c24814084438b8de60e3c498418b8f16519a039c38b043e191433c82e31dc602740c58f730cee09b429b8aa900e5062e771809d0e0e1c7411f82410d86062c1448aa9061a231486646c38e0e1cbc2f1944f0d863faa33bc71d0dd10fb626b8f88871719e43a682e31dc6459c0ed937d2646513c1c5418b86b20a22084c311021104ee3b4810680e719dc039802b0816098c30440a98e2e1cb202bc63f0e0e074c488871d0c5a17240ec8b4713aa051c1f68057061a526c3b890cc80af2b248278057000622ac0548fc90d2e062c09d8fca80af04e4363852500ae2c3a363c77f010e315c3638a288eff278457986c78ae247ca1f6c1d30c5a17240ec814712222754383874d0cee084c7e486971bc21d020c5cfc919fa4f0c67c413b83162ffc5048c0b113e15c409d42138e0e19dc73381d317121b1c1f688b90efe084c187848104da39741ae4789a36212da3bfc8b90056084c20f81068ee3178c4624769a8260a02391d1b112ed1c86205841f12d11c6e584811b14c51c361028a948c2b1bdc18783112a86154c30a81428433086428b469195d619a4178874d03b61a440fe86c50482172c5ac46e986224dea1b6c30d07520db20fec66901961a449c581fc8dbb1b2c30a46d3827a4b5c2aa46cb827a483a364cbf90c490ef600283bc8d8f19b4061847109f250c21dec1d307791afe0b1898c8d7349245b246ab9976) (q (ReplayFast.packedGroup 6 0x59c0c4905701de3f5c2ab820320be151482c843d18c9080e044845720b903be0d3808920ba03fc2e5906120be059c0c4905701ce06cc2818005203e41640e094dd1cb22064a908629243203bcaa0912b0406064207fc08920ba059c07f8fd708ae039a0b5c147028603f42a840ff811241740b381890216417c0b58ff722a2155c8d0905702be3e6c0dd80ff21fa26ec8d98db9145e16142998439285641644b68fc520b514ee704851682bf057c0dc8fd7011241740b3905f02de188c794415f811241740b380cd02be3ca40ef905f02da05bc7eb8b2d0a060f2a0afc08920ba059ca3480431daa0014281905f0b5e051c8a88fd702d63fda044c53b0b76057c82c84c1011213840b380cd1c8639142e88f290fbe035c2fd8ec51526123402784ef20ae3df441c45fb9c8a390c06681670112057c14d91368ba33b543fd92a88a77057c0b380cd03bd057e04481b91fae057c0b3808928d210e40dc8fd7036a407c0798081034e4164090c12120bd080e2c4905a8243017c066844f04c6415c81883d9007e151498a8819102647dc3aa8401040604821e5c04b037226fc030917486030334227408981120c0482b8167019a0f2a232c4911c250f2e0b6844f1e5102267cd81670ba237647eb803721fa407c0d4853b02ca119400c80d309c2033482c805f0112416c752843900fa1f7a044c1671bb23f5c01b90fd203e06a40b28027003200941e59055037e0acc4af808887970f2c9a945d18602415c2e88fd702ce0334227815f82be3ca22e8c30120ae3e6c0b380cd1c86391422785eb07cb3ca4017805309c239141f283e707c62db482d90590fbe17448ba45eb80a619dc38e802b000a36240fd455b9c86391449a8559a0b63a9482c453b8602415c0b380cd089e14ea2a6c0d3153e022a29dc30120ae14ec0028f9b01a6059c7218e451e5209b4017958700aa18143b7927b20be05b40b78fd7113a45d46c4871d034e26742f5453b82ce03342278f290a3f113482f44f588764162180cf9b0602417a232c4c50986418c4db90608727147c40842df892a1e0211ec005028d022603f82810cc20a2c8318089056249b20adc00502910336066815a82bf05bc82f41419e524bc43b69211262a4162082cf5b0b0a165c232905a819b038c066905701d64174794815f20b10336075905d019a130482c40cda0be033411e80e31e5204140b6816f069622747eb4105819a3ca411e853b018603044a28f9b24521db491681051fee375c80f8c8d0726073c1da4105847a0d2c080816503aa4d32066c23d0dea1bac37b853b01d6417406180c11c86391482a80dd1f36038c4aa8f2920a20aa482f80cd037e070c80f8ff720b20b7c914876d24220e8c73283d720b604ec082848d02810b7e0b3816f21fa3f5c1868ea6819b3ca4017807f0a760334982423d8a9a417c075905d047a415c16f83019192416216fc23d20ae13d406180c112aa41440718f2920be14ec075905d24524b443b6877705160a34407883b2062363c8ec90630ca2198c180905a847b13d406180c112aa41440718f290a7608f416f92d0897f12fc82d423d89ea030c0ad80c112aa038c794905f01d641747218e4502da05bc7eb80f70ab615646cd823d0282416227ac0c302b603044aa905101c63ca429d80eb20ba1234248849520b6415c1f1951d2a5a194427a9063098a0aac35285fb24521db441286888bf7038c794905f1c86059c0b6816f1fae014c2fd80f70b8513d6075905d092213d482d45fb80a603dc3f8457390724974a6d4141a0a240c40a092d91c1d147e908931482b703ac82e906102b616f482f42df85160a3481880550bf5056e830905901ba3e6c071815b05be416a0adc0e31e5200bc0ad80eb20ba130c29d8de901d6417427ac48d092a365c1f1905682b7418c2b9807f00be03ac82e84c30a7603340618e431c8a0aac27a8839106e20d494c927b10d6056c65180e30282071482a901f1e520b7c7fb802f2452416c07f851f02ce123424a816520ae0d4caa5915d16dd17ee30287d482833ca40a090308ae703a4828454d81ba3e6a16fcf29005e03ac82e84c305be14ee075905d20be11340718f288a3f022c0d3938c886352cc98f4411839601f205fc09f280e104423b8731119609dc37986f50dbe1b9c13980bf170210c2288c75d0f4e514227cc853037511b610f832e8823065c29d9516881711b412a426f803e3cc4a28876907c611bc51b879b2806255a088c927142e2a240888b5c82a717740a941fd958a2eb20e4c96906b9056633c86ef0e5e1b9437686f10e6218b431f821f0d2e07f409180b902b20a8c13482670fad048e199928c817f51443e2859a803f007c05f863f0e0e373c3638ffe817f007c3838dcf0e5e027c33c913d2852153200fc679017e07242058c7d0246087c04f81bb096e1e6c4ab846f003e4afc0ca9214824702fc0b981c9013e19e420584b7024631f490a826f0eba1592205c643082218d42054411843e38c2205c0bf039a18fc20581c9013e19e427c84110f36094c32282190e422d9a208c9fd017e102c0b3809f091a0a2c27c879b04a618b469b8a8308223d141108fb088234e64110841089f3027c302821725be5002205c40b0bca4ffa208cfa90c263e6a05fc09f0cf21c1c2088005017e00a4013801d08163dac90a941b227a) (ReplayFast.packedGroup 6 0x3d40de80891b0a417479480890eda147c91440fd8076415c00380cd039a113a01dd05f07de069c07e8ff7007603fc794403b8076001c044844b02e6269c142848d20ba416c26985cb113a1c74aa5855c81ff396402240fd800e03fc40e80fd20b103fe04491691bae04f207ed4db29ba4174046c5cb20c1001e0448007087203f40969057011a03fc0d3814b091a128c7cd803b02e6115c7944173a452033c730414b81fa023426980cd0a3a03f47218e451c1103fe04680fd019a03fc2518afe81ff001c07f814b1e5201ec11e414b800e03f421c8f9b011248a43ba87dd0ede49ec04684d3019a052c81881730a3a1234707895720a105ce35186c10d62414483182ab24d5052e00380fd0112023426980ff019a014421c80050c8a192c0a5851d004a1234117828b25a1057e0028f18820b03dc0029264811b03fc04680451e52416c00384390112416408281b9009603fc8a7808da0b603f40038439011203347fb845720be4164794815f011a39947cd881d15fe45a42468dd725fa407c2c2815082bf04b482b8089034e0a140adc1b91f3504b607e8451000d04160468f9a81fb03fc07e905700a6041407b817302b504167fb905d020a418407e9057000e10e4044905908aa3ca40c48f5f0b0a45a46eb901f0b2e416c97e808d091a04b20aac4dd01950446908922d085e00440aa4105819a03fc0888ff7008a03dc082905f20ba16f42d180fd20ae014c0448e431c8a06e40d98173113a3e6c80f922102920c1473783e5126e0d740f28a3b085652d42c484a520b504460a785a30ac904162d180fd20ae014c07f914f0ac903f682e810520c2130c82f85bd0112033407e8ff70222071480f81b31eb616140ef85a902fe2174794929925e1044682e80fd1fee02240a6905881fb03fc0668173008a077c07e8f28820b0fbc82e800701fe02240af8ff7020a05fcaa881a7037206cc7cd901f189a3b946eb410581fe001c1f7815f1fee41740448f2925e21db4916880f020a04420afc459008b03dc022817502b50536a42931482830334246849515fe3e6a07ec089034e06e44d38f9a800f042c07f800720be00147b68a2f234a2ce417c8b671669001e07e800720ae022406692f90e86451c82e916d028104f60d9901e81fb1c7c97c87150e7a1d0c3a3819d20c2417c00380cd1c86391407e85bd20ba086402581b9104103f6044905f000e415c2258a190b0605cc4238ff71c1a04f2003c0fd20b203fc04480cd20be45b479484450392057c8b4820320ba130406b800725ca1ddc9148f9b03724d7c03081e2800f123407e905900a603fc04480cd1cca10bc82d83d7000e4ba425289a91e5a01a47cd85e70ede053493d901f0116375c0d3914f1fed080e04484ad093e3e6c073905a8393416407f808927de0f8c82d80e7025903f607f80fd01ee417c2b187151665057e3b98089088a3d7c914905d095a3e6a0a6c0f90366078c030925a827b48b40af40ffa0b204f482f80ff20ba14f40668e431c8a11040a6916d079605cc44e8f291f36077c0b6802f034e415c2ad85ea829b053407f905d027a3fdc0c4819da2da3ca20c4c0891ebe45a40afcdd71eb6407a0a6d05f01fe417422084c1027a0224066815f1fee15942db80cb054a45b479480d715fa48040e1901f20aa06cc0a683ab03c5057e98d8053027a417c07f905d019a057c2de906122da0f2c0b9889d0b6e3e6c0f283e501960eb40e4415fa0be03fc82e8441027a14f40448a190afe05d44258f5f1e5104f682f80ff20ba02240668e430a5638fc82c8189240604f40958e59089e10147948f5f22d22cb40d98f9b203e039c6eb905b1fee057c30e87f0831303fc82c8e3f0872417c82e853d0112033457f8f9b02da415c20284551e523d7c07391691096416c2bf85bd20c204ec0ef901f02e6375c7fb416da62a00ec24a833c82d71e9425a415f891254244c68dd90ac903fe72c845101fd04b65968f9a822b04542c040ff81fe390c722853a81ff03fc82c41119bae407a07fd05f01123964256840f093e3e6c82d916d01df3ca4073c445011b0f742639493245102260668e4502ce022482e80e71e52417c0b6816f1fae227438e80ef011a07948d98a2f0a5628746bc88ed289502360028e45011241740738f2902da417c0b78fd7113a1c7407780cd02ce03dc07f8e430222069c04692250b9641842e7901f02be3e6c01780cf0c524b8482b812d20b6298489541118b96470207fc1dd00c2488a046c08d036626ec0ce40ef8112417407784fd019a254c044905d01fe03be0668167011241740af8f9b01ce3ca40b6905f02de3f5c07790510222227438e80f703be07940d383bb02d62d546f88a1d282a2a0c71f906326ce1d4c818416b81ce3ca482f816f1fae03340b3816d03be06cc80f81a703ca227438e80f702be3e6c01780cf011241747218e45075a0d2ca5a8bbb2772416c899906122be04b482b84ab25c22fc43038e6e8223143c27f81e50e96254c1ea40ef8112417407784fd129e022482e80ff8b96039c794816d20be05bc7eb8b59113903be0738f2902da417c0b78fd7113a1c74044905d02ce033470d8b55143a255a073c08920ba059c0c480ef01ce155c022800502d5039e044905d08ae03bc07f905f011241740b380e71fae0014088857b12222752077c08920ba))))) (q (q (q (ReplayFast.packedGroup 6 0x51c477785810802133c03c414188b604b40a790610b2e416426c905d001a069ca6585b902b63fda096c00702be415c0a0812c82bf416482f817302ea3fdc0038fd7011239042a2843d02a205b40af812d20c251c46b484cf0d62418a0bad05f000e3f5c04480cd02f201f402490570aae47b20b9c4570259057e2a2881d109646a42bf4151a1b645aca6e412da0b2417c0038fd70112417400681a70352407c0a88ff702b625b483085bd0259056e0038fd70112390c2dd812d20c2165c2e6835f004e54246e7915a825b13040e2812c82a3532c8ac929722a1053e79480cf00cd047e794826920a1019e82f905b000e3f5c794803100b20224033905d089a16f4261806924b21db43b9884b029e047c9ab9056829f216490884c30b7a416c04484db20b2418cac1860f0746160c341919d0b4e0f7c6519114823f417c033905d0b7a3ca422684c30112001c7eb803100d21ddc41d84ef091a51842c28f2920be417422680071fae022401880690eda21642de84c30b4d019e82f80071fae3ca40188089019a134c033811f0a3210e4034876d2422114482f9057029b537482c411f89a6001c7eb8031011203347218e45091a128c24f84a11f36415c225806902e61db40d381a90ff248b480f90db0196078c7fb82a5077652d475d90550712071c1d240678b76417c0038fd71e5200c404480670ee6212c08f935920ad047e08f80cd05a504d60eb8068823f3ca408f90310112033435186c10a121ac4828906301aa0aacaa987750fba49ac167931d1f35047e302800708a204d47218e45095644f2008c1c70d6d00360068f2902be004402a80890c0a1f7c450828b0fa90046008800d800e3f5c00680f11fee056c0af4011829a3ca40038fd7001a00440af905d01a600dc04480670eda1dbc908927b26d6416c0a783a320b100360af815120ba001c7eb803700fe02240668e4120be05d41f18189001a3ca402c817324522284246876d0ede0a2c8fb811f023a14f42a0831920b20674818814d0636081410082b30ea20bdc1f081c9084610ac31c864d003626148bd83a703ee2f9488c41f7949e072c55b41c9865e190c322869903b228820cec6050f05003682e815f20be05d40c480071fae00dc044800d091a067408f878f0f2a02f442681c920c216f42bf41c987c6001c7eb813b2a5a2e2c80f858528be06fc0fb9054833b05d40af83e3001a1234024853d08aa1092006d05d02be05d406980071fae00dc044808b0efa1e4c08f853d001905d682f905d02ea0626220905882eb001c7eb80370ab241720afd05d20ae13d482e90570112001c7eb905f189a1df43c980d30a8a37dc00882de82a3417406980071fae00dc044905f02a2415c2238545189a0b7c3be8011068d054682e86a320be416426080071fae00dc044815120c215942de92591e52056e0bc830082a31a8c82f90590982001c7eb803708821534248905b07c6123406684d90b2a4a147578957029a003622a800c829f10e406687df0d820ada0a6cf2920620224557905080c7001c9428007029a013c25383e300c5053694292e8801b4ba47cd80d3029a416426080cd009201f40bc9059011203347fb856509b21d74152800d0386254c82a414da0b2052e220905e828b001c7eb81a901e61db405e8191019a07040df906120aa13644a9414187c601242298da8827b1614896412d81e216b42714105800e3f5c07984cd0112216c2c2912d20ae03f6a6e93411bed03be2c48190811b4bc497f877e800f001c82c403b828e05140288d64800f001c0778e58800f00ec0468f9b000e04147fb4007829e04b4066803b011a3e6c8eb867b01de415c00380891c8639142b285b102a244ec80f814d20b9023600380fd20ba023448d412d819a00ec57f8f9b01fa4174003808d1fee04b42e58694811b03f482e905f01de415c21e803b000e022477b8f2924521db490894dd011904b601d905f01de415c21e80070b76022471d881d22d2212c6eb8583203e0a5407c815e81fb417c0779057087a00ec00385bb09820504069857309dd03be82f803b0112416407e905d01c23e6c096905b01de03f482e845322d904b607e905d20b2417c066812d1e52111406680fd20ba04b479483e3093e00ec0708f9b011248a43b9884b027a14f422893ee827b417c00385bb011215fa096c3e3093e44b422993ef298e18fc15b40fda0b2417c01d8089019a110409680fd10724a6409e905b02963e6c914815b1e51052e2538afe81fb4164096814b20be110426080530076001c2dd808902ea3ca406b80fd09de3e6c246922908561dcc4258605052a160a0bac12d0076056e0bf823c829700ec0028ee0827b417c2208264825b416482f8441098200ec00385bb019a04b41f1806520b64c8c7cd80d308c904b62a7853d20b2417c22084c1000e16ec044857f108e212490888391cca416c76e85b109b25424a31848d1f36034c27740fd8076038482e80cd15fe417c00385bb01ae113407e403b8076056a07fc44520bd03f624684a7097e13ba01dc0fd1e5200bc01d905700a6069c0038089039a06cc80f80ff1fee03dc44e9225025a41741f287df02e61234248905b091254b41098edd029224cc497412d811244b482f905b01ce416207fc089037a03fc2e590611bae1e6490c95310b0a1624896905a81ff) (q (ReplayFast.packedGroup 6 0x11bc2cb92b705da1e6c0f88d8704e200ac8d8812b0c9609ba034c0692496166c29c807b01130274165407b8ce612dc13891b080d309e4002854280cf09c41de404393aa310201fc01f08d900f63838cc8806f061c5934029813e13e2013c029003a08ba006c42727d5001e82c8037001a001c22b8174800f416479480ff000e3f5c018802720b6416404483f0801b003401b9059087205d43ef400da0ba003406b80d9023d003601b8089000e3f5c013905b20b2399497287771a763ca40bc803d034e00347cd81b5203e03cc82e8083024100f601b9059004e416c0038fd7011200fc82e803d22a23ca43ef803101ae04d201ec03f20ba00dc82c802720b603347218e450b7600f40bc85d11f36034c2488ea9087205d201ec03f20ba009c82d9059098e3ca43ef803c807f00dc82c802720b6001c7eb8089007e16ec2e5905f20c2010c03381791e52039c2228f9b1cca038440e905710964d5a033c02720b6001c7eb808902ca43f49428eab0202407c19685890acd010e066804303ba001c1b08fd7250a275a021c161006d00fe01b802720b641641ee80071fae022406691511e5200c482f80e7088a3e6c73280af01c220744099057109655742a2848d0b02528c14a403d804e416c0038fd7011200c406b808d00d2415c3bb883b09de123424884351f3500de021803f000e3f5c7fb80f1004e416c82c83dd098e017c04180a11cca01ec3cc927f24f64c7c23385850ca200f48308589203e019c0d381b51f3600dc04580d1011e1d54828828b03ce2b8a033c1c5000e3f5c078802720b6131c04180890342417c0a8844120ae417413480e100ce41448ff8f9a807b033400b803c815b1374739403da0b2009c82d83dd098e3fdc01f80a1086e01ec3cc927f08ce177498f879f0f0a399402180071fae03c402f80831c82418c342860f04c640c401e875503d602b42c5901e815b017c013905b0106001c7eb80f107ba00f43aa81e7098e49fc2338651263e161421c80cd014641540e180ad01b639340a5905c81b7001c7eb803d23ee49ec04481a7036a04747cd8201011d02b61dd83a5071206940d080190821028e1ca924880f73fdc0038fd7011201ea050c0071fae022440e916900f7055c6eb9571066a407c897905480873fdc82c802720b6001c7eb80891e5200c402180a11cc9010e79480ff20b100fe0038fd71fee009c82d9059098e0224246807b20ae124c7cd80431e52507c01f8e3b0143207497291690eee22944114043800e3f5c078802720b6131c04480431daa0d040d3901f20be06f421e8df702221e3a03dcff700f641742469059019a02847cd80a31e52114c2b280a58b962fd2051c02720b60224073905e81433fdc03d905d091a009c82d9059098e001c7eb80891c86391407081b5203e06f4050905101463ca401880d520be111403481110ed9028e22981830a750286027829f1cee1aec89e85172742114c0c2407b891a009c82d80cd0922123c7cd9057009e10d49318341034e407c0a281bd000e3f5c0789059004e416c03d8799247648643f78191054a1624830894509ba418c155814080f706f40038fd70112208a033c0cd054a032c26b906305620e5482a40638b0a122a013c12d1f36019c021905f000e3f5c0669059004e028c24684a3094e417403d9056804f0284830905f20b2001c7eb8027203e03cc0968f9b0112069c07e806320ad019e0509061004e407c0968f9b20be116c0668e431c8a3ca4033813d01aa417482884d30946037c82c8445014a069c08286bb1dad02960038fd70112038414a90570a8a0454a6e40a1814204b47cd84a720ae128c82e848d20be001c7eb807b20b1028626c80071fae009c80f80f3025a3e6c82f8089019a028482b813b014e029406d81a7003a3ca46fb896f09061e3c05685851c2d04ee066814d003a04ec5c5414d8142415c2ca84d9000e3f5c013901f01e604b47cd905f011203347218e450146069c6fb878f017a05342438bc12a1a16140c880ad037a06fc3c88ff720aa3ca470f87ec829b033409dc2730eb9028609680631f3501ee1c9955c804f04b47cd80cd00f641842cb813b034e0d7c0d08019004e028413c8f1e827704ec82e905f025a3e6c03d906109b2165ca319057000e3f5c044814d1fee03c46fb878f2422536c82c414d80f641840968f9b036a532a03dc12d1f3606d40a6812d1f36116c09d905d027a417c0038fd701123b5425390570aae15142238a8900f627320a6c12d1f36116c09d905d027a417c2de84c3034e3b5424684a720ae111c0a784ef107249740a6414f827641740968f9b034e116c09e92a9028b03640a0c29720a104f679480d700cd04ee0968f9b08b603347218e4509a6128c09d9061027a069c76a80a3102e3ca4033801d01aa1214828866f1cee44f40f1413d827a001c96d8e45019a04b47cd813b20c2128c269905f08b63f5c0a08ed50146205c07094a31e52019c00e9057052a03542428545154641443379251198a4e6a0a0c12d036a3e6a09ec12d1f3606d48ed413b8946165c09d877b004e00740d28279014904b682f80071fae02240968f29019e416422292290282407c0d4896f028a003409e9056828304b4794808920be416422292290ee6212c3b788130eda484422d814f20c2001c7eb8597028244b482b854507b2) (ReplayFast.packedGroup 6 0x2b671f80470e661cbc3988e59294202e41d980ad234e14fc3978731294202e439992e7022102b602387330e5e38fc3988e59294202e41d98fa10a56154ca4f8e730665011e29580ad1f3a011c72c80550aa6001410780c10305011e7ce80ad02b206240b18047024a193c0b6c74b256904961b488c10fad011e05682610e1214ac38e816d02e6056405681631f3a011c092915d294e2a1a023c733008e1f5a0b1c0ad043a02b40b182450309058e0b181731d6d0616130867682c702b413182610fad02b67ce852b285614ac0b180ad030a05b471f92851cb21014365812b00561c2438e951d06fa07ea0c2d2850a56550c0cd40ada50a05b4056816302e606140ac8e0b29ee3bcc06081f91cb21154171837a815b06140b18e3f02e605b438e852b0e121bb43988551294202e42ae8193015a3a3452941858c72058e942818502b2058c33d852b02e61ce43849349220506160ac8163031219d4327416382c61c749d1416382e605b438e852b0e12058c72c805301ca06346cd8184833700140c1418d8e6206341f194f4831b1f5c95280b882b3360c0b981591c16179491a937083133e74942852b2a8639640b9816d0e3a00140c181890e6e1bb43988d6d031a102404f94f52605063629587092942064a0c4c1730e3a1c2472c8d9b250a14acaa18005030604ac0c2c1fb0055060e91a814282eb46945d841739b060c44187830d060a1bc40b6871d0a561c240ba91f902e639647ce86150a161eb44a68563069a193ca9b8bc882eb14ac0b985cd285505ce186816d1f3a05cc49e936082e714ac2a987090de20c3c186816d0e3a14ac75395a1019247044ad878c82db14ac002816d061e0c449428d8302e626a47ce946a82e700140b686f506224a146c1866f0a56199c13995472856050c26e89410cde1bd433384dd061a1cbc753878c81cb51a4072807c82db4a143978e0b246a170c295869c82bf09d412a415ba9f2197c2b141519b92372c3a0414f827a051a0a6c5332a1215920a5c0250032462c546414580960ff20a0cf57036e012a07cd4c91a6d00ee07c8ea7036600ea09ec52b1efd04ee2759439286904d60028386825b32fc19741218ade4bca050c7450141034e069936a823f00b4a4d40a581d6029208ec36f0a6d04561b58f2280171a4c0054047808e08da088c7311fdd043e00f8a8a820b311416d41019cb228ba07fc439291503f69c1917881db03b463c40f180660f0c3f540ed8c861c0c645862d1bda08aa073c52b250a360c0e991750ac103861b4916681bf1d9c418887528760fdc2e9849681b7396466640cd8f9a4f442478f0c818314ac36e40af85c629b41d483690eae0f547f9874d036a037479181de81431d1c184409d8a5a168425292ea812b37241e2409193aa09344e8408981122b92047c5a51a510236a9294c280eb2b4c584880d265901a608d932c809b043c60f404ba132424c2228f36804f1794304400d801a001403480270096006c1869179002e165c2a14017802e013433986bd096501a602688ce8097005c006874908160134339802700ea012c35e94308097005c3a48027001a012c002840b0c7e150c00e8f1f0e86006c8bc82f908b627f46968ff100d101d606080910e45009e002804d001a005c3a4840b004e096a025c005002e0134963807500961af44bb4075802e1d2402688cf001a102c3398027049501360068075081214b420d840f067e013420e89610e623adc00b874900ea1024296841b081e0cfc002800d08160fbc3a185c913fa025203ac01700ea09fc046804f19e621fc57d86af12cd01d600b867300ea023c00b800d0c7e1d0c00283ef0e761cc4319864b08520f9c04a928f13f902563478d2c811f013c35e84b680eb001400680170c7e1d0c5a383ef08e6009c2a1801b1e3e45e418689fd0c6601d2046c67308ee12dc13e91b0809b00940cd4027802e1d2c39d800d0a8614cc23b84731e3e25849ce871d231d005e0068673002e009c398840b033202540504027802e1cc433993b5001a023c23b855f0faa013401394ad0119023e3988673001a005c9da863f004e023c04e8f1f01431d04371889a813b003431f80170e6219cc9da80270c96477c046c673011a4fac259408f8e6219cc9da8543223e166a046c6730a0a4fac93984b881131e2c5f4406995822eac4ca8ce2802f1cc4339801708ee0034034874108de1b8c8bc827b236219cc5fd81a280d31cc42cb87410e16150a00bc6730e621d043398585091a1b842cd8069096e13ec28691b121b2255c00b82a50d4602247108e7d1ce238f473681e9086202da044c0891c9e36547258e1d263e1de47074089811202347938da6811b07a404687c30fb202dc9358db6811b49fc93d931f1c1e36b2044ce391c5e38ac2678f6480d31b842d08395157601a4284850d03c654640ef40698dc22aec006867301ba50c2006c67300d20224173800d0546025c138801723621b12006c00d0ce609c414c8788811300343a4807b012e027c3a581e2801b0b9c00684730ce628dc04482a2801b023423b80692ab211cc23785970ce6009400c8afb12a60bb4138809705461c8c0068019004a2bec3a58c370e920784047818c801b0064398927d0c960032047c3150032009457d87310e761d2c61b81e113421c740c08601048e03b2046c06908e6))) (q (ReplayFast.packedGroup 6 0xcac12185f7011a006c174804d0036090c58085f704860cac2fa871f011901de298852d0a5e09dc13c8475005501361118f2f007f18e401f804d00e100fe31c803f0036090c534403f8c7200fc00d800528922b3c03b8877160901de55f8ae0807f090c00d8af916260a841f783fb01b500961b4811e8037553c18183ef1cb2001438f927927fa1c3c1898f6c8033376c6e286a51bbd004e319864b0c92059c00c801b004a18fc575873305e21d2c03b81df22de554400980dd0f6200fc70395271ef6059402a814302d100fe325864903164c6c2418a271ba600fa03bc64b0c920464012863f15d60bc43a583bb034e101c95680fb084628bc851927707060cac63c402595ba0eac57582f1077603ac0ef81a7080e144c31f91b10846191c51790a307060cac63c80fb20e5006e00c8add075619244b8816700321ccc57581db03a618fc2dd82f10e960eec351864b0c66006c33986750d5a029c012928500ee4fdc33e8f7a804b29bc0a3809108463f6c7f08fe500063f7477484c5092a13ca00dc63f202a1b140a3809101290066178801b004a01f432485010a2a00644a986a080fb19a43a5829d0d89006600d80250c96015c7ab81670a121454080807d003202943f6856482030bc400d8633004a18fc3258509020209b418390728203015c6b040258036192c324874b0049004e0a38091002503ee325826304b228bca348d80804b059c08c885e80370bc40b386490036009407d8add02d20d2c1a7835304da07c432e40fb8c9218fc3258f5702ce006c012816902ca4a143b49072804b192c0128add01f6074c08081198e1228bc74b41018c7e192c7ab8add0fae0bc4a5a8e090ce619d4080893f04d90406183810124ed03ee03b9248804b192c07d802515b903ee384814703a60ddc74b40258fae18fc07d94b50cea19f401281f503e6382c9b340fb8fae1ff4178826d06920d443eb86330c9618fc1dd83c501f6051c0d381d306ee3ebc81e907d0ea642fa07dc23f0fae14ac37c82290aa1006e131864b02ce51a481a80e300fa006c143409d875a032a032c6732599012e384803d1cb24a146c1804b0cf25354206863f00ca1cbc2f1809d04f203ec09391e71696161a04ec27700550196942852b1dba012c02394d51cb23e14a5081190b9a43e2025ce590e1202347c28065168a2a6c3cb804a80cb02347c2867b250a3964026852b013a3d5424f80650a923b72032c08d00ca360c94280470e121cbc09287190bd23e9c13b8ab5151a1f4418b4125809a193a04ec08d0cf64a1401e8047013a025c09285b5019604fc2c786e718c600140a7413f808e013401e808d1f0a4a1404e812516f2360c0328c3709ee3d5c2da80971cb212b408c89fd1bfa193c09f85ed026a4fdc7e9413f8e32360c942852b0e122ad45358158824b4a14026852b0796231c2b0409d808e0464046867b0e1212dc89d809c82331ccc3d5409da50a011c80d408da50a0134023852b113a3964a6293e5011a011c942889d009a00f42b28e4d22da07840c08a2718f20934645408d8c9e012e0238709189225243d5403f98f2093462b403d8a56154c07c852b234e01340238709027e04948b685510282058c01e8133007e012c1e8808c8097058c09f803d0256012a046c04d01f20504327804702c61c2402691a701f204fc092852b22da15440a0803f29aa097a025c0471f4e09dc18b403f8096027401f864f036e1c64046409d876604d4085809d13ea3c2c500404b876604d46fe81190096288a01ec163009a469c8b680f9008e00f409a89fd14be04661d98dfd013b2274800403d82c605042958551009a049409f80f9008e1c2401e9525081a231a01eca570a56049409586d30e1200ac0fd8125009a027401e87c922050276023889d0a56295c369812b0056154408c8bbf28ae027404f82d9015904662b281410a56295c369812b008e00ac0e78551009a04948ad914728a2381c08c83d106c5058e0a0852b025603e452b86d3009a011c165852b0aa2469c095840d118e2c7a0a0c52b0aa201348d38a570da645b4092812b01f2011c384863f02da4ad409a814113fa322c0b18b1f0dd6463a0b1c3b31bfa426479b844d1c12425a0a0c1350cea170c13c8f570766058c0a094c282c70f8c33386b5144d0566023852b0e121c6488281fb062d04de04f82191e6104968d380470a561b947bf40f9a34e011c29587151e2503068fc804d21f21eb2026c6390c9a011c0268137065603e2056c1f1054501363268e59082a011c02680c102c50136056804d18924a143268125008e04d472c8e3f0a5614f40b88159049a03e20b8c5bb087227f47ca8fc90d2e15f442392111f06528485b8e652161058e00281251cb2011c20a864d078209e4ab08171174230fc5278ab70fca3062026c64d024a01340f08e59082a011c060c0c11a5a09dc4fe404d9cb200143268125008e04d471f852b02c605cc0c285530182042c13b94a104ea0ecc6fe81751762425417e804c830b04940f04173824a078496d8e591c7e030413b92eb03323a9a0b1c047049a27f40acc277018103e672c83ef01f104de3268e59082a0014023852b02e20c845d041259cb2469c71f8137024a10541f7852b015a1c240fd82950e2a1c6469b94c91a5904de2029246824b14ac90981f1026d04467d091cf12a5) (q (ReplayFast.packedGroup 6 0x18c4592801b1a45043e63c801b15e9040e685801b16310406393919d0e1e1c7c599863116fd03ee383846a818f031c4164001800248da07cc001020503de0008c2881bf000498240db80023a82063c0010ea903060008758817f000416840b180024782041c0831d2d02be38a85350ac502ae10293ec814b00bc903407780ee1552014c0291006319a051c31d21ed00860518d030042193463540a3804231ac31c944919f500860558d0100420294681800517221c0c0518231203233c2055c0a50c92340a010c0211a06029605193fc804300145c880a30c8633dc05287451222511c31b826b07022f6467d8d5518720bec0108ffb1982030458840a59482190c67b80051722028c67880a50c92340427592851cb2042c1f792cf10ce171a052c64319ee00145c880a319820fe4a46863710820e3467d40a3814633dc0528a410af602aa052c0a319ee0294055c6431a0502960518cf70ade12a466040a38872028c520858d0af615dc6608d0319e21d1438a9285288e04f2051c0a501462f62052c0ab1a060dcc6788569014902ae2b780a59f3a3302051c335014600145c88647187218dc0108cfb198202945839496814b21e43f48f9e8147340c04ac60d0099008605180951a06008464c83fb0242192c63540958c92028a010c53d0e3e008400280948043028c33980a519e2006c2b58b110e4e027c3fa86cf004230c45c840218002028c33980a500362c44678809f0776090c2b587270fea1b3c4538883148e33fc3978523115e21a424686a30a7a17d44c5891f12160c145b68a410be217bc2e385c10042514c87880d90986071c21c8e02814b028c29e80051722553c588864b05ce043a051c0050146340c29e8b91012a553c2fc8b1103fe0c0c41e83fb18ce3262051c64d014600145c840a39a0231ac1fc916303fe081458880a5014632645788cff0cde037c98540a580d22aaa051c67b0f360b1409d8cf1253e494467f85ab21c102566608aab1722046c4da8d02810700546e44081899a020c04a808104ce42b204ac4d1099a43ba049c9f106521262041c4cd0986439a040c4cd09920a2c872908901023ef41468a4b209902061458663016101fe08580288043027c33d802106624fac25d891d0b9e4d92024cb7514e6021c5694009927a1e9a000c0010092229c8ce870f136618b403f8001135a553c004407f9226000402488a700fe467438789b30e4e011c4c1856f0c72258a03fc049114e0004607893a80fb087c05740498ec6000600280490106000403e808100fe1a2c0d74083814a01240028c751229012604180491225020e03e807f010647f43e987b522a5020e00289c9023201f438192ee80030004052808100fe23ac48a91fb128d012600088fd00922724040808300fe263c8a987af109e465429285911306168c8fa40498012012403e91530f660bd49f4899b02164b6c4c1404980fa1c0c02489c9014a250c4a8893b01261d0c4e191530f6a202c1df839b04f2195c4de81531365024e03e8319010202540d5898280fb000447e404980020124002807d11d101268a987af252a2434004c005125100064e480a5014600144a880010c9201fc489892913861c0c4b240018106012403f80db000200246d58125116d012638a800900021c14945804926a2353c080872f272d0126004800101b60204041807f1f2603e44a88943131e260c1ce91391276215c3fb8f91121a0d9c49440098002002404987cf01b600040048093051e01240dd827927f2031c055918f113a422a055c08100fe52947c88a7d030229c2024c27529da065406d800100121ccca738093051e0ef40558f31242a0cec024879b04f211747c0838500fe18dc5138f091f6102ae39980930e0a4ab424f8279072e5004394945a8127007ca0d83ef04f226f498389ac80131ccc0008cc5027d000606d800103324acc13c8c7b04ea09c40498bc1015629c407c819918f609d41388093000a4acc0cc8c7b04ea09c45e080ab052218a45c58008815726bc097847922c9024e9598705051e007c2378473135e008407c80092ab21e9c0658715237e51640a580f727c900260cc92b313ce16749b386f70546253c1cc40018002007c06d80090cf61cc46628477017e12dc15e86370e59002604189ad1fe226f2000c731198a036c4cf8001138625ac63d808100fe03ec274847d282a3e5a000c731198a267c08f8ea7024e165c03f808301b609cc4d58ec90e0a04cc33781970e6233140d380010006024c4d793a11a0a3f0477c80091f6e01542e182090c163a747dc400981560024041807f0f223f0a093c30b1d8611fc3828133032e28dc04940db836a23dc09387430cea4ad4a8580810106263c06d8982824f027c093813f93860204041899f131e25ac8ea80f9105e47944c14127836a267c09389c3013e04fc274896a827f1c14040829b26021cac8144127a3064ee2092c98f252a465404080830b26493c4a1411f92d6270c07dc9bd010601fc8ab882f11024a5404086592102250a051c11f253e028c07d4101980e0692051c08300fe1ccc39888f7014604046d740a391ee4aec3988733013e028c14480b90192121a08fc0fb258a23da07dc00501f5046632489228203301c8e540fb8522494206dd11b2271029632389c8812b0a444ae407d810247aa026c5f50e3e) (ReplayFast.packedGroup 6 0x1c2467380bb1a51006e38387050e160a2c140802d00360b24047401b8e0e1c14385801b187d02ee97a80bb11aa13c2067c7050e0e34a4384873f0e16544c4788e8509760e8203bc70501ed01ce01c80090c72095c03b40098db61b8450e800901d6254a01cc2571ac500260048639007100fe0c080228073002430580ed009a1c1c38486fb005200fc01c8d7b1cf23b3c21f8ec1084612b46da8e97286e095c72b4039805203b402687070e1201cc6af8d671ade0aa402f843d1ad6108c24f84ad091a35cc6a384c7007203441468611038e35a46bf40738052013438387050e121cfc22584451d7239b421184ad091a0a8c6d3828d0442059c07f403f9aae38ac2228e3480130024969401b840a2d5a004c7050e0e193c21c80ed027601cc026873b0f4e172c8f8848d003639a47368d5f1cf200fc6e281591b32033c8d792d9001100fe0b78ebc803703b409d8073003600fc715401b81da04ec03987070e0a193c21c816301aa01ac3b7927b0f4e172c8f8848d0e76383c0978ecf0036369a097c0ed027601cc01f401b825e006a0b1c0ed027601cc01f8d6e80e701cc6b580411aad00fe3d385cb23e2123438287070c9e10e409d80ed0e7600fc6ab8e291c6a0354035876f24f6204caae8dbf001236440acc12f245d00262e587a7009a022c0d382b900120604136403f8f4e172c8f8848d027603b439d8159007e460c097801b1af63b045948ede825f172c3d3809f00123bf470c401b8b96460c38387050c9e168c270922f02c6006c09793bd13f9058e38287070df6058c8d48d0882c71c24382870b02c500fe24687050e0e193c21c80ed009a1c2439f870b054636946a38db507b20354035876f10260ffc01f8163850608145d8403f803600fc1b78d9e82b31c2438287070c9e10e4026873f010a0a3470782a30efa4a648d78d7b29320a0c6b1836f00e104ee383870508a2193a097c6df0e7e0fb433340ed84c203b47428d6308a200a474384451d2d0416153958d209503b60768d63049e001c0268e6301aa3a7c38386df0db61c144028e8708720aba076cd631d0e10fc01486390d36358c0268e6301aa2bbc7454073806a00cc714406d9eb2373202dc7070e761c14384873f0e16051c09d404d809a1b7c129806d00b62e32036c04d0c7200a4133826901d90136371826704a601cc159806d009a2d9c7c0404d80e60acc1db8705009a01cc13381051bfa3a02082c105025e01cc1598279228504160268705025e099c07bc6971f923a7a036c7050e0e04bc039806d0c9d01363828707025e0974039826904a6099c32782b3009a01b60ac9142809b1c14383864f0dc601345b380d71d2d013638484390e0e013471280071ac6048401981e9114e1f8c74b8015188a2b4403693e90419035e3848705042101ce3828707025e099c32787090e160b7417180d700e63a5c04181471542006e38387091462006ca82407381ae0bbc17182dd04a6099c12e86db0e7e1b84039855d03961f1426c94310529035e383812f0e0a193c162825d04ce094c13482dd05c6035c36f86db0e7e1c2c37080730aba1f1426c845904120fbc2ff8d2c81af1c1c3828d370c9e1cec384873f0e16297c71280071ac607a407b8151028e2a8406b8ba119aa041408740d78e161c142d287090e761cfc0a88147154200cc06b82051612526408740f78216020a06bc7090e161c145c18a5f08721cec37d873f02a2051c5508b9b25da53242b680d707e63dd429380f682b30b9416b8a96829f1c143858b3102fa2ec20a0cd270d0234aa09fcd1d18aa347a097c269025d04ee0488150825f099c6b186c10c9601de7488077005103b66b18e9100ef110c7434029828231fc0028b6901da00145b4870300523214097875f0c921ee46444029829e09e409d8c2b000a2da409f8c790dfe053c60082fd170e53248d281ff07de042c0ac802900ee0dd20acc00516d22a3c4ca855718c9053e09f8c79029e05f457a414f800a2da20a6c117021d03362eb80cc82971cf43d641418c6e04ba09fc643025d04ee323812f99163cbc0808c8a825b034414682cc824f30641028b4c801737b4005412594e23952090c00b0f7d003600687cf0a85046637b918e821f469436b8f74804f1034013410384ea0e2a080d1210017002c0808e5907de4a14085919d0da21b3400291a51e1a2e8a005c10129aa341c096800503fe002c4038b6880170404023800b100e2b52005c7270af6040472c83ef00161bf44038baf16ee126c27385fc8203467438786d10d9a1c9c0878cdf020615bc63f81010c8a348a087c7270c7223cc56d4103800a278a080c8e11e19002e31f919d0e1e040c0058d230c96043a005c1010e921c9c3188f530d1a046456d8161023e551c0a68509001601944498954823f14d4aa341198e5e1c2429592851b06105c7ce89348207046431881190202040c0e6919d0e1e1b4400289e3157a3e742a541038c7e1c9c8ce870f0da218c46918d31000a278c9a583590205046608c8633021d046631f872718f215bc2bd8cd71f3a2942087d19d0e1e1c9c0028c7f13c615bcaa78cdf0207011c59241018e4e1bf40808103025a07fc0878575000a20045cd410f82064674387810f0202040c09681ff0dfa18ac002880116d1043e31e8c7e820704040238727233a1c3c0818575021e)))) (q (q (ReplayFast.packedGroup 6 0x111436d86e10ac600543848705145e37540bb8e868033006496985cb002e00546a58d630e0a1c240c08a2e8033005c0148d77088235ba00bcd7b00521c1c38480170031006e01487070e1200662118018802f00a400c8ecf0e0e1c243b48029088612349698009009a1b847738e790a12127c25680d51dbe36d401791310b0a005c5c9931f034e02d200cd56f0865002e32580288013008c00d817b03020dfc1b78167006a0134004808b093a00e40058019002a3b9c72b8df50d4a3bb47ac8d8d1d610066026849d1b8200646dd8d8d00d9006e011808b00ee00e400580090e0a1c2438580331ca6006c6ed81470076069c0dc8e330f7a36c200dc0390012002c0198e53054e008c026808b093a01dc38387050e121bec385803100d61db43ba8261017a1f74719801b01e20cd4389813501220eec1e381a7059a04b47568db1066e06d470a80f3037e036c06f8191002a177c23080810a52223201fc639005100ee026849d0e0e1c2438581470126069c0dc828b014a36c2019c077005218e401c80350d4a008c02680090116127403b802900161c14130803300d61db43ba921d0fba00ec72f8e39054e07a40788335026a0eec1e3812d00a2006400a8eec8077013424e806b0ede49ec3b680bd0e121c2c01d8e1d00b200fc6e0875b034e051a02cce1d00b2069c3ad8d9501ba06d46ff80f3057a1a6c0aa8e4f1cb6070407740598e0e1c14384870b13a2275403c89d28077013424e806b0eea1f743b680590e0e1c14384870b054e00ec02d806f1b2236fc03889d113aa1b644e9407181ba06d46fd82bd0d3605547178e3703824e52037c2a7243a013424e870501e2478c19a813507760b34145806f03a61c24383870500e2053c696406f8e0e1c14384873f0e16024400180dd1d8a1a6c46c405b854e01ac3ba87dd0ede49ec382805b01e204b419a83bb0269016e38387050e121c2c6df805b034e274410d89d4807701ac3b7927b0eda487438287090e16051c0d3803b0f7a016e069869b1c5d00ee384870b028e06e43828d9103d203c419a8135078e0142011c035009a0024045849d00ee00a401c800b0e0e1b6c37187090e1609b431c806f1d22001c35282a71d3e008c3b6876f24f600ec74d8e2706ae016c0d3808326ce06e43618d9f051654ca01dc4c30075008e004800b007201dc0458035009a09b4014863900de127439d873f0e1646bc0358d9f0062008c0a8403b80b21c246518e050076020a037c04d093a0164383873b0e161b840b3806f0eda1dd43ee807307760f540e58e91000e1a941538e9f059a389c047828b1d36166c36184c3033e328c70240738eea1f740ff804d093a01cc38387050e16001c15382cd016602ec5ab86d916a102ee3838705100e535c61f40b38e0e1c143858d3716a617e461e40738eda48740ff87070e0a1c2c163800700e634dc11d9141155a1c440f79113173901cea2487070db61b8c38286fb0e16468c45e8b8707360bd45d0835716d62fa2028c7090e16051c44e81b91b1605746d0403f8e121c2c6ca80731b8100d6028804d0012022c24e8077005200e400586fb016618e401a803300d64bd43ba82a90fba468c16a40338e1600c401780331b7e00fc6c840358e0e1c14385828b0176033c69485a50069033e3858baf0e0e553c69540bb8e0a1c2c5d787071c3a081469494491a3d02ce1308050814b00bc9ae91ae806b1c143858baf0e0e34a40528035209604143b680ab243a176c8a04035806200d46e840a58e0e1c14694870b175e175499c80ab10f22fcc3f4836f12f60c8a028c7050e162ebc02680090116127403b80290072002c383826d03fe18e400382a700a2059c037876d0eea48743ee82cf051602946948d37019e17540f380ab2b1502965568235024246e40f640518e162ebc39d87090e7e0144059815080a31c1c384870b00a205240a386c303720a2c0528d9e8167297408b8ce8811f013439d897f07a9022e7d1800b00ee0134136808b1af600a43858015007e352a045cd7b0016355c6ad80390db61bec3708d4704161fac19a8a7b245501de01c800b00121c1c38286fb087201dc6bb8d5b011635ac0478d570c9e07a43059141286e1f2c6a392e51c2235bc6b984c10165023e03b8fa28117002403b8d77088e35ea03bc00900ee022c75f8ee68117002403b843901160984748408b8e0e1c14004864f0c163b2c0058e5300721bec71991e3286e1f2c6d892e51c22354c76d40778886113476740398012013473a8d5f093a00e43b6921d001638f438280770116023c731818114be02ec71081e91cf2035c0e98de7066a08e477f8765142502ee02682611cc5023e04587090e16051c02681811cc5022e0268dc5002a39e203bc0390ede49ec02680771b8a05bc73c407782ce013438387090e1618a40a381a700ee36640178c4d011639a4246892e80ef059c384870b00e706e40a34039809a1c1c384870b076239a401c8e89235e01ac0378e211b3200c40b38dc51cc6024c3148147013e24ba01cc04d089a39e200dc00b001201346bb8e531cea38cc24e825123c5002e004800b04ae3a42005c257049e01340048039093a01cc6b086fb00161c1c382864f08723894744877710761db49088033009a398c11f82411a6e01dc00d808f0d4a3a7c22e8e8b1cca3a1a047c7070e0a) (q (ReplayFast.packedGroup 6 0x6c0db8b39036e252c38188bd0f460bd43168035011226247f6812e836b0b740da8293252d019603291a48037006c10382f1038207140de817c838b07141e7864504d2180c7a290a7030a42c20e2d32500d9070634b81bd8e5e19ac02d401b840e0b8c0028191036e03bc01a801b01e106de10381b703a600140dcc0ef023604120dbc68b026906d62da848081bf037c09041af967202220d6c415288900ee38e803a8357036c01041a98a4a1eea014c43b005106962768028833311040144185887e00a20c1c443005105c6222802882db112401441638ae200a20aec4eb0051056e21e8028824b113401441238ad200a2010c59d004104862d08020823f16cc01041138b6e0082073c5b1004103760cc802081b714cc01040c5a6ca049205fc0530305004e002801280df047c03740b98e3a039a04ec62d006900de80b80372345025e0858113287a065a04acff9006901ce00280ee80e333b401a406585fa0bec090406189ca00a202fd1a3186901668d1816280ab537c07e405185ce016402a805100624a1a02cc05500a200c402c806101d601940f240598e920f240f2405580a219d46a0805900a20d0c1a28055013209d40ad405980624c8202ac095006219d402a405180624a2c03980310cea014402ace19235a017c13c81ff01fa18fca16803480a30aec02c8073006219d404b819703ca29c406e805f04f20e44018934d000a18fc01e809d01720144038917080a31ccc2a1871d1ba60154028842a817305c40b68c9102b9025e0398059018a18fc04e8097007a192c059c9a50051027613c800d28a1025e03980311a0a26bc098830d04b22d9a02cc0970e66016204bc031251501ce018806580e602543a480618cea0ad2018c74b05d600c404e80cf0a1201940309217012e24e483a40618062027406781d30166192c03086a103b206040a380b8813b00c4059864b0c7e19d40c28423013a1a84036826b1a910276175874b0cea0274362867f0c7e192c0598185006200d465e829d01f9027601880738a0214544a940318e9619d40398031008901ce325806100e602cc517874b0cea06040a38ddd008901ce175874b0cea3bf404e80bf0d8a0b0c03983b8817f1d2c77e86751766048a04ec74b03aa3bf41758675013a02fc26a8402817f1d2c77e81d5013a2bac17580bf01b64cea0d1c423214502ce05981a08247048c02241a18c7e03f42e28034833f18fca6b8034833b18b40c84035806a34b2069c03501a5034601a80d0824f00d40934049806a01220cdc0350649065e01a8a5e811300d40444043806a010a03ac03500e9064e01a81fc832300d469b4139806a04e20c6c0350d55062e01a871a831300d434c4185806a0e0a0c0c03513a905f601a8fc882f700d46fe4177806a2a120bac035138905ce01a8bfc82e300d4649416f806a2f1a0b6c03516e9058e01a8c2c82bb00d464f4159806a2e0a0aac0351611054601a8c4e829f00d469f4141806a32ea09fc035184d04ee01a8d1a826b00d46754133806a300a097c03515d104b601a8c22824300d45da411d806a302a08ac03515c9043e01a8a80820b00d45644103806a2b4a080c03514e503fe01a8a7681fb00d469e407f917a22dc17a929500fd03de01a81ad0f6e34b2079c03517ed03c601a8b3081df00d45d840ed93ce0082072c141027d037e296802080771ccc186803a806b040458a803481b71bcca1540d78b3e0082038cdef00e102fe8e9836f023a1ae2033c195013e19ec0568066817309ac60940b1823a022a02fc94f071d01761fa80288063072c018873905c64b0415180990f361cdc397805d01ca017c1ea864b05764a0419988270d2d017e39886e50e5e1bbc1b483c7196202e202ec0310e720b8c96082a301321e6c1458d450fae350c02e82a70e621cbc1dd83c7068202e460284870a8e4a4476880b08063072c13187d70e621cbc1dd821f078e2f5c05c82e300be00a4018877b1eaa4c5a018c2e301721cc439c872f0e66074c05686b3180e03245b7848723d200c202fcd4d00be1cc4397828b1a8a0aa494880d716be121c2a38d51097a136c3b080bf0d4a357206bc7310e5e1ccc71f809f180e27c46dc40b1897a02c201fc3f9007d035618687330206403a069c0d5022a034ca578cea81ab00145d840d383962b22068cbb10a7a045ca4e810e819f19ec03640bda14a427c2c4902481771a1c22c802880ff01fc3e0400980124de205ac009026502ce0048364814b00246e7409580122522049c0091e490246004894c811f00242f9408b80123382041c009255902060048e6680f30024519407780122e02039c009205d01c600488c480df002449a406d801244d2035c0092899016e0048e7680b3002470440518012366a026c0092279011600487408077002437c4035806a1bf43168ded024100e63538028806b00e401a803b0486108c37e87f327f500ee04a8034807300d42cc8e58806b4f1401a800511b62cf201ac02929b215bc66b40338aee00a2018c1cf026d00be37f88bd0c8211a2005c3f90015008e1fc80288037081463740198012463200bc5e308f617942f3842101f9002600487090032011400b4019801209ac04140178db61b842b14015888e00a2004c0150c96002200ac015002e00a400c8445089a002400d85091d95005600b80290032) (ReplayFast.packedGroup 6 0xdbc7b79126804b00940264053840a0272028c37f003501360398703117a0bd40318073002e0c64025c1b9026900ee7878034802f4a1401d8017021600140778047967203ca01ec5bf006900ee9428715002e04f4295871529c1005e01e86431f3a00f472c841b082a065c00b801b06d201440d681891d26146a00bcd83250a48d47ce803d000a050c023852b0096005c01d404b807a18fc0858047000a03bc381894b0e6a04bc0b98999025900f60029285007a3964029871d008e14ac02594470e6e3e7491a80bf009a024c09580530e3a011c295872f131a170c45c806f080a052c047404da94a170c12a404b8e4a00f602392850096042c295803d009901461b48012809b040c4a5812e809701242e4403d812a03ba015d2610069009e024866b00331ccc00c802700da00f2013c027003204d4380804302a231a40a740278c7e012200cc00d0092005ca668049003207fc013800d002e1824210896117a61ccc0258a3f073204ac015825500da30da025c00501de0034024801903fe009c00b86090842065401580fd0c7e1c0c316819102fa4f0a00bc6f5002d00660028049001a1ccc025806d00321ccc03682550bc6065429588cd005606cc90f404b809218fc02180ef02a2053c38194f080930014077803529ae010a015c27f0055011639e800d0cda03da021c00d01e100f60398005168e00f409a800d00d61d3c31f803501e208143868735032e1fa44c48b6b005e042c07993bd004500f6002813501a2007e0e58196803300640068733008a007c5368255079a072c1cc86190dee1bac37a8dbd0ccd007e53684d9079a072c1cc861921150066a768808801b00340e9804b04f209c400f8035001a006406e807b01fa061c37f8ac30bae1bfc944845b02820a4ca284019801a074c399801f006a00640218f1b28e60e6413c827501de0be418a80fd0bae012401e888505ea013402581cd02ca05240dd829b008a1734845404d81324f6a024c67b013e01340dd81cd09764854a6992e0808700340e9804b001a1ccc00f8035008619ec04f804d097612dc1f7845b04f203f4829914480870e6c00681d3003e00d437f804300be003400f81d3006a1bfc1fd80588087007c00c803504f203f42eb9053007b4f5c0a04019835600340e9803d03a2047c00c83af0232048201ec39904e21bdc4a0811f0041006600681d3003e00643998091006a1bfc13c811f1716176407e83af07d6032c8c782bf0dd6053c0a0862502fa033200cc00d000a0062006c01f006a1bfc006814104f203f42eb803d08be4a2201ec03d003e00d406e8050807b00340a0813b003e00d437f814f0086012406d803d0242063426f4049801a053c09d827901fa050422f801f006a050437f888f007a0632021c27901ba061c006801f006a03f401e8141026a06340d4400d84f20034041874f0092065433d80430e66073c02d815f0f36019c1cb81370e3201da024c09f001a0014041867b037609c40e783d303960f3428889b1015a0e642838219062a187c97040438e66015c06e8043028219ec04f8083001a06ec3a7800503960f3402d803d0732296c3cd404380ae03740c8801f006a1234028814f009209e407e817d0086188422d80df03190146028839904f21bdc07e87e10241015e02b827901f9015e0c8813b003e00d402b8141010600343a7814f000a1ee40778841007a04d40698b3b032d015e00f8035091a117c021803100a2023409d81910baa04d4292800501de324499581970c7612bc07940438ca200d40c885d5029e01240be8652803f18b4021863f000a03bc13c80fd003e06440be80570281010e31f80650e66010c87c85cd0e9d0196032804304e2073c08980ca810318b40be407b8a4a04d2032c19d04f218fc305817d01fa17740e9801f1dc6191404281890caa22240a0883311cd01260a784e90275010e06e804301da008437983e90091015e3b59184809319e4165821725ae1822021c0dd01ad0036138827902be0034094822723624852006c279001a027c03d401980321ccc04f867b01ba06ec0e685cd009a00846c48f30803b0da4032401b840e00140778207003a081c02181d3000a012400d8197036e0da4009805702fa1a5c7f280b9028d015e0128005036e1e8c4a5812f0c5a049a021c74d014a006c021805721b9010e02481d3040e02047628057000a06dc02180ef0272239408a808702dd02061038005020201240db8081021e00940534081836e252a024c207000a03bc3a6804901c20ea479a800501de06dc3e0813e8093081c0244063a7d203ca00ec01d01e5006e103801b06d201260798005040e03bc00ec1b71671006e00d82070e9a074c024808922ce1d5c0ed85cb010250c426c8073003a039c0db806500ae018a00ed431003a0f8cab640a7967203fa044c0050036081c0cb80130092029c04480ee814f1d3406780b50bb2294a044c049040e074c0db874d014e022439983ab03b602943d485cb0eba03f401a813307de06bca5d413382d602ea053c025014d01260ed8048814f00140db808901dd01261038073040e006c02481b7011216d43f34089929604fa024c1d3000a06dc3a691670eae029c040804918ea252c09781330362043a00dc005040e06dc17182ef036a099c00d81d3014e012608080491b3a4cfa00dc20705c6))) (q (q (ReplayFast.packedGroup 6 0x38c0b3895300c60ab4031900321623f7c83b83390386131400040198036002c00b803d00620104a25873d005e00d491a801904b200ae015802d9e82060c856402b824a066479d401980ca006c024801900ce012c01b826d003200ac00d800b008e00b4170823280930d6c1aa830d00a1011e015801b003a00dc025801904da3d04170816d034500d600d800b0062512c01780650056003402f8017008e01341248035113a014a023c02d004a05740918a34806b00d4735802b034e011c0248a4d02ba27fa023c007213240ac85f90091cd60ab40df80f5098a063c0608389034a015a01ac047006901260d9804902d1000606c800080c7424c0cc9098809b018c05d8263003a09ac036827f022201a40278041009a428a036c0bb04d600bc12c800b0d2e00a4086806b83324272014c6970052005401990ee80d301a486590d300524312034c0692192056c8614069802a06648604063803a4642026c06302460132033c01701d6038c00e91910175013e0268023009d006600c80c4800702bc001406580324d92031c0a10005017e00c877080b702a40014059803204c202bc0190611015600c91ac80a7006464e405180320ed2027c0192ac1013600c91bc809700648d0404980323412023c0192699011600c8a708087511c0014041a5f2000a01fc717000500f638a800280770e140014037803203a4062403580320792017c0030c9a000c31b802e8067039401184ca805f000c85c8033215605c40ad8f3f214200d4321825904c63d54003903b216600bc01b82bb212d00be00c90b902e23cfc019802f066a05e41db89a2805f42e40b88f3f04d241ec00380330fd61f1c8b4802f02f205fc80381571fc100de1ee817902fe401c07c8fe0806b000c85c81711e7e19241348fad20f600cc74782632076096400382a703d2082c84780b721760af400c83350d3e04c40bc89a28067000c74790b9001a42ac0b8815b1e7e4284a34832704d23eb4324825904c608b483d80072076085485d40319222000a017c0030036005c48890b9005b058c0198ccc804b005c0018643199a342c01180030c6e532468840218042007466b4021800a000c0108ccd12220dc40108ccd170a2f5400182310049009e1b88002804300640018027186a1bfc0028b850c9a18dc0ae8cdf05820b24585815319ca09e460691a916e2168c010402b80320782013c0030c9233a2012c2fb13ae4692009c01301ad007e0118844803b190c001401b8c9a000a00cc6470005004e05e8413030a00da006c6370005002e3248003802e01cc009813f001a0c6402587030e6a1fa40058003005a018a009c00d0632012c4a5400d8026003409f800b0396065c29081348027002c00981d90035004e00c87030026227c434813b02ba04d409185c68033191401d80490069004e005814f00620064009802700e600740aa802b02390076039801d0026002c08b801e802700140058013004a007600280ef029e002c0188003003a004a012c37f0301006600980510015004e0a7800b0026065c325863f004a12c400c4025829e002c0188005006a0564a6b81548033053c325863f006a008c317400b803204d400580730e021cd43f4810527e204fa005c00b007e000a00cc04100320544005813502820094a7d80f0804b009409f930b10ea00140778521032e00bc07e80b5039a1d3a017c701292200d4316803c803300140778019026a14840cb8043008a00bc96181ff020e1c8420f85e30e5e02c2022c045006a011c024c20501e1011e9618018808b00145a380450031010e0028b470032010c022c07f01dd010e0028019008203c407782fd0086054402980a2808703f40c890e91106225466381508033006409f40418016053a00cc045003100be017800d000500be0a8817b083201ca005c00b005e04d409d864b0c7e048c3178034805f04d400280ef2822002c01780690f82041408b81cd032d00be31f8035001600bc0248043008204ba021c63f006a1d2405a8054808318fc020402f80160014034802f021e0814012807480830bcc01a402b8c7e00aa005c1350c7e002c01a402181b641ac010403d82a60642013c027001a095201bd0af204e1624854402d9fda0db4018802d02fa03f403e8070804b00fc13c81a1000a009409a8151001a041401e80350dfe00dc04b804a807f09e400b814f007a03f401a86ff007e06443dc875e807f001401e80350dfe003445e919905ea03bc09a804b007e29fa01ec073008214f431f803c80830034082863f04f203f402181350e06467c45b8881029e22f417a889510f60cd408d899521e601a418f82ff0daa1b440ff804107de17840a88175032205f4a1286170d520f6c0634043863200960128134807b04d400280ef04f2053c07e8319085a00f444380d521d2064201ec025002e04d2012c00d01de041408d80468007000c012802708c5009600b80030086012400c8671029e04d4a7d81508007000c0398319002e00940c5819f03250096078800300e6053c31f803c80070094078804d061a01cc381831900ae016403987a301e20134186871d00e60c64399801703fe081413f80350cd6178c08380fb01160fbc084804f265a066c0014059804a03c4026830d0d4601cc18c870301fa22f417a8057131200d4040822480af005c0c0817702c2) (ReplayFast.packedGroup 4 0x2c00183ef000e1a5c3968379001200ba003c00307de0004018805500b2005c00d801d001a002c00384d30a2e506c007803304aa0044027815b219d003e28b84d32836030c336866712ce0e7c10c85f1001d00460198255009e435a003c003000200c402a8059002e006c00e800d001600bc00a8009000e11c401440098036005c01880030012007401c8caa801301740308ccc800f0fbc259828f0cda013c01990d6800700c400d800b0012000c035802f1ad2427401680188007006c0008059000e000c031802e80070004064800d003a006c00b91910492108c018805909ae12b40a2804b000615e2003c0010192003400e801b002e464412480070062108c004800b002200bc6b484d709a612aca408667004a048c2658cdf19d2188466b402d80961592008c01d0036005c0cc81251e7645b4131804b0af20f5c8018fdf01f240da004c001006201140b38059002e032400d801d001a428c84c91910492001c156800902f23d04008802d005d004600d8017003a108c00084bd001635a425690bd00223eba004c03d1d32005c00d801d20121e740f4903d26c60022000c01b00160004018944a8033056c0b88f388003006c017802b04c60964000800d00163e1c0864001805e00340058f87003606640158259000e09a400c817f02f2)) (q (ReplayFast.packedGroup 3 0x2f52009c017003a335c00780010036001e00b800716161e6c01c94c88023005c00d800b003a27d45d18b8502c6008c00b862f170900061338000801f0984000400b80760002004c0270001001e0108aa48007008ca64400180360004064800300b6001c015801d0036005c00580010006016c021873d0192001c0078009008a1cdc01f8011061a01e49d940118036000c005800100b603240178d69008a014499e400980aa030c0048137005e35a4269821901365174009400f80020324001805b000e005c00d801d0016145c0594009801200540928f388013428c0b68f40800f00fc12c804b0091000e00080c9001a) (ReplayFast.packedGroup 2 0xd8005003a00340018001000d000e004800b002200046918bef00062952003c01719bd000e08b816305f6007a000c013001e000400d80110006005c008801d19ae053400c40038012000c00b85d5002a001a009c01b0022004c0b18003003300740058a508027005c00e800919ae175400980158156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41137 : (runProg 6 (evenMask 217) (s41137,get4 s41137 0) p41137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h69 h79 h80 h84 h85 h94 h99 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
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
  have u21 := (R u85 Z1023 85)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s41137 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7248 u28 28),(R u1 Z4 1)⟩,⟨Z869,(R (R Z4812 u63 63) u127 127),Z869,Z869⟩,⟨Z1736,(R (R Z5531 u63 63) u127 127),Z1736,Z1736⟩,⟨Z2596,Z6244,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,(R Z7698 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z4977,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1918,Z5702,Z1918,Z1918⟩,⟨Z2826,(R Z6534 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z427 65),Z4211,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R (R Z5267 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2064,(R (R Z5836 u63 63) u127 127),Z2064,Z2064⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z4586 u63 63) u127 127),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u84 Z1438 84),Z5378,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2266 u43 43),Z6020,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3380,(R Z6894 u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R Z7346 u99 99),(R u65 Z26 65)⟩,⟨(R u84 Z904 84),Z4847,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1758,(R (R Z5583 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2652,Z6358,Z2652,Z2652⟩⟩,⟨⟨(R Z294 u69 69),Z3837,(R Z7743 u28 28),(R Z294 u69 69)⟩,⟨Z1121,Z5017,Z1121,Z1121⟩,⟨Z1953,(R (R Z5737 u63 63) u127 127),Z1953,Z1953⟩,⟨(R Z2877 u127 127),(R Z6568 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z465,Z4302,Z465,Z465⟩,⟨(R Z1312 u28 28),Z5303,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2082,Z5855,Z2082,Z2082⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6775 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4674,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1558,Z5406,Z1558,Z1558⟩,⟨(R Z2346 u110 110),Z6066,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3430,(R Z6985 u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,Z7531,(R u1 Z45 1)⟩,⟨(R u84 Z948 84),(R (R Z4882 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1823,(R (R Z5642 u63 63) u127 127),Z1823,Z1823⟩,⟨(R u116 Z2706 116),(R Z6409 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3878,(R Z7769 u99 99),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z5052,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),(R (R Z5767 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2923 116),(R Z6614 u108 108),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z486,(R (R Z4418 u63 63) u127 127),Z486,Z486⟩,⟨Z1372,Z5325,Z1372,Z1372⟩,⟨Z2140,Z5890,Z2140,Z2140⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z6844 u28 28) u108 108),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4725 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5452,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6118,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3498,Z7022,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R Z7594 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4933,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1882,Z5669,Z1882,Z1882⟩,⟨(R u85 Z2758 85),Z6448,(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨(R u71 Z364 71),Z4038,(R Z7812 u108 108),(R u71 Z364 71)⟩,⟨Z1217,Z5217,Z1217,Z1217⟩,⟨Z2030,Z5783,Z2030,Z2030⟩,⟨(R u121 Z2952 121),(R Z6660 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4510 u63 63) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1421,Z5356,Z1421,Z1421⟩,⟨(R (R u107 Z2238 107) u108 108),Z5988,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3328,(R Z6868 u99 99),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R Z807 u79 79) 80),Z4782,(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R u1 Z1675 1),Z5492,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2535 121),Z6168,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z7132 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R (R Z7253 u28 28) u108 108),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),Z4824,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1743,Z5547,Z1743,Z1743⟩,⟨Z2611,Z6260,Z2611,Z2611⟩⟩,⟨⟨Z268,Z3808,(R (R Z7714 u99 99) u108 108),Z268⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4992,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R Z1922 u69 69),(R (R Z5706 u63 63) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R Z2849 u63 63),(R (R Z6544 u28 28) u99 99),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z436,Z4226,Z436,Z436⟩,⟨(R u121 Z1270 121),Z5275,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2070,Z5841,Z2070,Z2070⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6745,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z606,Z4635,Z606,Z606⟩,⟨Z1447,Z5391,Z1447,Z1447⟩,⟨Z2310,Z6032,Z2310,Z2310⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R Z7357 u28 28),(R u65 Z33 65)⟩,⟨Z908,Z4857,Z908,Z908⟩,⟨Z1762,Z5588,Z1762,Z1762⟩,⟨(R u116 Z2694 116),Z6370,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3860,(R (R Z7748 u28 28) u99 99),(R Z298 u69 69)⟩,⟨(R u7 Z1137 7),Z5034,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1960,Z5741,Z1960,Z1960⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6578,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4311 u63 63) u127 127),Z472,Z472⟩,⟨Z1328,Z5308,Z1328,Z1328⟩,⟨(R u57 Z2100 57),Z5860,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u116 Z3102 116),(R Z6808 u28 28),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z657,Z4686,Z657,Z657⟩,⟨Z1580,Z5413,Z1580,Z1580⟩,⟨(R Z2423 u43 43),(R Z6076 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3445,(R (R Z6994 u28 28) u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3727,Z7538,(R u65 Z65 65)⟩,⟨Z969,Z4886,Z969,Z969⟩,⟨Z1831,(R (R Z5649 u63 63) u127 127),Z1831,Z1831⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6420,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3915,(R Z7777 u99 99),(R u71 Z332 71)⟩,⟨Z1197,(R (R Z5056 u63 63) u127 127),Z1197,Z1197⟩,⟨(R u7 Z1992 7),Z5771,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2935 57),(R Z6632 u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z490,Z4447,Z490,Z490⟩,⟨Z1378,Z5334,Z1378,Z1378⟩,⟨(R Z2159 u46 46),Z5956,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3304 126),(R Z6849 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u80 Z795 80),(R (R Z4731 u63 63) u127 127),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1639,(R (R Z5463 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2488,(R Z6130 u28 28),Z2488,Z2488⟩,⟨Z3505,(R Z7043 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z163,Z3762,Z7604,Z163⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4942,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1895,Z5685,Z1895,Z1895⟩,⟨(R u126 Z2800 126),Z6502,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4059,(R Z7824 u99 99),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1222,Z5233,Z1222,Z1222⟩,⟨Z2044,(R (R Z5787 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u121 Z2956 121),Z6680,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z548,Z4546,Z548,Z548⟩,⟨(R u84 Z1425 84),(R (R Z5362 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2253,Z5996,Z2253,Z2253⟩,⟨Z3337,Z6877,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),Z4789,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5497,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z6192,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,(R Z7153 u99 99),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R Z7273 u99 99),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),Z4831,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1750,Z5564,Z1750,Z1750⟩,⟨Z2631,Z6270,Z2631,Z2631⟩⟩,⟨⟨Z286,Z3824,(R Z7733 u28 28),Z286⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),Z5002,(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨Z1928,Z5714,Z1928,Z1928⟩,⟨Z2855,(R Z6550 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z452,Z4243,Z452,Z452⟩,⟨(R u121 Z1277 121),(R (R Z5291 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2074,(R (R Z5846 u63 63) u127 127),Z2074,Z2074⟩,⟨(R u57 Z3022 57),Z6755,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z621,Z4650,Z621,Z621⟩,⟨(R u85 Z1484 85),(R (R Z5396 u63 63) u127 127),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6046,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3413,(R Z6922 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R Z7491 u28 28),(R u1 Z37 1)⟩,⟨Z917,Z4862,Z917,Z917⟩,⟨Z1788,Z5611,Z1788,Z1788⟩,⟨(R u116 Z2698 116),Z6380,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3864,(R (R Z7753 u28 28) u99 99),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),(R (R Z5041 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,Z5747,Z1969,Z1969⟩,⟨(R u116 Z2910 116),(R Z6586 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z478,Z4346,Z478,Z478⟩,⟨(R Z1339 u94 94),(R (R Z5312 u63 63) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2119 121),(R (R Z5865 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6815,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4706 u63 63) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1600 u79 79),(R (R Z5417 u63 63) u127 127),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u107 Z2428 107),Z6082,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3452,(R Z7000 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R Z7578 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1001 84),(R (R Z4893 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 Z1856 116),Z5658,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2719,Z6428,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),Z3986,(R Z7783 u108 108),(R u7 Z337 7)⟩,⟨Z1206,Z5204,Z1206,Z1206⟩,⟨(R u7 Z1997 7),Z5775,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R (R Z6640 u99 99) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z499,(R (R Z4467 u63 63) u127 127),Z499,Z499⟩,⟨Z1385,Z5346,Z1385,Z1385⟩,⟨(R (R Z2183 u108 108) u110 110),Z5964,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3317,Z6855,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z799 80),Z4745,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u80 Z1651 80),Z5469,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6138,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3531,(R Z7085 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3776,(R (R Z7614 u99 99) u108 108),(R u84 Z179 84)⟩,⟨(R u85 Z1051 85),Z4948,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1900,Z5691,Z1900,Z1900⟩,⟨(R u126 Z2809 126),Z6510,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4083,(R Z7843 u108 108),(R u1 Z389 1)⟩,⟨(R u84 Z1226 84),Z5254,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2053,(R (R Z5822 u63 63) u127 127),Z2053,Z2053⟩,⟨(R u121 Z2960 121),Z6708,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4566,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u84 Z1429 84),Z5367,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2257,(R Z6004 u99 99),Z2257,Z2257⟩,⟨Z3353,Z6884,Z3353,Z3353⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z4794,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1718,(R (R Z5505 u63 63) u127 127),Z1718,Z1718⟩,⟨(R u121 Z2551 121),Z6212,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3593,(R Z7167 u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R Z7287 u108 108),(R u65 Z21 65)⟩,⟨Z899,Z4842,Z899,Z899⟩,⟨Z1754,Z5575,Z1754,Z1754⟩,⟨(R u116 Z2640 116),Z6284,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z290,Z3829,(R (R Z7737 u28 28) u108 108),Z290⟩,⟨(R u85 Z1108 85),(R (R Z5011 u63 63) u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5731 u63 63) u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2873 u127 127),(R (R Z6556 u28 28) u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z457,Z4274,Z457,Z457⟩,⟨Z1288,(R (R Z5297 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2078,(R (R Z5851 u63 63) u127 127),Z2078,Z2078⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6760 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z635,Z4659,Z635,Z635⟩,⟨(R Z1496 u94 94),Z5401,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2339,Z6058,Z2339,Z2339⟩,⟨Z3424,(R Z6949 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R Z7525 u28 28),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R (R Z4867 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1818,(R (R Z5631 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6398,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3874,(R (R Z7759 u28 28) u108 108),(R u7 Z315 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z5046 u63 63) u127 127),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R Z1975 u110 110),(R (R Z5751 u63 63) u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u116 Z2916 116),(R Z6602 u99 99),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z482,(R (R Z4366 u63 63) u127 127),Z482,Z482⟩,⟨Z1358,Z5319,Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z5869,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),(R Z6840 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 Z689 80),Z4714,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5444,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6100,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3488,(R Z7016 u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3750,(R (R Z7590 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4900 u63 63) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5662 u63 63) u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),(R Z6436 u108 108),(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4022,(R Z7798 u99 99),(R u7 Z344 7)⟩,⟨Z1210,Z5211,Z1210,Z1210⟩,⟨(R u71 Z2018 71),Z5779,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6652 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z518 u43 43),Z4490,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1390,(R (R Z5351 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u107 Z2228 107),Z5976,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3322,(R Z6863 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z803 80),Z4772,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u1 Z1663 1),(R (R Z5487 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),Z6148,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,(R Z7103 u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3783,(R Z7691 u28 28),(R u84 Z186 84)⟩,⟨(R u85 Z1058 85),(R (R Z4965 u63 63) u127 127),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1908,(R (R Z5697 u63 63) u127 127),Z1908,Z1908⟩,⟨(R u126 Z2816 126),(R Z6518 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4114,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5261,Z1235,Z1235⟩,⟨Z2058,Z5830,Z2058,Z2058⟩,⟨(R u121 Z2964 121),Z6725,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u80 Z577 80),Z4578,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u84 Z1434 84),Z5374,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2261,Z6012,Z2261,Z2261⟩,⟨Z3372,Z6890,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z853 65),Z4806,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,Z5509,Z1726,Z1726⟩,⟨(R (R Z2582 u52 52) u54 54),Z6232,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3606,(R Z7220 u99 99),Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R (R Z7250 u28 28) u99 99),(R u1 Z5 1)⟩,⟨Z873,Z4816,Z873,Z873⟩,⟨Z1739,Z5540,Z1739,Z1739⟩,⟨(R u116 Z2598 116),Z6252,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3803,(R Z7701 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R Z4978 u63 63) u127 127),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R Z1919 u69 69),Z5703,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2832,(R Z6536 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z428 65),Z4214,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5270,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2067,(R (R Z5837 u63 63) u127 127),Z2067,Z2067⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6741 u99 99),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z4587 u63 63) u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1439,Z5380,Z1439,Z1439⟩,⟨(R Z2267 u43 43),Z6026,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3382,Z6895,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3656,(R Z7353 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z905 84),(R (R Z4848 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1759,Z5584,Z1759,Z1759⟩,⟨Z2657,Z6360,Z2657,Z2657⟩⟩,⟨⟨(R Z295 u69 69),Z3854,(R (R Z7744 u28 28) u108 108),(R Z295 u69 69)⟩,⟨(R Z1128 u94 94),Z5019,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1954,Z5738,Z1954,Z1954⟩,⟨Z2878,Z6572,Z2878,Z2878⟩⟩,⟨⟨Z467,Z4303,Z467,Z467⟩,⟨(R (R Z1314 u28 28) u30 30),Z5305,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2083,(R (R Z5856 u63 63) u127 127),Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6776,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z650 u69 69),Z4679,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1559,(R (R Z5407 u63 63) u127 127),Z1559,Z1559⟩,⟨Z2401,Z6068,Z2401,Z2401⟩,⟨Z3434,Z6987,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R Z7532 u99 99),(R u65 Z62 65)⟩,⟨(R u84 Z950 84),Z4883,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1825,Z5645,Z1825,Z1825⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6410 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3879,Z7771,(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R Z5053 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),Z5768,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2924,(R Z6616 u108 108),Z2924,Z2924⟩⟩,⟨⟨Z487,(R (R Z4419 u63 63) u127 127),Z487,Z487⟩,⟨Z1373,(R (R Z5326 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2145,(R Z5914 u28 28),Z2145,Z2145⟩,⟨(R u126 Z3301 126),(R Z6845 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4727 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5453 u63 63) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6120,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3500,(R Z7023 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R Z7596 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4935,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1885,Z5670,Z1885,Z1885⟩,⟨(R u85 Z2761 85),(R Z6494 u28 28),(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4042,(R Z7814 u108 108),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1219 84),Z5218,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2035,Z5784,Z2035,Z2035⟩,⟨(R u121 Z2953 121),Z6670,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4511 u63 63) u127 127),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1422 84),Z5357,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z5990 u28 28),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3331,(R Z6870 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R (R Z4783 u63 63) u127 127),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u65 Z1692 65),(R (R Z5493 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z6172,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,(R (R Z7133 u28 28) u108 108),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3618,(R Z7258 u99 99),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),(R (R Z4825 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,Z5549,Z1744,Z1744⟩,⟨Z2613,Z6264,Z2613,Z2613⟩⟩,⟨⟨Z269,Z3809,(R Z7715 u99 99),Z269⟩,⟨Z1076,Z4996,Z1076,Z1076⟩,⟨(R Z1923 u69 69),(R (R Z5707 u63 63) u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2850 u63 63),(R Z6546 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z440,Z4227,Z440,Z440⟩,⟨(R u121 Z1271 121),(R (R Z5276 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,(R (R Z5842 u63 63) u127 127),Z2071,Z2071⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6747,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z609,(R (R Z4645 u63 63) u127 127),Z609,Z609⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z5392,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨Z2313,Z6034,Z2313,Z2313⟩,⟨Z3388,Z6900,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3668,(R (R Z7358 u28 28) u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,(R (R Z4858 u63 63) u127 127),Z909,Z909⟩,⟨Z1763,(R (R Z5597 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u116 Z2695 116),(R Z6374 u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3861,(R (R Z7749 u28 28) u99 99),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R (R Z5035 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1962,(R (R Z5742 u63 63) u127 127),Z1962,Z1962⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6580,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z473,Z4322,Z473,Z473⟩,⟨(R Z1336 u94 94),(R (R Z5309 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5861 u63 63) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u116 Z3115 116),(R Z6811 u99 99),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4690 u63 63) u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1581,(R (R Z5414 u63 63) u127 127),Z1581,Z1581⟩,⟨(R Z2425 u63 63),Z6077,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3446,(R Z6995 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R Z7547 u99 99),(R u65 Z66 65)⟩,⟨(R u84 Z998 84),Z4887,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1833,Z5650,Z1833,Z1833⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6422 u99 99),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3927,(R (R Z7778 u99 99) u108 108),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1202,Z5198,Z1202,Z1202⟩,⟨(R u7 Z1993 7),Z5772,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2936 57),(R Z6634 u99 99),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z491,Z4455,Z491,Z491⟩,⟨Z1379,Z5336,Z1379,Z1379⟩,⟨(R Z2161 u46 46),Z5958,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3305 126),Z6851,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u80 Z796 80),Z4739,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u80 Z1640 80),Z5466,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2489 80),(R Z6132 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3506,Z7067,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3763,(R Z7605 u99 99),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4944,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1897,(R (R Z5686 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u126 Z2803 126),Z6504,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4071,(R Z7826 u99 99),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1223,(R (R Z5246 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2047,(R (R Z5788 u63 63) u127 127),Z2047,Z2047⟩,⟨(R u121 Z2957 121),Z6688,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z550,(R (R Z4551 u63 63) u127 127),Z550,Z550⟩,⟨Z1426,Z5363,Z1426,Z1426⟩,⟨Z2254,Z5998,Z2254,Z2254⟩,⟨Z3341,(R Z6878 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z819 1),Z4791,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1704 65),(R (R Z5498 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),(R Z6196 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,(R (R Z7154 u99 99) u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R (R Z7274 u99 99) u108 108),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),(R (R Z4837 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1751,(R (R Z5565 u63 63) u127 127),Z1751,Z1751⟩,⟨Z2632,Z6272,Z2632,Z2632⟩⟩,⟨⟨Z287,Z3825,(R (R Z7734 u28 28) u99 99),Z287⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),Z5006,(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨Z1931,Z5715,Z1931,Z1931⟩,⟨Z2863,(R Z6552 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z453,(R (R Z4251 u63 63) u127 127),Z453,Z453⟩,⟨(R u121 Z1279 121),Z5293,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2075,Z5848,Z2075,Z2075⟩,⟨(R u57 Z3033 57),Z6756,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z625,Z4651,Z625,Z625⟩,⟨Z1485,Z5397,Z1485,Z1485⟩,⟨(R (R Z2320 u46 46) u61 61),Z6048,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3415,Z6923,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R Z7494 u99 99),(R u1 Z38 1)⟩,⟨Z935,Z4863,Z935,Z935⟩,⟨(R Z1789 u43 43),Z5615,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6382,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3866,(R Z7754 u28 28),(R u7 Z309 7)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5042,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R Z1971 u110 110),Z5748,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u116 Z2911 116),(R Z6588 u108 108),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z479,Z4350,Z479,Z479⟩,⟨(R Z1340 u94 94),Z5315,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5866,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4707 u63 63) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5427,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2429,Z6084,Z2429,Z2429⟩,⟨Z3454,Z7004,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R Z7581 u99 99),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4895,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1857,Z5659,Z1857,Z1857⟩,⟨(R (R Z2740 u54 54) u61 61),Z6430,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4002,(R Z7787 u108 108),(R u7 Z338 7)⟩,⟨(R Z1207 u20 20),Z5206,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2007 71),Z5776,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2945 57),(R Z6642 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z514,Z4474,Z514,Z514⟩,⟨Z1386,Z5347,Z1386,Z1386⟩,⟨(R (R Z2185 u108 108) u110 110),Z5966,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3318,(R Z6856 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z800 80),Z4746,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u80 Z1652 80),Z5471,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2507,(R Z6141 u99 99),Z2507,Z2507⟩,⟨Z3533,(R Z7088 u99 99),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3778,(R Z7615 u99 99),(R u84 Z181 84)⟩,⟨(R u85 Z1053 85),Z4950,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1902,(R (R Z5692 u63 63) u127 127),Z1902,Z1902⟩,⟨(R u126 Z2812 126),Z6512,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4098,(R Z7845 u108 108),(R u1 Z392 1)⟩,⟨(R u84 Z1227 84),Z5256,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2054,Z5824,Z2054,Z2054⟩,⟨(R u121 Z2961 121),Z6713,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 Z573 80),Z4570,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1430,Z5369,Z1430,Z1430⟩,⟨Z2258,Z6006,Z2258,Z2258⟩,⟨Z3355,Z6885,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),Z4797,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1720,Z5506,Z1720,Z1720⟩,⟨Z2556,Z6216,Z2556,Z2556⟩,⟨Z3594,(R Z7208 u99 99),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R Z7289 u108 108),(R u65 Z22 65)⟩,⟨(R u84 Z901 84),Z4843,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1755,(R (R Z5576 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u116 Z2643 116),Z6292,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z291,Z3830,(R Z7740 u28 28),Z291⟩,⟨(R u85 Z1112 85),Z5013,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5732,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2874,(R Z6558 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z459,Z4286,Z459,Z459⟩,⟨Z1296,Z5299,Z1296,Z1296⟩,⟨Z2079,(R (R Z5852 u63 63) u127 127),Z2079,Z2079⟩,⟨(R u121 Z3059 121),Z6761,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z644,Z4666,Z644,Z644⟩,⟨Z1553,(R (R Z5402 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2342 u110 110),Z6060,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3425,(R Z6961 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R Z7526 u28 28),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),Z4876,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1819,(R (R Z5637 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u116 Z2703 116),Z6400,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3875,(R Z7762 u28 28),(R u7 Z316 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5047,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R Z1976 u110 110),(R (R Z5752 u63 63) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2920,(R Z6604 u99 99),Z2920,Z2920⟩⟩,⟨⟨Z483,(R (R Z4367 u63 63) u127 127),Z483,Z483⟩,⟨Z1361,Z5320,Z1361,Z1361⟩,⟨(R u121 Z2128 121),(R (R Z5870 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3200 126),(R (R Z6841 u28 28) u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4718 u63 63) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1606,Z5446,Z1606,Z1606⟩,⟨Z2454,Z6102,Z2454,Z2454⟩,⟨Z3489,(R Z7017 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R Z7591 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1007 84),Z4901,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1871,Z5665,Z1871,Z1871⟩,⟨(R u85 Z2749 85),Z6438,(R u85 Z2749 85),(R u85 Z2749 85)⟩⟩,⟨⟨(R u71 Z361 71),Z4026,(R (R Z7799 u99 99) u108 108),(R u71 Z361 71)⟩,⟨Z1212,Z5212,Z1212,Z1212⟩,⟨(R u71 Z2019 71),Z5780,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),Z6654,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4494,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1391,Z5352,Z1391,Z1391⟩,⟨(R u107 Z2234 107),Z5978,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3325,(R Z6864 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z804 80),Z4774,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u1 Z1666 1),Z5488,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),Z6150,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,(R Z7118 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3786,(R Z7692 u28 28),(R u84 Z187 84)⟩,⟨(R u85 Z1060 85),Z4972,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1909,Z5698,Z1909,Z1909⟩,⟨(R u126 Z2818 126),Z6524,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4118 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),Z5263,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2059,(R (R Z5831 u63 63) u127 127),Z2059,Z2059⟩,⟨Z2965,(R Z6727 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u80 Z578 80),Z4581,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u84 Z1435 84),Z5375,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2262,(R Z6014 u108 108),Z2262,Z2262⟩,⟨Z3373,(R Z6891 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z4807,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1729,Z5517,Z1729,Z1729⟩,⟨(R Z2585 u54 54),Z6238,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3609,(R Z7223 u108 108),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R Z7251 u28 28),(R u1 Z6 1)⟩,⟨Z882,Z4819,Z882,Z882⟩,⟨Z1740,(R (R Z5541 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u116 Z2602 116),(R Z6254 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z247,Z3805,(R Z7708 u108 108),Z247⟩,⟨(R u85 (R Z1073 u69 69) 85),Z4989,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R Z1920 u69 69),(R (R Z5704 u63 63) u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2838,(R Z6538 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z430 65),Z4215,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),Z5272,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2068,Z5838,Z2068,Z2068⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6743,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4623,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1440 84),(R (R Z5381 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2295,Z6028,Z2295,Z2295⟩,⟨Z3384,Z6896,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R Z7354 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),Z4852,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1760,(R (R Z5585 u63 63) u127 127),Z1760,Z1760⟩,⟨(R Z2665 u99 99),(R Z6362 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R Z296 u69 69),Z3858,(R Z7745 u28 28),(R Z296 u69 69)⟩,⟨Z1129,(R (R Z5020 u63 63) u127 127),Z1129,Z1129⟩,⟨Z1956,Z5739,Z1956,Z1956⟩,⟨Z2888,(R Z6574 u99 99),Z2888,Z2888⟩⟩,⟨⟨Z469,Z4306,Z469,Z469⟩,⟨Z1317,(R (R Z5306 u63 63) u127 127),Z1317,Z1317⟩,⟨(R u57 Z2089 57),Z5858,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6799 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4682,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1577 u63 63),Z5410,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2405,Z6070,Z2405,Z2405⟩,⟨Z3441,(R Z6992 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,Z7534,(R u65 Z63 65)⟩,⟨(R u84 Z952 84),Z4884,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1827,(R (R Z5646 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6412 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3881,(R Z7772 u108 108),(R u71 Z328 71)⟩,⟨Z1182,Z5054,Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z5769,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2928,Z6628,Z2928,Z2928⟩⟩,⟨⟨Z488,Z4430,Z488,Z488⟩,⟨Z1374,Z5330,Z1374,Z1374⟩,⟨Z2151,(R Z5926 u99 99),Z2151,Z2151⟩,⟨(R u126 Z3302 126),(R Z6847 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4729 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z5459,Z1637,Z1637⟩,⟨(R (R Z2479 u16 16) u64 64),Z6126,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3501,Z7039,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,Z7597,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1013 84),Z4940,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1893,(R (R Z5671 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u85 Z2764 85),(R Z6496 u28 28),(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4046 u63 63) u127 127),(R (R Z7819 u99 99) u108 108),(R u71 Z366 71)⟩,⟨(R u84 Z1220 84),Z5220,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2041,(R (R Z5785 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u121 Z2954 121),Z6672,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4539,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1423,Z5359,Z1423,Z1423⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z5992 u28 28),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3333,Z6871,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R Z809 u79 79) 80),Z4787,(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨(R u65 Z1694 65),Z5494,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z6180,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z7136 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R Z7265 u99 99),(R u1 Z14 1)⟩,⟨(R Z888 u20 20),Z4826,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1746,(R (R Z5550 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2626,(R Z6266 u99 99),Z2626,Z2626⟩⟩,⟨⟨Z270,Z3818,(R Z7723 u108 108),Z270⟩,⟨Z1088,Z4998,Z1088,Z1088⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨Z2852,(R Z6548 u28 28),Z2852,Z2852⟩⟩,⟨⟨Z443,Z4231,Z443,Z443⟩,⟨(R u121 Z1274 121),Z5286,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2072,Z5843,Z2072,Z2072⟩,⟨Z3018,Z6751,Z3018,Z3018⟩⟩,⟨⟨Z615,(R (R Z4646 u63 63) u127 127),Z615,Z615⟩,⟨(R (R Z1470 u30 30) u61 61),Z5393,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6036,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3390,(R Z6910 u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R Z7370 u99 99),Z35⟩,⟨Z910,Z4860,Z910,Z910⟩,⟨Z1764,Z5606,Z1764,Z1764⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6376 u99 99),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3862,(R (R (R Z7750 u28 28) u99 99) u108 108),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),Z5036,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1963,Z5745,Z1963,Z1963⟩,⟨(R u116 Z2905 116),Z6582,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z476,Z4330,Z476,Z476⟩,⟨(R Z1337 u94 94),Z5310,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 Z2115 121),(R (R Z5862 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3120 u108 108),Z6813,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4691 u63 63) u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1584,Z5415,Z1584,Z1584⟩,⟨(R (R Z2426 u43 43) u63 63),Z6078,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3449,(R Z6996 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R (R Z7548 u99 99) u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R (R Z4888 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1836,(R (R Z5651 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6424 u99 99),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z334,Z3974,(R Z7779 u99 99),Z334⟩,⟨(R Z1203 u20 20),Z5200,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1995 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),(R Z6636 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z492,Z4462,Z492,Z492⟩,⟨Z1381,Z5338,Z1381,Z1381⟩,⟨(R Z2162 u46 46),Z5960,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u126 Z3306 126),(R Z6852 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z797 80),Z4741,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u80 Z1642 80),Z5467,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2490 80),Z6134,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3527,Z7082,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3764,(R Z7608 u108 108),(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),Z4946,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1898,Z5687,Z1898,Z1898⟩,⟨(R u126 Z2806 126),(R Z6506 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4074,(R (R Z7827 u99 99) u108 108),(R u71 Z370 71)⟩,⟨Z1224,Z5248,Z1224,Z1224⟩,⟨Z2048,Z5819,Z2048,Z2048⟩,⟨(R u121 Z2958 121),(R Z6698 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z555,Z4562,Z555,Z555⟩,⟨Z1427,Z5365,Z1427,Z1427⟩,⟨Z2255,Z6000,Z2255,Z2255⟩,⟨Z3351,(R Z6880 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z825 1),Z4792,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1706 u99 99),Z5499,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2548 121),Z6200,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R Z7155 u99 99),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R Z7275 u99 99),(R u1 Z18 1)⟩,⟨Z895,Z4838,Z895,Z895⟩,⟨Z1752,Z5568,Z1752,Z1752⟩,⟨(R Z2634 u52 52),Z6274,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z288,Z3827,(R Z7735 u28 28),Z288⟩,⟨(R u85 Z1103 85),Z5008,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1937,(R (R Z5716 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2864,(R (R Z6553 u28 28) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z454,Z4263,Z454,Z454⟩,⟨(R u121 Z1280 121),Z5294,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2076,(R (R Z5849 u63 63) u127 127),Z2076,Z2076⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6757 u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z631,Z4654,Z631,Z631⟩,⟨(R u85 Z1487 85),Z5398,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2332,Z6050,Z2332,Z2332⟩,⟨Z3420,Z6926,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R Z7515 u99 99),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z4865,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1790 u43 43),(R (R Z5616 u63 63) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2700 116),(R Z6386 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3868,(R (R Z7755 u28 28) u108 108),(R u7 Z312 7)⟩,⟨(R u71 Z1163 71),Z5043,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1972 u110 110),(R (R Z5749 u63 63) u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2912,Z6592,Z2912,Z2912⟩⟩,⟨⟨Z480,Z4358,Z480,Z480⟩,⟨Z1341,Z5316,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5867 u63 63) u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6835 u108 108),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z680 80),Z4710,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1603 u79 79) u127 127),Z5429,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u107 Z2432 107),(R Z6086 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3456,(R Z7005 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z7588 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z1004 84),(R (R Z4897 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u116 Z1860 116),Z5660,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z6432,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4010,Z7790,(R u7 Z340 7)⟩,⟨(R Z1208 u20 20),(R (R Z5207 u63 63) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2012 71),Z5777,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),(R Z6644 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4482,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1388,Z5348,Z1388,Z1388⟩,⟨(R Z2187 u110 110),Z5968,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3319,Z6858,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z801 80),Z4749,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1654 u94 94),(R (R Z5472 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2509 57),(R Z6142 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,(R Z7091 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3780,(R Z7623 u108 108),(R u84 Z183 84)⟩,⟨(R u85 Z1054 85),(R (R Z4951 u63 63) u127 127),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨Z1903,Z5694,Z1903,Z1903⟩,⟨(R u126 Z2813 126),Z6514,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4106,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,(R (R Z5257 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2055,Z5826,Z2055,Z2055⟩,⟨(R u121 Z2962 121),(R Z6721 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z574,Z4574,Z574,Z574⟩,⟨(R u84 Z1431 84),Z5371,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2259,Z6008,Z2259,Z2259⟩,⟨Z3357,Z6887,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4798 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1723,(R (R Z5507 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2560,(R Z6218 u108 108),Z2560,Z2560⟩,⟨Z3595,(R Z7211 u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R Z7313 u99 99),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),Z4845,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1756,(R (R Z5580 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u116 Z2644 116),Z6350,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z292,Z3832,(R (R Z7741 u28 28) u99 99),Z292⟩,⟨Z1114,Z5015,Z1114,Z1114⟩,⟨(R (R Z1950 u46 46) u54 54),Z5734,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2875 u127 127),(R Z6560 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z461,Z4290,Z461,Z461⟩,⟨(R (R Z1310 u28 28) u30 30),Z5301,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2080,Z5853,Z2080,Z2080⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6769 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z4670 u63 63) u127 127),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1554,Z5403,Z1554,Z1554⟩,⟨(R Z2344 u110 110),(R Z6061 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3427,(R Z6964 u99 99),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R (R Z7527 u28 28) u108 108),(R u1 Z43 1)⟩,⟨Z943,Z4879,Z943,Z943⟩,⟨Z1820,Z5638,Z1820,Z1820⟩,⟨(R u116 Z2704 116),Z6406,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3876,(R (R Z7763 u28 28) u108 108),(R u7 Z317 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5050 u63 63) u127 127),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z1977,Z5762,Z1977,Z1977⟩,⟨(R u116 Z2921 116),Z6606,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z484,Z4374,Z484,Z484⟩,⟨(R Z1364 u28 28),Z5321,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2136,(R (R Z5871 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u126 Z3201 126),(R Z6842 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4719 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5447,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2459,Z6108,Z2459,Z2459⟩,⟨Z3491,(R (R Z7018 u99 99) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3753,(R Z7592 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4902 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1876,Z5666,Z1876,Z1876⟩,⟨(R u85 Z2755 85),Z6440,(R u85 Z2755 85),(R u85 Z2755 85)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4030,(R Z7800 u99 99),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1213 84),Z5214,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2023 71),Z5781,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2950 121),Z6656,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z522,Z4498,Z522,Z522⟩,⟨Z1392,Z5353,Z1392,Z1392⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),Z5980,(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3326,(R (R Z6865 u99 99) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R Z805 u79 79) 80),Z4776,(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨(R u1 Z1672 1),Z5489,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z6156 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z7129 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z189,Z3787,(R (R Z7693 u28 28) u108 108),Z189⟩,⟨(R u85 Z1064 85),Z4973,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1911,Z5700,Z1911,Z1911⟩,⟨Z2821,Z6530,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4119 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5264,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,Z5833,Z2061,Z2061⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6734,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z580,Z4582,Z580,Z580⟩,⟨Z1436,Z5376,Z1436,Z1436⟩,⟨(R Z2263 u43 43),(R Z6016 u108 108),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3375,Z6892,Z3375,Z3375⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z4809,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1734,Z5519,Z1734,Z1734⟩,⟨(R (R Z2586 u52 52) u54 54),Z6240,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3611,(R Z7241 u99 99),Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R Z7252 u28 28),(R u1 Z7 1)⟩,⟨Z883,Z4822,Z883,Z883⟩,⟨Z1741,Z5544,Z1741,Z1741⟩,⟨Z2605,(R Z6256 u28 28),Z2605,Z2605⟩⟩,⟨⟨Z267,Z3806,(R Z7713 u99 99),Z267⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z4990 u63 63) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R Z1921 u69 69),Z5705,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2848,(R (R Z6542 u28 28) u99 99),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z431 65),Z4223,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),Z5273,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2069,Z5839,Z2069,Z2069⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6744 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z599,Z4634,Z599,Z599⟩,⟨Z1443,Z5390,Z1443,Z1443⟩,⟨Z2308,Z6030,Z2308,Z2308⟩,⟨Z3385,(R Z6897 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R (R Z7355 u28 28) u99 99),(R u65 Z32 65)⟩,⟨Z907,Z4856,Z907,Z907⟩,⟨Z1761,(R (R Z5586 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u116 Z2693 116),Z6368,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3859,(R Z7747 u28 28),(R Z297 u69 69)⟩,⟨(R u7 Z1135 7),Z5032,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,Z5740,Z1957,Z1957⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6576 u99 99),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z470,(R (R Z4310 u63 63) u127 127),Z470,Z470⟩,⟨Z1322,Z5307,Z1322,Z1322⟩,⟨(R u57 Z2093 57),(R (R Z5859 u63 63) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6802 u108 108),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z652,Z4683,Z652,Z652⟩,⟨(R Z1579 u63 63),(R (R Z5411 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2422 u43 43) u63 63),(R Z6074 u99 99),(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3443,(R Z6993 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,(R Z7535 u108 108),(R u65 Z64 65)⟩,⟨Z958,Z4885,Z958,Z958⟩,⟨Z1829,Z5648,Z1829,Z1829⟩,⟨(R u116 Z2709 116),Z6416,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3895,Z7775,(R u71 Z329 71)⟩,⟨Z1191,(R (R Z5055 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u7 Z1990 7),Z5770,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2933 57),(R Z6630 u99 99),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z489,Z4431,Z489,Z489⟩,⟨Z1375,Z5333,Z1375,Z1375⟩,⟨(R Z2157 u46 46),Z5954,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3303 126),Z6848,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4730 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1638 80),Z5462,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6128,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3503,Z7040,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3760,(R Z7601 u108 108),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4941,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1894,Z5683,Z1894,Z1894⟩,⟨Z2766,Z6500,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z367 71),Z4058,(R (R Z7823 u99 99) u108 108),(R u71 Z367 71)⟩,⟨(R u84 Z1221 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2042,Z5786,Z2042,Z2042⟩,⟨(R u121 Z2955 121),(R Z6674 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z546,Z4542,Z546,Z546⟩,⟨Z1424,Z5361,Z1424,Z1424⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5994,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3335,(R Z6874 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z811,Z4788,Z811,Z811⟩,⟨(R u65 Z1695 65),Z5495,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z6184,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,(R Z7148 u108 108),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7268 u108 108),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),Z4828,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1749,Z5562,Z1749,Z1749⟩,⟨Z2630,(R Z6268 u99 99),Z2630,Z2630⟩⟩,⟨⟨Z272,Z3823,(R Z7727 u108 108),Z272⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R Z5001 u63 63) u127 127),(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨Z1925,Z5713,Z1925,Z1925⟩,⟨Z2854,(R Z6549 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z446,Z4239,Z446,Z446⟩,⟨(R u121 Z1276 121),Z5290,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2073,Z5845,Z2073,Z2073⟩,⟨(R u57 Z3020 57),(R Z6754 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z620,(R (R Z4647 u63 63) u127 127),Z620,Z620⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),Z5395,(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6040,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3412,(R Z6913 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R (R Z7379 u99 99) u108 108),(R u1 Z36 1)⟩,⟨Z915,Z4861,Z915,Z915⟩,⟨(R Z1787 u43 43),(R (R Z5607 u63 63) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2697 116),Z6378,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3863,(R (R Z7751 u28 28) u99 99),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z5038,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1966,(R (R Z5746 u63 63) u127 127),Z1966,Z1966⟩,⟨(R u116 Z2909 116),Z6584,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z477,Z4342,Z477,Z477⟩,⟨Z1338,(R (R Z5311 u63 63) u127 127),Z1338,Z1338⟩,⟨(R u121 Z2117 121),Z5864,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6814 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4702,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1590,(R (R Z5416 u63 63) u127 127),Z1590,Z1590⟩,⟨(R (R Z2427 u43 43) u63 63),Z6080,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3451,(R (R Z6997 u28 28) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R Z7557 u108 108),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4892,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1839 u52 52),(R (R Z5652 u63 63) u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2713 116),Z6426,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3982,(R Z7781 u99 99),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),Z5203,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1996 7),Z5774,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),(R (R Z6638 u99 99) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,(R (R Z4466 u63 63) u127 127),Z493,Z493⟩,⟨Z1384,(R (R Z5339 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2171,Z5962,Z2171,Z2171⟩,⟨(R Z3315 u127 127),Z6853,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u80 Z798 80),Z4743,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u80 Z1649 80),Z5468,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2500 80),Z6136,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3530,Z7084,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3775,(R Z7613 u99 99),(R Z166 u20 20)⟩,⟨(R u85 Z1050 85),Z4947,(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨Z1899,Z5689,Z1899,Z1899⟩,⟨(R u126 Z2807 126),(R Z6508 u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z387,Z4082,(R (R Z7829 u99 99) u108 108),Z387⟩,⟨(R u84 Z1225 84),Z5251,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2052,Z5821,Z2052,Z2052⟩,⟨(R u121 Z2959 121),(R Z6700 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z561,Z4563,Z561,Z561⟩,⟨(R u84 Z1428 84),Z5366,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2256,(R Z6002 u99 99),Z2256,Z2256⟩,⟨Z3352,Z6882,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z827 1),Z4793,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,(R (R Z5502 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u121 Z2550 121),(R Z6208 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,(R Z7163 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7283 u108 108),(R u65 Z19 65)⟩,⟨Z897,Z4839,Z897,Z897⟩,⟨Z1753,(R (R Z5571 u63 63) u127 127),Z1753,Z1753⟩,⟨(R Z2635 u52 52),Z6276,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z289,Z3828,(R Z7736 u28 28),Z289⟩,⟨(R u85 Z1105 85),Z5010,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5730,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2872 u127 127),(R (R Z6554 u28 28) u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z456,Z4266,Z456,Z456⟩,⟨Z1282,Z5296,Z1282,Z1282⟩,⟨Z2077,Z5850,Z2077,Z2077⟩,⟨(R u121 Z3048 121),Z6759,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z632,Z4658,Z632,Z632⟩,⟨(R u85 Z1490 85),Z5399,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2336,Z6052,Z2336,Z2336⟩,⟨Z3422,Z6927,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R (R Z7524 u28 28) u99 99),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z4866,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1791 u43 43),Z5628,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6390,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3873,(R Z7758 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),Z5045,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1974 u110 110),Z5750,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2914,Z6600,Z2914,Z2914⟩⟩,⟨⟨Z481,Z4362,Z481,Z481⟩,⟨Z1352,Z5317,Z1352,Z1352⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5868 u63 63) u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3195 126),(R Z6839 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z683,Z4711,Z683,Z683⟩,⟨(R (R Z1604 u79 79) u127 127),Z5431,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u107 Z2438 107),Z6098,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3458,Z7010,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3741,(R Z7589 u28 28),Z88⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4899,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1863 116),Z5661,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),(R Z6434 u108 108),(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),Z4011,(R Z7793 u108 108),(R u7 Z341 7)⟩,⟨(R u84 Z1209 84),Z5210,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2013 71),(R (R Z5778 u63 63) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R Z6650 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z517 u43 43),Z4486,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1389,Z5350,Z1389,Z1389⟩,⟨(R (R Z2188 u108 108) u110 110),Z5974,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3321,(R Z6859 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u80 Z802 80),(R (R Z4750 u63 63) u127 127),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1659,Z5483,Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z6144 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R Z7097 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3782,(R (R Z7690 u28 28) u99 99),(R u84 Z184 84)⟩,⟨(R u85 Z1056 85),Z4964,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1905,Z5696,Z1905,Z1905⟩,⟨(R u126 Z2815 126),Z6516,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4107,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1232,Z5258,Z1232,Z1232⟩,⟨Z2057,(R (R Z5827 u63 63) u127 127),Z2057,Z2057⟩,⟨(R u121 Z2963 121),(R Z6724 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z575,Z4575,Z575,Z575⟩,⟨Z1432,(R (R Z5372 u63 63) u127 127),Z1432,Z1432⟩,⟨Z2260,Z6010,Z2260,Z2260⟩,⟨Z3359,Z6888,Z3359,Z3359⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z4803,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1724,(R (R Z5508 u63 63) u127 127),Z1724,Z1724⟩,⟨(R (R Z2581 u52 52) u54 54),Z6224,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3596,(R Z7217 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R Z7322 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z903 84),Z4846,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1757,Z5582,Z1757,Z1757⟩,⟨(R u116 Z2646 116),Z6352,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z293,Z3833,(R Z7742 u28 28),Z293⟩,⟨Z1118,Z5016,Z1118,Z1118⟩,⟨Z1951,Z5736,Z1951,Z1951⟩,⟨(R Z2876 u127 127),(R Z6566 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z462,Z4294,Z462,Z462⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5302 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2081,Z5854,Z2081,Z2081⟩,⟨Z3071,(R Z6772 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4671 u63 63) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1556,Z5404,Z1556,Z1556⟩,⟨(R Z2345 u110 110),(R Z6062 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3428,(R Z6982 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R Z7530 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),Z4881,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1822,Z5641,Z1822,Z1822⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6408,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3877,(R (R Z7765 u28 28) u108 108),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z5051,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),Z5764,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2922 116),Z6610,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z485,Z4382,Z485,Z485⟩,⟨Z1370,Z5323,Z1370,Z1370⟩,⟨Z2138,(R (R Z5872 u63 63) u127 127),Z2138,Z2138⟩,⟨(R u126 Z3204 126),(R Z6843 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4722,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5450,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6114,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3495,(R Z7019 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R (R Z7593 u28 28) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z4903 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1879,Z5668,Z1879,Z1879⟩,⟨Z2757,Z6446,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z363 71),Z4034,(R Z7808 u108 108),(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),Z5215,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2024 u99 99),(R (R Z5782 u63 63) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2951 121),(R Z6658 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4506,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1393,Z5355,Z1393,Z1393⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z5986,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3327,(R Z6866 u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),Z4777,(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R u1 Z1674 1),Z5490,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2521 57),Z6166,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3551,(R (R Z7130 u28 28) u99 99),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,Z7697,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 Z1067 85),Z4975,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1914,(R (R Z5701 u63 63) u127 127),Z1914,Z1914⟩,⟨Z2825,Z6532,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),Z4203,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),Z5266,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2062,(R (R Z5834 u63 63) u127 127),Z2062,Z2062⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6735,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u80 Z583 80),Z4583,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u84 Z1437 84),Z5377,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2264 u43 43),Z6018,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3378,Z6893,Z3378,Z3378⟩⟩,⟨⟨Z864,Z4810,Z864,Z864⟩,⟨Z1735,Z5530,Z1735,Z1735⟩,⟨(R u116 Z2589 116),Z6242,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3612,(R Z7244 u108 108),Z3612,Z3612⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41137 ok41137)
