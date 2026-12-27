import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s23786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117004865827602486) (lf 155653) (lf 155653)) (node (lf 12550840499) (lf 1130512369127571492) (lf 12550840499) (lf 12550840499)) (node (lf 1826911) (lf 999907975907491910) (lf 1826911) (lf 1826911)) (lf 1026932871938015243)) (node (node (lf 2214731789) (lf 8265042170506912530496) (lf 2214731789) (lf 2214731789)) (node (lf 106115624206496) (lf 882806691161735176) (lf 106115624206496) (lf 106115624206496)) (lf 1071983720075411622) (lf 109963645616186)) (node (node (lf 6375858207) (lf 8855419052257054507084) (lf 6375858207) (lf 6375858207)) (node (lf 4899528713) (lf 7010483405318030360596) (lf 4899528713) (lf 4899528713)) (lf 2023651) (lf 774704904928591900)) (node (node (lf 101166882275464) (lf 9150666050922397696102) (lf 101166882275464) (lf 101166882275464)) (node (lf 745555) (lf 7305766430581369323562) (lf 745555) (lf 745555)) (lf 3277083) (lf 7379535397975390371892))) (node (node (node (lf 872488965) (lf 1117015860944044086) (lf 872488965) (lf 872488965)) (node (lf 1098979476296204436) (lf 1130500274902138922) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15101313240) (lf 116558702215196)) (node (node (lf 14161191059) (lf 8855419045659984740416) (lf 14161191059) (lf 14161191059)) (node (lf 15235342531) (lf 7969885227341442498568) (lf 15235342531) (lf 15235342531)) (lf 13282196226605860028488) (lf 126456722931776)) (node (node (lf 6644129827) (lf 8265123246295321624660) (lf 6644129827) (lf 6644129827)) (node (lf 110514207752328) (lf 855771894291628058) (lf 110514207752328) (lf 110514207752328)) (lf 2039929) (lf 7379508371979579588652)) (node (node (lf 24741897609229) (lf 1130534357481406472) (lf 24741897609229) (lf 24741897609229)) (node (lf 48384216432660) (lf 972881985465417790) (lf 48384216432660) (lf 48384216432660)) (lf 3211569) (lf 918833287144243252))) (node (node (node (lf 11074183301) (lf 8412580091001303466042) (lf 11074183301) (lf 11074183301)) (node (lf 32438948806682) (lf 138002266783818) (lf 32438948806682) (lf 32438948806682)) (lf 1035953273856082082) (lf 123156845821996)) (node (node (lf 954862087519248530) (lf 8855355999663247949896) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 117111747289283) (lf 7305577262904345001996) (lf 117111747289283) (lf 117111747289283)) (lf 1957999) (lf 125358016593996)) (node (node (lf 15369281699) (lf 9150666041026793046100) (lf 15369281699) (lf 15369281699)) (node (lf 1679437) (lf 7010510435711887654948) (lf 1679437) (lf 1679437)) (lf 770110) (lf 9150503889449974857772)) (node (node (lf 1062944631225090188) (lf 137999849668630) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 999917876880851032) (lf 1777753) (lf 1777753)) (lf 3162443) (lf 1116991671688314932))) (node (node (node (lf 352267) (lf 9150539925943575281722) (lf 352267) (lf 352267)) (node (lf 12886466746) (lf 138002266128458) (lf 12886466746) (lf 12886466746)) (lf 1892455) (lf 12080463924)) (node (node (lf 15944730714125) (lf 1026930673317609544) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172895966150788) (lf 7010528436916257636364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507192107185) (lf 136354072559706)) (node (node (lf 15503515811) (lf 1026943867457142880) (lf 15503515811) (lf 15503515811)) (node (lf 1827015) (lf 972878685722574886) (lf 1827015) (lf 1827015)) (lf 3195149) (lf 8486529189186280128556)) (node (node (lf 11215908654132681342992) (lf 138001997414426) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1117015867454554312) (lf 7969903271426765963326) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3187075) (lf 1008911876090232886)))) (node (node (node (node (lf 286739) (lf 116555346772022) (lf 286739) (lf 286739)) (node (lf 12550824083) (lf 1130496976098770982) (lf 12550824083) (lf 12550824083)) (node (lf 6510338079) (lf 999910174930747466) (lf 6510338079) (lf 6510338079)) (lf 1008922871206674443)) (node (node (lf 3288473609) (lf 8043699256020504772672) (lf 3288473609) (lf 3288473609)) (node (lf 4765294659) (lf 999900281473581064) (lf 4765294659) (lf 4765294659)) (lf 62129454243941) (lf 123157785346106)) (node (node (lf 10625612834976808796176) (lf 8855446073854818779212) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7047028805) (lf 828753600833699860) (lf 7047028805) (lf 7047028805)) (lf 2056403) (lf 1080949679992520732)) (node (node (lf 90067113590792198824411146) (lf 137997836304392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 8781505956480817807402) (lf 14295916739) (lf 14295916739)) (lf 3211553) (lf 8486367063997741006900))) (node (node (node (lf 1409392645) (lf 1117018059967332406) (lf 1409392645) (lf 1409392645)) (node (lf 34088551858198) (lf 1130514568553513002) (lf 34088551858198) (lf 34088551858198)) (lf 1859683) (lf 126454307012636)) (node (node (lf 46732801187861) (lf 8855446067257749012544) (lf 46732801187861) (lf 46732801187861)) (node (lf 1613893) (lf 972852293282758664) (lf 1613893) (lf 1613893)) (lf 58830516477995) (lf 112163608428616)) (node (node (lf 15235063971) (lf 9150566961834990714964) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 107764488110106) (lf 1663051) (lf 1663051)) (lf 136905708437720) (lf 954857684640120876)) (node (node (lf 24741830492172) (lf 1130494775330652172) (lf 24741830492172) (lf 24741830492172)) (node (lf 1098997070630109380) (lf 891820490707484740) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3309887) (lf 8265096207105371308084))) (node (node (node (lf 188423) (lf 9150449853951027707962) (lf 188423) (lf 188423)) (node (lf 137451705688234) (lf 1130514569895690302) (lf 137451705688234) (lf 137451705688234)) (lf 57731139018789) (lf 131952938975276)) (node (node (lf 10256632915856606773254) (lf 954873079279550536) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907840344261) (lf 666609717644263436) (lf 125907840344261) (lf 125907840344261)) (lf 62129856897071) (lf 119860995244116)) (node (node (lf 15369347237) (lf 8855446081551400173658) (lf 15369347237) (lf 15369347237)) (node (lf 42336164282380) (lf 7231979450987862016036) (lf 42336164282380) (lf 42336164282380)) (lf 3227907) (lf 954857686116761644)) (node (node (lf 4228259887) (lf 138002265882646) (lf 4228259887) (lf 4228259887)) (node (lf 6510288969) (lf 1071978769453793374) (lf 6510288969) (lf 6510288969)) (lf 3211601) (lf 954865381221548086))) (node (node (node (lf 80999653353768227677749252) (lf 8855419042361449857082) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1564858) (lf 1130534363252768862) (lf 1564858) (lf 1564858)) (lf 61029808365607) (lf 12885426230)) (node (node (lf 10738704532) (lf 8855473093253559795784) (lf 10738704532) (lf 10738704532)) (node (lf 12027736542807803314182) (lf 891813890684928012) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175186096) (lf 131956428636256)) (node (node (lf 11208532105) (lf 9150621011627589025888) (lf 11208532105) (lf 11208532105)) (node (lf 6510190665) (lf 7231979452087373643814) (lf 6510190665) (lf 6510190665)) (lf 3162383) (lf 9150620983040286703660)) (node (node (lf 11216124835161333661712) (lf 138004682096666) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 136354476007624) (lf 999903577860980798) (lf 136354476007624) (lf 136354476007624)) (lf 13690830855) (lf 1116998268757737526)))) (node (node (node (node (lf 1204357) (lf 1026940568519524406) (lf 1204357) (lf 1204357)) (node (lf 3557179412) (lf 1130507971215212582) (lf 3557179412) (lf 3557179412)) (node (lf 15034212570) (lf 1071975465952804952) (lf 15034212570) (lf 15034212570)) (lf 1117015860944044043)) (node (node (lf 401425) (lf 8265096213702441074752) (lf 401425) (lf 401425)) (node (lf 5570650179) (lf 7453340364479616499720) (lf 5570650179) (lf 5570650179)) (lf 62129454243913) (lf 131953878499386)) (node (node (lf 15033704604) (lf 8855464088253328293964) (lf 15033704604) (lf 15033704604)) (node (lf 7047159881) (lf 101165002719252) (lf 7047159881) (lf 7047159881)) (lf 1728691) (lf 8855392004271011168284)) (node (node (lf 102266125508770) (lf 1130496974085505032) (lf 102266125508770) (lf 102266125508770)) (node (lf 1744981) (lf 972878686393663536) (lf 1744981) (lf 1744981)) (lf 3178789) (lf 8265042163909842763828))) (node (node (node (lf 4630814725) (lf 131948912394294) (lf 4630814725) (lf 4630814725)) (node (lf 16711688377) (lf 138001058758704) (lf 16711688377) (lf 16711688377)) (lf 7181492323) (lf 98967589650476)) (node (node (lf 117108525670547) (lf 8855473088855513284672) (lf 117108525670547) (lf 117108525670547)) (node (lf 55531042086981) (lf 5903624713299868942348) (lf 55531042086981) (lf 55531042086981)) (lf 58830449360938) (lf 125357748158536)) (node (node (lf 1351717) (lf 9150593983432754987092) (lf 1351717) (lf 1351717)) (node (lf 12175256454401242972170) (lf 828753601639006240) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 136905573990584) (lf 8043618180232095678508)) (node (node (lf 95119232770189) (lf 1130512367516958732) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376071239) (lf 107764488405060) (lf 6376071239) (lf 6376071239)) (lf 3227973) (lf 9150539922645040398388))) (node (node (node (lf 1188959098322862084) (lf 8265042167208377647162) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4362592315) (lf 1130512371275055172) (lf 4362592315) (lf 4362592315)) (lf 57181383196708) (lf 105565196386356)) (node (node (lf 50031738707987) (lf 981894677043822664) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377247941) (lf 909804095509053452) (lf 125908377247941) (lf 125908377247941)) (lf 16175194343) (lf 14227947604)) (node (node (lf 99517413499013) (lf 9150612001129799385178) (lf 99517413499013) (lf 99517413499013)) (node (lf 129756131049668) (lf 8781505953182282924068) (lf 129756131049668) (lf 129756131049668)) (lf 3326211) (lf 8486484153190006341676)) (node (node (lf 7449468971) (lf 137999446966298) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769429) (lf 8191237178713918963774) (lf 66526963769429) (lf 66526963769429)) (lf 3277145) (lf 1035930175722176566))) (node (node (node (lf 112711552966797) (lf 9150611983537613340730) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362584096) (lf 855758700152012808) (lf 4362584096) (lf 4362584096)) (lf 131407143526567) (lf 14630469686)) (node (node (lf 2214846491) (lf 9150666034429723279432) (lf 2214846491) (lf 2214846491)) (node (lf 15503777987) (lf 7231979437793722482700) (lf 15503777987) (lf 15503777987)) (lf 679987) (lf 131956697071716)) (node (node (lf 12416589989) (lf 1035953265735155812) (lf 12416589989) (lf 12416589989)) (node (lf 1513262256455483408) (lf 7453376409769309945894) (lf 1513262256455483408) (lf 1513262256455483408)) (lf 3293455) (lf 864790088797044788)) (node (node (lf 16174817457) (lf 1130507970812559392) (lf 16174817457) (lf 16174817457)) (node (lf 50033349713947) (lf 891820485338775620) (lf 50033349713947) (lf 50033349713947)) (lf 16643981323) (lf 1026930672914726966)))) (node (node (node (node (lf 1597587) (lf 1117012562409111606) (lf 1597587) (lf 1597587)) (node (lf 99517816152213) (lf 1130522264866586662) (lf 99517816152213) (lf 99517816152213)) (lf 6510338081) (lf 98966515908636)) (node (node (lf 1812127763) (lf 8265123235300205346880) (lf 1812127763) (lf 1812127763)) (node (lf 14161584323) (lf 7453367386077380771848) (lf 14161584323) (lf 14161584323)) (lf 66527500738633) (lf 116561118134336)) (node (node (lf 2617548835) (lf 9150621000632472748108) (lf 2617548835) (lf 2617548835)) (node (lf 110514274869385) (lf 101166210138134) (lf 110514274869385) (lf 110514274869385)) (lf 2007253) (lf 1026906484061798428)) (node (node (lf 12483649698) (lf 1130514566271811592) (lf 12483649698) (lf 12483649698)) (node (lf 48384216547396) (lf 8781505959779352690736) (lf 48384216547396) (lf 48384216547396)) (lf 3309863) (lf 9150485879449511854132))) (node (node (node (lf 13221568645) (lf 7527136375461634375738) (lf 13221568645) (lf 13221568645)) (node (lf 34638576050203) (lf 1130525564072607792) (lf 34638576050203) (lf 34638576050203)) (lf 15369789635) (lf 109962706092076)) (node (node (lf 117110136348821) (lf 7822338331533634011208) (lf 117110136348821) (lf 117110136348821)) (node (lf 97926681115941660810297348) (lf 6493920523659648335884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676941) (lf 136352864600136)) (node (node (lf 55528894341157) (lf 8855473099850629562452) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 7453367399271520305184) (lf 13758980291) (lf 13758980291)) (lf 16779215084) (lf 7822320301741961707564)) (node (node (lf 130303739076749) (lf 1130494775867523092) (lf 130303739076749) (lf 130303739076749)) (node (lf 5570617367) (lf 108864000032838) (lf 5570617367) (lf 5570617367)) (lf 3211591) (lf 8486511179185817124916))) (node (node (node (lf 13490004101) (lf 918836585679126586) (lf 13490004101) (lf 13490004101)) (node (lf 34638576148527) (lf 1130525565549002822) (lf 34638576148527) (lf 34638576148527)) (lf 1099008066820260004) (lf 119858847760436)) (node (node (lf 85232590957989897410068490) (lf 1008916274808094792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412670172896167502018) (lf 6272631652368769122316) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129856913457) (lf 125358956118106)) (node (node (lf 10846928735012479320070) (lf 1080983764853407834) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129756131000460) (lf 855785095410728998) (lf 129756131000460) (lf 129756131000460)) (lf 3227913) (lf 8412724198492798189612)) (node (node (lf 1450033) (lf 138000520839194) (lf 1450033) (lf 1450033)) (node (lf 123709622493385) (lf 7969885257028256448574) (lf 123709622493385) (lf 123709622493385)) (lf 3342697) (lf 900825483422728246))) (node (node (node (lf 112161730035853) (lf 1080966172667363386) (lf 112161730035853) (lf 112161730035853)) (node (lf 106115691323553) (lf 74773770223624) (lf 106115691323553) (lf 106115691323553)) (lf 131407143297191) (lf 868406)) (node (node (lf 2080595991) (lf 8855392030659290234956) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 882782499758440460) (lf 57729259987013) (lf 57729259987013)) (lf 2007267) (lf 136354877866086)) (node (node (lf 828759099600830600) (lf 1117018059967381604) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1728595) (lf 7010555475006696325162) (lf 1728595) (lf 1728595)) (lf 3277079) (lf 1035926877187260468)) (node (node (lf 3959857203) (lf 1130494776941264932) (lf 3959857203) (lf 3959857203)) (node (lf 137453853434066) (lf 909835983359918150) (lf 137453853434066) (lf 137453853434066)) (lf 1116987273641295879) (lf 981896874993221686))))) (node (node (node (node (node (lf 286725) (lf 1008922871206674486) (lf 286725) (lf 286725)) (node (lf 12148170915) (lf 1130514568150859812) (lf 12148170915) (lf 12148170915)) (node (lf 6510338139) (lf 1071965570348154950) (lf 6510338139) (lf 6510338139)) (lf 112157300195339)) (node (node (lf 3288473613) (lf 8412616123096857378880) (lf 3288473613) (lf 3288473613)) (node (lf 869299194036617376) (lf 891813890416492552) (lf 869299194036617376) (lf 869299194036617376)) (lf 1108012517094375590) (lf 112162668904506)) (node (node (lf 1318945) (lf 9150566957436944203852) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 7969714097152671875092) (lf 48933166964745) (lf 48933166964745)) (lf 2023635) (lf 900805692213346332)) (node (node (lf 101166882259080) (lf 1117024657037197418) (lf 101166882259080) (lf 101166882259080)) (node (lf 6107586627) (lf 7969849217236121141290) (lf 6107586627) (lf 6107586627)) (lf 3293467) (lf 8043618184630142189620))) (node (node (node (lf 1409359877) (lf 1035953265466703926) (lf 1409359877) (lf 1409359877)) (node (lf 34638307680295) (lf 138001058709546) (lf 34638307680295) (lf 34638307680295)) (lf 123709958062240) (lf 119857237147676)) (node (node (lf 115460667506835) (lf 8412724209487914467392) (lf 115460667506835) (lf 115460667506835)) (node (lf 14161633475) (lf 8191246156226359771144) (lf 14161633475) (lf 14161633475)) (lf 61030076801099) (lf 12885770304)) (node (node (lf 11208532131) (lf 8486484175180238897236) (lf 11208532131) (lf 11208532131)) (node (lf 972888033719779464) (lf 765702099425329178) (lf 972888033719779464) (lf 972888033719779464)) (lf 8121024600) (lf 8043591158634331406380)) (node (node (lf 26941055082509) (lf 137998104707084) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 999903583229689918) (lf 119311307530389) (lf 119311307530389)) (lf 3244337) (lf 8855355988668131672116))) (node (node (node (lf 13221666949) (lf 8486367067296275890234) (lf 13221666949) (lf 13221666949)) (node (lf 105015911276715) (lf 138003608961118) (lf 105015911276715) (lf 105015911276715)) (lf 1876069) (lf 125355869110316)) (node (node (lf 954862087049461892) (lf 8043735289215570313288) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125907840311491) (lf 7453151215494289850380) (lf 125907840311491) (lf 125907840311491)) (lf 62129856929895) (lf 126457528238156)) (node (node (lf 125905692565667) (lf 8412724223781565628506) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167996997) (lf 7010528450110397169700) (lf 5167996997) (lf 5167996997)) (lf 3162371) (lf 8043735273822407524396)) (node (node (lf 1062946280693858444) (lf 138000118136854) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510288981) (lf 118759604682840) (lf 6510288981) (lf 6510288981)) (lf 3195211) (lf 9150666023434607001652))) (node (node (node (lf 614411) (lf 8265123232001670463546) (lf 614411) (lf 614411)) (node (lf 12886466746) (lf 1130534361910591562) (lf 12886466746) (lf 12886466746)) (lf 61029942616135) (lf 131953475846196)) (node (node (lf 18143888187405) (lf 8855464086054305038408) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172896167501956) (lf 7010555458514021908492) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 16175186156) (lf 125359358771296)) (node (node (lf 15436406946) (lf 9150612004428334268512) (lf 15436406946) (lf 15436406946)) (node (lf 1958087) (lf 999900283486847014) (lf 1958087) (lf 1958087)) (lf 3244301) (lf 8855464070661142249516)) (node (node (lf 11216124826914795126800) (lf 138002265882650) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123159866671304) (lf 909831585313407038) (lf 123159866671304) (lf 123159866671304)) (lf 3219847) (lf 1026926274868150326)))) (node (node (node (node (lf 548883) (lf 1080980466318344246) (lf 548883) (lf 548883)) (node (lf 837768498751226002) (lf 1130500274633703462) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510338079) (lf 1071967769371410506) (lf 6510338079) (lf 6510338079)) (lf 1026937269984591883)) (node (node (lf 139273) (lf 8265060184905422045248) (lf 139273) (lf 139273)) (node (lf 5033730115) (lf 101164197412872) (lf 5033730115) (lf 5033730115)) (lf 66527500755045) (lf 125356808634426)) (node (node (lf 10625756950164884652048) (lf 9150593979034708475980) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899512329) (lf 882806691967041556) (lf 4899512329) (lf 4899512329)) (lf 2056371) (lf 8043618171436002656284)) (node (node (lf 90068884478223274941366282) (lf 1130491476527284232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 891806191687614506) (lf 14295916691) (lf 14295916691)) (lf 3244321) (lf 7527172400960118521908))) (node (node (node (lf 2483134469) (lf 126450951569462) (lf 2483134469) (lf 2483134469)) (node (lf 12953526453) (lf 1130525563669954602) (lf 12953526453) (lf 12953526453)) (lf 6913040483) (lf 10469851164)) (node (node (lf 10182836931262867980292) (lf 9150593972437638709312) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 46734412161093) (lf 999873891047030792) (lf 46734412161093) (lf 46734412161093)) (lf 60480320979018) (lf 116561655005256)) (node (node (lf 11476983971) (lf 8486511196778003169364) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 118759604551706) (lf 50032947060803) (lf 50032947060803)) (lf 136905708437688) (lf 1008900880973873196)) (node (node (lf 26391299260428) (lf 1130496974353940492) (lf 26391299260428) (lf 26391299260428)) (node (lf 1098997070630109332) (lf 909834889216999492) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3350935) (lf 8486457135990288580660))) (node (node (node (lf 319495) (lf 7527172404258653405242) (lf 319495) (lf 319495)) (node (lf 137451504287914) (lf 1130525565012131902) (lf 137451504287914) (lf 137451504287914)) (lf 57181383442500) (lf 136350985551916)) (node (node (lf 50029725442067) (lf 8855392028460266979400) (lf 50029725442067) (lf 50029725442067)) (node (lf 125908377215173) (lf 8781316788803793485836) (lf 125908377215173) (lf 125908377215173)) (lf 7449960551) (lf 123159530176596)) (node (node (lf 12148056197) (lf 9150593986731289870426) (lf 12148056197) (lf 12148056197)) (node (lf 112713566560397) (lf 7305766427282834440228) (lf 112713566560397) (lf 112713566560397)) (lf 3252619) (lf 8855392013067104190508)) (node (node (lf 7449485359) (lf 138003608223766) (lf 7449485359) (lf 7449485359)) (node (lf 8120967257) (lf 130854232637544) (lf 8120967257) (lf 8120967257)) (lf 3244369) (lf 981886979388424246))) (node (node (node (lf 81000833945388945089052676) (lf 8412724206189379584058) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1581121) (lf 138004682096744) (lf 1581121) (lf 1581121)) (lf 61029808136231) (lf 13422362678)) (node (node (lf 10738704524) (lf 9150620998433449492552) (lf 10738704524) (lf 10738704524)) (node (lf 13490512067) (lf 909828289194442764) (lf 13490512067) (lf 13490512067)) (lf 16175169712) (lf 136354475212896)) (node (node (lf 12416589991) (lf 1080987063388291168) (lf 12416589991) (lf 12416589991)) (node (lf 7583932489) (lf 7305766428382346068006) (lf 7583932489) (lf 7583932489)) (lf 3211535) (lf 1116987273641803820)) (node (node (lf 12953460909) (lf 1130494776672829472) (lf 12953460909) (lf 12953460909)) (node (lf 1117015867454554312) (lf 8781650082664010203198) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 15435874315) (lf 918844280247222326)))) (node (node (node (node (lf 1335429) (lf 1035947767908483126) (lf 1335429) (lf 1335429)) (node (lf 29140413874196) (lf 1130511269750145062) (lf 29140413874196) (lf 29140413874196)) (lf 1843297) (lf 125351439925259)) (node (node (lf 1204243) (lf 8412670166292385923136) (lf 1204243) (lf 1204243)) (node (lf 6644392003) (lf 8191210127429340741640) (lf 6644392003) (lf 6644392003)) (lf 66527500755017) (lf 136351925076026)) (node (node (lf 15033958561) (lf 9150611993433217990732) (lf 15033958561) (lf 15033958561)) (node (lf 5973286921) (lf 7969903248337021779988) (lf 5973286921) (lf 5973286921)) (lf 9224480056518695862450) (lf 9150539909450900865052)) (node (node (lf 11544125602) (lf 1130500272620437512) (lf 11544125602) (lf 11544125602)) (node (lf 48933972369429) (lf 101166881767472) (lf 48933972369429) (lf 48933972369429)) (lf 3162407) (lf 8486403092794760036404))) (node (node (node (lf 9463472261) (lf 136347495776310) (lf 9463472261) (lf 9463472261)) (node (lf 136352328261812) (lf 1130507971886301232) (lf 136352328261812) (lf 136352328261812)) (lf 7181459523) (lf 11543167020)) (node (node (lf 117110136283283) (lf 9150620994035402981440) (lf 117110136283283) (lf 117110136283283)) (node (lf 46734412128261) (lf 6051198665889813790732) (lf 46734412128261) (lf 46734412128261)) (lf 16175177957) (lf 126457259802696)) (node (node (lf 29140078338083) (lf 1026937270387376212) (lf 29140078338083) (lf 29140078338083)) (node (lf 12175328511995280900106) (lf 101165808025632) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 2056411) (lf 9150422824656682041388)) (node (node (lf 130303739125901) (lf 1130514566540247052) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376071191) (lf 1071964475802632260) (lf 6376071191) (lf 6376071191)) (lf 3260741) (lf 8265123228703135580212))) (node (node (node (lf 9740205138888510980100) (lf 7822338323837052616762) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35738356211743) (lf 1130525565414785092) (lf 35738356211743) (lf 35738356211743)) (lf 125909316706469) (lf 109963242962996)) (node (node (lf 85231410240267290920763402) (lf 8855419050058031251528) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289221) (lf 7010483400919983849484) (lf 117111747289221) (lf 117111747289221)) (lf 16108085478) (lf 131955623329876)) (node (node (lf 125906229502117) (lf 1035947768177016922) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713499443340) (lf 891802893152731172) (lf 112713499443340) (lf 112713499443340)) (lf 3350935) (lf 981879283881033772)) (node (node (lf 4228243495) (lf 137999715434522) (lf 4228243495) (lf 4228243495)) (node (lf 66526426865737) (lf 882809987549134910) (lf 66526426865737) (lf 66526426865737)) (lf 3318163) (lf 102261695397942))) (node (node (node (lf 94568470126724) (lf 1035930175990972474) (lf 94568470126724) (lf 94568470126724)) (node (lf 35738289045536) (lf 101164196773896) (lf 35738289045536) (lf 35738289045536)) (lf 127008828350631) (lf 15033172022)) (node (node (lf 2214846487) (lf 8043735291414593568844) (lf 2214846487) (lf 2214846487)) (node (lf 126457260597442) (lf 7305766414088694906892) (lf 126457260597442) (lf 126457260597442)) (lf 6577340466) (lf 136354743648356)) (node (node (lf 11879620745) (lf 8855473108646722584676) (lf 11879620745) (lf 11879620745)) (node (lf 1513271052548505616) (lf 891803992664358950) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 3326223) (lf 918833285130797108)) (node (node (lf 131954281685164) (lf 1130514567882424352) (lf 131954281685164) (lf 131954281685164)) (node (lf 51683154083914) (lf 909834883848290372) (lf 51683154083914) (lf 51683154083914)) (lf 954857684640038923) (lf 109958276907062)))) (node (node (node (node (lf 1597603) (lf 1026943867054456886) (lf 1597603) (lf 1597603)) (node (lf 1098979476296319140) (lf 1130525563401519142) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 6510288929) (lf 10469425180)) (node (node (lf 3422773267) (lf 8412697187890150195264) (lf 3422773267) (lf 3422773267)) (node (lf 15235326147) (lf 7969876220142187741192) (lf 15235326147) (lf 15235326147)) (lf 66528037642313) (lf 119859653066816)) (node (node (lf 2885984291) (lf 1080976068272013388) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125705) (lf 118759604551702) (lf 119310502125705) (lf 119310502125705)) (lf 2007221) (lf 1035913683316555804)) (node (node (lf 1417261) (lf 1130522262853320712) (lf 1417261) (lf 1417261)) (node (lf 48384216547348) (lf 972874283515314224) (lf 48384216547348) (lf 48384216547348)) (lf 3326247) (lf 7822338320538517733428))) (node (node (node (lf 10000375941) (lf 7822284280641524072506) (lf 10000375941) (lf 10000375941)) (node (lf 32439015923739) (lf 138000521297968) (lf 32439015923739) (lf 32439015923739)) (lf 15369789603) (lf 112161729380396)) (node (node (lf 117110136283269) (lf 8043699260418551283784) (lf 117110136283269) (lf 117110136283269)) (node (lf 112713432342723) (lf 828743704692031500) (lf 112713432342723) (lf 112713432342723)) (lf 15906676909) (lf 116561923440716)) (node (node (lf 10773132750418740527108) (lf 9150621005030519259220) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698520779) (lf 882793494874718240) (lf 14698520779) (lf 14698520779)) (lf 7449862207) (lf 8043681230626878980140)) (node (node (lf 792728653582860428) (lf 1130534358286712852) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375923735) (lf 1071965575314260038) (lf 6375923735) (lf 6375923735)) (lf 3227975) (lf 1008905279691817012))) (node (node (node (lf 13422895236) (lf 8265096210403906191418) (lf 13422895236) (lf 13422895236)) (node (lf 4228341815) (lf 138001997692998) (lf 4228341815) (lf 4228341815)) (lf 1099004218327990436) (lf 123157382692916)) (node (node (lf 1286173) (lf 8855446071655795523656) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 7010501415318493364236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7584210993) (lf 126458467762266)) (node (node (lf 10847144907794593103878) (lf 1117012562409242714) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663175) (lf 882806693175001126) (lf 1663175) (lf 1663175)) (lf 3260681) (lf 1008900881645305900)) (node (node (lf 62126769446959) (lf 16845832218) (lf 62126769446959) (lf 62126769446959)) (node (lf 136904298930389) (lf 8191246185913173721150) (lf 136904298930389) (lf 136904298930389)) (lf 3285391) (lf 918839882200645686))) (node (node (node (lf 918828892453707908) (lf 1116994970223198266) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106115288670369) (lf 7305631303900850290696) (lf 106115288670369) (lf 106115288670369)) (lf 135805189808295) (lf 16107044918)) (node (node (lf 4228112411) (lf 9150539935839179931724) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 8191246158425383026700) (lf 40136939708425) (lf 40136939708425)) (lf 2007251) (lf 16107044970)) (node (node (lf 101166882275492) (lf 9150666049822886068324) (lf 101166882275492) (lf 101166882275492)) (node (lf 696403) (lf 855785095679164458) (lf 696403) (lf 696403)) (lf 3162395) (lf 98963160481844)) (node (node (lf 3557187619) (lf 1130500274499485732) (lf 3557187619) (lf 3557187619)) (node (lf 137453853434058) (lf 8781560015069509140550) (lf 137453853434058) (lf 137453853434058)) (lf 102261695397895) (lf 1008918473160097846))))) (node (node (node (node (node (lf 548869) (lf 1026937269984591926) (lf 548869) (lf 548869)) (node (lf 12148170899) (lf 1130525563267301412) (lf 12148170899) (lf 12148170899)) (node (lf 6510338139) (lf 8191327257303536304202) (lf 6510338139) (lf 6510338139)) (lf 1080976068271767563)) (node (node (lf 139277) (lf 9150485886046581620800) (lf 139277) (lf 139277)) (node (lf 106115221553312) (lf 909828288926007304) (lf 106115221553312) (lf 106115221553312)) (lf 1108016365720617126) (lf 116560715481146)) (node (node (lf 53330676293661) (lf 8486511192379956658252) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259986953) (lf 720657311219318804) (lf 57729259986953) (lf 57729259986953)) (lf 2023603) (lf 1026906483658768412)) (node (node (lf 1400875) (lf 1130480481410842632) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 8191210146121038413866) (lf 6107586579) (lf 6107586579)) (lf 3326235) (lf 7527136372163099492404))) (node (node (node (lf 2483101701) (lf 125351439925302) (lf 2483101701) (lf 2483101701)) (node (lf 34638307581975) (lf 1130507971483648042) (lf 34638307581975) (lf 34638307581975)) (lf 15101313184) (lf 123155772080156)) (node (node (lf 1220629) (lf 8486511185782886891584) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 891787499989942280) (lf 15235375299) (lf 15235375299)) (lf 61030076801067) (lf 131954281152576)) (node (node (lf 11476967587) (lf 981901274113589332) (lf 11476967587) (lf 11476967587)) (node (lf 118760746303624) (lf 101166210138138) (lf 118760746303624) (lf 118760746303624)) (lf 991336) (lf 9150395803058917769260)) (node (node (lf 26391299309604) (lf 137998104739852) (lf 26391299309604) (lf 26391299309604)) (node (lf 117112149942421) (lf 104465953521726) (lf 117112149942421) (lf 117112149942421)) (lf 3309873) (lf 9150503893848021368884))) (node (node (node (lf 13221798021) (lf 864793390150582330) (lf 13221798021) (lf 13221798021)) (node (lf 1126004372998078634) (lf 138004682702958) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 57731139264581) (lf 126455380754476)) (node (node (lf 954862087519248516) (lf 8265096218100487585864) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 125908377182403) (lf 7969660049559096819724) (lf 125908377182403) (lf 125908377182403)) (lf 7584211051) (lf 131955086458956)) (node (node (lf 125906229436579) (lf 8486511200076538052698) (lf 125906229436579) (lf 125906229436579)) (node (lf 5167996941) (lf 7010555471708161441828) (lf 5167996941) (lf 5167996941)) (lf 3187075) (lf 8265096202707324796972)) (node (node (lf 3288719403) (lf 138001460477974) (lf 3288719403) (lf 3288719403)) (node (lf 5973385289) (lf 1071975470918910040) (lf 5973385289) (lf 5973385289)) (lf 3342667) (lf 900822184887795766))) (node (node (node (lf 1155085) (lf 8486484160886587736122) (lf 1155085) (lf 1155085)) (node (lf 12886466746) (lf 1130525566756962392) (lf 12886466746) (lf 12886466746)) (lf 61029942616103) (lf 136351522422836)) (node (node (lf 17594132365324) (lf 9150611991234194735176) (lf 17594132365324) (lf 17594132365324)) (node (lf 1630279) (lf 855785093665898508) (lf 1630279) (lf 1630279)) (lf 132507124990128) (lf 126458870415456)) (node (node (lf 11879637157) (lf 1035951066711900256) (lf 11879637157) (lf 11879637157)) (node (lf 1958111) (lf 101166210678822) (lf 1958111) (lf 1958111)) (lf 3260685) (lf 9150611975841031946284)) (node (node (lf 91882494649641645491191824) (lf 138003608223770) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136354476007636) (lf 972881980096708670) (lf 136354476007636) (lf 136354476007636)) (lf 12080021515) (lf 1035933474257109046)))) (node (node (node (node (lf 548899) (lf 1117009263874179126) (lf 548899) (lf 548899)) (node (lf 1482805) (lf 134702523793446) (lf 1482805) (lf 1482805)) (node (lf 778331) (lf 999917871512141912) (lf 778331) (lf 778331)) (lf 1080983764853276683)) (node (node (lf 3288604689) (lf 8486421113790339317824) (lf 3288604689) (lf 3288604689)) (node (lf 5033746499) (lf 1071957875511640072) (lf 5033746499) (lf 5033746499)) (lf 57731273498697) (lf 126456320278586)) (node (node (lf 123708011454621) (lf 8486529206778466173004) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333745221) (lf 891813891221798932) (lf 57730333745221) (lf 57730333745221)) (lf 1859795) (lf 8043645193033766928412)) (node (node (lf 90068884532267570048622602) (lf 1130493675550572552) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569923) (lf 8191327239711350259754) (lf 14698569923) (lf 14698569923)) (lf 3277089) (lf 7822320306140008218676))) (node (node (node (lf 4630618117) (lf 1080990361923141686) (lf 4630618117) (lf 4630618117)) (node (lf 136902151184565) (lf 138000118644778) (lf 136902151184565) (lf 136902151184565)) (lf 7181475939) (lf 131951865233436)) (node (node (lf 10182981046450943836164) (lf 1026926275271098432) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55530505183301) (lf 666609712141336588) (lf 55530505183301) (lf 55530505183301)) (lf 60480320978986) (lf 119860189937736)) (node (node (lf 12013887651) (lf 1008922871877861460) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 107759119400986) (lf 58829979623499) (lf 58829979623499)) (lf 1121531563521802424) (lf 1116987273641377836)) (node (node (lf 97318390292645) (lf 1130500272888872972) (lf 97318390292645) (lf 97318390292645)) (node (lf 1098995421161226388) (lf 972885284000301124) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178821) (lf 954862084163272756))) (node (node (node (lf 581639) (lf 7822320309438543102010) (lf 581639) (lf 581639)) (node (lf 1564735) (lf 138001460822078) (lf 1564735) (lf 1564735)) (lf 57181383442468) (lf 12080037940)) (node (node (lf 50031738724379) (lf 8265123239698251857992) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111478853765) (lf 765688905285713932) (lf 117111478853765) (lf 117111478853765)) (lf 7449960495) (lf 125358553464916)) (node (node (lf 15369412773) (lf 8486529214475047567450) (lf 15369412773) (lf 15369412773)) (node (lf 130305886871693) (lf 7969849213937586257956) (lf 130305886871693) (lf 130305886871693)) (lf 3260675) (lf 9150539918246993887276)) (node (node (lf 3154468903) (lf 16845176854) (lf 3154468903) (lf 3154468903)) (node (lf 8120901705) (lf 7305793463174249873470) (lf 8120901705) (lf 8120901705)) (lf 3260753) (lf 1008908577555300406))) (node (node (node (lf 81000834017446539126980612) (lf 8486529196882861523002) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35738356162593) (lf 5460866824533992112136) (lf 35738356162593) (lf 35738356162593)) (lf 495453140528414790) (lf 13690830902)) (node (node (lf 10537304204) (lf 1080973869248757832) (lf 10537304204) (lf 10537304204)) (node (lf 127007083520195) (lf 972878683977744396) (lf 127007083520195) (lf 127007083520195)) (lf 811091) (lf 126459138850916)) (node (node (lf 11879637129) (lf 1117015860944126048) (lf 11879637129) (lf 11879637129)) (node (lf 7584096333) (lf 855775195645329446) (lf 7584096333) (lf 7584096333)) (lf 3244303) (lf 9150666019036560490540)) (node (node (lf 16174686381) (lf 1130496975696117792) (lf 16174686381) (lf 16174686381)) (node (lf 1794139) (lf 1071961172301643838) (lf 1794139) (lf 1794139)) (lf 868363) (lf 954873077803057206)))) (node (node (node (node (lf 1597573) (lf 119853881704502) (lf 1597573) (lf 1597573)) (node (lf 3557064724) (lf 1130512369261789222) (lf 3557064724) (lf 3557064724)) (lf 6510338137) (lf 1080989262411497483)) (node (node (lf 1543675923) (lf 954868681233039424) (lf 1543675923) (lf 1543675923)) (node (lf 13356277955) (lf 855758702970912776) (lf 13356277955) (lf 13356277955)) (lf 66528037642341) (lf 109964048269376)) (node (node (lf 123158188531868) (lf 1035940071595622476) (lf 123158188531868) (lf 123158188531868)) (node (lf 7047028745) (lf 87967909806102) (lf 7047028745) (lf 7047028745)) (lf 2040053) (lf 1008892085552283676)) (node (node (lf 12483657899) (lf 138001058430984) (lf 12483657899) (lf 12483657899)) (node (lf 46734814781461) (lf 1071957878195994672) (lf 46734814781461) (lf 46734814781461)) (lf 3211559) (lf 900818888634728500))) (node (node (node (lf 10000343173) (lf 1117024657037197366) (lf 10000343173) (lf 10000343173)) (node (lf 1531963) (lf 1130512369932877872) (lf 1531963) (lf 1531963)) (lf 7181459491) (lf 102266124582956)) (node (node (lf 99516339626117) (lf 1080969471202246720) (lf 99516339626117) (lf 99516339626117)) (node (lf 97926090784102505085681668) (lf 6124985642184786214924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16175177933) (lf 13422641224)) (node (node (lf 55528894275619) (lf 9150611997831264501844) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175328519691929477130) (lf 7969849211738563002400) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 2056379) (lf 9150449846254446313516)) (node (node (lf 97318390243469) (lf 1130525561656688652) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973270551) (lf 972886383511928902) (lf 5973270551) (lf 5973270551)) (lf 3342661) (lf 8855419039062914973748))) (node (node (node (lf 9740205138888510980100) (lf 8043699252721969889338) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362592311) (lf 1130534361507938372) (lf 4362592311) (lf 4362592311)) (lf 130307497435301) (lf 112162266251316)) (node (node (lf 85232590831888008332066826) (lf 9150566955237920948296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311429) (lf 7305631306099873546252) (lf 125907840311429) (lf 125907840311429)) (lf 1974385) (lf 136353669906516)) (node (node (lf 125906229436549) (lf 8855473103149164445786) (lf 125906229436549) (lf 125906229436549)) (node (lf 129756131049612) (lf 828755801064947750) (lf 129756131049612) (lf 129756131049612)) (lf 3178761) (lf 8855419034664868462636)) (node (node (lf 7449468967) (lf 137999849668634) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769417) (lf 8781532989073698357310) (lf 66526963769417) (lf 66526963769417)) (lf 3228009) (lf 1080966172666970166))) (node (node (node (lf 112160656171140) (lf 8855473085556978401338) (lf 112160656171140) (lf 112160656171140)) (node (lf 4362469408) (lf 855758700152045576) (lf 4362469408) (lf 4362469408)) (lf 135805726941383) (lf 15301640246)) (node (node (lf 4228128799) (lf 8265096220299510841420) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 8191210129628363997196) (lf 1646665) (lf 1646665)) (lf 2023669) (lf 15435907174)) (node (node (lf 12416491657) (lf 9150621013826612281444) (lf 12416491657) (lf 12416491657)) (node (lf 1513271053890715664) (lf 909818391173873702) (lf 1513271053890715664) (lf 1513271053890715664)) (lf 3227925) (lf 981883680853508148)) (node (node (lf 1466419) (lf 1130525562998865952) (lf 1466419) (lf 1466419)) (node (lf 51683154083866) (lf 972885278631592004) (lf 51683154083866) (lf 51683154083866)) (lf 94565113888779) (lf 1117002666804314166)))) (node (node (node (node (lf 106663500726404) (lf 123152416636982) (lf 106663500726404) (lf 106663500726404)) (node (lf 1098979476296319124) (lf 137999850209318) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 53332622901280) (lf 105563585773596)) (node (node (lf 5570256915) (lf 8486484164185122619456) (lf 5570256915) (lf 5570256915)) (node (lf 13624729795) (lf 8191237149027105013768) (lf 13624729795) (lf 13624729795)) (lf 13282160193960349040712) (lf 123158187999296)) (node (node (lf 2886000675) (lf 1117004865827848268) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 122058139484182) (lf 119310502109321) (lf 119310502109321)) (lf 16712130791) (lf 1080949679992946716)) (node (node (lf 26941055131685) (lf 1130525561388253192) (lf 26941055131685) (lf 26941055131685)) (node (lf 396363501956268052) (lf 8781623053369664536624) (lf 396363501956268052) (lf 396363501956268052)) (lf 3195179) (lf 8043699249423435006004))) (node (node (node (lf 11074117765) (lf 8043645209526441345082) (lf 11074117765) (lf 11074117765)) (node (lf 34088820293674) (lf 1130534360165761072) (lf 34088820293674) (lf 34088820293674)) (lf 15504007363) (lf 116559775957036)) (node (node (lf 810733704834072708) (lf 8265060189303468556360) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 117111478853827) (lf 7010429357724455305228) (lf 117111478853827) (lf 117111478853827)) (lf 15906480301) (lf 119860458373196)) (node (node (lf 10773348923200854310916) (lf 1080980466318524500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410282221763) (lf 999887085186564128) (lf 120410282221763) (lf 120410282221763)) (lf 901214) (lf 8265042159511796252716)) (node (node (lf 1062946280693907620) (lf 16844537878) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51682952757318) (lf 972888582535184458) (lf 51682952757318) (lf 51682952757318)) (lf 3293511) (lf 8855446060660679245876))) (node (node (node (lf 106507) (lf 8412670162993851039802) (lf 106507) (lf 106507)) (node (lf 4228341791) (lf 1130534361642156102) (lf 4228341791) (lf 4228341791)) (lf 9003074083391570215076) (lf 125356405981236)) (node (node (lf 18143888236565) (lf 9150593976835685220424) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 7305649320498383061004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584161841) (lf 14630600794)) (node (node (lf 10847144912193109417990) (lf 9150666044325327929434) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1827019) (lf 891813892429758502) (lf 1827019) (lf 1827019)) (lf 3326217) (lf 8855446056262632734764)) (node (node (lf 62126769446957) (lf 138001460477978) (lf 62126769446957) (lf 62126769446957)) (node (lf 136903762026697) (lf 891817186803892286) (lf 136903762026697) (lf 136903762026697)) (lf 3309935) (lf 954868679756480566))) (node (node (node (lf 9961448981879765155846) (lf 9150666026733141884986) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 106115624272048) (lf 828753600028393480) (lf 106115624272048) (lf 106115624272048)) (lf 1108016365720846534) (lf 16643981366)) (node (node (lf 6375596059) (lf 8265123241897275113548) (lf 6375596059) (lf 6375596059)) (node (lf 5973286983) (lf 999876090070286348) (lf 5973286983) (lf 5973286983)) (lf 2007219) (lf 16643981418)) (node (node (lf 96768164659336) (lf 1080990361923174502) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107603027) (lf 972878685991010346) (lf 6107603027) (lf 6107603027)) (lf 3195163) (lf 1080962874132054068)) (node (node (lf 3557187603) (lf 138001058660388) (lf 3557187603) (lf 3557187603)) (node (lf 137453652033738) (lf 972886378143219782) (lf 137453652033738) (lf 137453652033738)) (lf 1080966172666970119) (lf 1035940071326974006))))) (node (node (node (node (node (lf 548875) (lf 1035944469373550646) (lf 548875) (lf 548875)) (node (lf 12550824099) (lf 1130534359360454692) (lf 12550824099) (lf 12550824099)) (node (lf 794719) (lf 8781623067663315697738) (lf 794719) (lf 794719)) (lf 1008922871206674439)) (node (node (lf 2214731785) (lf 7822338327135587500096) (lf 2214731785) (lf 2214731785)) (node (lf 1597507) (lf 972878683709308936) (lf 1597507) (lf 1597507)) (lf 9076870067985174806694) (lf 119859250413626)) (node (node (lf 53330676293649) (lf 1008918473831350348) (lf 53330676293649) (lf 53330676293649)) (node (lf 5973286981) (lf 7453223277486374420500) (lf 5973286981) (lf 5973286981)) (lf 2056419) (lf 85769020948508)) (node (node (lf 58827831877675) (lf 137997836271624) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 855777394668585002) (lf 14698586323) (lf 14698586323)) (lf 3178785) (lf 8265006135112823734324))) (node (node (node (lf 4630585349) (lf 1080989262411497526) (lf 4630585349) (lf 4630585349)) (node (lf 34088551858214) (lf 1130512369530224682) (lf 34088551858214) (lf 34088551858214)) (lf 15101264032) (lf 125354795368476)) (node (node (lf 46732801122323) (lf 1008911876761583680) (lf 46732801122323) (lf 46732801122323)) (node (lf 8338874188302428700867) (lf 909801898499457032) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61030076604459) (lf 136352327729216)) (node (node (lf 12013838499) (lf 8855419056655101018196) (lf 12013838499) (lf 12013838499)) (node (lf 118760746287240) (lf 909820588183601178) (lf 118760746287240) (lf 118760746287240)) (lf 991320) (lf 900814488306368556)) (node (node (lf 26391299309580) (lf 1130491476795719692) (lf 26391299309580) (lf 26391299309580)) (node (lf 119311307415701) (lf 1071961177267748926) (lf 119311307415701) (lf 119311307415701)) (lf 3326257) (lf 8043735278220454035508))) (node (node (node (lf 73735) (lf 8855301948771138011194) (lf 73735) (lf 73735)) (node (lf 137451705688242) (lf 1130512370872401982) (lf 137451705688242) (lf 137451705688242)) (lf 57731139264549) (lf 11543593004)) (node (node (lf 3691241495) (lf 8486457146985404858440) (lf 3691241495) (lf 3691241495)) (node (lf 117111747322053) (lf 8191020978444014092300) (lf 117111747322053) (lf 117111747322053)) (lf 7584211047) (lf 136353133035596)) (node (node (lf 12148121765) (lf 1008926170412744794) (lf 12148121765) (lf 12148121765)) (node (lf 5167947789) (lf 855785095276511268) (lf 5167947789) (lf 5167947789)) (lf 3195139) (lf 8412670155297269645356)) (node (node (lf 3288719399) (lf 138001997414422) (lf 3288719399) (lf 3288719399)) (node (lf 8120901717) (lf 122058139566174) (lf 8120901717) (lf 8120901717)) (lf 3178833) (lf 918836583665713206))) (node (node (node (lf 42334217805837) (lf 981886980462428218) (lf 42334217805837) (lf 42334217805837)) (node (lf 1573055) (lf 138003608305758) (lf 1573055) (lf 1573055)) (lf 57731273252903) (lf 12482723894)) (node (node (lf 88521223348365) (lf 1035937872572366920) (lf 88521223348365) (lf 88521223348365)) (node (lf 6912811079) (lf 882806691430170636) (lf 6912811079) (lf 6912811079)) (lf 132507124990128) (lf 15033253984)) (node (node (lf 12416508069) (lf 8855473106447699329120) (lf 12416508069) (lf 12416508069)) (node (lf 130856783528134) (lf 1071957877524906022) (lf 130856783528134) (lf 130856783528134)) (lf 3326221) (lf 8855473077860397006892)) (node (node (lf 11216124835161333678096) (lf 16845176858) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 136354006204616) (lf 8781623061066245931070) (lf 136354006204616) (lf 136354006204616)) (lf 12482723851) (lf 105560230330422)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008926169741606966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3557179428) (lf 138001058676774) (lf 3557179428) (lf 3557179428)) (node (lf 15101321435) (lf 8781650096957661364312) (lf 15101321435) (lf 15101321435)) (lf 1117015860944044039)) (node (node (lf 270353) (lf 9150503900445091135552) (lf 270353) (lf 270353)) (node (lf 5570617411) (lf 7305766411889671651336) (lf 5570617411) (lf 5570617411)) (lf 66528037642343) (lf 12483117114)) (node (node (lf 12886220956) (lf 1026932872340865100) (lf 12886220956) (lf 12886220956)) (node (lf 57729259970569) (lf 999900282278887444) (lf 57729259970569) (lf 57729259970569)) (lf 1859763) (lf 918820093004709916)) (node (node (lf 90068884532267569981440010) (lf 1130494775062216712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 855785096081817648) (lf 14698569875) (lf 14698569875)) (lf 3326241) (lf 8043681235024925491252))) (node (node (node (lf 4630683653) (lf 1117019159478976566) (lf 4630683653) (lf 4630683653)) (node (lf 16711622837) (lf 1130534359763107882) (lf 16711622837) (lf 16711622837)) (lf 6778806307) (lf 136349911810076)) (node (node (lf 99516339626131) (lf 1035933474525855808) (lf 99516339626131) (lf 99516339626131)) (node (lf 55531042054213) (lf 666609712409772044) (lf 55531042054213) (lf 55531042054213)) (lf 60480320782378) (lf 123158724870216)) (node (node (lf 15235113123) (lf 8855446078252865290324) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 122052770775066) (lf 58829979607107) (lf 58829979607107)) (lf 1121531563521802424) (lf 7084387488397454164012)) (node (node (lf 97318390292621) (lf 1130507969470382092) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098997070629994644) (lf 999906881764573252) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195205) (lf 8855392017465150701620))) (node (node (node (lf 1122313) (lf 8043681238323460374586) (lf 1122313) (lf 1122313)) (node (lf 35738356244535) (lf 1130534361105285182) (lf 35738356244535) (lf 35738356244535)) (lf 55531914428452) (lf 102266661453876)) (node (node (lf 50031738740763) (lf 8486484168583169130568) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907571875973) (lf 855760899175301132) (lf 125907571875973) (lf 125907571875973)) (lf 13503521126143666995246) (lf 126458065109076)) (node (node (lf 15369281669) (lf 1026940568922259546) (lf 15369281669) (lf 15369281669)) (node (lf 130305886822541) (lf 855774096133701668) (lf 130305886822541) (lf 130305886822541)) (lf 3318163) (lf 8265123224305089069100)) (node (node (lf 4228243499) (lf 138004682096662) (lf 4228243499) (lf 4228243499)) (node (lf 53332287332425) (lf 7969876249829001691198) (lf 53332287332425) (lf 53332287332425)) (lf 3342673) (lf 1026922976333217846))) (node (node (node (lf 112710479093893) (lf 8855464078357723643962) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362584112) (lf 7010393326728413020168) (lf 4362584112) (lf 4362584112)) (lf 131407143526599) (lf 14227767350)) (node (node (lf 87971467526284) (lf 1117002666804592712) (lf 87971467526284) (lf 87971467526284)) (node (lf 15503794375) (lf 101164465848332) (lf 15503794375) (lf 15503794375)) (lf 811059) (lf 15301689444)) (node (node (lf 12416508041) (lf 9150666047623862812768) (lf 12416508041) (lf 12416508041)) (node (lf 7584096329) (lf 8781505954281794551846) (lf 7584096329) (lf 7584096329)) (lf 3260687) (lf 837768490630168628)) (node (node (lf 132504104607917) (lf 1130500274231050272) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909840411) (lf 7969885260326791331908) (lf 52232909840411) (lf 52232909840411)) (lf 16107044875) (lf 1008916274136809526)))) (node (node (node (node (lf 1335443) (lf 1080983764853276726) (lf 1335443) (lf 1335443)) (node (lf 101716973740197) (lf 1130514568285077542) (lf 101716973740197) (lf 101716973740197)) (lf 53332690018337) (lf 94568469331996)) (node (node (lf 1812111379) (lf 9150539929242110165056) (lf 1812111379) (lf 1812111379)) (node (lf 13624713411) (lf 7305793433487435923464) (lf 13624713411) (lf 13624713411)) (lf 62129454227529) (lf 112163071557696)) (node (node (lf 1335331) (lf 8855473095452583051340) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 101166075904022) (lf 119310502125765) (lf 119310502125765)) (lf 2007269) (lf 8486529180390187106332)) (node (node (lf 102266125508770) (lf 1130507969201946632) (lf 102266125508770) (lf 102266125508770)) (node (lf 48933972254741) (lf 7969849220534656024624) (lf 48933972254741) (lf 48933972254741)) (lf 3227943) (lf 8855337974269622157364))) (node (node (node (lf 11074084997) (lf 7379562422871689527354) (lf 11074084997) (lf 11074084997)) (node (lf 34638576115739) (lf 1130514568956166192) (lf 34638576115739) (lf 34638576115739)) (lf 15504023779) (lf 105564659515436)) (node (node (lf 117108525670533) (lf 1116998268758081600) (lf 117108525670533) (lf 117108525670533)) (node (lf 97926681079912863791333380) (lf 6272559594774731063308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175177901) (lf 131954818023496)) (node (node (lf 29140078338053) (lf 1035944469642133588) (lf 29140078338053) (lf 29140078338053)) (node (lf 12175328519691862294538) (lf 8191210140623480274976) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2056429) (lf 7527172396562072010796)) (node (node (lf 130304007577741) (lf 1130534357749841932) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376022039) (lf 999907981276201030) (lf 6376022039) (lf 6376022039)) (lf 3162439) (lf 9150566944242804670516))) (node (node (node (lf 1188989885118226438) (lf 8486421110491804434490) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 4362592287) (lf 1130514570432561222) (lf 4362592287) (lf 4362592287)) (lf 1099008066820260036) (lf 116560312827956)) (node (node (lf 85232590957989897477251082) (lf 8486511190180933402696) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377182341) (lf 7453205258689818394636) (lf 125908377182341) (lf 125908377182341)) (lf 7584211049) (lf 123159932829786)) (node (node (lf 1368103) (lf 9150621008329054142554) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 828759099599880230) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3211529) (lf 9150566939844758159404)) (node (node (lf 7449600047) (lf 138000118136858) (lf 7449600047) (lf 7449600047)) (node (lf 12691900407449987481672) (lf 7453376422963449479230) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3309929) (lf 1116994970222805046))) (node (node (node (lf 112161729912964) (lf 9150620990736868098106) (lf 112161729912964) (lf 112161729912964)) (node (lf 106115691389089) (lf 882780298318921736) (lf 106115691389089) (lf 106115691389089)) (lf 135805726941351) (lf 15435874358)) (node (node (lf 6375612447) (lf 954875278302806092) (lf 6375612447) (lf 6375612447)) (node (lf 4899528773) (lf 855760901994168332) (lf 4899528773) (lf 4899528773)) (lf 2056437) (lf 131956831289446)) (node (node (lf 12416589961) (lf 1080989262411546724) (lf 12416589961) (lf 12416589961)) (node (lf 1513271053890682896) (lf 8781559997477323096102) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 3162391) (lf 1008905279020384308)) (node (node (lf 3691421747) (lf 1130534359092019232) (lf 3691421747) (lf 3691421747)) (node (lf 50033282596890) (lf 999906876395864132) (lf 50033282596890) (lf 50033282596890)) (lf 1080958476085461003) (lf 954875276826345526)))) (node (node (node (node (lf 1089541) (lf 1080987063388209206) (lf 1089541) (lf 1089541)) (node (lf 1098977826827436180) (lf 1130534359494672422) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 123710025179297) (lf 109961632350236)) (node (node (lf 12013707411) (lf 981890278997311552) (lf 12013707411) (lf 12013707411)) (node (lf 14161600707) (lf 882780300735184904) (lf 14161600707) (lf 14161600707)) (lf 13282196226605860044872) (lf 125357211287616)) (node (node (lf 3422904355) (lf 9150666036628746534988) (lf 3422904355) (lf 3422904355)) (node (lf 118760746303684) (lf 104460584468502) (lf 118760746303684) (lf 118760746303684)) (lf 16645021926) (lf 1116978477548781596)) (node (node (lf 26941055131661) (lf 137997836943368) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734747664404) (lf 891817192172601406) (lf 46734747664404) (lf 46734747664404)) (lf 3178801) (lf 8265060178308352278580))) (node (node (node (lf 13221601413) (lf 8265006138411358617658) (lf 13221601413) (lf 13221601413)) (node (lf 34088820293658) (lf 138001461477438) (lf 34088820293658) (lf 34088820293658)) (lf 15504007331) (lf 119858310889516)) (node (node (lf 954848892909928580) (lf 918844282260521032) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907571876035) (lf 7231790286609372577804) (lf 125907571876035) (lf 125907571876035)) (lf 1080994217999302828) (lf 123158993305676)) (node (node (lf 12148056227) (lf 1117009263874359380) (lf 12148056227) (lf 12148056227)) (node (lf 119860459299010) (lf 828753601907441700) (lf 119860459299010) (lf 119860459299010)) (lf 901182) (lf 900814490588217388)) (node (node (lf 1062946280693907596) (lf 137999446966294) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51682952757270) (lf 1071967774337515594) (lf 51682952757270) (lf 51682952757270)) (lf 3342663) (lf 9150593965840568942644))) (node (node (node (lf 221195) (lf 8855392020763685584954) (lf 221195) (lf 221195)) (node (lf 96111964126363120197550110) (lf 1130525565817438282) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1099008066820014244) (lf 126455917625396)) (node (node (lf 18143888236557) (lf 8486529204579442917448) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670170696942895236) (lf 828753600296828940) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129789796400) (lf 131956025983066)) (node (node (lf 88859811120685952352403462) (lf 8486529217773582450784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1958091) (lf 909828290939273254) (lf 1958091) (lf 1958091)) (lf 3178765) (lf 9150593961442522431532)) (node (node (lf 62126769446929) (lf 138001863180314) (lf 62126769446929) (lf 62126769446929)) (node (lf 136904298930377) (lf 8781541996272953114686) (lf 136904298930377) (lf 136904298930377)) (lf 3252619) (lf 981890277923356726))) (node (node (node (lf 1140957193) (lf 7822320312737077985344) (lf 1140957193) (lf 1140957193)) (node (lf 106115624272032) (lf 855785093397463048) (lf 106115624272032) (lf 106115624272032)) (lf 1108016365720846502) (lf 105565599039546)) (node (node (lf 6375596055) (lf 981896876067078220) (lf 6375596055) (lf 6375596055)) (node (lf 7047028807) (lf 855765297221812244) (lf 7047028807) (lf 7047028807)) (lf 2056439) (lf 136355548954736)) (node (node (lf 101166211170440) (lf 1117019159479009382) (lf 101166211170440) (lf 101166211170440)) (node (lf 5704933395) (lf 7231979454286396899370) (lf 5704933395) (lf 5704933395)) (lf 3244315) (lf 7084387492795500675124)) (node (node (lf 3959873587) (lf 1130507971080994852) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331868874) (lf 8781623065464292442182) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1026930672914726923) (lf 112157300195382))))))
set_option maxRecDepth 524288 in
private def p23786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba423084d309aa0dcc1a0832d06860d140c68a53136a066c2df4cc5808e14d46458199143604940e98c71140931fe2e38372936726cc1f7853506be34da4d9c35f198a073c1f780fd01a2017c02389cb0132022c03e85690ad617842f185550b8e15f42ce80d301160d8c52b830118fe26cc0c4472f833e1cba63fc0471a2126ce06d8537033626cc0398079007e0d424d9c9b300ce31fa662c3ef01fa017c1af8a031a69034606780d11a6614d46628269149534ce1af8d3307de14d469bc2691491331602f8535047228ac645835f0332286c52f8117024a074c5028025008e022c03e856b0bc60d8c2a38cc514b134ce1f78d3306be34d61b18a569a6708e406783ef00be0d7c501c0470a6a28a4645808b03320c0450b812503a6280c638c07d004a31c268fcd1f14d134c600280529a5f15cc03e4d2d8a76297a695c239023f129c08f49cb93960fbc4e44d2994d20fbc6324d278bbe152266bccf719ad34965238a4b06b60fbc5244cd7944a07445274cb5991e32d406c809919ad32d611c8cb49a4714ec5154d19808e3462690c047003e015268fc3bb139d347611f8cc913d10cde25383369a3708dc2794cb5996a270a67bc1cf19ed346603e85690bc21554023877a9a2f0eec4e241218ab2172a08fc18f07e2048408f84f2865f073c11c800b001a0364197818e939b299c1dd89cc9a2b0c142a5c0470a95344e11d84f29a23000c02a472f84da08e43974d0f99f207245124d0d9a1a07540eb8a109a1b287c0e98a4e9927324c52f4d0984763422111c22309e5342e253886698e731cc0ad4d0985220a4c2794d07831e33b42ce4d058a7628ba681c4651499340608e823903360622678c25519e11f7e29985350fbe096c41e4cff810e015e023805699fb104c2084cfb945e339c503477b86021dea646c047191933e60e781c5146533de0eb8a2e99eb09b40f34cf388320dda2b7c56f02b933c6299853504a21f2a641c53513f6320c51045b18b6227a2673c12519cd16c611c8a2e84bf03ec02f825e8b53177c2d845838a6a06bc0ca425f84be034c2d485d30b0533be648807c99db178c675c56b00f931ee11c807d18f6034a674ca21047228ca673c535035a065a672ccbf0211338e12d882c99c315642b14cdf88060fd2486c94d065a243266ec25104dd336e2e785ab0acd32ae0da8caa99b3198436880a90c55335e4e5853b139d335603e8c7198e2014a2b8c57100f9333e0fc82108fcf09ac29a87e7199d334e26d88788fcf096c12887e699a311fc1b18482999f09543e9423f847e14d43474265880e150211fc265047d1dee013805484cb096c33c423f847e07fc0fc89dd0a6a09944ed822b0ef533360ff825b047d332e0fc823e9993275c25389e2998f0df42794c3198622622662c28d001d079626984d503c9330e13581e682bf0474235815e9983177c2cb4cbf8b1615662ef8558997b024403e4cbb83f2083a65cc31900b532de5138cb5877628aa457c8af098e22c22d0c59d0b42078a659c03500b532c641884c7105532be50b846b14ad15862f1856098d731ac0f14cad88d6119452d4cab807a01ca2b7c56f0b2d32a60868284994f012c64b4c918ad217842af45bf807e01da2dbc03300e5166629a84c510e5164e019803501d91516010854f00aa056c2aa800d0a8a16dc17445538b7e01f42a985728a9f164c2cc85450a9e15542de8c90994b15b403e4ca38122072c29a8533191e275c513899109b6255443a80cf0a9701f42b4856d0a8a152c2aa85bb1923324402a4ca18bbe16ea64fc1b1032932762cc85d30b79326e025804d142932660ad81170331325e08e815a992b023c4f74c9386b629620f2c1e500f9078603481e10ac216862f185a08193032403e48b1916a132c45845798a6e13922b7c5df0ad903262b78579019107962b881e50b4b153c2d24c91800a0ba2647c05f00c2275a2bbc5e10aed3236028807d18e331c42aa45818bb61602645c535191304ac0cc4c8781f20322642c5e30af9320e0928198990317842db4c7f88060dc263ec07d18f715f42f1856a8b0f161c0854c798a6a09a263bc54f0b3131d621684aa98e7166403e854f0ae131c62f0856898df0244636c1e118d7167c634c5450ad201f2633c03b00e5319652e835b14c5318e1d380c298c3053461e4c5f8a0e13fc23f4c5d8936148a62dc519058e0ea2295c515046214aa294c51507ba14a262cc37b0735315e17383bc98ab1454295412982520072629c10504e1314628a8528989f04342134c4d8a6a091c12482070325110600b80190881312e28384f90a71312625c82d106a1311e12a8226988b0f14621c37b07313106008801905b5049e0938125049530fe1258125032530f628d822b043524464888c3d0912125448c4c3d923e122c48b491192262444247890c954330ec17f8aa0849714d41254c3b86220bf455245798bb615e261cc201043504a609381290a2530de1b284e28a5f14742974c35863a016a298c3df0a6130ce28a8530986326641f7899c985f146c0a6845e985b05540a2801c9857142427d853898530cb41f94c27865a12ba612c50909f6308e25e853887ef0cb41fb4c2187960f1c4974c1f87120e2c00e4c1d83fe093c11e4c1b8256058a60cc40307020fca60bc3cb079a1fba60ac1dd0349304e1b5836f1215) (q (ReplayFast.packedGroup 6 0x170c2ce85690bc2157c1ae836100d214d44d7830114c2295c52883350662129c0028d00935f017c07d804700fa15ac2f185c30b3a15a42f0855509fe0d942838361090e0d7403489af14ae29445168330935f017c07d804700fa15ac2f1857d00d214cc29a89af04720364432809908d6273a4d7c05f01f6011c03e8d391a550a4e023807d0ad217842aa8055000631ca148c9c100d2017c0238cc51496291c07e835b06c629246868a4f00fa15a42b585e10bc6157c2be85c3066e00140058291052603644d78d13144926be29a8583032a26bc0cd834500d90cde19b8331144a0d142c189ae998b2704034805f008e03ec6908d0d00fa15ac2f185c31a620d6c4db8cc51a9e0cdc6964d4f8a76297c51583310b060d144da4cc59382011c0348d2100be03ec686807d1a62351c66282f50ada177c2cb8287001a0bcc230815a936f15ac2f1859d0afa03ec02f8c651a560cbc4db4d47943634d629d8a1e998b0d6c2b585e30b8634d44db853b01f601a402f8cc4936f15ac2f185c30afa03ec034805f18ca34ac198823906820d0c1a280d714aa26dc6a2c0db1a6f00fc03a4cc5998a297c19b8a2a9a6b15a42f08555145934c652c853b14b9348607d805f0a6a0d7c1b18a57142a074c03e85690ad617842f1855f0afa16742e18a51066200141978d01944e160c0ca89b1033601b2528c1d300be0d041a1834514a226c42c1803f144e340403b4cfd866e0d144d4ca090b0626a2501cd3514bd270618082e500d2017c02385330a0e13fc4e08a4b142203f45018a4f1a1a121c235807d12a615a426285e10b8e32d62038376940701a402f804706be29241468a031366119c5264a038b7216ec2f185df0b8615b4198807d068a07344e6c9af0b0628924e0c301139a343402f80fb008e01f42b585e30afa01a429a8cb51a3e33140cc83bb022e352c4e049cd81f6017c02389cd00fa074c50149cd86be15ac2b685e30bbe15f42dd818d1a2227342338a0394360eec4e0418d81f601a402f800b051a036411c8a0280d306340348c998802150250cc56d0bbe16ec2b485e10b8e0c0429989b308d6282c20884db1431166629a859910e90c0e64c805f008e0c0c51b8ca389b631aa64cc1cb03aa282a631c047009e2884504846b1945216629b8065068a0d5429a88590996215a0c6c08b031928065178583136d047e2ce811e831b01a41ae818c93730c2c1b8418d9372073c07d806900be011c03e856b0bc616740c68c63023e2802631c18d00d229861b0836514b906364dc81cf00be03ec023807d0ad6178c2ce818d023e0c0402f80fb008e01f42b685df0b7615a42f08555145a29846884a2d808e34c250cc41306ed047e11c81cf00be047a0c6c069143226e40e7805f01f6011c03e856b0bc616742b485e10b8e155411c80690602284c1a0832d068a34840c6819b06ca01dc4db4a1986ca298a509c533060233f41b849b980d20d746a281d701f601a402f804700fa15b42ef85bb1372322c5148d4913f3322c51689b2937335140348d47137227e4500c36114ad27e603480fb00be28041f889f894030d8450a49f983ae011c03e8535032a06640cd8117024a0d842b685df0b2e15a42f0859103ae011c50080250276056c0ac81f71a6d26e60eb805f01f6011c03e856d0bbe165c29a82e50606285c6578c988607017c023807d051a353c2b585e30a8e15a42f085910aaa017c0238535032a06640cd8013002e045c09289f9004a003c09d8055012e083418182fb137228646318a129a9f011c29a846b0332353608b8c729a97011c6a14d4783ae017c07d804700fa15b42ef85bb145228246a38d4986c2289a6a3c46b136535160348365145e322c1268d0d01f6017c023807d0ad217842aa8c9f06c2297264fc301008e14d402a8021004a26dc64f8a069a5715b42ef8597145e322c50f824d1a1a011c67d811902b2294e11289ce8a9707240e98a0a81a3011c29a8a151932289a034c0d1081a01a42a58d2b14a5350e2358c729a57022c02f80fb047234aa6a0c5370a6a136c2738d3b899621e2695c35b1a5629a452c81d1008e01f42b485e10ada177c2dd856b0bc616742e38d3b1a22118c5334d3b83a214cc143800d067e063c1a084c506e5152e068840d14d201a41ad8a5900be28ac6458a1b03aa11ac0458c79149603ec695835b0a962962695c35b06022962034c08b00d10cae235887280d3103452f8a5301a21034534805f008e03ec0eb807d0ad6178c2ce8069191634ac515406981a21034534805f01f6011c0eb807d0ad6178c2ce8a1b00d228ac2538239023a063a034c40d14360344534805f01f6011c0eb807d07e201a451c80cb819613645334223894613ca065c1d700fa15b42ef85970a6a31ac0cd8197022e31cc0ac8469044501a62b585e30a8e15a42f0855f081a017c02385350b0606540cc89b50336045c0108d3b00d20cac065800e9a7f13745354d3d88ce29aa527cc79149d1dee0238a5d0ef62952682cc8b1a0928b62318a2c9a7700840364d3988d6152a530c46314c134de23484f29a6b14ec53140d186be0342699c46714cd26ce023828d1365344602389b386020ba2068c9b314be0344529cc79149503464d9836314b20c04146808b01a2017c02380fb198a28ac0e7807d0ad215ac2b685e10bc6177c2e3859d0b76) (ReplayFast.packedGroup 6 0x28646458cf71425286600085450b7616c43bd8d0d142516ee1b085ba9427022c000823f008e14d44f089e906b633244f18ce70b06065403189d3134a066c03e8025068a324403645458ef615124fcc4a713852706517846b14111516000823f13d2151464589c08a8b00044f481d70602022c11f89d508d615144e0ccc9136f0d744db45458002011c2c18545134926de29d89e48ef700044ee877b06c616ea3bdc00106be278c3bd8c8b00020d942d8808b13ae073c2a984a906820d0c1a2846113be2694269803f03da01da3bdc00106be1dec4f147df83a628223bdc00106ca16c404589d503a612a423389e68b8732042aa45bb800227822d8c10113c9154e0318301008e12a403e84610ad2134c2f084d518fd12a602380630aa626ca000c08b000112965088a4f0a66141c27f8487148e11ac4a9432f943e34f452e428f84da20f20c6ccf10fbd034613687de813b14ec50d409b832e066c6354069847208943e5400198f2034404e85370136139c0008069031a322c66b828f01f60cba147c533149e291c51284db06b60a3a197c05f008e01f42b585e30b8616742be85690bc21554645809d0a6e026c273800100d214cc29a84a506c20cba252c5330a6a297451384db047221a20c6c0d1013a14dc04d84e7000201a40c683610ade14cc03480010136027429b84e701a206341ad8d0d00be011c29a84a5149e292426d895918d6129c0cd81951449129603480010136027429b84e7031a0d8429a84a5032a066c02f804700d233c463644a580be011c03e856b0bc6170c2ce857d0ad217842aa809d0a6e026c273800100d214cc29a832f866e14ec6328a2f0b620cbc3bd886906d60cc20c6c50709fe2974243830281a3027404d8001146628d451e809d06c2063204dc53504d2000404e806900be011c2998535094a03446458d0f06ca0d7c1b1856f14ae291c04d8a2681a30004252806900be011c1b283630ade285452381d300fa15a42b685e10bbe167c2cb80d108c2134c26a8cf103cd034650a8047192e0342252c09d06c628d2181c4db00a908ee51e818d8a7628e2000c09d00d214cc29b80011916063463c84e7095208ec07d856f149e28941ae84db051f29242538958847701a404e80011916063463c853709ce12a466b830100be011c299807d0ad215ac2b685e10bc6177c2aa857d0b760c0c3bd82390476293c26d8959094a132c688828f09e51dee034805f008e27e2254c5330a6a33a451e8867098a21a2181c53709ce14cc5128a21145e136c4ac853b099628ac4d9835d1451063629a8365136e14d4134835f013a017c0238537060633e40c6430386be0004645809d00be011c29b8a25144207240c6400185ca0274034850709fe14dc25484e7090e000407d8a4f00aa136c63c8a3280ab14cc4ac84cb12a9000663c809d09521dec181818500be011c03e82e509fe141c243853709ce0c0402a80011436284450f835d04722864657859880ab06143bd80011a6a2842000c05f008e01f42b585e30afa15a42f0855500d20a4c02a846b0002293c2d880d88ef731e468643038a6e027429a83010952284c0ca8199024a070c0cd801b00be011c03e85690bc215542e389c10ef60c0c64f477b86020b94299833f06820d2c1b984db0ef5284e17284ff0a0e121c29b84e718c628ba4e0ca0b190628f408c8d4a895314d41b284a9136f09a42b744a98a6a09a41b2830100be12a450d8a4b03a634cc14944a986be0c0404e805f008e14d44db84a9033204944e08a11146627fc0e38c709383027402f80470a6e152c0c6c07d031a26ee23084eb09a526de1af8301013a017c0238cf900fa15a40c685e108c2171c26984d5196912a61dd89c2813708e404d43378a6614d452c8a2b14d20d6c11c8d0b14bd0cd615d8320813b14d413484a9013a03ec2b78361148d0276254809d19160cd466b806900be011c299853500fa15ac2f185c3136e28945238a4f06b6292425383371a12219a4dbc09d19160cd466b805f008e01f425480690a6614dc29a89b70a7626ec11c8867098a138c43449bb9a9228aa254c09d095203ec4dd44a9813a322c19a8cd700d2017c023807d095215ac2f185c31382292c527835d14920a3419b49c1813a322c19a8cd700be011c03e856b0bc615f42b485e10aaa12a41808069138208e44fcc0d9000201524e0cc8b14560d742b685df0b76322c69589f9145112a619a809d095226ee0b58a3e8953017c023807d0ad6178c2be82e508020d9c18080690a6614d425482391a32213c06b80d90a76295406d8093012e0a5c4dd833f00860b1c05f44a99a0a027219ac09d191601a402f80470a6614d41b2835f06c615bc19a8a47144e295c11c81cf0137219c03e84a90ad6178c2be809b01b115be07d80fd14950cd602f80470ade01f419a89c1039e28fa4e0c09d19160cd4511456f866a0c041af83650ad206342f084610b8e134c26a8377080e290a19ac16b013906362b685df0b7615ac2f1857d136634440c68a48852315bc03e409d98f20a4204dc09d013613ca148c33514220a44034805f06c20d941ae8a47149e2924235828d13660cdc2dc89af8bc6170a19ac0fb052201a402f804706c20d941ae8d0d00fa15a42b585e10bc6171c2e18335142a285c50f828d19fa284a19ac05f01f6011c03e856b0bc6))) (q (ReplayFast.packedGroup 6 0x2450b8a3713e609b4046815b146e27cc1368a63050214dc29a8a290472211426284e7108d0026034828103ca152c07d805f001201b4065815913d627dc0258535032a066c0488ca282b3152c1368159143e141c27f853706c2139c24380d682b7012c29a8195033631b20acc26d01f6017c068c04b0a6a06540cd8c6e819701a40f280d10196351a068c9f70a7627d2065c2810a6609b406880cb113e13142bc88a08197023429d83f1009603ec02f80ca81a329a41f780d080db152c07d805f141628f429d806d1471047e025815a80db012c4f7853506c2066451a8117011e350a004c069050207942a580fb00be141c27f853702be01b41b084e71936121c0ac8239197a15ac2f1857d0b3a0624004811d01b2047c50f41898a6a063c25389f704da34fc4234159945e27b413680d789b622c2036c06903ca0a040ac818d0312152c06b806d1435057e2a585330a6a154c5058a2119d228f42fd8867108a14ec12a811f1472178c2ca836102be28d20f2c06906c6141c27f853709d607920acc069050205620c6c5370a6a06fc075818d04720a3c14883ef13ea1cbc4da42918a6614d441e873104da067c4d3428f8a6614d44f789ad1472037c1f7870a831b14cc51089ab13da28ac06f826d07de1c320c4c0010a6614d44c88993131630c411c828e81af012c07d805f02b208e408e818d0ad6178c2be859d0312066c2db80db01ae034c04c89ca831b01f40488c9482b310942998a2113da28ac13683ef08322262036c3ef052101a6034800102b101a6197853700da293c03482e506c2317c69284e3149a135c02a406980d2061403689cd19ce27fc0158a1100960cbc524805f1a1a14d40cc8117148e0a344e2809901f2003c2a385e30ad6021403e406d865e01a42c1818500da0b941b08c5f031a298c29d8c92831b14dc27183550656063419b856d044a015426b8a1c866f0cdc1b3c4cb1961063650f82250a66280469483450ff101b619780690b0614cc28384ff0a6e121c0c6840106aa01b450b89c914c632bc112881310561ff40e4c381185101b629b858306aa339c29a81950336066402f80fb039213fc28384871936045c0c2806d06ce12940bb8a0e894b08944d1825b10b10d9e2c18185066e12941b389a8866f14cc19b8812894b11ac4d88367868a132c3ff433790560cb43fe406d80be273c5008cfb14ba0264036418d865e280c29a8069032a0cbc19b856d03190cde27f8507090e14cc19b8a1f142a286c50e83ef08c6204a19bc533066e204c6568d1f14b90cde29a83ef07e229a4656882b0fa2128c68d41c9993600040e48998865f0d941b1832f13ca27841dd89bc865f0d8c1b2832f1496345c523432f80d20d9419784a913910cbe1b28c9b00be160c29a8199022e06540cd8ce70656026419783ef031b07ac0c6432f94b228144da806d851a00ac1a2808500da003c6938562865714dc1aa85330a6a272c4d1834510aa096c3fc41c98002263c4c6898503a600ac1a2808519de01b2034c50709fe14d403481c91a3a03ec2b78a49142228945278361094e121c52384a508d6033c43941c9839227741b285b083930d942b74069991e00040348d1d0a8a0724195832f14c614ec1b08a5e865f0b9419782e506c20d9c2b68337031a14ec13d8a448adb0fbc4e5822514350cbe11c85330a6a1f2c3e983ef094e298453441c980020724195c5bb132d072627f80690a0e121c2a28d1d0a6a08e40e48a171392298c65782250fa107262a280691a3a072464782390ada0cbc27f8507090e14d41958a1f094e1f9c507827b10890cae29a8225138e273c3bd832a8adb08e429985350ada219c3e584a70b2e287a2b6c23919360cbc2cb8a1f0ada27aa2cbcc9b023a08944df877b011e341a197c4ff0a0e121c29a87d30fa2129c197454580d234745128a291412270c51782250a8a0d846914545945e14cc28384ff0a6a289c24389c10fa2204c415823707e2088a034c06906c626f41b289e107762792034c54506c60d9403485970b7705dc51f459786ca08e42dd89cb0b2e12a22ddc5330a6a1a1a2cbc5370a6a272c1f78a1b14b208943e9832d076a1f1c532835506a200cc61a44a98952295a034c0010a6614d44c78987132e30c4034454586c6270c1b28cb685231094148436786ce0b942a28a031491151621281c90a8a292c50d8a6913ea0cdc025856d811e33b408f45458a660fbc14889f1149e10642538946852314cc29a82390a76218c20c89f683cb120c26941c98392073c0e68a1083931f7c5124159931205dc4ed409b87de0632000c53504d200044ee809b06be00044db89e8813707244d281e503921514686800113d216ec4ec89e313c22754031809b06c216c204dc089000208fc023853500fa15b42ef8597137a089414881590986045c04d41e5839207944d2cc8b0b751dee4fc89ce8aa728dc51084a7147907960e485451a1a0792254c3bb14bd079617284ff0a0e121c000853713d2278c4ea846b03ca139c12ec25d0b3107962358063000227640448d1513cd07262a2800106ca16c40458363008e27644f189e513c20724031855309520c0403e834106860d14230856913be269426985e1007e01dc26a85c703360ddc67981e50826274413581128a8b00042a289dc8b77000468e45458ef600042a285bb0b62) (q (ReplayFast.packedGroup 6 0x934123483d88760072408c1f105091ffe05b83028fcf10ec21c801c8fbf0e1c14747d38782149a3e5c0b9043d1dee1e385268e63053410d472f85960caa386c1f904811c2e03180610bc517f60f5827c8bf7040c13f45e3885a12c22f0c28d060a170e17485c300a5177e56b83471671177601980748bb712f41ab44cf89ae118c267418b833a046c0c544f589ea14e223ac02500a511be23784750a25176628c85388baf0a8414f85128bab01840e78c7a8ba715ac16d45d1986e10822e7c50118a9171e18d805a8b8b008418583470b83014c670806a8b7710ac22745b583a232922d8c4b50a7108e611c80fb01a516be05f80c5013e086a028c02101be01422d5c11f001a0ba22d0c05702420dc22cfc34700d5167620d810a8b33006c16e45978a2a14e22c3cc690b0d16566348c7e8b2702bc09f801c8b1b0e5c0564583883e31422bec55900a515ee14482e88af30b1c1a8418b838a16840c5457598960ea22b9c55900ad15be14a82de8adb158c2ac80ca8ad70a6c14c8512837300f40dc834f00ed15a60fb820e8aa70df4155839882bb05742a8cc9d05d1078602e81e08a9f012c639454d809a153a2a5c08b137115261898c3a8a6314542984053808e014a069c05f01a5062e030818a81ab017c06a40d980be0362174c04d05d10cce031833282bb012c0ae433180c60cc2035c05d00d511662ef84588a8f177c2ea45458bbe15d222bc5e108ad150e2f085c08a7716ac2ec452f8b56173a296c5ab0b6913de2e985dc8953174c2eb44a58bb6174222fc5db0b1911762f185ae801f1544007445b8a9a003a22cc549001d115e2a1800e80a3021c023805087ff02640248c8687fb147429443fb8a2a14ba1fcc51708b1087e28d821e848f14d412343ab8a320eaa1f8c53307f10ebe29983fa875b14cc1fe43a98a2e115a1bac51708bd0d9e28b845a866f145c22e432f8a320eba195c51907510c0e28c83ac843b146c10e42218a36088210dc51b04350a4628a852c849314d412442458a6a0912147c53307fd09b6194809a84bb1474628423f8a3630e211dc0391869000600089a0846f00044ce41e58002266a0c7c001133106360008990831300044c4415f8002265a0adc001133d056625c853880a3339402840d7897a06f2067c4bd06a1032e0238050813b107c088409b98f2002203ec5ab0b8901b62f0857a80d314d40cc405580022652004c001001201544c4816f13b50156004800100aa0024645853700d201b411c807d02de05a40de8a41013613ac1b2809d0a6e13ac27f850706c211f45228d410b31027629a8a3b0aa628f426b8878813708e429985351462290c1f78731033a27f203ec06d047201a40048c8b000201f404d809d02ce265204ec001132614cc29b8535131a06f4065409b80020d94618407d8002264c4cc85371342139c04e406d8012322c000899102de288a034c00902da00040b5899480ab265c0b78a3e801314dc034800913ba278c4ec854b00c60154048836509ce276c4f489d5009600044c4850709fe05d44e9847f13ce0464232825d18e50156036800913c6018c03489dd0b622754025854b13b200044c48091197a15a42f085c700aa279c26e80d680ab27742d889d9009632f42b485e10b3e0244135805503cd01b600489d50096278c031806913ba152c4ec823f0a6a274407a826d011a01b41b28d1d13d201f42b485e10b3e31b467a819b098635340cb406d80d200244ee828113aa152c4ec89d1011a278c03180f5009601f42b485e10b8e09b44f289d1011a278c11f8533084a106444c832d06ea015626e89e6801301a429b805f001229245088a3300da293c02a84e70122033c04d8a3e819f293c508850709fe0d842438a47060611ac0678598813700044cb817513fe04640e3804b1a0631ca02ac05500db0d94508805f0ade28fc5198001132e05d44ff8119038e012c29b8091137631ca02aca4b07de293c519850709fe14dc272847f149a136402a400980be01a400080fb0a960794004806d1332285c51b8a630096024426d807d0ad217842cf85c70136035e08781130b26104c0af409b998628da036c06903ca0024036818902b614dc273854b01f6017c000853501ae026c4c7809109b6043c08985930826016c17a83770b9e16ac2b98cbd04a217f204dc06903ca002404d853709ce01b40c4815b01ae141c27f847f06c232b40ac40d78a0e13fc23f80d682b7056c51841898a9603ec02f8a3d143e012c048807d0ad217842e3809100022684087811314d6164c20984dd02bf016c17a837680db14dc273854b01f6017c28384ff04fa01b40ad847f09b614d40af825b1a7616620afc3671059056e29b84e7000213dc28384ff1326282c0ba89fb08fe116451d846509ae16644b98055046e111c068c3f109e502760008535132208e42538cd280db09ac00089a1147a287c0ba8091140e01b40ce80d1145d026e0f28a03013a0794034809b047614ec50d850709fe14dc272847f14ce136423288b102b309442cc409b813629a204ec1e5140601a413e81e502b202740ac823b0a0e13fc29b84e508fe14ec53384d908ca338c2cc4159800213dc299850709fe14dc4d08a1f14d205d41f784e508fe11645358a531026205c244881081970674398406d943e012c636400980d207942a580fb00be) (ReplayFast.packedGroup 6 0x1314265896692731314265893899f30df45104cf787320bdc1de4cf5881a2952679c35f14d707b4274454994d61522678c0a90c3933be048859490b30dec42c446d85ce11b2676c4c50a790496092833699d30abc6224ce7878a1ad2672c3df08412166054885899c704941fc4ce18a6614e266bc0a90735334e05489f099930f046214cc5898e14fa658c2d506b132b60988214991710a42584b2781520852591c14906e92c0e15789c695a3125c5184acd815226b2516c0a9020a2c0a4f7c5170a7127b60f684ea8bab0f3c1e887988b27052c2c941e181f61752041c08303c127a64f789ec93c70ab451349bb812226ea080c04b02012786043810a93af143c12349d5898a28b206cc0fd01b123a624588e88b3f02142cf4985896a13aa2e2c0850b8918560478cf2810300a4040460b891226aa2fbc22b130917d602f806313c60d6c4f0806113ae322c4ea835f13d2141c27f8cb08be7080412245eb869a06cc66145e58bca017c02e80630bd62b422f6c297060517ae2f585e50bd917be0bb84e88bdb0174030805f159917ae65685ef0bda31c41af835b00c601842408cb70bd517962f28cad0be617b430a85f500be018c0308cc5164d17ce2f28cad0bda17d41a085ef0b7e01dc0098033007a33241ad81930be617da2ffc3f10a22092a2f9c5f500be01842598cd316460c842f985ff0556182a2f9c1390be5334e031805d0691332600a803b131e0cfa662c341198701dc65ec013032532de21884b0996311ac24385ea8bef17dc25f806300ba01840d48349096204c4154842906cd185625d84b70e1618522f7c4b70bdd17ce15885f2995b32b42f6461385620d22302c0a50429180e1ec84208c03043421245f580c601842fa84b30972180c42a86048beb17d430084b50c2a184c656c06300c221522faccb10bea12f46564cb180c20174657c139035117d638585f4995b1c2c3014ca78a3a14aa651c3dd0656140c62845c180fe170264fc50f0905170e10082468a9b170c2a64c9d892a123c4b84c9b8562271a64bc40d0391325624b8491093625d2649c1b503e532461808ad2991f131c26288e695431ae424786b294d7272455041ad849606b461f45499392152455449c9860229aa48cc93b05622462475c489092e125447548e591ca272446f4c87870e0fc2641c5130ad631fe21f801c98f70a2c1a1833098e7092c1344c718256064a637c0310612112415b4c658246058a631c03f00e5317e0fb84f2949711ac5254c4b86fa0e6261dc1dd04e92b4e1858ad2987305c41fc408181c602040354c358a1a0c0a618c2d113460c0a5a2c55501952ce62598a289643061c60e4b01898e11b257fc4c715c7095429f40df810e037a56dc13904292b5e0e68ca684db12dc29c418f84da063a569c31517e12b3e28b815894d70c4c18a8bfc81bf037c5354485886e0fe2083c1070a9d12062428501090129ae010856d00d529a625e807106b1294608c8a5088a304e422845c3801a000c2e14a6783ee284a532c2a91885298e25983a894c3040c20e4a5f94be300418a8aa294bf0c0417f8aaa94bb12ec29c4a5988ba0ad252bc4c70a79295612a8540932712ec0a989930435294e21b848294a3071c2a7454d8a9a047a527c1191497075408f457d8afa172a524c03300b503661f780d8948b0e9c1924a43865212aa520c65d0c4e02a43664a3d8c66019c30d4a3b8cee122c33a4a39819a0fd251bc5350a7128d61ee8c5a946713bc1094a31855e28be216844a945b288427684aa872b13b41ca844e945703ac074803b00ed28a621b83a8944f1234512c42b0895265e1fc83a9008a265a511c2050166087a510c40507e506fe25e8071037d287e15f82cf0039287612a8270943700fc03d4a19828e06ea50bc147044128561ea8526942710c42794a1183fe282e12d823c80a303c40284a098a3a3152503c4950a49281612d89b4940702941cf4a018562112a4ffc2b1073127f6259853893f704e465d49f9865a30624fbc1f109d527d61e5852693e70f6419549f183ee08424f7c1a1033a2b8a4f6cadb033e2d124f5c42d0899279e05280ec93cb029410849df885a061c19684b093bb0e1c1d649d1804217824e7c9d1139e2c040708ad293a3274459049db8a3614e24ecc3d10a4d274e1be839a93a32bfc0718ace939f037406f8abc939b132c29f423d830e08f2096c12d025e144a080c1d3020232920d7c1af00ed272e0d68191824a064201bc03700b523a624c849511d1272624784930916238a4e3c42d089d27161a28343157d270e0ee826e8317129c0c549c180420d1403549bf81f20264069458d805e1632170c295007e0d3c03b84bb05c126f623182e89377136c0f349b9895a26de1268185048906de0db8076936b061c2628b88936301c407745fb849a17ea4d6c37b07860e6a4d5c42b089926a60f58284934f08c461940c5828e086a060c0c5002203024d2c4c50a7d268e28683a893430e1c62d499f870e0caa4cec3db13210b8e25984ea85b30b6400a82e29337141c29c4999807e0d2c4cbc29705b52656628850107f1264e287833693230e1c1d5498f870e0c0a4c6c153043d262e03880ec931307c4272498785960cba4c2c14d044122c60fb82550451219e168833690c70f042104859878e0e6a42ac4c5095d211e086827e908b)))) (q (q (ReplayFast.packedGroup 6 0x2884514c4c514511c6e262871b184d222e4458ae30ff5288664b8908920b12e46c5473d8e02241415482d105963174510832d159a215429281f50936083c1a481a10e79288651088bc98bb34cc46d4acd865a21540c28245049a269240ec70112d6251c566896d081a0e0440e81f70a8213cc126842914ae14f44b284c10a3a11fc6388248982f295440e4acd92d6241416588d91443126c1e68522920b149c6e383c10a1a0cbc1b380a519591c0629a84b30b2e1c044a58905059623345668945090a04c42b4880e920b14d425985971b9e252a38ecae3101d1c061518c490e0214d4259859714420cb4485871d059622f45668905090a04c42b487fa959b124c2924a218a6a12cc2cb8a21104215a46b38968944312cc38e82cb144212140988527041e07dc60b4a219a4a34cc46b471d8966373a380c5350966165c4b685271b9e0b2c6f142a386ba083415145ed8972347219fc4c51b250a8e67987010bda321c1948d250e3228842628a6509560cfc21484ef05460a5c18180a50e3a084a510c81712aa07dc5328437041e0cfc098829706cd1c662028a2109da12c438c85408bdb33cc64385ed0e0128a6206853c8bdb0ca451481f70bda07dc25c82d11bda355c19b4a299452207a532cded1bd128a642a871b934a1c660c28d488bdb084419f80a5054617b238ac949115233d440f470f897228a2383c4b905a228a2380c71b0e1e37dc6bd87150e0e2b3438047079bee1c3c38d8d7b0e2a1c6409c8acd0e0d1c6656687188e2b1d6c38a8d7d12c1279e0fb894f842606a403289e684eb084413a8907814a040c074471b9bee1c6c483894f197a0a8c1f88a64929f0cec1948df70e1e1c6c483894f1b41299638783291b420ca44a7c94f027215a46d149079a3236141f8471b9bc21c3e6f9871b055237dc679832914ca1c3c3ad87151aca241a532cdf30e360aa46fb84b9059237ec6798c5d0786299262ec535127a232469583d518b937ee4968d5d0e2937ce38d82971bee32f46c8c517097228da65ecd91067d23de2b4871d82620d9a38dccbd1bee33cc6f9871b0e1f23dc38e8acd06da1c3a38ec71d11ef24f41b688f68e3737cc6798df7197a37ec25c871d145226b40548df10e351c7638e89ac9bf712e449e8a291be224da6f9ccbd1bee24b438a80a913e2207268cc32918322492687c43706cd32f66fb8d0f0bff17fc19d8cbc9a1f33cc6fb8d0f1bf60d7c1ad83291a3237f468d8d111be537f649f8d111bf937ce6fe8cf91be537f64928df5126d346668c893c9bf727d46874df7990e37da6fcc535003a081c6414df79a1e0ca460c86dc9beb101452b4df392a637c62638d929a1f0ca44a383811a1d37be6f78495093623826f7c977093223b26f6c50f087637426f5c141183d37a61688de789720ea26f2c4050a81378e1e688d88e0f15a43834de192c2377e3ad81390ad220726eec4b7146d376e3b58d6d106537661ed84209baf04e44e34dd58272363a6e9cd6d104136b66d68dd18326092a6e7c9a31b8d37362db83589b9714646e4c4b5146d363e1098d8f089d371e3e9832a9b8b0ab45174dc3870e0cac4c8829700860b726e0c0a513e136fe21d814107f136f615489c69b1f0aa4052830292d334944b447499b1e1d226cac25504dd33ce6ca8cf29b7712cc2714cf384ce33cc6264125824a064a3d5cd250f5536561af8d949b730f2c4954db789d212040b683249b6b12d42714ce38966338a6d9c4b50b2d36c627981f70ff536be2168c5f0e5536b6282847c9b570ac415788be824b10ec0924d599ab214f23dccd250f7136a6265853c9b4f0aac1e78c4a9b4b099c6264da399f220526d0c75319f21d6a4a7c94f19f225826cfc0e10691367609c89ea9b371414287847c9b330eec5634d7380ce35ca6cbc2b11ab936560f884e89b27101c29e4d91997a17fa41ec37507f20b5441e4d8f827215a44044d8d83e209f267bc3cf06f6101c67b4d8b87520dd42878c3e9b130aa46224d87904235b43af4d858a22360e2038247049a15026c0c25504c935fe0f889849afb04e45934d7b8e9220246b6893287270e4c1084d7987be31426bbc03d00f535d60fb8c469ae731d40d584c103b213a26b8c3c104b935be2608ae29adb04e42b44d6b8a0a14aa6b4c2b10bc60d240d08c9a9acf04c4242486390c6149a692c431099612aa65ecd67197a330c6924d67802e064a6b2c0670691358e0fb8d569ac307640de4d5f8916148a6aec0a91ab70844278839e9ab313042714c8b99160cda6abc131041d35561c783f09aa70dec4ff4d51880e10726a7c149037935360fb8d4b870213ca6a4c24d0491351e2028a549a8707bc2754d418a3a121a69fc1050dc534f6058801c9a77146451b4d39881a1502315c1050c5534d624a849711dd1ffe16987fe9a670f342934d318a661762696c0a5199d34ae2cb893e9a53040c1384d2783da070a68bc7c31a2e1efa692c0c301d9348e00c80150185348608980ea99c70d7c271412f825e338a684c7a71a121eb268fc3d107a6236268ec2c91451346e67c895a9a3333e44ac4d1793aa1eda689c2c91645344621b8d009a1f10341f94d0d820a0392685c42b0912112a684c7af13aa1ea2683c42b18bd33f667e893c9a0b145451b4d0387c630ca680c51d08f933f626389368e3b1c74054893c99f7) (q (ReplayFast.packedGroup 6 0xe623adc815106237d4415471b859e0d9a219c511071e37440098c4887270a8c0928393090e20843ad84c508661c6c36b84a30bfd10ce15181250726364424388210eb6131447a8ced0a7e100412685ff049223f40c2843307de21523adc125072636442438821194e1d6a410c96b0a56141428e824712ca0934662475b854620844b38deb0bfd121e2598d6b025d0e4e1c982a30eb61e6c24385ff080233b420088a914aa207a243c79b0546229c45c84c511161c6c24348b98f362524484837d081a30a2453c8f5125e1c6c49048219292242465e89668f3737b4259812f07f207d46ab475b8546229c3cd875b0bfe100460b475b8eb6229c4b581dd054624b46f6894706fa20840c281a5034e04c403283670552280c07648218492093448d479b854624b425980d11b16362446c46118972362c16a8cb088670df421944878e3a22621c9c1250a6a12e42cb41259b220a8c05381250bfe10041c986111bda230467685411b5209344c0853d0492091c2608c710a221414243879986b60eb2308c96d19da25ba1c9c2a3014e17fc2008d91024a0e4c15189d90d761844676878d9842149a308c36d12790e4e3bd80a71b220a8c092892d125e0e4c2ff4125896603442ff81250c1f144447f4125824a092a304c0a501d109d60fb81dd04e917fe2ff83ae8727131425140a7814e0e4c3db82a30ef61e9a1c9c2a3014e0e4c3d88d910f4a1efc1be89b90f810e4e6c880a707260a8c30489d913f21e6a304c2a313b21eb2303c7010f350e4e151877b0f51034e3dd879f0e361ef4068c4b3025e362c1038209143d029e1518d91014e0344494894b0786034a1c1c3931425034e15180d112b624a440c837b03ee0e6450982a9086a255a068c38301a20f0c069413782c2120a069c38301a2181c1be80db046a242c308860f0ebe20842b481f7026e04cc06982108c0f0f0c4b640d18706312c15485ad0c0e337c4fc80d08c0f242c196871b12d22ce44b745ad989625b448e83431a350e0e1518931127e27e447d40a7814e0e0c4ec82a30d910e0e151877b1241029e6c880a70ef60e0a2a9c4b30909128e200853c886710341fa438589660dd21c1c9f505460bd406d8443046a18243038745125a23d4196880303ee084410781370266034c2768383070a12c422b81a10b5a0ae41a440d3985213cc1fb80fd0866025c06940a79b22029c15185d509461e943cc87b10aa61eda251c0a70546175429340a79b22029a22dc2ab188910d621b88f6814f0a8c45c80a713b210d446a8369120510d666f80d11b4e33e447740d1923a200438c840503ee0344251853c814f0a8c45c80db046a22f4410890b11ba18443078de3129625b46fe81f7055630a4279832d06921e3407e8435086600a405380d381a6160422d48bd8a4e0f4c68f8dc7117a2334196871b03ee349446d820f11ae12cc6b348b9918a22e44618a15125122e645c893f0e0223ea462c9311a6623126fec90b1bc6252c1fb896c9bf737b461f8dd10026006c16d83669bef01dc0764125824a064c6f9c01300360b6a45cc52707aa22e44618701119133e61968cf89bd710046d44cdf86fa337a68ec14f06e932c66f684b9024f0ea41fc82c3024e3472037c4b900de32c26e7c821079e1fd2448cdcf112131260618c489bc7252c1be89308f1b0e7c49845d58baa1e643df83cf0f6117566f185d507aa1e326f1c79107a61ea26e7c3d510fd371e40183d30fdd368637586b9079e1b5268bc33b06a132b665683c307961b52656cd17078e32b268bc931079a2312656c3c511b923b6100878b817230fc10f42a391da0b5c16282a3040202e410f81451a390a8e47682d1059614d4480891505461e2a097cdd1025e092a651c431098612b2476c90111da080405c8303043e29961c48905871630b2476c905194624141518535144229943c5cdc7195a23b41b7878a91db23b43d04cad8f460da43cb478b8f1627e43c74905854632b44828da10172345c6d185269b8f1ecc3cf8c970f75368e1e5865a850309fc0b882809b430c0c28683671b0b053c6f54d178f821edc3d2832d1a2d35ee1008c3e9ac731741234d1d98ba3742688c3cd0d5d317610382090039312608980e893fb206440088331373100c614491b92d61d6c4e188a6922b145c4fe42a3854624061c38c8711ff0d741d648c193060db448e4701865a1c621dec16718a90a8e15187011a3a23fc69583bd11820b2c1b6836911a5230616582d112020dbc45d43bd880a1c6419683bd19da0b2c16883c911810ef62028da919da0b4448f8917070214f41de84c105ca344247fcd1d05461c0447f82cb122a23b61b6836911d9245616582d112360dbc45f48ff8a6a288437e481d8862132c4dc853e854724543808d2b0546207419f836d11fd20764ac84071b52255421b83671ac6205a151c2a309720d5c037881c922b347438082a31a56101462489150e3236a41968ced18b9352612684ad1a7b06141244c5d98ba245a48ac6fb080a295c1b7836d117e24741fe89149a57145c29a89fc9a3b27d43804d1987820cba65ec32d1a4932b62598d8a98bb10dc1b38131187e309e0fa820e944312cc2cb47018e021b5a40ec3a90e7b143421d84390e2b34f418147019442207439e870114520b44484871512de0cb46928ca712cd288640e8701120a) (ReplayFast.packedGroup 6 0x1ef43c3475d878204e410a89c709e3029427841a593ea069238cc139042a083c05284ef0f420c0a278c2a9065d069609287190f621fe4125818509e210b40d281391a9a1cb2278c76b0fe620ca0d2c7f907da088c28c8125085a27ac25681a50ad21cb20d2c79b034a13c40fb84d913fa37243ae47f9824a19923d8c223024a1c64480875712b61edc09c8819085a1fe238cc78b0e311e1e0a5813f0ebe307c18183ab057a0fa23afc13f0296007238cc9f504470494037875f12c624d44bc87870a2207d428782070f6225441be8719044610123d8c97907e20eb42008da90a7a25d4260835b1b591e1e3af812500de360c4b1475f824a1e1c3af87b11ba61efa3c3c787024a192a3c3c7870f62360c0fa85110bfe04943e0842d0866331c3db47fb8a2210ca3e1c4b506b11ec6069879f840230fc61e4787824a1b523bbccdb06e11d763e18d6d10691cae6b68800899b27ac26f819d0c210fd61bd842d18bd09d64e383970429097e3a687b1027215a440641fd897e14e2092c125026709d403786e2824b049413a86e6824b049413a81330eba1ddc2168381081a30a46d8879e826709d4092872b0eba14d46d98777046a036c135842d0702103469c84f3026614f41fa81fd03ee133412f4777885a1ecc3a7880f027207dc27987f906f624823aec7850e5709d40698125085a1e1c3ae874f19ea1caa3aec275024a034c3ae842d0f0e1ddc09c88030ad2325c3fd47778eee1eca3aec27501a604943ae47bd802e37423aec5351b6620243ae87bd1452200a3bbccf50eed202644c8a2911511e1e44c87871a9a1f82401c7b31ada203a3aec72b0eb61d723dec81f1ada1ef23fecd6d100504ce67687bc824b09d428a806f024a1e1451b8133086612fc286851104960614638833b075e0d941b08d4119f618423fcc1f718be0de46c74133886614446e883870a6a36cc09947f38272279a3dcc3c31aa51eae1968d688f4f02e410e4405880a14f23d1c22f05211e86154844e8f3b0954412479b8272253a13ac265049a3132092c27508661444092443391fe0fc2092c125049509d613a879b070e10ca3cdc33b07591e561a680ea8f1b15a43354773892e367238ec497145d184621684ac8c1f1004530810684eb080413a46078786310a2ffc139041d17ce24689aa8b5b1fcc39f8d6d0f290e4e09c863e854704e464d427789d605cc1904275987e08bc11f41338026005c13a410781d203ac01d80c281a30f24355406f81a201bc308810681a3183c068412f878a1aba092ccc31a41041e15185ff020e0a8c2ff812506ba313451583ad04ee140c62a40d1840230fc2e1823f01a2034e100885481a309dc51540a7849a06142f9406f9b2201bc29080a70402034c068806f0a42029c100812f128e25240998c61113104ce262871c825f0344151806f025e1dec496412f81a20a8c0378521014e1e341008acd0d7d03466c8806f054603444ec86d081a301bc29080a704020344069c4b3025d0346151806f01a2034c4ec836d11e5034e4ec892681a30a8c03789d9080a33b41c988f880df03443738d9101a201bc151893f12b60f0c2d6406f80de1dcc33040d180de034c06887b30ee6252a068cd9101a604cc303890306da03444ae460780de1dcc32c40d39b22181c09980d3014e242c0688201159a25ba069c13300de1dcc0694785840208b424346079b2204cc15186070f0a23ec19689d501a225023c2c607080a04cc3cd80d10f091e6e30389d50f270cb4363478586fa30a448f460780de0a8c3b986070786101420e810314551dce100822f0e611c060a6836682673644099460f840212e40974487987e086a099c2a30266183c05341338c22121c03782a30266183c3cf41338546121c35d8487026633dc45d4133890e04cc03787010f0a101452a87728e030a8c307448786820a8c03784870c1f08046fd460d816a055410f4487890e1e443dd87a90f660aac1968c4b1ae21ee2243c4870682183430387ac8c1b369c3808794890f1e9c67b878e826701bc1518d910c1a04cc3c8879f0f521ecc15583c5189504ce099879d0f4210142438ced0f4504ce30787931b4e1eb41968d0902661eaa3c9c795065a2754692879702661e4a307c7a708b61e3a306c22d1a0509d60618df680df0834092806f04ea37b42958231134e141461f8dd104960d9c095831d02fd120e2038d5884eb0a8c6c88274881708c440841338966147459c8485026631521c9c701124d09d66f68dfb03ea084410780a502620d9c093cdf7007e03b2037c2a300de17fc083c60f10a901be1c98125054609d4205848308c214740378127020e1314306836d11111836571836d0ff1041e40b87550c1a22840fb81070ad1049e38c8405065a049c67688f88907102c13a83930c22120c3cd84cb0862352429f479b92aa204c44e875b898a2b8a241c719080a0cb46d4888d14aa1ff2205c1250a6a2882099c045086e0b6c14a81670905041e5718a55188e287409984cd0816041a3a9c50518a909d61c9812505461e6c3ad851d1012049c4ac889f0ea609d440a412786fa101462883c10736241c20e406f886e12e403781268eb71e6c3ad882b12b2227c13a8752905710144154809924a22546a3880890ab099c123483183ba137a415c82b14aa22bc29e482b9062295c41548218552))) (q (ReplayFast.packedGroup 6 0x24c06d835b07d608cc13180fb079e29541ea40fb96562df45768bb51742017c07d8239039e02140268c7c83c312cc1fc813111120f4c44484b31b7e065c1fc81cd05aa222c161801d01260fac06d85d508c208cc1318b2b16fa2e8411c857f19822b5c5b0816502d22e445438047011207822eac1cd05860bcc208888b07d608cc39243d38baa368465d83d29123140c28280a285ab12cc16a8d1c911712cc4fb4889839a145c6e441cd8966145c0e68885829222064cd83f890b710e416283a89023043440841cd8966073427548518966211616b8d1c839b12cc0e6848502e605c402a89ee839b12cc28b81cd02e605c402a8538839b07c40e684b306ea0fe416b843b0f53058c11985d380b605fa2bac3c1084d0736259857509660734275447788ee144a105c10d01dd07361058d2b0966174c0a7817302ca05c416d8295039a0f042e841cd8b7e06541f381cc8ad7094433341cd97862ed45be8aed150e2d84182846700fe07342a6420b85c631042598d2b0a2e16fc2e98131029e114c0a0817302e2211416d89970416015414a856b0a3e11841f08aed17862ef45da8a87010a27422e9c1f10966145c24283f90a0e143c280843b0ba6058c01c87a8908b17542b483d48f5308cc0bf43d587aa1ea23ddc2d70f751f1602180c282ab05543e2483b85a20d62415c2c507120c0a40fc4b307f1068e4f48b7915c2068c5a14819808a0ea22cfc02d0b3d2056100821c901f061c38647fb852e00721e9c7fb10a20f4c42d47fb87a21fea3f7c40d080e252a1eacdc707aa1fba406c25104e11fd61c784328fdf1fb43f783d10fe91f1661687d70f891efe3bf87be8f8b02bc10e47c184a21f123d6c7c104a21eb2404c2950fad1ff61e58d108ff70f5442647f985fe0c5454147f387f2143c21c843b043e1f76057801c8faf080c102801c8f770b143dd47c1880e22023ddc0b90f751efe424825b0fd11e6e203879a8f77288c10f820300391ede43d84cb10ed1ed605c82208ebb1d7435347b380e20d523d6c40d109d1ea66e7880c8f4b0f443e443cf8f4a221444b83cf11551e9644883d307a222023cdc40d12411e56203840d0dad03461e180d08f1f20ec12d87dc8eff095412887d6813f027c05085128ee7096c5d147718ee2096c3bf475d878e1a623a4c20907821d246d2475786c20c923a2cce70da117fe1e3863c879b0f1c1e686aa8817144419542758daa0f1435c42098a4e36940378209081609d4086842700de0f641ed86fd0d72192c09c89c7055a1b1a13ac06f0e920f6c13a86fd07b20f6c28c8dc90e8a0f6c32585191b920f6c2ff474592ba1d5c3b988d4881736943a4806f0412102c3a24749989e01ba3a2c3db0cc91cae08184268e4b2c6c5e083bb176917fe2ff81f7145220d22d6c29505e5160e0c0803702f513362468980881723b410442a384562042104c5270411097e3af821a84131334104840b09fa3724100858304be16b46ed842d05460df43928c5f0e590a8e3ab82a312051c9662582b10e55102e266820909fa14d420581fc8b5b1e943e087250f561eda205c4fd03ea144403785351b4a043429c840b0dfa10b46a586e088171e541d64209841201bc29a8597097e102c6d245838a2201bc20783f08413082403782010a0a35e43a4837b0b590826104874509fa01bc6e4820103ea1e6c2c187ad0f521d743c747ad86fa10b427947a987ea19c23c7c7b515a21e3a3cdc4fd00de372410085050f3618f2236c4c308d91e6e62883df0cae1ea43b9879a8f5335b43f6479b9ada202a2c1c5350b2e141428883f1075a0d342c180ea8b5b0e6415785ac8f17100421044cd899a1e2c3cd8d530d8d1e6e26686d50f1701bc29a8597097e2154205c10d0815133626687bf04ea1b823c3c4b519e60d523c2c22d04fd1d763ae84cb098a1d3c4aa475d99ca0d841b2835d07be0bd41a084130eba301c5ff8091051a0dc419889af0b911d761ef8ce506ca07cc5ce474f8a3a35e23a2c06f021a1e1408344cd8f7e14d40378db310aa043413a852b0a3a1d0c26688d112b2254c38cc49705ce10ac58044cd8e3213344aa822311a5133626687510e761224518474387be109a266c4c50266133424b82310a62233a38cc743124e04cc653892284eb01bc19d840f075d088e157848d145d04ce24484c3099901be0378132834b07dc3c38526824b26dc137406f824a01bc10081a51bbe1eea0d2c12500de144411181a507820cac15482751bae19020d2c527034909d60378201024a196a111c2230f1604943cd82750e8a1d3c1be8dae84eb09d43fe4223885a0494037820103ea1ea43cd8cc70f650496092875d04460f2c37e42238a4e1eb43ae81250ed6088c03785110e311eb63ae806f0402049429387c084471d74037820104461e2c1e887498e921eb23cdc7fb00dd1e1e1e089e507551d764fa81a5824a0694216806f0eba1cb43fd8d4d0ead1d760d28223085a01bc0fa85111ba9069603782010ff101be3c381a50eba01bc6f0475d834a19043f987870f361d742934803887a31fa3f9c1a5024a361c3c34579896a15e23dfc8451a7109d609c82748f371e2c11181a50f7904de21f81368f17149c11147878f161e1c6d1879a8f171e2c3c381a50f361ef61e386ca8f630b04181479b8a4e1e1e0d281250f7e049411180b9043e) (q (ReplayFast.packedGroup 6 0x2b1c56183150486003208bc3050a99040608f8a6d08120d8c1af836515822b0c56389b300c616f46508c770bc200945598165156a040456b8abd156e045c4e54471839632920e7c1c705fe119c0ba85cb194233042d5404b9592022402583631595062e14f830282470bdc2bd409395960d942678ac680932ae426e808906c60d6c5658ac302c6048c0958ab303162ada00fc315008e018c0e584f70f5a271400f82950039000e557800315962ab42388ac106ca3662001c40908e22b0423b8ab5155a03e402f8049012615c463b849d1572073c525800314d912765568477156a2aec2388ac101f2024c02f80490ae231dc2358171149e2aca23bc477002e058a23bcac90812118455680f900be11c45608093157605bc68a8a6c88e7156c02b4471955a0124049801906c20d6c1b18ac715862b2c07f8063081234bc29783b3158a11c417982f5062e2afc56484d7133111c61b08ac7155a03fc204809306b62b0c03180491a5e14bc1b18acb00220bbc02d8a6d15920c5426b8cb4861b03e455741e383c62ad20e7c08908d6294424e40d9846a036208ec47308f6144a049c11d01262b2c0e5830c8127047400b816306c62b041af8ac3051a0d94563809308c22b2417f82e90b7232140e7823501b22aba0e7c01703322adc0e7826915790a4e2388476823b2ad40e98abd04d20754565835f15860d8c560828d06ca2b1c0498235155e03642bf8ca1023a0a4a2d3c1d71949168e04380528b37005402d454f8a5e0dc2204c08b081102260448409823e29b2186cab903c705ac55d400398d2000c5a241ad81161eb208fc11f02de2aea08fc11f033a2ab42048d98833b0d8c560411f823e08ec562803900b60c640d68ac0823f2b2455a8acb157e06740f18ac5061a047c2a741e39596067455f8ac9156a078c184854e83c72b2401b831b03c62b020cecac909b206722a7cab31262166a27bc4db19dd133e1dd8aac893b047c559440986c22b04564836503c50a4e174825788ce2b22121c0fd155d078e5658007033906b61da8aac833b2ae40bb8aba82eb024426e8376823b0c0417e82f714da2b1411d8abe822f090c0d6404b89b21194025805f155d012e0e3804b0a9e31ac08b811d0336064c55b411f82ea2aea006c0630525001e2d185db08c60bfc0e584db0122013400382e90b7a328425484f70b96127426783770e16047c6524007800e136c0e5809105fe013400685cb194a0ddc08fc40904ae1502006c00d000a136c0e580910b46078c0cd846305fe15646608053023e29b455a8169156606746388ab68b470bfc26d80910b46169c650852f137a0ddc146840715860d7456347e5896a28aa3f0c4b703da246a3e7c7cf0fc6096c42047cf84aa09443e747d18fca095412887d08f9b31940c147a58fc209443e682550f491f863c783d10fc2096c41f48899112192a48cca3b0cf9185e31e8617015218c220dc91912e9032620d82fd06ed025604a80c893330d0c1b9499799b60dca2b5c56b0cd1262618289468f9b094412a87cc8f8309543e049878072016a4b4c30105ee2a7a4b1c1f1030525761ec842692af0f644c3495187b20eaa4a7c2b10741252e1178a08928f008425088d30a7615724a0c30515a524d62828c9e92632acc2248abe925f096c2a0492d874e0b7a41ec4b91079249e25b8596924b0b4461a855092430e341d641438876050c2a8491b828e06f2485c6eb06da1b1a484c4c511e9241e326866f0152186a277c4ef041d240e0868422879f022c1e748ff8d6e125435848fd891e1bc247cc66502721bca47bc3d10dc923d612d853e91e708ac6c648ed846217f246ec24f183a09bc0c28d608b33004c2cc48db829212ec1fc48d985a20caa236c49108d9235e28b8539069e12ec2df41e7811213740f34033806601da139c4bb04e5235625c8374908702841f847e59086096c3f2484f830e212c196884e91a701fc02948d187b63142467c8cf16ea2fe42358c0a919f233c5b8846316ed233e233846517f5231616284be9187026406a48c1845a30ca45ec28d05d11c7637986ff0e3a1bf245cc0670c9522be03081c5033a31b20f3c1c503cd22ae2968566915322a42338b4b08922f32454cb4108922da2453c4070cb51676047859c818700d4061459b88ca293c2cd853b093922862598988913f12dc0de489d881e108244cc22f029a225e3a9821a912b14cc2cb48898c820f4431e4715934a093438a4881994e08c460d817a90cf11ac2328bb88f5b011c66a47a9872e0ad21e9cb61044a2e8208cc11907a504260438109197e014a392c2cb14c51c560ec827c8bb7072c4dd45d580e2176a2e8c4bb1645154625c886687ab0d6c00440c9809203221e9c46b0aa2292a1e7c30b004e014a187c1ed028e060a16ac7d3084d09ce0a4848484730ea46df8a1e83c3010c16d41cd83ba09ca07dc517096603ec0a6888081f712cc0e680fb00e2052469340fb839a078416880fa83c312cc271835f06a103ee25980fb07ce174207dc1cd05aa12cc6df80fb05a2216c1d4850d0e2903ee0e684b301f6345c25981cd01f622241f5888b06b2292465684110466098c5d68bc317422a1c5e0830f0f5903ee0e6888b05aa12cc6df80fb086e114c3d440fb896636fc44481e1032e07342598dbf05aa222c161801d071e0eb44cc8d550802) (ReplayFast.packedGroup 6 0x21ba5d6c10d00dd2a8655086b6973b0b0c6f340ef813e02fa020c03d008203ba5c8c43719a12e1e16583d914292dd60a6843a942b2dd46c2832a825312e450a88d5016204a25bec1eb19512de60a7814100392dde1ad831e96eb0d9c286832a88770d9c0f4843908762baa431c36510c5216e3e983aa8253216c28b83a90a1a141c280812896e30d8c2714a438f2a2f024d1c629020a1b9246cc2d1134623621aacdb5096a290c1aa495d821e25725b7ca410182000c033c6270d82019c3214b458d86326c37a4b43878e1b3a59cc48b0d9e122c314865f1afa1912595cdb5096a0d7c1aa4a438982290a486c90d12e10f4637183d10d99250e2068942914700fc077489b859a0c9c01a832e880b228c202889a95d702ec575412982520c0a58dc3c70cad2c5e19487de962b0d6c1904b0187961ba2576c2bd13e52bae059801c95cf0f1c3664a398702103451c4aaf840208ac0624a3f84b6379241fc0890d710a8e08882a2811319ac044883f0d0223fc4a486ac907f20fc30f40898cd6149c55781ff04b60222211c2710206108a41fc83f0a4e0f2c357483f907e0b5608682d4919b1034466483f8cd6281c3e08ae704c61ac429383c10fb208cc51f883f0ca635b431c47d981721f62211cc9908452b9e13a852695c301c407548ff84b615942a0483791fe14923ecc97b07551f063e087d90f82096c41b412d825a065a4f6c4b713d91cee390873b070e06924fac83f00dd1e464fa879095af0aa40528d18940f1adc3588a070d71028e05181e700392b5656a834506862b9a56acbab068e2baa0e2c1c516a92b4e08680e8959b043405c80e89597370c4ee4ac987961e42563cc1f02c23342562c98702fd2b0e38d84f89583061c2564abf8782354a55ec51b0b612aee28a8c22957307ac0e14ab3845607ac0a38ab2956f146c6114ab5897a01c40e04ab3942e32cc0c14ab197ee2fcc1f78b2c955f0f1c4264aad85820caa3eec0b50fb911b6218846c950f0a2415a4a6194c20872536c4b50bb1297605c8a5c8f9702e43e58a618a220eaa52ec7cb0a220c0a527cbed16de119c5ef4a4b81720cba0e1c07103850f4e1e98b1a948f02e451ac3030a22087250ec4b713b51d2664887491549285625c8c308e5f140c1ee872e94072fb45f184a7170d27f626b84dd1739033e2ee80cf0b6d27de6f789791a6a260a4f7cc970e6d27ae0338002890b12e424249e997ea0bdc5fe49e7896e13aa4f2cc1f060527661768d9a93ab0e3c1c6801c93a713145f349d1878e1b4a4e2c0f701fe2c524ddcbcb10ce2d924dcc62d0152198a4dbc66f078e19f24d9c7fd0d71266e043807f15a92606115881092f714441c4838b0ebe1f2a4bac5050a1e11fa1aac35518c60d424b9c3d913e60cbc1c580bc88070f241c0840318ad04f622b8591027925a62008a5492930334666494583da0b8a498c6c901521962497c6d50c5e02a4332476f84aa09443b7462b8c561b9a496c0dd101924861288cca923714142858511025a0662064c08f01911d2617f8968867b0cf449044f988861d22104c4430411095e27c825691ef12f468948eb83de227a469c02111a523a6073807487ab0f5452348e78402121a13ac3cd04e9062e14a818a919b101c46648e586b60d523e6c7cd030104a60208128915700fc14b834b05b905760ea815c84af1404287850704ad200e05b80b1100518ae31586a29083122c473483f896e1762407c71b00dd1f9651a85030a511ef6203892e8f6718244e947ad86b6033a1dec51d086e12141de8cd08e3712f451b470b8a2e29722f0c3db134d176e0a082388b8f0b4459c45ab85522ce22d2c2e717e1161625d81eb1a9d15fe2bf89810996260a2bfc4c5098e25fa0aec46b02b906ae03381aa825f0b2453140d181a204bc365457b808624b22b8c22d0ad7086c28282908acb1004643454d87b630ca27bc02d056a22ac03544cf967e2d1c1128b16899b0c7416c449d81e6042a23cc4e10a7111de16488d488e3010c69182de8813005c00d8df3107a0b7a198c74f1965074e31486cf0152197a0d6c1d303590c3625b8d30860b1f9c0a9809280eb00ec03a42d38ea6087212bc5d705e5085e28d8c55042e144a003c007192a095c24c849312e5095e64a897b088632542664243896e1f9211cc7e706cd087e11c8dbf0fce287c68e4213896e350a0f4c3670a1e087a0f3c2d30605078e21b871a838712f40e1419d8032005405e417591ee36e20a8c4071289047e2038948822f045c37583c30da9045e1e587bc81c307e409c880f030e32bc070821282030b1c197409389760cda044c2290766150203ec1510176087a025c4bd0f6501260468470803f15ac12a825b0cfd003601a85c6800b02141a283ef01aa16142c0807d0aca0cc4002806a800f239447488eb11e1000e001830d1559000e0038ac1001a000c0258ab4800f00340018ab5038e047c53680890602095c2a64003801a0764564800300922b0400380928007047c5368ac9001a02240018101158211e41b0835b15962b1c56181610486007a080c461023e29b418a800d09ba02240038acb06ca0d7c5638ac3136616f465085a50b9605d430a84131562044c13581e703d22adc0cd8c70801b2ae456481e3001a1194233819d159500360f181011596075408f8a6d0812045c560836106b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c34f420f837a083c29341bd837a14b404441bd90b602240de800304f6053c5c38527078209cc29085ff189e1d743958c3a84f702245c382c6837b022413d81bd18c2148429383c10fc61d72163c14f091e2d0c293427b8596255c4f9843b01660e246164161927a1d2c508885e829f00440b0814e846702e452e8a6506050586008867b01120044306823302c2078c1e5423381122e1c30641e387b21f620dec50f0406081450f8700808301040dac1b500ed058600881610112000c0f182cb16e90586008867b0112183416a801107b205843f186a482c3004431680030c1a004404482d502fa06940b087d51472205a0b0c0110112000c30682d502fa05820d2c3d9113905860b0869082fb0f64115851b146e2abc11f84bf027e052c60f8c5a82c323fc4a486de829f2c0429341378456146c0a381eb155e031448d81bc8007022420b813700062e1c2024137800604dc24a865c826f000c0088662800704dc0a78495091e000c20b808907b2226c0088521170e25cc64e871710460aa416389f1034a24441bc8387129a24346cf83f6826f053c24a8003082e02241ec889b0a422e1c4b98675034a15a409b8c1f02620c640b0817f02fa08cc13d8426829f004420b808900062e1c19783828007000c0a7848f078e201c0e989f0878f123c33b8cd30c51053e00886d30022000c1c186f7029e1bea1c1c0110cf5053e0fb83830a4d000e29383c701820f3413980890bda053c03d80030cde27c430685270782105c3908cd8800702a400189f10f01183600881e393a2149a0a7c14f03c50f3629383cd092a2b9a20bc4170112216c296c2cb0fa6285220bc527043e0b5215cc4b911b1003e007852d057110163bd8656878f0f1c31043cd80220f34202877b0f5d10162938405078e1c42202ccd30da50f363be880b10b21c221e5c663065f07dc37d86f1085a0f3216ac52700222c02107c011041d04de2818137183d087e24a83cb0dc5083e573849513a1067e1658384802327b400841758f361502097ccf3075d029e42e880512661d1c59088928023022410780a7002212cc39282cb108a1cf2008c0a70966105c053820f0966022400882d50c1a05343f94011825e029c28b84b3146e27bc04485210a4e22240ba821f1b7e00440cb80771116098c11987a50a7e2b945bd8465033e06845ac8b8f02ca2d1a0a8c40d02a10b562878203040a287c531412f814e0224093c12f0a0e2452053c20f05aa27bc04480a70c060f6444d8c4f08020cbc20240a7841e0b544f780890a4e0f040538a3b0e0a02e409347058f3a1e44382479d891619146b6865e87a308ac51e42d5841e27bc1e882d50a4e0f04210840114761e742458ae68f3b2954350437d86fa30a2202c4050a810f464f783d10a4d128e25a82bb08472c541a844058f9e122c3e8420f841e1014259841790c6138a202c527078227bc1078405082e128c245869f08461f3c12a8201103a2092251c3c114761f8c3504417880a083c044895d13de2cac03c8b3916dd10161078527078207c427484c109461082107c08910b6149c1e0820f05962852107c52713de216c1078a3b0f3a122c20b8d251b52132c194840115c61f7c202479d8d4209544d18270841f27bc2938a3b0546216c107848b0f2319743c886ee841f28ec10787058796257a107c2a3041e197a1e8c17509160f4220bc4170f3a22b220bc70512c2105c4564aa183e21f32197c8550a222bb462e4127824e0cba51ec0b9148e0874509c2cd057a1f5a450c905029604fc45049ef8112149c1e084d105de36da482c21b044202d43eb48a18fba1f5c10e485b8a42045c293484184d236323c0ca3d0cd91cfe3cf8268892736f44cf420f83ee083c22383cd8f0213ca0d5c4d109d1029e1638b770af102260d580a701122282053c49b0112124c0d586f681131cfc04484b31b7e053440f850d08720f34575885a811324140d5873f0a42022442086b30862132c4e680a70959241618885268e7f34cc39f81ab11431484550473f8e7e34cc329484183562104470473f8e7e0f345f981a50a1a1e5e2b48131103d1cfe39f848b1a660f3447087f10f2307dc509878186f2069239fcd3303561aca094c2d102511cee25b82d116451c9e26088a0835706ac13983cd1a6606ac2908837096e34ec04441ab9a6606ac5f1866b0a4e0f0439f4707817220ac3e5890507551c0e1e08c4e83570f3469981ab106e2f043814245849a0912120c0cd04811c0e69981ab0e060f345f988370a4e0f0450a8d3303561c1c33087970e431e2c6764707879a34cc0d5883705ae10dc383470397e6149c3908d3302621c0a390cd33079a06ac41b84371a1e0b5c5648707958e06920d5c73b0aa6053439d8d33079a1c1c2a981310966146451b81ab0ad219843908a110f0106ae29080fb03551c0e2b4879083571c9c38187eb03560764171473b97c6149c1e0873b1a6619ac39fc7e30d291cee39d8d330a421e7c044473b9a661ac46998bf3079a14840448dcb0ca635b439d89ef0e7d2fce699866a882f295412a841704e12f8e3fe852697bf12f42ec4ac78a062b1a5e0cb750bee318454bc2c504062baa50eca1d06be00224a0c94105fe0c2454b4bbd9492060a3f1c25508451c163f1870518a6206a242c14d09092ed60608002879b0f34293486f9422) (q (ReplayFast.packedGroup 6 0x1c07d81e501721f2c16283aa83cb001c07d838904ea0b640f28abc87130e2400383a3045a291c362c98107c50e8e00383e7159a0fa21c4c007118208ac1098c4f00de03ec3a5883e85bb301460784a71719001e1158006858b14241c4804514da0b7211cc6b70d520db435741e983d202ec11c401185ee2a3a003c0110e8e001a12fc6b70d66182c35841798d8a1ba41b586be828b31546198505074e0872003c01102f2001c10d82210a16080c05d89db044605141608a9712c612fa0c9c71f10f625244ad414580220b14003821b0a220cac1ed850b13b6088405d850f047e05e40c181f106ce20f441f40078022001c47981f102fa31e40a28180831f1b4453e414583e204fc28d88410402058c14984e8800f00440038045028a05e40088007008a063c09f825f044612fc14b809b13b5063e1d3821d0a161f5c39e88c513b5001e00887fd02f20b140088a3501760f6c0a6818f000e056c4ed86ef0ef9063e008813f146a02ec111814d074605e40c9879d06b61df40c789da832704fc0c9821902ca31cc13e46ef86b61d2441b878511dd15c639586fe887f103437042c580220b1410d823f0442080c05d8223087e0b1410d80110a220cac3f183e8887f0e9c14a8a970ae21bba162c2a30022208c40e843f058a053400387bb1552202c2d689c8907b205c3be413382661ad2411c011103a0fec0a6814b027e208c1118295105715245034823802220743fec17d06550b163fe89b2828b0514162822282f305e4008481d87d210fe21f8010902f0d6c3a4480b9366134c38b8c108f77267c40587fd0f75202e4d988cd08223032111c7d704451b161b4836f0d891ff63fe83c88fd7140c15347738fd6212c405877288cf205c23284671775205e5ae846316cd1fe635b86b3098e1fe2405c40d1175201e609891f06d225ba3fcc68111ea19aa368c30116b90a16116828480231b44008822b0fe732cc11040118da2004411589628fcf2fd418a8a9a8fc708b444b4745808603ba382c04305bd1b4601b81470da2230400881f1029a1e7c27483630ddf152441f46d180220f9c1168a091541014659d8b2d15f2014454f422597462c741128b628af724fc155891c8023004411587450da20f9c2bd46d1802208ac62a8a091132141410d81310e0915ee2bd8bc288db1d14368846d0ddd1c1637d87050de915ee001857a8fab103436e40118022148413a83e7000608ac5e147bb97ea1ec61858aa885b70b6c3d7c2950a911e9600c8015017d1e7621e848106be0a9a099c1330d6d1d264a087488f230444142475d862a0c043ae47618922125c4118761142221b23c2c1a511e11df625f807306a51dee0b38cd08ebb300c5fc84a717151d2e3a5831506122a023a5ca8b06162ec23a3c03700b602ec11047158ff21c5239ec3a709cf0b0427343c987921baa12fc17d06560eac16080b3041f083c12f45d98972176226dc9fd1822136c5cd4717991e1ada21fc43f07b6230238aca8b06022ee2243c269090d10fe21f848782221e1221fc179045a31541348505090d102628782a68707143c21e843f04472bac10e401180220f0446082748023088c35c822b0e2a088c1f3840900220e0c3cf87168e57125c37947178e2e1b5238ac6ff0447088c38a822d1412226455981338d6618e409986b08e2b1c5411147178e2e2b4433a471795a224243454715845a329c44c87150e2d1c8624886ec8e2f134c3668497098a2f2a38acad104511c4642e81870e8d088e35b86d3194e226437b82230de11c260c3874c823f103408f47058c161bba310cbbb16ce119c5e5460d878624ca2ffc3c3198a24da204c57f08111776132896a8af723bc4c189f709222f041c1897e8a5b010c2bd8019017d14961b082a687171fe41c5407d93260e9c03e432f865e088227ec2af089613b41cc446d86f60e6415786b485af12242158a0084a714cc3854143924a0b4425c8359007a27940a1807284531bc423686ec82a724844968cce818f094c063822880fb054c03e898d10560b5c3eb44e7841e087226fccf10d3110ee05b80b10fcd10e64bb8aff12e1105e4dc86d28813134c5e24405896630ba119c14d04650c161b08424812712dc0f685191bba098c50e84e680fb288c18280930a1e01f21fbc6271a7e1a7a107c511041d0f3629a89f4879713f448d43c7838220f2119c7bb0465070621c8b9c835b0e243d840698a6e01a40e04025804a06b207ec0130811001607e800482ab0554482438b97620bdc5dc4383845610dc0a687010bee0cbe02185ae80232abc0f5822b018a051c28d8011065d05e61158a1701762abc0f5817919120e0a17dcbdd152a0bec5e9419983322ad20bcc14700b605e21c1c147177a2862197c1831236177450c42d592f61ec445042c7826e27ca14cc2af055a214a0b0c161101509ee0a580430441087e575875f0441083e1018aeb03ce1f5a0f1c3c1084e045a0dec29906410696262871509bd05f611585110716053e1c4825e826f0b3415e8aeb183e2542044c0030a49004625e8136800702240018011082e2e1c2938521136d00460a784950cea000e293814f037a087c044820f037a0f640a784950022000c3778ced134a100412a89030d3d00460a781bd092a09ec0a78495037a0224107801103c605f40d2868b0c4e252436c427b8dde) (ReplayFast.packedGroup 6 0x3141018aeb040201040288263074e0b1c1c5829d13ba10443ca801f17a20c2c549407391ce01cc0be8051011230cc0e6ccad04c61efc5d0417d87c601ce473805100e630cc0adc08901771a4c33e81ff02b501ce03980bb0439056e044801f0c961a4c11e86fc80e7056c0a5807300a20e9c0be85b700f612d41a882a3058d05f60ad813f0296088c60f807300820e9c3e18219027e0144131851b058e0e2c14e82a101362774289841105b6058c00f879515ea08943c0415b843602ee2828c5507d101ce4738041017604fc0a5822300e604fc0a58c1f029a01440e683fb02fa04ca039c0bb027e052c111805100e606b403d815a80e7014405d814d02960b1c28d83a703d213fc29c84bf00e60b0a16dc51d07d107a61d380bb043201440a6813f02960b1c1118c1f0262098c28d81e905b6057c2eb838a85b71f3c3e88281135507a628d8383069902ee028821b0a0a02ec0f4421f8a222a5c19541e98522073600f80890c9618bc37f86eb0d4e04140e640bb808208841d3821b0406288c10f81e9044201441638c6701750b1e34a866b1b021aba05dc22101760e9c1c5829d0efa0d5c0bc42c386a60a8e1ad838a85071f045d042818fa212343e7427d85fe2e7a115c3e9140e05f6556817882b7007c1318115139e05e430f414593461a82077c6fd0dc21a4c37986c713be192a06fc9a50a82101c4b640598d8a047a028c22b00a236340f889e70e7d01461158051000e146c02c85f7142e088410e88150296142c3eb828300e607f415d833906a5016602c814d028e04fc1158051000e146c0778ca90fba05cc14180df146d03be02c81470f3e08ac02c80ef02e609a413e40ef80b2051c3cf8051000e03bc09bc757084103be02c814b00a204fc077814d045604dc00385310a3e02fc28d81450882134c2bf8001013d051600385310a3e02fc28d84410006056c04f413780b2052c028813f01de02fc1348007078204fc077822b0a620294140841f10860bbc19082a901120e84389892914722182077c007026e05f44f940598456014411f80070a3630f4287851104060b1c282850b050603bc02c874505460bbc0a242a38642001a141c269108d01461158051102a21041158051102a09a41414285852e0c7a141c22b00a2001c10e850518aa0b0c0a587d7029a04fc1418a3d07ca0a1417583e50546134c08b83e502c60f4c26d882d104e357c41a42a382ca0b6a142c2ed126a05a4192428384560144003821d0a0a3154161814b0fae053409f82850546058c141817305b62024193428382220a0a16dc17306460af408b83d312322f0a151c2ed126a05943c8428584560144003821d0a0a315428883e514260c0a028c2c3028e08ac0288d8d050a01bc134428585460146161813f029601444ea843280a308ac1d180b900a2269c08b82da80a308ac1d180b9078e01441e083e5050a09f4081824d08f6047c20e86e888f715041e8ccc502a10f1e16183a30b260f1c1c68432878f001c1d183d10456282408b83e505b50e8e028822b0f210cd60c0847b064505564958de512450146161814700a201bc1618051000e0f440b2814d045605544d38117178609a41e9867d0cf6125433a415584560b0c003805107a20f9462a84ff028e05342c981730a3614e406fc2eb066a12fa028c2c302e604fc0a6814b0456001c1358cab07461d7c11180a1078e05542e1824d04f20d6c1778361051e139c24388c1062e014413286ee80a31e540288c0915562cbc57e8b3d0686037a243c3e5022e290a0aac4870586272c1e383a30ebe0284115813f0296088c1f2811717860d8c3cc815485bb0d841474155822e0f941ad8411000605543f782dc878f0b0c0b98007064a0b0c0a3879f078d1bbe37184890dc91b1620381510912250a273c2650dd10f1e11582c3027e052c1d18223090e0f921d1c2c302e608640a580070a36006405f817d057a0f1c4d383a306450f1e161814b003202fc00383dd02fa0af428d821902e60c841d1c2ed06b60a8428f809b0a250d3602a851285bf0a5c5bb42db8822290a162c76d130621f45088834858708ac10d850518aa08ac13dc23f01121a4c33e87bd0dd5097e31986350c8228fc31f422d8fda2324502884c8327064c3b1420b903621ac4b08a050eb1064e0c9882683cb24cc155890e832721bc4bb4155832620ca0a2c21b02fe080c0b140b587de2a9a022c04506220b12008c30b00210116162830706262a7a020c0370fe5001e003822b008200dc11040078082001c05a805a8083055444c800703ca01140aa8041045a05141f1820b026204342128a0906c21c5412f420b845a0434482821b0a22142c287859701d60d3c1a685250849051639e8a468083001c0aa822d028a09ec654810d04420104105427b800e02d40aa8145045a32a4086827b036a03aa13dc22d1952043410d850b0b2e06dc0754145800e0554116804507c6051452341558746011646080070d8a0b6c115804505860552022c6c504f6011400382db04560e2416f829503ca20aa1c4c0b909cd09ee00382db0456088405783c70d8a08ac13d80070f9608fc16f87af107d0b6e36280070da21c1c13a822b04f60b6c1c446d18fb20b62362c007149609d416283898a4e1ae2162c7e706121ec20f2c389000e07941d186c5045a05120f2c8c10712))) (q (ReplayFast.packedGroup 6 0x7f65f28be7040a2f6423186f482eb006400d8009014e287c25f806701be05841548a3d00a2146c1e084cd044604c40fe8753043a029467083a102e907f63e785bb0fa10586028827a81bf0024053829b00a202240f48d0113b21efc06280df0589029e0338009147a024c0f48281043605340ae8299014e0a8c3d140a780ce024c140821b00a2002406281e902ba28f40a68299043a029409883c1050a029c2e782a682ab11942318b6a814f006c00a837913aa0e6c0aa80a70c1605820aec43d0fd611f2004c05104c6024c0048067011207a414881fd046622643df857f02b907f6033805104c6024c00482830a360b6405c8a1703f90a4628d8d9b0e6203140fe4283812607a40338a470502086c0a6828305320f8c14882a38a0614041534283887a3404141429980a202242bf87bf04c60a045ea80c50836331416242818a221022106c2630e2e0c8c5ea8b89041a0a8c6d58343109e1cda0aec3eb195a2f9a049c2ef01260b7c14c828082330bec0ae8449179a04645b442fb97aa11245a842a597da2f745a7811916d90a0614b81e9054a0bbc68080930642226425f8067148e146c1e08ce105f505765a08b4b099e0572049c1e9054a0bbc680889900ce0a5c5238051012508a6020822281270ca4131832301261f3c11487d105020abc2d243238f82098c38b820d054631d45ea82b1117d0bbe0338297054a01440f482ef04f60c3e14b8a47054a12044ec847d04360f940b4816506690bee208805104c6036c01980ed014a0a1417d805917b62f445f58af508c6135c1a3891685f710445f68bdd17a62bdc5f48b1f009a0174042859f02a2047c07f855f099231a2049c09305fe0c245e6409381262f72177ca470e020a0e1f0828283d30d8c0f442c7852a291c1f183fa85870a74450415b90e220a40ad8764843f0e841ca839883d313040288067043e07a46198c550782140c2828501043a029405c88a1054e0aa429f822906f60e72160c0a505090a0e368828283d301440f442998ea6031210fc06711420a5c5238051043e087405282991866097e260825e853313041e0853f050b31641144283863e0a6441f425f8112097a10fc21f0506019c14288a08507019c450821f052e291c02880d10532098c141421f8a0a019c4508297148e087a14cc29906220c1c17e8bf08547237c47187f115fe220a14cc9e906120bfc5f7420d918e232c43f8aff0fd904ee549830117b504ce04487bf026500ae044805d0f7e098c106821b169207d4223802b0342046c05f85f902761644279837f08ad09ee044857f04bf1efc29f42298f1e094412a87c88447058c0bf414f829e1f020ffc0890afe22cc571882e826721c4414897903fe04ca10ccbcf170615ec10c871105560abc4894219855a0abc47d415b942225e2099c871047a1d9205fc1330e99019e0398067017e14c4028815b018a144400f80890d2619f431789490a821b8420083f082b701440ad41cf971e2e945ac81cf173d02ce26980b2841f1bf434986ff136a192a05fc223028e35ec10c82d300a2088c00f8147029604fc10780bf045202840cb825f19320fc212fc01f04c60454208879504be2cdc5c281870c55089622680590a81086610c82010446051c61f4219844a0144107801f04c60862127c26512dd08ae24486fe8447083c10d832f044508a61328688844b083c1f242238a1e1c04028823f04c6141408a82230f46007c08b8b4d179e2cd45f2844907ed088e282821f98aa0f9210cc1171741083e033820f044604fc0a58219043a307c10f42198a2208641d54223841e051c4738067041e0f74028814702b5087e57582bd0655085e37581050d4d083e033821b041e284c205420f80ce0f641ee827a83d302243df82650dd5019e020806681270bdc5e9407d80fa15c2033c06700e7080406288e680cf019c049821d0a0a0a44033807300a2098c0f4409380ce01cc0288263012622640a6832f070a343c04484d30f7e15fc13a8be6812701cc3d280670e0a30cc049420597c22e0c2538be683d3007c13a8ba0826724fc11e8860812720fc022806780e6019c50b81470b5e0054197830f07ce252c179838b0ff1019e0338221043a144428585050a1e085c049406780e6024c44c852d00ce2cac049894b113204cc049894b113201cc236822903d204c444b41e98be62c0c367417d80a2007a033c0931296226402883c100e63154282821b0262052c6bb80bf00320bcc03386ab0d62354c354406784c6007c17d817d0dda019c1738af282fb12345a286ce829f1f3c3e882810856112c4f182af05321fdc127888681df1efc059c57f174d024e03983e680fb126c24c86f080e702cc0a380730ad60144059809300e6285c06285110656087c154883f01121c72039c0b300e60f6c03e883f00a2024c1ed8a17018a080c57580890c5e1a4c37f8a3906d61b8419e86c6816705f4530817d0166053c19581e9040a2b2c61980ee840b2a5c398414f8a22053a0f4c2c1041d05f603983db02fa088410e8a35027e05340a58511040a1fec39e83ad01df0224077417d80a2043c03983a707b602240be86b8839b10941ae852482fb0c141c5407380a2022403980c50a0a08040be81e9052207320f4c3e302fb01cc062850500820c3c1018a1715d605f410f82910a2208aa0bec073142e) (q (ReplayFast.packedGroup 6 0x8bc02c808900a2051c25b869311ba19f2028c005045e022402080510175019e04486928057001411780890dfe0144002822f008200ac04487bf00e500ae020802b000a08bc028827301121efc033809313861ccc47a872c8127022400c4073998a07fa02cc051000a022411786a680570144002822f011200ac3df805880570014117820104960614044802a80cf022445b87e90e6a28444244059803214fa020c05101a500ae37e80190c221bca00cc6fd098a1bfa00ac2170c5d004618e82228013002412d8255107100263e382510fb5001628d8011000a080411f8ddd187d0016028851b002202241318019000a16c427f8c550f7e057c0b98984800b00640a6800900ce04c404480050a6228f437e86c70de6326c36a40058012019c00c814d028e06440a58051002a30cc62a80770a060014075841f07e10016028800900ce00640a681470296064401580150a9a3154282821d015e14042818077186604fc06d8041003a007c16c83c104c6073420f8059000a205c1af88df11c2132c5d3405985b2029400f826300b200165d28ba315aa001418a877280b30b6413188170ee6253c355401584c6022400a402b803205340a380670322052c02882630112252c00ac7bf002a02e46fb401980a2098c033851b00220224110821b0f6a14442858505040609b42d8891518aa04b43df80150032016404482630f7e00540fa8133017e0dec01540599142019a015c2f5014a0bac01582a9073d00ae1408287053a0d7c0b181190549006645084d113b1005616c883f07ce09d410c401180e6019c45080510112002400a85310f7e098c00880b2802b019c0088015071a00640288263003e134c5d28ba704fa1c5a00cc2c305b9005600a82d30012005444c805104c6004403380b900820064062801f02be165c25f8c3318aa140c280802b05860a541b0835301ce1092015c3c1097e006c0cb84d304c6036c01582a9052e0d3c075841f00b2037c62586ac80b304ec3ea875d000900ae153874906521ad469286b280331d4c00a4005952229c453a8a6f0132001200ac01109a60144044826301dd004603980671142019c008821d01720144131894b0a3602243df801505ca0a7c17683d504ea0f9c237811d07a6006200ac05100220314033821b03e600244a5821d0e6202e404487bf0056064413184130a3600540b481ce802b057c0c0820f037a0a4a008c0671142252c02880590442053400882ed031600aa008c0590442053450b80150a22252c0338d9b126a05a41b2835f051e0a0400882bb1bed0166287894b00ce014405c8059052a0bb4380802b907e09d41f3802a80b3366c4a5805104bd00ae131801f00fa2f9200cc26301121efc41989d310690046028806701121efc50b8015107e098c6fb82d5002209d436a8c4b0dc10026033800904020314037400980ce228400480a70012006402c8067147a05740158c3318aa0f042818505043a029462c854108020fc43cd4059857e1012015c06700a2098c0f480190036065c0ae814f0112056c01582a9052e0a5415d85bf0a7e1edc049842b0896113c2318bd717022bcc25381a10ed500ae033805103d2002400c8089147a056c131815d0036065c0a782f5050e005401584b5094613a41a8817302da0a7415282fb1152024c3db402b84c6056c03b853f0f6e0164049842b02c20ac42258b7f089e2bc4098802a82c3223c4008741164224720a7c089147a0bb4187811707ca053a0aec067003201440448a3d0f7e30cc62a83c10a0a0b0410e401980120064053c0c507961f8200cc05100ce002405380fb107e07a404487bf0036098c0cb801905520a5c14a829b02ba056c0b087b7144e024a0b0cbed091a024c43b415d88fa0b6c1e4814f840a1bf2053cc551a0614143d340198036065c028808904c6291c2028d03107e1efc0ad8cad07c22f3c00c8b8281271da44bf8a11105d016649f84cb1275006615781608013006c0f4805100ce002400c80a70382016415483890576024c0b2815d0e2e053c24b848d12fa1d9c43a8a111059024e3e887cf012612343e0405983d20024033801b014e070400c805102fa01640ba815d82ba064a0bac0510012098c0be801903820cf4208817517d22f442248445044905d61e8811e80b307041318bed067a01642088bea82cb098c5d3414f8e2e053c06884fc82c324fc384886082bb131445684391049037e06f88ca829f24e467e40df845a1ce2053c1470331024e3e78a250fa1006600481e900ce10f400c82bb05da0574680830e803307a4004848500ce01440448263129620fc3df801905860a542ea8a47195a0f84162815b092e2f9200cc4811b36086c0b283c907d22e5c5f38be509b2093a004c00905d6006400482a1052a1c040338a4700a20b0c14f801b03d2024c05381470451029e1318197014e0eb410640a7814e037c0c984910ec225c206fc497091a245c1b48966814f2f4c5f68a0303ca36ac67e409380a2053a00cc00905420a54380806705da022400c8807107d006617682c68013006c00480a701be058400c80c5028e1414111831d0f450066004806703d2029c06f81610032006c50f82a9147a024c0288263032e05d43d18505043604c400f81fd064a05cc11981930416183450184c509ba2e62119c44f138e10ac2ee85ff12c9) (ReplayFast.packedGroup 6 0x1d46338a0f156e0302048c027001a003c53e841300be063c045802116b60e9c04c834106e202442e5409980422d6c045800d004e104c69b81e115be0a5c4698b5f0aba0d142a7405f804e0f6401dc00d041500860068027082603441e781210a95003e65983d904150036013841301b6008456f803b01ce2cc4592805f01e2064c5ad808f0216162c2ac83cf14fa07145b0800d04362d7458c804d0512026400741c5804e008456f80e70ae9064e0108adf01ce2cc459280f101b6009c209808f0216162c2ac8193038a29f40c78cfe838b064c5ae820d036d064e0108adf0076064c0dcccb914f9064e0108adf01ce2cc459280f1004e104c06d808f0216162c2ac819319fd06c61a0837083270c545b240218326036c0138a7d082600845b2419d81f215dc0368c6907fe26fc12c823504c22d62010c02100fe0c542e088d3068a15745af852f06be2d9c26b83768327064c5ad820d16c232cc18c81b88327021406d80270826064c65982f50409064e06d85c514f905b61b08b5c82b70d042d0402782b62d8c01381b116c1056e0138b6102da064c59881110226269c0ad4193963203cc0138b6102da001406080db0b3a067459240498092030e1b28b66812315cc53e402782da02440138a7d001a2d7400280c301422c641dd8b6308661042007c08f093a08142c78adf0a5e003c1b84027804e064a068c341068e01d456f402783b62d6c1e7855d0a5e156c22f855500da013c598808f01a20bd40b68a0f01b6171456f8b2500be03c408583e5163207144618027133230620edcb3103262c64068831716ba0c7453e808f05ea0eec5b1847308220fb407980db0b02230c592419382da082a048c0d105ea02445ad831d062e2d740c9809d027a2d8a0c9ca7d01162d7406d80e715be234c2ab856113822d7c0bfcb19077604261ae8b628123034417a816d021229f40068b5d16ca001414480c101b6039c56f802d068e167c08d80910ac6048c2d481928213044406d80e70b8a2b7a013c08f14fa011c01383cf021215541358c6903b62d5c649817e838b090c2cb40d1838a05b40688b60838b05b41f1417b86ca36ea0b6c16d16c205ec10b86af038a2d740b6820316c108661e7855d0a5e05d410e421786222d920e2c16d036f06dc5b0417b82da05ec10b81c506322d843ab81b116c507160b681c4842f2d845ad831f06b62d7c1a186bf040710541b08b6282f705b44d0821682db0e445068a0f074e2d6c10c83dd04060d041108a7d001a2d745b282290122048c233822502da11e40bd416d87220e9c5ad821904060d041108a7d001a2d945ae809102460f741148225096a09da048c2890b72328422e85cb18de2cfc0b98b57012213740b64225844a23f43794229897204a42e88dcc844b122c115422184360882111c36316cd086611183410431088e1d38b5b04360e446598a7d0443009c1e7855708ba2a1c15a8b5d0516087210dc2f706162d740068a7c8407086410183dd0d8e000c5b24203874e2d6c10d8b5d0512013417a834706862b7c474803b00ea2cc406d8b2500be03c41108a7d0406003a110c0f1011e0f3c2aa855b00da117c085841916320ee41f988c284370f741d38b5b16ca086c1a1821d86b62d7a10dc0030d8d08661d38b5b072208645ae800d06b629f45af830b004e0f3c1a1828b043508661d38b5b05ee086210dca590aad086650786a907d200ac1a38adf0076249c03b421788221e545b141c596c206e65ae81b7876a2c620d8c3b3163105961358a7d011628345078539007e06e41a78b3f0b7e06dc0d98b57115e2d5209ec3bb1631046e042899700d500c61848b64801f2d941a08077033600c40b981af001e2cfc5aa82b10566046c09e403196ca2d5c0bd84dd02ca06c40e2400f82e606bc59f8b550062112408d800e841f0d1c27b420d863a00e42e981730b05082e00280c0840b0d1c3bb859e8407026458c420199d603c459241ff89a62f2a0accc7911d903be28e83e680e3145c25d888480d300140a480ef002e01c428b806902b103be03884bb14d20b4407780ec83eb07d413841fd9a5a34a44d841f58206034a0f4c089125d0796349880d0d4d073e0b88c32839b001433041c18786196a0dec9c30c61018603085b4836b135c4de84630b7a0224254849e835b135c1b9419d8b12321404c80d503330fb42084195886e14743bd419389120ada0c8c06f0329062e401830283132a1454483ef14e5061e5b8832081f70b2407d417d8a0e236a0bcc64b030e1a4a0bac3430a9505b617b837282cb0244635859503360d0401941618b360bca09dc13b05e5057e47c864a82bb105c26381d282b70f046278116829f242c37f414d8c961b1c060892f00f227ac317414b84ae16b41d441478e421ac209fc4071aa217ec2a0413b833a062a099c19d035904b61578c42823f193c30c8a390cb1047609c845109e2047202bc12100ad0476519844c823309a413f40ef8f8a0d6206fc4ff09e9034e3048cce819b2f742358b6c818b03340c440138026176a05fc72f0a51028e0d680a281770d9c286843b060502e60868a2a81670b3c15f8d62815f1f0417387d0814f0544263811e81271e4c370403d807a06d2039c49709f9016608b8c590da9010602086ea80a31b1c370804193f21bf2015c17904710016020802b000a)))) (q (q (ReplayFast.packedGroup 6 0xd04036865b00ba022433283db012b269c01a409380ba00be32b865b03820dec01780910cba0e641588655096a120a048c4b30905023e03f865e805f0224332865b0cc600bc6538df10cbd00be32d8651005e0992045c66306da196a043c8a70a81021604486650c9a09544d386508103022433288a714ae0ff432f406d86d2194a01ac6510cba1954036865f01020f7c042865705ae198c29881370bde130401a40858c0625a4326408180da197c32e865513c6194a036c65d0a3a1d3c329806d0caa0ab4622407f8ca6147403f86550102234422d8656810310dc28e80810cc6207c5c881671411020632d8d93098a198203fc4b9077901d61ed80750f16295a03ac25d0cbd01b646886568047124424b802280c7126c24784950ca6197c2f6865c80c3024c37e405f90320fe202ec05d02f6109202ec4b309d601740b8817300aa245202ec05d103e141c510405d8966222c0818517146e02240f240578d8e22e4317405388ce26ea026c33b096a338427d83ac8093101c1bd83c31aa2316429e854101ea023c0eb8095077d011e4978bb480872924075403f8c9a26146da84c115c607c4328403595c61932018c8310c6100be12a864c8053022433240238cba09cc32f402185c605cc2598186801f149c332400d8862132c56040038006219c310400b80160d8c048800b06c22d8c0018a7d01162d9c0068b090046003c5af8063163203fc0108b5703963232010c00b06c22d8c58c80ff000629f40458b67008e0084598800f16be018c01485550ab201b42d38b5904f2098406c8b248053000c53e808b001a2c2401180ca8007002c021802916c2002c0078b5f001a2c245ad802f05160c1c1a18397056a16cc2528b650006080c1eb40298016003c18d823b14922d6c56a835300621aa2005c00f16be2d74146802116622c6401483bb076a2d8c5b0809d01b6002c52482f516ca06d4061400b80162b7a014ca7d00522c645ae83bb16c60c040068b090046003c5af8b5d051a022c02985550aba32042a1852f117a0ccc1b984c3018500a658c8341001e2d7c5ae834506862b7c5ad8d3701b62c94014808b14fa08ec1da8b60805303e40068b09001e2d7c5ae804d00c60ed45b0823b14fa063c011805302ca06742aa402180522b7c0248021008e0172010c0350832023c0078b5f01ee018c0068b09007e00842c3403f80ae0d8c5b381cb007e2d5a02bc05716b900fe0148adf00be2d6c01f8a0d141e07445aa81af069e14e202fc02915be00d420c800f16be03dc1a1802714fa00c4154808f06e2173422f810b01b6033a024c0350832023c0078b5f001a2c2417a805716ba01245ad802f05160d0c013837114fa172c18d85a90f522d82024c05716ba0bd40148adf006a106407b800d16120c6453e804900be351202eca4914f9015e09e80348093008c2d18cbf13c100d601a8b6116c60d945b3804906c22d740078b5f051a2d9426b89bd1942172c064404996c20bf40b64035806a2d8c1b08b5d0092015c5ad404996c600d41b08b5d041a0c0453e4035801a2c245b1807514fa008c04380530aba14bc2aa8559006a0d845ae802915be00fc58c80f3001e2d7c1468c8105d201340318c6900922d5c1b28b6700c213245aa805d06e501d61068035801e2d7c1b08b5d051a2d6c01a807f0b920214174804d00c6023c4cc82010992030a01acb5b00ea003c5af800d1612104c0478343004e0dc453e85c90ac2020401a4085801e2d7c2dc8ca10b9601fc209808f06860dc203fc00f16be26bc0cc8c7a80eb01d417a800f16be0d845ae828d001a2c2418e8a7d16ca023c01180530aaa3204174836508cd01d61b08b5b05ea2d745b28b25001e2d7c1a1808f001a2c2403a81ad018501d606e80f1012e0d0c017828d009a018c2e585c90a8a16a422c8c8501560adc0fd842f1a960352035c3ad082101761a081ae80af0be45b24029801a2c24071800b801a2c2403f802906b62d740058b6100520ec4084402980162d84042800d161200a45af834500d6158c2a280ad042e0034584802916c22d7c1a2808500d6159c29783c306e1002e042800d161200a40058a7d001e2d7c2b689c0801f0d6c0bf8b5c801708345ad803116b6167c2b185450b8a29f40068b09005201d45b0800b07220244055805716ba0c6c00783e280af167c2b185a91942157c1a3805d009a015c1448123056e115c09a860a81230034584807f812e2c92005c59f0ac615140428029041e002c05640758b3e158c2a28085072e1634005820e80af0d1c17b811a80770d3c16c400f801e00ec021c039197100ee209800d161229f4011808b16ca0c542be837709ae088a007c00f16b6104c10c8a7d06360f9c5048160806b292456f4027879e04840ba402181ba2c92007cb5b16c20034584839716ca30cc00186d4801b0034007802701420cac01d400d804e2d6c0068021006a001405e4027804e2d7400781b6804f010c0dc805715be009c1a2821c804f003c5b0831311a61574297807f004e104c1b84057801e2d840488a7d01160c4c02b80748123010c65c4075801a01d40078b61004e104c04583130361017e17a831914fa022c0ad400f8122026402f800f16b6010c1d382950ade078425c88e4801f009c006800f0043008453e4099801a01d4633809101320e9c3d64099801a) (q (ReplayFast.packedGroup 6 0x18bc08a873b0daa030447b83eb195a28b2020c04d0dc2022c37f805d0081005604586ff0dfa0134002826b0c9602ac3638061014202b431780571aca0aa405e805d19e61bac00a81150bbe343403d8851125d02f632580050de6057c6b940ad8142013405586c70dfa192c04586ff0dc20014007806f00ba1bcc0af842d0f56082410a844f15ae1b52050c04d0156018437e808b0dfe0014007802902f2028465d8cb70de604c42a986f881571bf4325808b0dfe001400784b501561bcc28b8a37005207e43bf823c81571bf404586ff085a028427c83548143192c002800f013b27ec01440978262025a04cc029000a01f204ac0a51315013602686ff01171bf43ad867c80cf09cc37c404d812a019c002826b009a022c02e8099013a18bc02b801501ca24bc1c38ce30759027602e806e81332514045c09500ce0134045840f025d025e2b4867c812b0014007809502a618ba04ac251000a07d4007409380420402048c1a7068a12ba047c6fd0d8e1b8421f81c881171bac36386f301161ee436a408b8dd624040284035806a009a043c34f01d501fe04485f10bea00142f2859680fb32ec007405380fa009a022ccbb005100e60c28240806b15242d6804480370bcc00d81628063016c01c8302805f13bc227402980621a2c0148005001e00bc31a8d9d0d1d00be03380310d16014c002800f194e19fc01786910cce07b453584c10d1e15a43088131030a227a017c035005e1a242f3807f0d0a0dbc01080268063014c017803080a71a3402984cb0d1d014e0178d930d1100d60338035134e19fa01ac667005e3604344402f80ce00bc1ef89a70cfe019c01783df084225a4333402f80ce14540178053006a12e46704035800a003c017868f00a600d43428027005228c4345403580ce0f6c4cf899d05a202943458adb0069014e343868f004e00a4029868514621a2c02e8a290d21014e002800f005e019c01483db05721a2c08e803580ce00d40298690805f009c341868f005e1a2c02e836b0d2100be6e2802980ce00bc014868b017e009c043868d09221a4402e84b30d12100c6988686810f00a4345802f00ce147446880318d1200c404886908063019c2308005001e179c653866700ea19fa014c02f00ce00c4013848d0d1a00a46538689080e007c2a0403180ce00bc002800f004230cc3338231003e34e43438dc1132100be002800f0d1e1a141bd8067005e1a2404382a918860f04628851d0061021e347868506f6019c04380270e9e00c2043c08b0d22021c34586850922116c346870f0d0500be34280870d160dec00783c319ae2084209800f0d1e17443338435005d022e342837b010e1a2c347805d0d120f0c0028945001e0e6466b85ab005d021e3478685000a003c1fa866680e700841f4405380a612f4039808702b2165a043c5150e36098a039c05311da145438d84bd004e125c29c801f1499014e01380350c92014c31e8ad10c8d014e01380350c9200a438c8644806b009c4f68035096a18ec22d863d0052278c3224035804e27b401a864516e212341738a5b0b2d00d64f680270a3a097446883c1025a18f2013c6b5004e1a5433580350eb61ada01ac035010e19ac013869509662b8c26084cb09ca1acc0b88552806b021c002800f0cd6009c34a80350eb61adc62a85010f2d009e01a8087000a003c2958231194e01cc28286b30c7219ac21884cb03ee2b043408d2b09a6022c02983610b5a0d6c0b08bc917662efc5468407004d022e0ab8c1b048a089a043c0350d62021c0458231194e084c35986b709120692045c69501161adc3ad866a81171a540438a6b1ade19aa043c6b1000a003c31c81390f1902060be85d880eb09546ca827103be01d203fcd810091004e00b801280eb07dc52a8569188e03dc528407383d616140a4888080db14745c840638a7a100458b84aa807f12cc1de403581121ae2010c03513da0f743e986fd07ba1f4c002802102be1bcc1ec86eb085a018c3d0803e80c70f743e980210de600d42bc832919e605e42f1403f801e0144302898e804300d40cf82cb004100d63e983dd07b21bac37f833f0df900be017806f00631a345338666805f18a4533861a80470014007c0230ca600fc331800f06de196a014c51d11a1003e0078029007e01d433140238052003c01f866300da0202007c03f00c6195400780890cca00bc0458531046200d2007c00f0782008c4d380288047194401f86630c9a09540de86510c9a00fc331827315fe197a007c0630caa00fc331800f004500be01f866300c61954011c36b0ca5003e0078023007e198c017874f07be35e432f89a70a02131c32888db0061008e007803f0cc601cc011865311b614046bc802e80e7003c01f86630c6201cc3298491011d01ce01f866300e619440ee8d950c9901ce042802e80c700fc33180730cca018c58d852280e700fc331802f00da194c03f865d0cae0f14039407f805e01b4329807f0cbe0b9c01f86630922131c25c814b09a6300a036c74f19ca197c200803f14ae198a01fc03f00da195c01480930cba00bc01a8ce90ca602161ef89a680db025c32a806d005202fc1ee8095010a021a04bc09900521f9404b4099805212d46d98d310a6a047a04bc097114e12d40148db3112a142420887ff00b608da04bc4b50112199461b8dd880db) (ReplayFast.packedGroup 6 0x196002800f0ce235b403286df13da18fa032c0050032003c34d8063807e19c2030c2af004d017e338805f0f2a2952029c0530071017e00c869a80b3015c38d4019811200544d3801907b61b241bd89a70782008c66b862280331b5c20889a700320f8c00c8407004e001465382310db60b9c09d8bb68033269c1ee83df0822001400c80c104621b5c2038b0e80af1454016404184aa311c063826f15c60754046804080a710ac62f88b100a30edc52a4047994e00b201fcaff008d00960bd8024807b0144527402589660b8c02c81f11b7e2514290805d0886135401f816300ae014c17a8127007a017c1ba8317063a0184133811300c62f745528b73138a00945a940638942151c2e580630c2a29ea031c4a10a7615744a3899b08ea2b7202fc2e3128a12cc0298127007a0bd402b80590a42110c26a817102e631542808a63062e2a0c5dc894715d1014e17184b300b2017c02e805307c5018652f8c011546251c57d405f85c60174259805907c6214402d8b7100bd01660e7899480af015c17181f104cd015e25982e303e2251402e84d500b205c461c817706ea14340308477059e01dc671828f05ea148422189d700ad018625982e300b205c44ca817705ca01741f18ce30fbe017e013879514bd016602c82e318aa140440f81730966017c0f889450a42110c26a8de900ee018469d801e80c32e9453f898915c9016662a850114c612cc02f8503128a016417a812700ee338c14780b305c63154280881f02e607c4290805d0886135402b4059986601741f14057803e1e5457a8a93128e2fa2029cce30fbd00e652a825503ee09bc1388569188e023407b803880a30554066404b82de01b201ec03d0b7e0dd2024c4b91075011e03f8074808b01fc024404180fe161a012c07f004900e603f8a50806f04e410f402d8112005200cc9310c45002e2e8806e8007006401681eb000622040dd400383d6269c0058a09042600dc0b4831b09a6000c37b84d709ba2e52016cc550a0a13fc01c85fc801700644d48c550a0a13fc4d38a0904d608ec5d885fd03d600e4577802d001500e628a8539036631ca005cb9303362bbc0058163025605a40dd400b8016160c0e385310106036c0884019941207ac3e64015809a1bac01c86c7002a0db437f4015802a1bcc00c804d0dfa0014020815f008a01cc2494045809a1bac01c8050802b00e43638019009a1bac00a84290e4a0da4013401580721bf425980150d4e006469880610e4e12aa01cc0190dfa01146e580390de6171c37c8431099602040bc84ac807300140078019002a1a9c0228dcb005207e425a86fd085a00e46158dd51b1e192c09881ef038500e637e8005001e006400a86a7008a372c01481f90c5e03843258cbb061a07bc09886e10072035a022c6fd0dfe013419f86ea8033001400c892f009a0162019c48d004d0066026800500320ca436a86eb008a1b840198103022e1eca019c005001e013437e803300de00a40bc86eb0e1a006419480450dc20fbc08b841c808b0eb41d78117071e183a019c019006601a41298060806700cc00c8329009500ce37986c7009a1b543dc86ea8033006401986ff0083005410986a6806700cc0c280190dfa178c65180670de500ce00a86a700320134019813111d607ac06b814e8067006401980150b0a1a9a019c0150d4e006437981eb0dfa1b54002800f19361b1c10a81bf125d006602686fd000a003c3258019008205e40d0803280831bf4002804d0daa011c020815f096213b421886f91a1e045c4104041800a003c0208044808f0014007804d026200cc09880988033192c37e80190262011c0bc81a8808f04c4020c005001e0134019c06f125e085200cc04d0dfa010403781790066011c00c84ae808f001400786fd0c9601340378179195e1bcc25a80fb00ae192a019c6fd009a010403781790daa1bac3638191008e00cc0c6836d0dfe245430986f2808f01340c886fd00de05e40028ad902be013400a86a71116053a020c005008e0534002892f00a60d2c02088d502bd015e0d486fd000a322c0af4053800a0304497804d160e057c23b83eb195a2c4a026c053011e001402686ff00ba015c4f6815e80af013437f805d0de6014c36386fd1936240436a404d8a66014c363804d0c5e001400786fd098a015c38586f3085a365c03186d480af1bf42628053009a001402b8079008e159429e404d802a1a9c086804d0fea24040028106809b1b8402686d500a6005435386c70dfa1804200837c809b014c032805d0dfe1b1c02682cb06d6009a026c065009a02ea032c0150d4e014c36386f300f6019415686b90042313a032c065120201ea032c0150d4e043402986c700c203ac032834880f71bcc02986c70daa0ac436a80150d4e04341bd81e30731014e02680150d4e001400780531572192c03d86f309f2027203dc0150d4e01340298517159e12e467085070dc2154419b86d505521c0c6254053800a003c02989f10cf9014e3178005001e0294497814301261bcc029802913f6192c25e8c2517be34c40f386e100b60312029c6fd014a001449781430de610b404985190e36372c0af8053089901360028097001d01060028215001d005602686e10dfa0054379842d000a003c1c08c5f0cf9005600a808b0dfe0014007826b00ba1bac02086c700d2))) (q (q (ReplayFast.packedGroup 6 0xb4057c675006703cc6c086e2805b02840108097004e00b4065803301c602e452a402d81920014050800f0042025c013802d0dca19cc0598d6d01761902016cb330142008406c836101f2034c5dc8ba5005a0f3405740d9880e2f1a069c0a100420d840598bb88193009c03240bb896e0362046c0450cdd016e05080210055013e0548006804f009c06980a1021a009c027830500b5013e01380a1083e043404c807f0a060d6c040808c804f028411d80a1021a02ec0b08027009d02ee05080d7021a0322013c02701762ee2027c04f0142043409480c51761034e05080d7021a032406941299752261c541408d86b60d8404640cd8212294a009c1410025000e00180cc815f000c057402d80060512012c0250059049e1de802c824b0654016400980060022091c00309bd04866ec802c823f0cc4016411d80061f3a00fc003003d046e468802c82331d0c01641179af200b208ac74f0059044e001885482233394016410f87fa00b2086c3df0059042e628802c82131474016410780062292080c003115903fe001869881fb000c44640fb8006098a07cc00304cd03de001811481eb000c34b40f380061a7a078c0030c3903be00186a481d7000c34e40e780061a8a072c0031169038e00186a081c3000c33440dd800618da06bc3db0059035612e802c810b000c0f9404b809600b2036c02d02d601b2032c0030225018e001876f0ee1011e0308d5a801b000c0874007800600b434c8007004a008c33780530d99001e002800f0da619bc001803f0d31000e016823100ca001c0018023001a18946698672801b00b403280470006269c1e0800500c600340e98c58801b37c40064065801a018c00380470d9637c4367400d81aa018c3698007000600140318417135a1ba2001c02d000600345d68064801b00b40018065021a021401480d70f7a190400686e681af00b4032810d134e0f0409f8672810b00b45048065021a00a437287bd0ced004e07e801280cb26a4515802d01ae09fc042806504d1035601680d5005a02146bf80dd01c603840168063134e0f0409f86ca81c700b401289a7078204fc37140e1805a2afc4d340dd805a018c504802500461aec36186c10cda0dec68340d996e22ee206bc02d01ab018c4d3800707c502fe05f86f100661bda05fc0ad028d02d6314862d1be21892031c02d0462018a040c0b5017e02f405d8080817f02f405d8a9c816b02d405f8ab080c700b406a8c550a060c0c4d383dd0bc232cc04f8199005a0f7402d835b00c503560168231005a269c1ee8a09130e034e2d6805f81a6017c05e8bb881a7017c54140d18c6604e433a40b9880e1b92050cc330059015e0508056813f023c000408986f613ca043cd810089018e04380bf0311017e06280c315150176287850508fe0d8c49a4001814e0d74000404381120e6200ac1dd024a3052003c02d010a17846538231000a018c00a80b90182001c04f401580ba021411880d1021a0054021805500de017c25f40d1810a17846538231000a018c06080b9962202ec58585ad018a2c3202ec0850bc2329c118800500c601740f88811018226145508b1105b2058458580b91619018e06880d3000a241c031805d042629040078d6d0c2d018e069800501a207a465381d3046203540ae841700c607fa06ac00501a6034404281e881a7029456940b5955602d453c40d18bc200b2067c005012503360028788819719d4019867681930f9c0778c54818f023c046402785ee009a062c2ff004d030e1808026817f0c2c01340bd862a009a05dc309004d02e617c802681670b9c01340ad892e009a000c3f1000102ae1d78000814f0eb400040a18a66000204fc0150171010612a804104e1026662a802c812f2824016409380a6003a047c387000101a60c58068811b0a3c0004083990e000202fc0270a6e043402f8043010502261558026802b02245be82310029022e1e28026810f2ebc5d583ef1651020e21283610e91020653b83ef153101fe3a4802680af015c136407d80ae027a03dc0571b9101e602b8ddc80ef015c6fc407580ae28da039c057190501be02b853880d3015c28940678fca00b2032c057101d017e02b8539021a021a00cc07d0051000602f869b000200640168067004e329c36d89e300de1b6200cc02d134e0f6c0008067004e116c364400180021af402b802d003201945618d910db1019608682310231016e1c58026800f2b3c27f852a800300b400089a700ce0f8a000c0570032000440786bc800300b400c86bd0252329c034800115761b64003886912b225540068754800f019c003806500b6295c409875112a621940fb8a0a80b705441c9860a8003019c00c85090ffe1044269805b046e029c00040698a5613fc6d9406580ca1dd2033c02d00d2019c4d383df00df00b401286d70dbe0cfc36e406980be00b403483df134e1a6a034c671005a019c4d383dd0db21b5c01689a707821b2403487bd005101a602b837b00322b0c4ff86bc80cf017c34d40658e461984508878280bf017c01140638922009a02fc05f0c7e018c09c85690ce1018e36e802d0db219c4012875b0dbd017e02f810304e20954338405f80be006401680d31a0a00a202fc4b700c5013602b8ac2805f04e40174019800a0064007869b0112017c02680650db20094031c0630dbd) (ReplayFast.packedGroup 6 0x42001c0050005001e0028015001a0044003807b130a076466e8028800f001c00b802b0d81005e00689ed0022008406a83c1000e01840078037001e000c01c8632800f0084003800d0212042c1e0800f0022000c00f89ed0412007401c81391976005a00ec00f000600e400e401f8022003c0018039003d008600186ed000619dc049801080030004367401f8002201200ec0010e51006e00086cc802f00043e440078002005c007801b000e01846ae401b802e004400780530c35005e3138001000e003c054800318b20f0406a86ec802300440078001024608440fb80e08023006c008801701e60134570800f013a037200dc00301c5005e000801701e6006c07f8003003a007c07e87b9020d007e00080ff1992035200ec00101e603fc15880f48037000c08a80e2802f003407989ed000203fc0308027001d000e001842b001e005c0fb8089001a000c00b800f000210ac2b48c5f02720e0402b863c8007005c00a80f300062b8a00bc0150cea005c000866e802f006c15480610562005c336401b801a27b4007802f0c65005e0068985006612d42114015804a0036002800d002a005c00d800f003a00a400f81f9007e18cc11e8678803b364400e84c5004207743ad853f0cda093469e809080570dec0458042804300fc319401d807e19e200dc0710019005e00a8005001e19ec12a86fb139a00e200ac00d002a12ec03a801f04e6005c071401581de0014006800f01c2000406e80ff19a627c407880a501ce28444d28029049a14d403a8acf0036325c07a400d800a003c00a80f3001a037409c856901c1003600a8021001a001400780e1012a27c200ac01500420034002800f003a00a400f81fc803b005402c8020802b0074002800f005600a4016803f01a20052016c64300a618ca015c00f197600fc0684021803a0034002800f004200ac016803f0ce900b620980db005a19b42f481f7008100b6000803f0cde0b5c6a98677022a022a015c001000a003c00e8021007e19bc04386728043000407f80f301ea0ac4010860701d5009e01780dc8043000407f82b105ae038c08a80ad145e039a00ec005001e19ec378805301dd0036002801d0002004c00780a9018200344f88674801b004c05480471aba003407b8b2713e211240708673020a2c12006c00d0231007631680f1000a003c01f861a8037091c124851101da17ac0534017800614fa009c0070003006c00e804b00260c0c084803b000a000409981e700ee005c62e80a2803b007400d8109021e046c015401d803a008401280130036043c025803b060601e42cc80270356006c01d84e1005a25d46e840278036134427140218f0e00ea00ec0130002012c01d801d00b2318c181401d800200ec00e807914350076009804b0605004e00d810f1966006c087810902160e9c08d801306b60d84040803c8003000407480b100360424085803b0042017401a8207016e0e9c00e82f10025008600d8109021600ec000804b0a6a01a41d388a300e5006e0008027004200c404f802100360d6c2d683610101006e010809f0332006a010c03b0042042c28281128003000406b806480371034024400180960cac1d58001003500c60258cb30061012e2888113007500f6047835b007a031a024c049018a02f455140499556030c600403d86b601aa01dc01f193234e4041402781ae109a00acc2700290026086811100161d5a001c003099619e2001c00309960732001c0090006132c26384c101ca29ac06e40039ada132c00481010012131c2658002801307dc6ba8469116201442794003804a0392000c0010756140c085400180020d840044001857a0e9405282cd05960aa40138033006a0014000800300130484032400380ce004420080f91ac60d941ae84e9001200ec01e8ccf0ef22954001403b999e018a004c03b119e00f408e8009065a342c43c403b90e6072442b400b8bde002a01ac16f001500ce0bb800a805b05ac0054027948a006e0088cb30069004e190807e802300340848065022e004408f8a4901d9004606a810900ca045c20f801300fe0d6c00840138212019408d8013022e0014238801b007603b200dc06f01da22ac04d40138026045403240138212049c13984370026334463880f90491004e00580650212046c0098273032e012c03681030a6e009c066807f02ce235c00d40278016004c139819700da049468782e1003703ec00f81a304e2037200cc10d00421b2a008c0810155002e0168033000a009c00880250036025c098804900160062024c0a1004204c4002800f016a013c10a4033805a0044050801b08a60afc5bc831d00aa115401980df00f900ce44880988037025c019805f005a00440a48025003602140c040338142009c1f1802d004a2924024805a802300b404b8011006636fc1ba8163158900ce008802d004e009425c802a802300b401280a1002212ec04c850106ce0c740428182802300b404b80a11b7e00441ba402d804e00b404b8033011a19ca019c0a1078202cc01980cf01d603fc62182b1090612d407a40b3816602ec05c8032817703bc6c086e8817300140078489098e00fc5e580eb06ca0362059c005001e00e4071402d805a025c01380b9016619ec33b8df10ce502e607180ef1be203aa059c02d0142008404b80bf04aa03e45d2402d804e)) (q (ReplayFast.packedGroup 2 0x342108365001100163728001801a00046c984c1001500060098015003600040028011001e007406a401b802a000406a801700350006010801500061b9407186ed0002007c0114021800e043409b8006802f001c00a8017021a001400780af003b007400fc05300890076003810d00a619ca00bc015000a) (ReplayFast.packedGroup 0 0x380010006035400b80188007000c0038005021a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23786 : (runProg 6 (evenMask 217) (s23786,get4 s23786 0) p23786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h94 h103 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u20 := (R u84 Z970 84)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s23786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5462 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1268 121),Z6376,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2401,(R Z7830 u116 116),Z2401,Z2401⟩,Z4531⟩,⟨⟨(R u7 Z336 7),Z5591,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6840 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R Z2662 u116 116),(R (R Z4814 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),Z5729,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u40 Z1825 40),Z7073,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u121 Z2955 121),(R Z4933 u117 117)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5866,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7653,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3446,Z5328⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5492 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1340 u94 94),Z6452,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),Z5629,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1701 65),Z6865,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2692 u20 20),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R u1 Z830 1),Z5761,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7298 u77 77),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3071,Z5196⟩,⟨⟨Z1082,Z6028,Z1082,Z1082⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7737 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3546,(R Z5369 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5515,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6548 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R Z2556 u117 117),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R Z489 u76 76),Z5660,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1743,Z6894,Z1743,Z1743⟩,Z2825,(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u84 Z894 84),Z5786,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1924,Z7492,Z1924,Z1924⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z5266⟩,⟨⟨(R Z1127 u94 94),(R Z6184 u75 75),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2242,(R Z7763 u28 28),Z2242,Z2242⟩,Z3661,(R Z5413 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5549,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R Z6668 u116 116),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,Z2613,(R (R (R Z4795 u12 12) u76 76) u117 117)⟩,⟨⟨Z657,(R Z5694 u117 117),Z657,Z657⟩,⟨Z1763,Z6973,Z1763,Z1763⟩,Z2908,(R (R Z4881 u12 12) u76 76)⟩,⟨⟨(R u84 Z947 84),(R Z5839 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z7593 u28 28),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,Z3373,Z5298⟩,⟨⟨(R Z1203 u20 20),(R Z6268 u77 77),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2289 u107 107),Z7783,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3866,(R Z5436 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5469 u91 91) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1280 121),Z6404,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2408 43),(R Z7840 u116 116),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z4563⟩,⟨⟨(R u7 Z340 7),Z5600,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1663 1),(R Z6845 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2667,(R (R Z4819 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),Z5735,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u40 Z1830 40),(R Z7097 u28 28),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u121 Z2959 121),(R Z4963 u91 91)⟩,⟨⟨Z1044,(R Z5968 u77 77),Z1044,Z1044⟩,⟨(R u121 Z2117 121),Z7659,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3470,Z5347⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5497 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z6472,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,Z2507,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z459,Z5635,Z459,Z459⟩,⟨Z1712,(R Z6879 u116 116),Z1712,Z1712⟩,Z2738,(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z5766,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R (R Z7354 u28 28) u77 77),Z1871,Z1871⟩,(R (R Z3118 u116 116) u128 128),(R Z5212 u91 91)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6052,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2183 u110 110),(R Z7741 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3611,Z5375⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5519,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1497 u77 77) u94 94),Z6580,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,Z2576,(R (R Z4781 u12 12) u76 76)⟩,⟨⟨(R Z514 u12 12),(R Z5668 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1750,(R Z6899 u116 116),Z1750,Z1750⟩,Z2832,(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R u84 Z903 84),Z5820,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7531,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3321,(R Z5273 u117 117)⟩,⟨⟨(R u7 Z1137 7),(R Z6212 u75 75),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2247 43),(R Z7767 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3690,(R Z5421 u91 91)⟩⟩,⟨⟨⟨Z268,Z5563,Z268,Z268⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),Z6708,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,Z2626,(R (R (R Z4800 u12 12) u76 76) u91 91)⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z5699,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R Z1788 u39 39),(R Z6994 u28 28),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z4886 u12 12) u76 76)⟩,⟨⟨(R u84 Z999 84),Z5845,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u40 Z2041 40),Z7597,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3382,Z5305⟩,⟨⟨(R Z1208 u20 20),(R Z6292 u77 77),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7794 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,(R (R Z4005 u12 12) u76 76),(R Z5441 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5482 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6416,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z7851 u116 116),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z4667⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z5610,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u1 Z1677 1),Z6850,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2672,(R (R Z4823 u12 12) u76 76)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z5740,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R u40 Z1835 40),(R (R Z7135 u28 28) u116 116),(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u121 Z2963 121),Z5018⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5984,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2136,(R Z7693 u28 28),Z2136,Z2136⟩,Z3488,Z5356⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5503 u91 91) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1438 84),(R Z6496 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u57 Z2518 57),(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z473,Z5644,Z473,Z473⟩,⟨Z1729,Z6886,Z1729,Z1729⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨Z864,Z5772,Z864,Z864⟩,⟨(R Z1893 u39 39),(R Z7413 u28 28),(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R (R Z3123 u116 116) u128 128),Z5227⟩,⟨⟨Z1108,Z6076,Z1108,Z1108⟩,⟨(R u43 Z2194 43),(R (R Z7746 u28 28) u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3635,Z5380⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5525,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u63 Z1557 63),Z6604,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4786 u12 12) u76 76)⟩,⟨⟨Z618,(R Z5683 u117 117),Z618,Z618⟩,⟨Z1755,(R Z6926 u77 77),Z1755,Z1755⟩,(R u103 Z2857 103),(R (R (R Z4864 u12 12) u76 76) u117 117)⟩,⟨⟨Z907,Z5826,Z907,Z907⟩,⟨(R (R Z1971 u104 104) u110 110),Z7538,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3327,Z5287⟩,⟨⟨(R u7 Z1145 7),(R Z6236 u77 77),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2254,Z7773,Z2254,Z2254⟩,Z3729,(R Z5426 u91 91)⟩⟩,⟨⟨⟨Z293,Z5575,Z293,Z293⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6755 u75 75),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2652,(R (R (R Z4805 u12 12) u76 76) u91 91)⟩,⟨⟨(R u7 Z707 7),Z5705,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u103 Z1803 103),Z7001,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u57 Z2947 57),(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R u84 Z1007 84),(R Z5853 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u40 (R Z2052 u39 39) 40),Z7612,(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,Z3388,(R Z5314 u91 91)⟩,⟨⟨(R u84 Z1226 84),Z6316,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2313,(R Z7801 u116 116),Z2313,Z2313⟩,(R (R Z4043 u12 12) u76 76),(R Z5448 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5486 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1322,Z6436,Z1322,Z1322⟩,(R u40 Z2463 40),(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),Z5625,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1694 65),Z6857,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2680,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z5745,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1848,(R (R Z7217 u28 28) u75 75),Z1848,Z1848⟩,(R u126 (R u121 Z2997 121) 126),(R Z5043 u117 117)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z6008,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7704,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3505,Z5361⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5510,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1461,Z6524,Z1461,Z1461⟩,(R u121 Z2541 121),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨Z485,Z5653,Z485,Z485⟩,⟨Z1736,Z6890,Z1736,Z1736⟩,(R u126 Z2815 126),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨Z882,Z5780,Z882,Z882⟩,⟨(R u103 Z1898 103),Z7462,(R u103 Z1898 103),(R u103 Z1898 103)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z5248⟩,⟨⟨Z1121,Z6120,Z1121,Z1121⟩,⟨(R u43 Z2204 43),(R (R Z7752 u28 28) u116 116),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3644,Z5398⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5538 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1564,Z6644,Z1564,Z1564⟩,(R Z2608 u116 116),(R (R Z4791 u12 12) u76 76)⟩,⟨⟨Z625,(R Z5689 u117 117),Z625,Z625⟩,⟨Z1759,Z6947,Z1759,Z1759⟩,Z2885,(R (R Z4877 u12 12) u76 76)⟩,⟨⟨(R Z938 u20 20),(R Z5832 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7588 u28 28),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3353,Z5292⟩,⟨⟨Z1182,(R Z6252 u77 77),Z1182,Z1182⟩,⟨Z2279,Z7778,Z2279,Z2279⟩,Z3800,(R Z5431 u91 91)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5581 u117 117),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1640,(R (R Z6777 u77 77) u116 116),Z1640,Z1640⟩,Z2658,(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117)⟩,⟨⟨(R u7 Z716 7),Z5714,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,(R Z7014 u116 116),Z1821,Z1821⟩,(R u121 Z2951 121),(R (R Z4896 u12 12) u76 76)⟩,⟨⟨(R u84 Z1017 84),(R Z5858 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2083,Z7634,Z2083,Z2083⟩,Z3427,(R Z5322 u91 91)⟩,⟨⟨(R u57 Z1242 57),Z6352,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z7821 u116 116),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,Z4245,(R Z5456 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5466 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1270 121),Z6380,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2402 43),(R Z7832 u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,(R Z4539 u117 117)⟩,⟨⟨(R u7 Z337 7),Z5592,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1657 u128 128),(R Z6841 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R Z2663 u116 116),(R (R Z4815 u12 12) u76 76)⟩,⟨⟨Z758,Z5730,Z758,Z758⟩,⟨Z1827,Z7078,Z1827,Z1827⟩,(R u121 Z2956 121),(R Z4954 u91 91)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5869 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u57 Z2100 57),Z7656,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3447,Z5332⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5494 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1352,(R Z6456 u28 28),Z1352,Z1352⟩,(R (R Z2503 u110 110) u128 128),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R (R Z436 u75 75) u77 77),Z5632,(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨(R u65 Z1703 65),Z6866,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2731,(R (R (R Z4834 u12 12) u76 76) u117 117)⟩,⟨⟨(R u65 Z840 65),Z5763,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u116 116),(R Z7308 u77 77),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),Z5200⟩,⟨⟨Z1088,(R Z6036 u75 75),Z1088,Z1088⟩,⟨Z2166,(R Z7738 u28 28),Z2166,Z2166⟩,Z3547,Z5370⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5516,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1484,(R Z6560 u28 28),Z1484,Z1484⟩,Z2560,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R Z490 u76 76),Z5664,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1744,Z6895,Z1744,Z1744⟩,Z2826,(R (R Z4854 u12 12) u76 76)⟩,⟨⟨Z897,Z5817,Z897,Z897⟩,⟨(R u40 Z1925 40),Z7503,(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z3317,Z5269⟩,⟨⟨(R Z1128 u94 94),(R Z6188 u75 75),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u43 Z2243 43),(R (R Z7764 u28 28) u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3663,Z5415⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5559,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),Z6672,(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,Z2619,(R (R Z4796 u12 12) u76 76)⟩,⟨⟨Z663,Z5695,Z663,Z663⟩,⟨Z1764,Z6983,Z1764,Z1764⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5841,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z7594 u28 28),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,Z3375,Z5300⟩,⟨⟨(R Z1205 u20 20),(R Z6272 u77 77),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7785 u116 116),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3868,(R Z5437 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5470 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1282 u91 91),Z6408,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u63 Z2411 63),(R Z7842 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z4567⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z5601,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u1 Z1666 1),(R (R Z6846 u28 28) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2668,(R (R Z4820 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),Z5736,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u40 Z1831 40),(R Z7129 u28 28),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u121 Z2960 121),Z4971⟩,⟨⟨Z1046,Z5972,Z1046,Z1046⟩,⟨(R u121 Z2119 121),(R Z7671 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3471,Z5352⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5499 u91 91) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1431 84),Z6484,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u57 Z2509 57),(R (R (R Z4747 u12 12) u76 76) u117 117)⟩,⟨⟨(R Z461 u12 12),Z5636,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1723,(R Z6881 u116 116),Z1723,Z1723⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z5769,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,(R (R Z7358 u28 28) u77 77),Z1876,Z1876⟩,(R (R Z3119 u116 116) u128 128),(R Z5215 u91 91)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6056,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R Z2185 u110 110),(R Z7742 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3613,Z5377⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5521,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1498 u77 77) u94 94),Z6592,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨Z606,Z5669,Z606,Z606⟩,⟨Z1752,Z6900,Z1752,Z1752⟩,(R u63 Z2836 63),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u84 Z904 84),Z5821,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1957,Z7532,Z1957,Z1957⟩,Z3322,Z5274⟩,⟨⟨(R u7 Z1139 7),(R Z6224 u75 75),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2248 43),(R (R Z7768 u28 28) u116 116),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3691,(R Z5423 u91 91)⟩⟩,⟨⟨⟨Z269,Z5566,Z269,Z269⟩,⟨Z1606,(R Z6712 u116 116),Z1606,Z1606⟩,Z2632,(R (R (R Z4801 u12 12) u76 76) u91 91)⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z5700,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R u103 Z1792 103),(R Z6995 u28 28),(R u103 Z1792 103),(R u103 Z1792 103)⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R u84 Z1001 84),(R Z5847 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u40 Z2042 40),Z7598,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3384,(R Z5308 u117 117)⟩,⟨⟨(R u84 Z1219 84),Z6300,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2294 u76 76),Z7795,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R (R Z4031 u12 12) u76 76),(R Z5443 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5483 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6420,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2454,(R Z4679 u117 117)⟩,⟨⟨Z387,Z5611,Z387,Z387⟩,⟨(R u1 Z1678 1),Z6853,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2674,(R (R Z4824 u12 12) u76 76)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),Z5741,(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u40 Z1836 40),Z7159,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u121 Z2964 121),Z5019⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5988,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2140,(R (R Z7695 u28 28) u116 116),Z2140,Z2140⟩,Z3498,Z5358⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5504 u91 91) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1443 u76 76) u91 91),Z6500,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,(R u57 Z2524 57),(R (R (R Z4769 u12 12) u76 76) u91 91)⟩,⟨⟨Z476,Z5645,Z476,Z476⟩,⟨Z1730,Z6887,Z1730,Z1730⟩,(R u126 Z2809 126),(R (R Z4844 u12 12) u76 76)⟩,⟨⟨Z869,(R Z5775 u117 117),Z869,Z869⟩,⟨(R Z1894 u39 39),(R (R Z7451 u28 28) u116 116),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u126 (R u121 Z3156 121) 126),Z5233⟩,⟨⟨Z1112,Z6080,Z1112,Z1112⟩,⟨(R u43 Z2196 43),(R Z7747 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3637,Z5390⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5532,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1559,Z6620,Z1559,Z1559⟩,Z2596,(R (R Z4787 u12 12) u76 76)⟩,⟨⟨Z620,Z5684,Z620,Z620⟩,⟨Z1756,Z6937,Z1756,Z1756⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z4865 u12 12) u76 76)⟩,⟨⟨Z908,(R Z5828 u117 117),Z908,Z908⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7550 u116 116),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3328,(R Z5288 u117 117)⟩,⟨⟨(R u7 Z1146 7),(R Z6240 u77 77),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2256,(R Z7774 u116 116),Z2256,Z2256⟩,Z3756,(R (R Z5427 u91 91) u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5577 u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z6769 u28 28) u77 77),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z2655,(R (R (R Z4806 u12 12) u76 76) u91 91)⟩,⟨⟨(R u7 Z710 7),Z5709,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1815 u67 67) u107 107),Z7002,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R u84 Z1008 84),Z5854,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u40 (R Z2053 u39 39) 40),(R Z7616 u116 116),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,Z3390,(R Z5316 u91 91)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),Z6328,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7806 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4215,(R (R Z5450 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5488 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1336 u94 94),Z6440,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u40 Z2472 40),(R (R (R Z4736 u12 12) u76 76) u91 91)⟩,⟨⟨(R u1 Z404 1),Z5626,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u65 Z1695 65),Z6859,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2683,(R (R Z4830 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5747 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1853,(R (R Z7253 u28 28) u75 75),Z1853,Z1853⟩,(R u126 (R u121 Z2998 121) 126),(R Z5047 u117 117)⟩,⟨⟨Z1076,Z6016,Z1076,Z1076⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7728 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3506,Z5363⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5511,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1464,(R Z6528 u116 116),Z1464,Z1464⟩,(R u121 Z2542 121),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z486,Z5655,Z486,Z486⟩,⟨Z1739,(R Z6891 u28 28),Z1739,Z1739⟩,(R u126 Z2816 126),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R Z885 u20 20),Z5781,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u103 Z1899 103),(R Z7466 u116 116),(R u103 Z1899 103),(R u103 Z1899 103)⟩,(R u63 Z3231 63),Z5250⟩,⟨⟨(R Z1123 u94 94),Z6168,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u43 Z2207 43),(R Z7753 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3645,(R Z5399 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z5544,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R u63 Z1566 63),(R Z6648 u116 116),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2610 u116 116),(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z652,Z5690,Z652,Z652⟩,⟨Z1760,Z6950,Z1760,Z1760⟩,(R u40 Z2888 40),(R (R Z4878 u12 12) u76 76)⟩,⟨⟨(R Z940 u20 20),(R Z5833 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z7589 u28 28),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,Z3355,(R Z5294 u117 117)⟩,⟨⟨Z1191,(R (R Z6256 u28 28) u77 77),Z1191,Z1191⟩,⟨Z2280,Z7779,Z2280,Z2280⟩,Z3823,(R Z5432 u91 91)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5582 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1649,Z6786,Z1649,Z1649⟩,Z2659,(R (R (R Z4810 u12 12) u76 76) u91 91)⟩,⟨⟨(R u7 Z719 7),Z5715,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,Z7019,Z1822,Z1822⟩,(R u121 Z2952 121),(R (R (R Z4898 u12 12) u76 76) u117 117)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z5860,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7643 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3441,(R (R Z5323 u91 91) u117 117)⟩,⟨⟨(R u57 Z1244 57),Z6360,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2345 u77 77) u110 110),Z7822,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,(R Z4405 u117 117),(R Z5457 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5467 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1271 121),Z6392,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2404 63),Z7837,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z4543⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5596,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6842 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R Z2664 u116 116),(R (R Z4816 u12 12) u76 76)⟩,⟨⟨Z774,Z5733,Z774,Z774⟩,⟨Z1828,(R Z7080 u116 116),Z1828,Z1828⟩,(R u121 Z2957 121),(R Z4960 u91 91)⟩,⟨⟨Z1023,Z5956,Z1023,Z1023⟩,⟨(R u57 Z2102 57),Z7657,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3449,Z5341⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5495 u91 91) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1358,Z6460,Z1358,Z1358⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z440,Z5633,Z440,Z440⟩,⟨(R u65 Z1704 65),(R Z6867 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2732,(R (R Z4835 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5764 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z7322 u28 28) u77 77),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z5206⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6040 u77 77),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2171,(R (R Z7739 u28 28) u116 116),Z2171,Z2171⟩,Z3550,Z5371⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5517 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1495 u94 94),(R Z6568 u28 28),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2563,(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),Z5665,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1746,Z6897,Z1746,Z1746⟩,(R u63 Z2827 63),(R (R Z4856 u12 12) u76 76)⟩,⟨⟨Z899,Z5818,Z899,Z899⟩,⟨(R u40 Z1928 40),Z7513,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z3318,Z5270⟩,⟨⟨(R u7 Z1132 7),(R Z6200 u75 75),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2244 43),(R Z7765 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3670,(R Z5419 u91 91)⟩⟩,⟨⟨⟨Z247,Z5561,Z247,Z247⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z6692,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,Z2620,(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5696,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1765,(R Z6992 u28 28),Z1765,Z1765⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R u84 Z997 84),(R Z5843 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u103 (R u71 Z2023 71) 103),(R (R Z7595 u28 28) u116 116),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,Z3376,Z5301⟩,⟨⟨Z1206,(R Z6284 u77 77),Z1206,Z1206⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7792 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,(R (R Z3987 u12 12) u76 76),(R Z5438 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5471 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1288,(R Z6410 u28 28),Z1288,Z1288⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z7849 u116 116),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z4639⟩,⟨⟨(R u7 Z342 7),Z5603,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1672 1),(R Z6847 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2669,(R (R Z4821 u12 12) u76 76)⟩,⟨⟨Z800,Z5738,Z800,Z800⟩,⟨Z1832,(R Z7130 u28 28),Z1832,Z1832⟩,(R u121 Z2961 121),Z4983⟩,⟨⟨Z1047,Z5976,Z1047,Z1047⟩,⟨(R u121 Z2126 121),Z7682,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3472,Z5353⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5500 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1433,(R Z6488 u116 116),Z1433,Z1433⟩,(R u57 Z2512 57),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R Z462 u12 12),(R Z5639 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1724,(R Z6884 u75 75),Z1724,Z1724⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5770 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R (R Z7375 u77 77) u116 116),Z1879,Z1879⟩,(R Z3120 u128 128),(R Z5220 u91 91)⟩,⟨⟨Z1103,Z6060,Z1103,Z1103⟩,⟨(R Z2187 u110 110),(R Z7744 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3632,(R Z5378 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5522,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1553,(R Z6596 u116 116),Z1553,Z1553⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z4784 u12 12) u76 76) u91 91)⟩,⟨⟨Z609,Z5680,Z609,Z609⟩,⟨Z1753,(R Z6920 u77 77),Z1753,Z1753⟩,(R u63 Z2840 63),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u84 Z905 84),Z5823,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1960,Z7535,Z1960,Z1960⟩,Z3323,Z5275⟩,⟨⟨(R u7 Z1141 7),(R (R Z6228 u75 75) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2250 43),Z7769,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3692,(R Z5424 u91 91)⟩⟩,⟨⟨⟨Z270,Z5572,Z270,Z270⟩,⟨Z1614,Z6713,Z1614,Z1614⟩,(R (R Z2634 u59 59) u179 179),(R (R (R Z4802 u12 12) u76 76) u91 91)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z5702 u117 117),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1794,(R Z6997 u28 28),Z1794,Z1794⟩,(R u57 Z2945 57),(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R u84 Z1002 84),(R Z5848 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u40 Z2044 40),(R Z7603 u116 116),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z3385,Z5310⟩,⟨⟨(R u84 Z1221 84),Z6304,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2295,(R Z7796 u116 116),Z2295,Z2295⟩,(R (R (R Z4035 u12 12) u76 76) u117 117),(R Z5444 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5484 u91 91) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6424,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u40 Z2459 40),Z4683⟩,⟨⟨(R u1 Z389 1),(R Z5613 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1689 65),(R Z6854 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2677,(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z5743 u117 117),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u40 Z1837 40),(R (R Z7200 u75 75) u116 116),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5038 u117 117)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5992 u28 28),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2145,(R Z7696 u28 28),Z2145,Z2145⟩,Z3500,(R Z5359 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5506 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1447,Z6508,Z1447,Z1447⟩,(R u57 Z2525 57),(R (R Z4770 u12 12) u76 76)⟩,⟨⟨Z483,(R Z5647 u117 117),Z483,Z483⟩,⟨Z1734,Z6888,Z1734,Z1734⟩,(R u126 Z2812 126),(R (R (R Z4845 u12 12) u76 76) u117 117)⟩,⟨⟨Z873,Z5777,Z873,Z873⟩,⟨(R Z1895 u39 39),Z7457,(R Z1895 u39 39),(R Z1895 u39 39)⟩,(R u126 (R u121 Z3157 121) 126),Z5245⟩,⟨⟨Z1114,Z6092,Z1114,Z1114⟩,⟨(R u43 Z2198 43),(R Z7750 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3641,Z5394⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5534,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u63 Z1560 63),Z6628,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2605,(R (R Z4788 u12 12) u76 76)⟩,⟨⟨Z621,Z5685,Z621,Z621⟩,⟨Z1757,Z6939,Z1757,Z1757⟩,Z2878,(R (R Z4866 u12 12) u76 76)⟩,⟨⟨Z910,Z5829,Z910,Z910⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7568 u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3351,Z5289⟩,⟨⟨(R u7 Z1148 7),(R Z6244 u77 77),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2259,Z7775,Z2259,Z2259⟩,Z3795,(R Z5428 u91 91)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5578,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6770 u77 77),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2656,(R (R (R Z4807 u12 12) u76 76) u91 91)⟩,⟨⟨(R u7 Z713 7),Z5710,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,Z7006,Z1818,Z1818⟩,(R u121 Z2949 121),(R (R (R Z4894 u12 12) u76 76) u117 117)⟩,⟨⟨(R u84 Z1010 84),Z5855,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u40 (R Z2054 u39 39) 40),(R Z7621 u116 116),(R u40 (R Z2054 u39 39) 40),(R u40 (R Z2054 u39 39) 40)⟩,Z3415,(R Z5319 u91 91)⟩,⟨⟨Z1235,Z6340,Z1235,Z1235⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7813 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z4239 u117 117),(R Z5452 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5490 u91 91) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1337 u94 94),(R Z6444 u116 116),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u1 Z405 1),Z5627,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u65 Z1698 65),Z6860,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2689 u20 20),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5748 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,(R (R Z7254 u28 28) u75 75),Z1859,Z1859⟩,(R u121 Z3046 121),(R Z5051 u117 117)⟩,⟨⟨Z1077,Z6020,Z1077,Z1077⟩,⟨(R (R Z2160 u58 58) u170 170),Z7729,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3519,Z5365⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5513,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6532,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u121 Z2547 121),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),Z5656,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1740,Z6892,Z1740,Z1740⟩,(R u126 Z2818 126),(R (R Z4851 u12 12) u76 76)⟩,⟨⟨(R Z887 u20 20),(R Z5783 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1902,(R Z7486 u116 116),Z1902,Z1902⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z5251⟩,⟨⟨(R Z1124 u94 94),(R (R Z6172 u75 75) u77 77),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),(R Z7755 u28 28),(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,Z3649,Z5400⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5545,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u63 Z1569 63),Z6652,(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2611,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨Z653,Z5691,Z653,Z653⟩,⟨Z1761,Z6952,Z1761,Z1761⟩,(R u40 Z2897 40),(R (R (R Z4879 u12 12) u76 76) u117 117)⟩,⟨⟨(R Z942 u20 20),Z5835,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R Z7590 u28 28),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,Z3359,Z5295⟩,⟨⟨Z1197,(R Z6260 u77 77),Z1197,Z1197⟩,⟨Z2282,(R Z7780 u116 116),Z2282,Z2282⟩,Z3824,(R Z5433 u91 91)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z5584,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6808 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R Z2660 u116 116),(R (R (R Z4811 u12 12) u76 76) u91 91)⟩,⟨⟨(R u7 Z720 7),Z5725,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u40 Z1823 40),(R Z7034 u116 116),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u121 Z2953 121),(R (R (R Z4899 u12 12) u76 76) u117 117)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5863 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2089 57),(R Z7648 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443,(R Z5324 u91 91)⟩,⟨⟨(R u57 Z1245 57),(R Z6364 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z7828 u116 116),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,Z4409,(R Z5459 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5468 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1279 121),Z6400,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z7839,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z4561⟩,⟨⟨(R u7 Z339 7),Z5598,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1659,(R Z6844 u28 28),Z1659,Z1659⟩,Z2665,(R (R Z4818 u12 12) u76 76)⟩,⟨⟨Z778,(R Z5734 u117 117),Z778,Z778⟩,⟨(R u40 Z1829 40),Z7089,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u121 Z2958 121),(R (R Z4962 u91 91) u117 117)⟩,⟨⟨Z1032,(R Z5964 u75 75),Z1032,Z1032⟩,⟨(R u121 Z2115 121),(R Z7658 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3469,Z5345⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5496 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z6468,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z450,(R Z5634 u117 117),Z450,Z450⟩,⟨Z1706,(R Z6872 u116 116),Z1706,Z1706⟩,Z2735,(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z5765,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z7337 u77 77),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z5210 u91 91)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6044,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2177,(R Z7740 u28 28),Z2177,Z2177⟩,Z3551,Z5374⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5518,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1496 u77 77) u94 94),Z6576,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,Z2564,(R (R (R Z4780 u12 12) u76 76) u117 117)⟩,⟨⟨(R u43 Z512 43),Z5667,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1749,Z6898,Z1749,Z1749⟩,(R u63 Z2830 63),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R u84 Z901 84),(R Z5819 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u40 Z1937 40),(R Z7522 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3319,Z5271⟩,⟨⟨(R u7 Z1135 7),(R Z6208 u75 75),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2245 43),(R (R Z7766 u28 28) u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3689,(R Z5420 u91 91)⟩⟩,⟨⟨⟨Z267,(R Z5562 u117 117),Z267,Z267⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R Z6704 u116 116),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,Z2623,(R (R (R Z4799 u12 12) u76 76) u91 91)⟩,⟨⟨Z689,(R Z5698 u117 117),Z689,Z689⟩,⟨(R u43 Z1773 43),(R Z6993 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R (R Z2928 u104 104) u128 128),(R (R (R Z4885 u12 12) u76 76) u117 117)⟩,⟨⟨(R u84 Z998 84),Z5844,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7596 u28 28),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z3380,Z5304⟩,⟨⟨(R Z1207 u20 20),(R (R Z6288 u77 77) u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7793,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,(R (R Z3995 u12 12) u76 76),(R (R Z5439 u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5481 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6412 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u103 Z2429 103),Z7850,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z4665⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z5606,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u1 Z1674 1),Z6849,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2671,(R (R (R Z4822 u12 12) u76 76) u117 117)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z5739 u117 117),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1834,(R Z7134 u28 28),Z1834,Z1834⟩,(R u121 Z2962 121),(R Z5008 u117 117)⟩,⟨⟨Z1049,Z5980,Z1049,Z1049⟩,⟨(R u121 Z2128 121),(R Z7688 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3475,Z5355⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5501 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1435 84),Z6492,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u57 Z2516 57),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z472,(R Z5643 u117 117),Z472,Z472⟩,⟨Z1726,(R Z6885 u77 77),Z1726,Z1726⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z5771,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,(R (R Z7395 u77 77) u116 116),Z1888,Z1888⟩,(R Z3121 u116 116),Z5222⟩,⟨⟨Z1105,Z6068,Z1105,Z1105⟩,⟨(R Z2188 u110 110),(R Z7745 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3633,Z5379⟩⟩,⟨⟨⟨Z141,Z5524,Z141,Z141⟩,⟨Z1554,Z6600,Z1554,Z1554⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4785 u12 12) u76 76)⟩,⟨⟨Z615,Z5682,Z615,Z615⟩,⟨Z1754,(R Z6923 u77 77),Z1754,Z1754⟩,(R Z2848 u39 39),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u84 Z906 84),(R Z5824 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1969,(R Z7537 u116 116),Z1969,Z1969⟩,Z3326,Z5285⟩,⟨⟨(R u7 Z1143 7),(R Z6232 u75 75),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2253,Z7772,Z2253,Z2253⟩,Z3696,(R Z5425 u91 91)⟩⟩,⟨⟨⟨Z291,Z5574,Z291,Z291⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6722,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2651,(R (R (R Z4803 u12 12) u76 76) u91 91)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5703 u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u103 Z1797 103),(R (R Z6999 u28 28) u116 116),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u57 Z2946 57),(R (R (R Z4890 u12 12) u76 76) u117 117)⟩,⟨⟨(R u84 Z1004 84),Z5850,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u40 Z2047 40),Z7604,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z3386,(R Z5313 u91 91)⟩,⟨⟨Z1223,Z6308,Z1223,Z1223⟩,⟨Z2310,Z7799,Z2310,Z2310⟩,(R (R Z4039 u12 12) u76 76),(R Z5447 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5485 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1316,Z6428,Z1316,Z1316⟩,Z2461,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u1 Z392 1),Z5615,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1692 65),Z6856,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2678,(R (R Z4827 u12 12) u76 76)⟩,⟨⟨Z811,Z5744,Z811,Z811⟩,⟨Z1846,(R (R Z7205 u28 28) u75 75),Z1846,Z1846⟩,(R u126 (R u121 Z2996 121) 126),Z5042⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5996,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2151,Z7701,Z2151,Z2151⟩,Z3501,Z5360⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5509,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1459,Z6512,Z1459,Z1459⟩,(R u121 Z2535 121),(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z484,(R Z5648 u117 117),Z484,Z484⟩,⟨Z1735,Z6889,Z1735,Z1735⟩,(R u126 Z2813 126),(R (R Z4846 u12 12) u76 76)⟩,⟨⟨Z881,(R Z5779 u117 117),Z881,Z881⟩,⟨(R Z1897 u39 39),Z7458,(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R u126 Z3197 126),Z5247⟩,⟨⟨Z1118,Z6100,Z1118,Z1118⟩,⟨(R u43 Z2202 43),(R Z7751 u28 28),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3642,Z5395⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5537,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u63 Z1563 63),Z6632,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R Z2607 u116 116),(R (R Z4789 u12 12) u76 76)⟩,⟨⟨Z623,Z5688,Z623,Z623⟩,⟨Z1758,Z6940,Z1758,Z1758⟩,(R u40 Z2884 40),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨Z917,Z5830,Z917,Z917⟩,⟨(R Z1975 u110 110),(R Z7578 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3352,Z5290⟩,⟨⟨(R u7 Z1149 7),(R Z6248 u77 77),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2268 u12 12),Z7776,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3799,(R Z5429 u91 91)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5579,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1638,(R Z6771 u77 77),Z1638,Z1638⟩,Z2657,(R (R (R Z4808 u12 12) u76 76) u91 91)⟩,⟨⟨(R u7 Z714 7),(R Z5713 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u40 Z1819 40),(R Z7007 u116 116),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u121 Z2950 121),(R (R Z4895 u12 12) u76 76)⟩,⟨⟨(R u84 Z1013 84),(R Z5857 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u40 (R Z2055 u39 39) 40),Z7622,(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,Z3422,(R Z5320 u91 91)⟩,⟨⟨(R u57 Z1239 57),Z6348,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7815 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4243,(R Z5454 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5491 u91 91),Z35,Z35⟩,⟨(R Z1339 u94 94),Z6448,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2487,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u65 Z421 65),(R Z5628 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1700 65),(R Z6861 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2691 u20 20),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R u1 Z828 1),Z5750,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z7263 u75 75) u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z5052 u117 117)⟩,⟨⟨Z1079,(R Z6024 u116 116),Z1079,Z1079⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7734 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3545,Z5366⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5514,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6536 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u121 Z2548 121),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),(R Z5659 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1741,Z6893,Z1741,Z1741⟩,(R Z2821 u117 117),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u84 Z892 84),(R Z5784 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7491 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z5254 u117 117)⟩,⟨⟨(R Z1126 u94 94),(R Z6176 u75 75),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),(R Z7758 u28 28),(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,Z3651,Z5401⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5548,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1574,Z6664,Z1574,Z1574⟩,(R Z2612 u116 116),(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z654,Z5693,Z654,Z654⟩,⟨Z1762,(R Z6961 u28 28),Z1762,Z1762⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z4880 u12 12) u76 76)⟩,⟨⟨Z943,Z5838,Z943,Z943⟩,⟨(R u103 (R u71 Z2019 71) 103),(R Z7591 u28 28),(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,Z3372,Z5296⟩,⟨⟨Z1202,(R Z6264 u77 77),Z1202,Z1202⟩,⟨Z2285,Z7781,Z2285,Z2285⟩,Z3854,(R Z5435 u91 91)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5588,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6839 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R Z2661 u116 116),(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z5728 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u40 Z1824 40),(R Z7059 u77 77),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u121 Z2954 121),(R (R Z4901 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5864 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u57 Z2093 57),Z7652,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3445,Z5327⟩,⟨⟨(R u57 Z1248 57),Z6368,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2347 u77 77),Z7829,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z4491,(R (R Z5460 u91 91) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23786 ok23786)
