import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s29951 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85765531074584) (lf 1071961172301299754) (lf 90117)) (node (lf 10773132750418740527108) (lf 12080463924) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385788735498) (lf 1130507969201946632) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991351) (lf 8191210127429340741640) (lf 991351) (lf 991351))) (node (node (lf 80999653353768227677749252) (lf 15435874328) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634421388) (lf 1080983764853276726) (lf 96768634421388) (lf 96768634421388)) (node (lf 48384216547348) (lf 1130511268676403222) (lf 48384216547348) (lf 48384216547348)) (node (lf 3178785) (lf 882782497342308364) (lf 3178785) (lf 3178785))) (node (node (lf 945853788618670227) (lf 116558702215196) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3557064724) (lf 8855419045659984740416) (lf 3557064724) (lf 3557064724)) (node (lf 1859683) (lf 16442523690) (lf 1859683) (lf 1859683)) (node (lf 85771235541020) (lf 108858631045140) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 10537353356) (lf 119858310889516) (lf 10537353356) (lf 10537353356)) (node (lf 13356277955) (lf 123159932829786) (lf 13356277955) (lf 13356277955)) (node (lf 15906676941) (lf 792708304429285384) (lf 15906676941) (lf 15906676941)) (node (lf 918839886428602432) (lf 7305703374689027883040) (lf 918839886428602432) (lf 918839886428602432)))) (node (node (node (lf 1204359) (lf 1026915279751708696) (lf 909831590682116158) (lf 1204359)) (node (lf 8412526040113556504708) (lf 8855473082258443518004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886871693) (lf 1130485979237498892) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056411) (lf 999873891047030792) (lf 2056411) (lf 2056411))) (node (node (lf 253963) (lf 1117024657037197336) (lf 253963) (lf 253963)) (node (lf 11879702695) (lf 8043645209526441345082) (lf 11879702695) (lf 11879702695)) (node (lf 6510288921) (lf 1130525562596212762) (lf 6510288921) (lf 6510288921)) (node (lf 3211569) (lf 693636807732150292) (lf 3211569) (lf 3211569))) (node (node (lf 86871553228934) (lf 9150593952646429409308) (lf 86871553228934) (lf 86871553228934)) (node (lf 136352328261812) (lf 954875278302806092) (lf 136352328261812) (lf 136352328261812)) (node (lf 57181383442468) (lf 138003608961118) (lf 57181383442468) (lf 57181383442468)) (node (lf 981879286095626284) (lf 7231862349700968775702) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 14966595743) (lf 9150611975841031946284) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 131956831289446) (lf 117111747289283) (lf 117111747289283)) (node (lf 132507192058063) (lf 7969669054559328321544) (lf 132507192058063) (lf 132507192058063)) (node (lf 112159515033676) (lf 101166075953188) (lf 112159515033676) (lf 112159515033676)))) (node (node (node (lf 2483200005) (lf 105557411676184) (lf 122058139566174) (lf 2483200005)) (node (lf 12416508041) (lf 12885426230) (lf 12416508041) (lf 12416508041)) (node (lf 7449731143) (lf 1130525561656688652) (lf 7449731143) (lf 7449731143)) (node (lf 3252619) (lf 1071933684510261260) (lf 3252619) (lf 3252619))) (node (node (lf 1695919) (lf 8043591149838238384156) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 981886980462428218) (lf 11879702701) (lf 11879702701)) (node (lf 51683154083866) (lf 134701180600356) (lf 51683154083866) (lf 51683154083866)) (node (lf 3318163) (lf 87963749056532) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 837764092583657516) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 8855446073854818779212) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143526567) (lf 134703328591940) (lf 131407143526567) (lf 131407143526567)) (node (lf 1026919680147488820) (lf 1071939182069088278) (lf 1026919680147488820) (lf 1026919680147488820))) (node (node (lf 87045020344130017658339344) (lf 1116991671687888948) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127007486173379) (lf 1117012562409242714) (lf 127007486173379) (lf 127007486173379)) (node (lf 132507124990128) (lf 738665108498317320) (lf 132507124990128) (lf 132507124990128)) (node (lf 16107044875) (lf 8191246171619522560036) (lf 16107044875) (lf 16107044875)))) (node (node (node (lf 1630343) (lf 954875276826345496) (lf 909834883848290372) (lf 1630343)) (node (lf 58827831861283) (lf 1026937269984591926) (lf 58827831861283) (lf 58827831861283)) (node (lf 12396716473472877428752) (lf 134703328296980) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 3211535) (lf 693631315408535564) (lf 3211535) (lf 3211535))) (node (node (lf 10805715081) (lf 7527109337371195686940) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 116561118134336) (lf 3691421747) (lf 3691421747)) (node (lf 123160269373646) (lf 1130507971215212582) (lf 123160269373646) (lf 123160269373646)) (node (lf 112159246352408) (lf 96760244813844) (lf 112159246352408) (lf 112159246352408))) (node (node (lf 8043618172539944263818) (lf 8265006130714777223212) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356162593) (lf 136353669906516) (lf 35738356162593) (lf 35738356162593)) (node (lf 7584161895) (lf 134706147213416) (lf 7584161895) (lf 7584161895)) (node (lf 136347495350279) (lf 7010555466210603302938) (lf 136347495350279) (lf 136347495350279))) (node (node (lf 2885984291) (lf 8412634130898297126964) (lf 2885984291) (lf 2885984291)) (node (lf 860229) (lf 1103458883646619656) (lf 860229) (lf 860229)) (node (lf 2056439) (lf 74773770354696) (lf 2056439) (lf 2056439)) (node (lf 1117015861950873696) (lf 855775195645329446) (lf 1117015861950873696) (lf 1117015861950873696))))) (node (node (node (node (lf 286727) (lf 10469212184) (lf 1071965570347876394) (lf 286727)) (node (lf 15369281699) (lf 8412697181293080428596) (lf 15369281699) (lf 15369281699)) (node (lf 8043708269824413548682) (lf 1130512367248523272) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130791) (lf 7453367386077380771848) (lf 16712130791) (lf 16712130791))) (node (node (lf 95118293082253) (lf 1117012562409111576) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 1117015860944044086) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098997070630109380) (lf 137998776467478) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195173) (lf 828759097855049740) (lf 3195173) (lf 3195173))) (node (node (lf 29139004497941) (lf 8855392004271011168284) (lf 29139004497941) (lf 29139004497941)) (node (lf 134152566751396) (lf 8855464081656258527296) (lf 134152566751396) (lf 134152566751396)) (node (lf 7181492323) (lf 1130507971886301232) (lf 7181492323) (lf 7181492323)) (node (lf 954848891969896476) (lf 693636808805924886) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 2214846487) (lf 131952938975276) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 131956025983066) (lf 13624729795) (lf 13624729795)) (node (lf 1957999) (lf 891787497707831304) (lf 1957999) (lf 1957999)) (node (lf 1026926277485690944) (lf 972878685319921696) (lf 1026926277485690944) (lf 1026926277485690944)))) (node (node (node (lf 1335435) (lf 1116987273641295896) (lf 891820490707484740) (lf 1335435)) (node (lf 10847144912192639614982) (lf 918836583665713206) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129756131049612) (lf 1130493675819008012) (lf 129756131049612) (lf 129756131049612)) (node (lf 16779215084) (lf 720652908340871180) (lf 16779215084) (lf 16779215084))) (node (node (lf 1187975) (lf 7822194192156302082076) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 8855301948771138011194) (lf 16040452263) (lf 16040452263)) (node (lf 136354476007636) (lf 1130494776672829472) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244351) (lf 101165136265236) (lf 3244351) (lf 3244351))) (node (node (lf 13745439023113) (lf 1116978477548781596) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 123158993305676) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307497435301) (lf 1130511271360757822) (lf 130307497435301) (lf 130307497435301)) (node (lf 94567328989228) (lf 855785094336987158) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 12819095703) (lf 1080958476085968940) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289221) (lf 136355548954736) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080995317645164718) (lf 7010456377123196321800) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1008922871206674443) (lf 999889283538305060) (lf 1008922871206674443) (lf 1008922871206674443)))) (node (node (node (lf 11074117765) (lf 126450682740760) (lf 8191237178713918963774) (lf 11074117765)) (node (lf 12416589961) (lf 105560230330422) (lf 12416589961) (lf 12416589961)) (node (lf 16040714443) (lf 137998775795732) (lf 16040714443) (lf 16040714443)) (node (lf 3318163) (lf 6493929530858903093260) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 810733701947621404) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607919) (lf 8855464078357723643962) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245001371) (lf 138001058660388) (lf 122610245001371) (lf 122610245001371)) (node (lf 3187075) (lf 882793492458504212) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 11543167020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 8855464088253328293964) (lf 4228341815) (lf 4228341815)) (node (lf 131407143297191) (lf 1130525565549002822) (lf 131407143297191) (lf 131407143297191)) (node (lf 1080962875944468532) (lf 7305631313796454940698) (lf 1080962875944468532) (lf 1080962875944468532))) (node (node (lf 123705863954589) (lf 9150422829054728552500) (lf 123705863954589) (lf 123705863954589)) (node (lf 126457663250566) (lf 8855473106447699329120) (lf 126457663250566) (lf 126457663250566)) (node (lf 974947) (lf 738665112659066888) (lf 974947) (lf 974947)) (node (lf 16644137080) (lf 1071947978161602598) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 79174032212100) (lf 112157300195352) (lf 909835983359918150) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 1117009263874179126) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704933395) (lf 138003608223764) (lf 5704933395) (lf 5704933395)) (node (lf 3326223) (lf 7305631306099873546252) (lf 3326223) (lf 3326223))) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 954868681233039424) (lf 3959840787) (lf 3959840787)) (node (lf 123160269275294) (lf 1130525563401519142) (lf 123160269275294) (lf 123160269275294)) (node (lf 1105944) (lf 96764002959380) (lf 1105944) (lf 1105944))) (node (node (lf 18143888236565) (lf 8043699245025388494892) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389105) (lf 9150566961834990714964) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121032805) (lf 5903588682303826657288) (lf 8121032805) (lf 8121032805)) (node (lf 918836587893719098) (lf 8191210137324945391642) (lf 918836587893719098) (lf 918836587893719098))) (node (node (lf 6644129827) (lf 116560312827956) (lf 6644129827) (lf 6644129827)) (node (lf 860249) (lf 1130488177992351752) (lf 860249) (lf 860249)) (node (lf 2056419) (lf 855785093397463048) (lf 2056419) (lf 2056419)) (node (lf 125353654567012) (lf 909818391173873702) (lf 125353654567012) (lf 125353654567012))))) (node (node (node (node (lf 548883) (lf 1080949679992307736) (lf 7453340386469849055280) (lf 548883)) (node (lf 11611185285) (lf 8412724202890844700724) (lf 11611185285) (lf 11611185285)) (node (lf 981897982089117834) (lf 1130522262853320712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121139288) (lf 7453376393276635529224) (lf 8121139288) (lf 8121139288))) (node (node (lf 112711552835717) (lf 1035953265466703896) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 1080990361923141686) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 1130494776270176282) (lf 1777753) (lf 1777753)) (node (lf 3227943) (lf 891813890684928012) (lf 3227943) (lf 3227943))) (node (node (lf 46732801187861) (lf 125354795368476) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161703) (lf 9150620994035402981440) (lf 65425170161703) (lf 65425170161703)) (node (lf 15369789635) (lf 134701986414640) (lf 15369789635) (lf 15369789635)) (node (lf 1008892087498440732) (lf 828750302432985110) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 4228112411) (lf 981879283881033772) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 15033253984) (lf 15235375299) (lf 15235375299)) (node (lf 62129856897103) (lf 1071931485487005704) (lf 62129856897103) (lf 62129856897103)) (node (lf 1080969471201902599) (lf 8191210140623480274976) (lf 1080969471201902599) (lf 1080969471201902599)))) (node (node (node (lf 1597603) (lf 12080021528) (lf 909835988728627270) (lf 1597603)) (node (lf 15503515811) (lf 1008908577555300406) (lf 15503515811) (lf 15503515811)) (node (lf 647243) (lf 1103478675124649996) (lf 647243) (lf 647243)) (node (lf 7449862207) (lf 792710503452540940) (lf 7449862207) (lf 7449862207))) (node (node (lf 1302667) (lf 774704904928591900) (lf 1302667) (lf 1302667)) (node (lf 35737416622125) (lf 9150503897146556252218) (lf 35737416622125) (lf 35737416622125)) (node (lf 16644833497) (lf 1130507970812559392) (lf 16644833497) (lf 16644833497)) (node (lf 3227975) (lf 738675003700232212) (lf 3227975) (lf 3227975))) (node (node (lf 48929945346057) (lf 7822230229749414133804) (lf 48929945346057) (lf 48929945346057)) (node (lf 34088820228122) (lf 131955086458956) (lf 34088820228122) (lf 34088820228122)) (node (lf 9003074083391570215076) (lf 138001460822078) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 98965375074356) (lf 999900282413105174) (lf 98965375074356) (lf 98965375074356))) (node (node (lf 1318945) (lf 864790088797044788) (lf 1318945) (lf 1318945)) (node (lf 954875284410613892) (lf 8855446081551400173658) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1974385) (lf 6493974564656153624584) (lf 1974385) (lf 1974385)) (node (lf 15033171979) (lf 7305703376888051138596) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 1105927) (lf 12482723864) (lf 8781541996272953114686) (lf 1105927)) (node (lf 101166211170440) (lf 981896874993221686) (lf 101166211170440) (lf 101166211170440)) (node (lf 1071978770998051014) (lf 137999715434516) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3227913) (lf 6051225687487578062860) (lf 3227913) (lf 3227913))) (node (node (lf 3288473609) (lf 864776894657511452) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 1080966172667363386) (lf 132504104607917) (lf 132504104607917)) (node (lf 1126021967331803290) (lf 1130514568150859812) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136348770959367) (lf 999887084514967572) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 102815008792731) (lf 7084387488397454164012) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405471) (lf 1117004865827848268) (lf 106115691405471) (lf 106115691405471)) (node (lf 1071983720075411622) (lf 1130534361642156102) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 116557561364534) (lf 6493992588950267789338) (lf 116557561364534) (lf 116557561364534))) (node (node (lf 123708011454609) (lf 8265006135112823734324) (lf 123708011454609) (lf 123708011454609)) (node (lf 7047012421) (lf 9150621013826612281444) (lf 7047012421) (lf 7047012421)) (node (lf 811059) (lf 7453232278088559411208) (lf 811059) (lf 811059)) (node (lf 1080983764853276683) (lf 909828290939273254) (lf 1080983764853276683) (lf 1080983764853276683)))) (node (node (node (lf 352267) (lf 1026937269984591896) (lf 999907975907491910) (lf 352267)) (node (lf 24741897609229) (lf 15435874358) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 1130488178931875862) (lf 14295916739) (lf 14295916739)) (node (lf 3211543) (lf 828752500785184780) (lf 3211543) (lf 3211543))) (node (node (lf 1812127763) (lf 8855301932278463594524) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 125357211287616) (lf 12550824099) (lf 12550824099)) (node (lf 6510338081) (lf 134701985955882) (lf 6510338081) (lf 6510338081)) (node (lf 126452897726488) (lf 118759604551700) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 17594132414484) (lf 9150503889449974857772) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115624272048) (lf 1026937270387376212) (lf 106115624272048) (lf 106115624272048)) (node (lf 58830516477995) (lf 7010393326728413020168) (lf 58830516477995) (lf 58830516477995)) (node (lf 1026922978950807610) (lf 7305649331493499338784) (lf 1026922978950807610) (lf 1026922978950807610))) (node (node (lf 12013854883) (lf 8486457135990288580660) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1103473177297993736) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 972878683709308936) (lf 1859763) (lf 1859763)) (node (lf 1080990363735162982) (lf 891809487940616234) (lf 1080990363735162982) (lf 1080990363735162982))))) (node (node (node (node (lf 1138821) (lf 864785690750451736) (lf 891809490222497840) (lf 1138821)) (node (lf 15369281669) (lf 9150593965840568942644) (lf 15369281669) (lf 15369281669)) (node (lf 5167947789) (lf 1103512759717183496) (lf 5167947789) (lf 5167947789)) (node (lf 136905708437688) (lf 8781541966586139164680) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7527046280383705464964) (lf 1080990361923141656) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 1117024657037197366) (lf 7449468971) (lf 7449468971)) (node (lf 8120901717) (lf 1130507970409906202) (lf 8120901717) (lf 8120901717)) (node (lf 3195179) (lf 7453340366678639755276) (lf 3195179) (lf 3195179))) (node (node (lf 84022336846697872777953286) (lf 136349911810076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953526453) (lf 116561923440716) (lf 12953526453) (lf 12953526453)) (node (lf 1876069) (lf 134703329247300) (lf 1876069) (lf 1876069)) (node (lf 837764098019508268) (lf 8191075027137100775446) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 6375858207) (lf 1008900881645305900) (lf 6375858207) (lf 6375858207)) (node (lf 5704884293) (lf 15301689444) (lf 5704884293) (lf 5704884293)) (node (lf 7449960495) (lf 7010438362724686807048) (lf 7449960495) (lf 7449960495)) (node (lf 981896878281670732) (lf 882793494874718240) (lf 981896878281670732) (lf 981896878281670732)))) (node (node (node (lf 1409359877) (lf 98963160465432) (lf 1071965575314260038) (lf 1409359877)) (node (lf 12416508069) (lf 1080966172666970166) (lf 12416508069) (lf 12416508069)) (node (lf 5302214727) (lf 1103489670241091596) (lf 5302214727) (lf 5302214727)) (node (lf 7382745150) (lf 891789696731086860) (lf 7382745150) (lf 7382745150))) (node (node (lf 1433735) (lf 7084360458003596869660) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 119859250413626) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909905947) (lf 1130525562998865952) (lf 52232909905947) (lf 52232909905947)) (node (lf 3342667) (lf 882790193923571732) (lf 3342667) (lf 3342667))) (node (node (lf 48930482233353) (lf 8412526040109193527340) (lf 48930482233353) (lf 48930482233353)) (node (lf 137451705688218) (lf 8855419052257054507084) (lf 137451705688218) (lf 137451705688218)) (node (lf 61029942616103) (lf 1130512371275055172) (lf 61029942616103) (lf 61029942616103)) (node (lf 12080021515) (lf 855766399552307222) (lf 12080021515) (lf 12080021515))) (node (node (lf 53330676293661) (lf 981883680853508148) (lf 53330676293661) (lf 53330676293661)) (node (lf 1026937276964839556) (lf 9150612001129799385178) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7584161841) (lf 7305631303900850290696) (lf 7584161841) (lf 7584161841)) (node (lf 15436177510) (lf 7231979450987862016036) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 581639) (lf 12885426200) (lf 8781650082664010203198) (lf 581639)) (node (lf 58827026571307) (lf 1117004865827602486) (lf 58827026571307) (lf 58827026571307)) (node (lf 794701) (lf 134701985955860) (lf 794701) (lf 794701)) (node (lf 3195149) (lf 7010456379322219577356) (lf 3195149) (lf 3195149))) (node (node (lf 401425) (lf 1026906483658768412) (lf 401425) (lf 401425)) (node (lf 16174686353) (lf 112163071557696) (lf 16174686353) (lf 16174686353)) (node (lf 6510338079) (lf 1130534359360454692) (lf 6510338079) (lf 6510338079)) (node (lf 98965106622488) (lf 882795691481792532) (lf 98965106622488) (lf 98965106622488))) (node (node (lf 120409073901723) (lf 9150422824656682041388) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144299262110) (lf 125358553464916) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 62129454243941) (lf 1130534361910591562) (lf 62129454243941) (lf 62129454243941)) (node (lf 119856096297014) (lf 855768595756826650) (lf 119856096297014) (lf 119856096297014))) (node (node (lf 8265006124671624773776) (lf 7822338320538517733428) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 581641) (lf 1080990361923174502) (lf 581641) (lf 581641)) (node (lf 2056437) (lf 792708304429465608) (lf 2056437) (lf 2056437)) (node (lf 123154631311456) (lf 1071957877524906022) (lf 123154631311456) (lf 123154631311456)))) (node (node (node (lf 1663115) (lf 1117009263874179096) (lf 1071978764487688286) (lf 1663115)) (node (lf 26391299260428) (lf 1008926169741606966) (lf 26391299260428) (lf 26391299260428)) (node (lf 48933972369429) (lf 137998775959574) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162395) (lf 738667311682322444) (lf 3162395) (lf 3162395))) (node (node (lf 12013723795) (lf 8412634117704157593628) (lf 12013723795) (lf 12013723795)) (node (lf 29140480991253) (lf 136352327729216) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101313240) (lf 138001863180330) (lf 15101313240) (lf 15101313240)) (node (lf 136348502523928) (lf 104460584468500) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 88521223397517) (lf 8412670155297269645356) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 9150621005030519259220) (lf 1597507) (lf 1597507)) (node (lf 58830449360938) (lf 630578721601978376) (lf 58830449360938) (lf 58830449360938)) (node (lf 102261695397899) (lf 747685506053357600) (lf 102261695397899) (lf 102261695397899))) (node (node (lf 29140078338083) (lf 119858847760436) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979607107) (lf 1103478674856214536) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007269) (lf 7231979435594699227144) (lf 2007269) (lf 2007269)) (node (lf 136348770959466) (lf 12348882986) (lf 136348770959466) (lf 136348770959466)))))) (node (node (node (node (node (lf 155653) (lf 864776894657298456) (lf 909834881834975274) (lf 155653)) (node (lf 10773348923200854310916) (lf 131953475846196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113813212455107) (lf 1103489669972656136) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147447) (lf 855758702970912776) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000833945388945089052676) (lf 868376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129754184655012) (lf 1117012562409111606) (lf 129754184655012) (lf 129754184655012)) (node (lf 46734747664404) (lf 1130512368188047382) (lf 46734747664404) (lf 46734747664404)) (node (lf 3211553) (lf 891789696731267084) (lf 3211553) (lf 3211553))) (node (node (lf 29139004465171) (lf 8412670146501176623132) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740197) (lf 8412724209487914467392) (lf 101716973740197) (lf 101716973740197)) (node (lf 6913040483) (lf 16845176874) (lf 6913040483) (lf 6913040483)) (node (lf 837755301926486044) (lf 999917870841004052) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 10738704524) (lf 123156845821996) (lf 10738704524) (lf 10738704524)) (node (lf 13624713411) (lf 125358956118106) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 101164196724744) (lf 15906676909) (lf 15906676909)) (node (lf 954868683179196480) (lf 792721502327144480) (lf 954868683179196480) (lf 954868683179196480)))) (node (node (node (lf 1335431) (lf 1035922479140667416) (lf 972881985465417790) (lf 1335431)) (node (lf 1368103) (lf 1116991671688314932) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 1130488178260787212) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056379) (lf 1071931485487693832) (lf 2056379) (lf 2056379))) (node (node (lf 647175) (lf 6641602571436743295004) (lf 647175) (lf 647175)) (node (lf 12819243183) (lf 8265006138411358617658) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769369) (lf 137999044902938) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244337) (lf 720658405899026452) (lf 3244337) (lf 3244337))) (node (node (lf 10134634630) (lf 8486529180390187106332) (lf 10134634630) (lf 10134634630)) (node (lf 1531963) (lf 8855392030659290234956) (lf 1531963) (lf 1531963)) (node (lf 55531914428452) (lf 16443179112) (lf 55531914428452) (lf 55531914428452)) (node (lf 1035922479140667399) (lf 8191102048734865047574) (lf 1035922479140667399) (lf 1035922479140667399))) (node (node (lf 10671579287) (lf 1035922479409578028) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 136354877866086) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507192058031) (lf 675614717875765256) (lf 132507192058031) (lf 132507192058031)) (node (lf 1080976068271767563) (lf 855774093314965540) (lf 1080976068271767563) (lf 1080976068271767563)))) (node (node (node (lf 9463472261) (lf 112155286749208) (lf 130854232637544) (lf 9463472261)) (node (lf 12416589989) (lf 981890277923356726) (lf 12416589989) (lf 12416589989)) (node (lf 7449862223) (lf 134699570495500) (lf 7449862223) (lf 7449862223)) (node (lf 3260675) (lf 5682272791614206427148) (lf 3260675) (lf 3260675))) (node (node (lf 7600842271574581133446) (lf 8264952078723155656732) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030849709) (lf 8855419042361449857082) (lf 132503030849709) (lf 132503030849709)) (node (lf 51683154018330) (lf 137999715483684) (lf 51683154018330) (lf 51683154018330)) (node (lf 3244399) (lf 792721498568917012) (lf 3244399) (lf 3244399))) (node (node (lf 50031738740763) (lf 864785690750533676) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244527) (lf 9150593979034708475980) (lf 35738356244527) (lf 35738356244527)) (node (lf 127008828350631) (lf 1130534361507938372) (lf 127008828350631) (lf 127008828350631)) (node (lf 1026919680415924276) (lf 720660605593452570) (lf 1026919680415924276) (lf 1026919680415924276))) (node (node (lf 87046200935750735069642768) (lf 7084387492795500675124) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 113263053914246) (lf 8486529217773582450784) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507124990128) (lf 6493992579054663139336) (lf 132507124990128) (lf 132507124990128)) (node (lf 16107266160) (lf 891802893152731172) (lf 16107266160) (lf 16107266160)))) (node (node (node (lf 1122313) (lf 981896874993221656) (lf 8191327254005001420868) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 1035944469373550646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 138001997414420) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 720652909012058124) (lf 3244303) (lf 3244303))) (node (node (lf 11879456905) (lf 8043618171436002656284) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 8043735284817523802176) (lf 3959857203) (lf 3959857203)) (node (lf 1008928926708908190) (lf 1103490771497566246) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 112159514787864) (lf 104457765732372) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 8043618171440365453450) (lf 864785693569187884) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362584112) (lf 8265123246295321624660) (lf 4362584112) (lf 4362584112)) (node (lf 8121032807) (lf 138004682096744) (lf 8121032807) (lf 8121032807)) (node (lf 136347495350283) (lf 792718203792261146) (lf 136347495350283) (lf 136347495350283))) (node (node (lf 2886000675) (lf 8486421107193269551156) (lf 2886000675) (lf 2886000675)) (node (lf 565257) (lf 1130480481410842632) (lf 565257) (lf 565257)) (node (lf 2023651) (lf 7010555456314998652936) (lf 2023651) (lf 2023651)) (node (lf 1117015860944044043) (lf 8781505954281794551846) (lf 1117015860944044043) (lf 1117015860944044043))))) (node (node (node (node (lf 548871) (lf 1026906483658555416) (lf 999910174259494954) (lf 548871)) (node (lf 125905692565667) (lf 8486484157588052852788) (lf 125905692565667) (lf 125905692565667)) (node (lf 927853687049044106) (lf 1103492968507588616) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16645021926) (lf 7969876220142187741192) (lf 16645021926) (lf 16645021926))) (node (node (lf 112711552868493) (lf 1026943867054456856) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 1035953265466703926) (lf 1433647) (lf 1433647)) (node (lf 134154915848402) (lf 1130534358420930582) (lf 134154915848402) (lf 134154915848402)) (node (lf 3227941) (lf 7010555458514021908492) (lf 3227941) (lf 3227941))) (node (node (lf 46731190542357) (lf 9150539909450900865052) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152768102564) (lf 9150611986836148224064) (lf 134152768102564) (lf 134152768102564)) (node (lf 7181459523) (lf 1130512369932877872) (lf 7181459523) (lf 7181459523)) (node (lf 954848892238331932) (lf 7010456384819777716246) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 4228128799) (lf 136350985551916) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 136354072559706) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929895) (lf 972852292208459784) (lf 62129856929895) (lf 62129856929895)) (node (lf 1035933476740448320) (lf 101165808025632) (lf 1035933476740448320) (lf 1035933476740448320)))) (node (node (node (lf 1597579) (lf 98959670804504) (lf 999906881764573252) (lf 1597579)) (node (lf 10847144912193109417990) (lf 954865381221548086) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062962225558880396) (lf 1130494775330652172) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986864223) (lf 738667307118788620) (lf 7986864223) (lf 7986864223))) (node (node (lf 1302673) (lf 94568469331996) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 9150449853951027707962) (lf 16040583343) (lf 16040583343)) (node (lf 15034163412) (lf 137999447048224) (lf 15034163412) (lf 15034163412)) (node (lf 3277119) (lf 855766396733407252) (lf 3277119) (lf 3277119))) (node (node (lf 48929945346069) (lf 9150666010240467468316) (lf 48929945346069) (lf 48929945346069)) (node (lf 32439015923739) (lf 125358016593996) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099008066820260036) (lf 1130512370872401982) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 1080958476085461003) (lf 891813891356016662) (lf 1080958476085461003) (lf 1080958476085461003))) (node (node (lf 14966579351) (lf 1116987273641803820) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 8412724223781565628506) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957436039342) (lf 7231817306008113594376) (lf 131957436039342) (lf 131957436039342)) (node (lf 1026937269984591883) (lf 90166933143588) (lf 1026937269984591883) (lf 1026937269984591883)))) (node (node (node (lf 13221601413) (lf 131948911968280) (lf 882809987549134910) (lf 13221601413)) (node (lf 828759099600830600) (lf 1116998268757737526) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14966972615) (lf 137999044263956) (lf 14966972615) (lf 14966972615)) (node (lf 3350935) (lf 7231799293808627335180) (lf 3350935) (lf 3350935))) (node (node (lf 3288473613) (lf 8855247889082935050268) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 9150611983537613340730) (lf 12953460909) (lf 12953460909)) (node (lf 120410684874907) (lf 1130507971080994852) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 891800691847462932) (lf 3219847) (lf 3219847))) (node (node (lf 85232590957989897477251082) (lf 1008900880973873196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341791) (lf 9150611993433217990732) (lf 4228341791) (lf 4228341791)) (node (lf 135805189808295) (lf 134703462809670) (lf 135805189808295) (lf 135805189808295)) (node (lf 102263909990454) (lf 7453205266386399789082) (lf 102263909990454) (lf 102263909990454))) (node (node (lf 106113677893777) (lf 7527136372163099492404) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177349128326) (lf 1117015860944126048) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974931) (lf 747672307753074696) (lf 974931) (lf 974931)) (node (lf 1008926172627337306) (lf 855785095410728998) (lf 1008926172627337306) (lf 1008926172627337306)))) (node (node (node (lf 1138699) (lf 1080976068271767576) (lf 8781560015069509140550) (lf 1138699)) (node (lf 1417261) (lf 14630469686) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 16442523668) (lf 6107586627) (lf 6107586627)) (node (lf 3178773) (lf 7453205258689818394636) (lf 3178773) (lf 3178773))) (node (node (lf 1543675923) (lf 8043645193033766928412) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 9150539929242110165056) (lf 12550840499) (lf 12550840499)) (node (lf 122610177917086) (lf 137999850209318) (lf 122610177917086) (lf 122610177917086)) (node (lf 119856096296984) (lf 104465953177620) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 18143888236557) (lf 8265060173910305767468) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389089) (lf 8412724220483030745172) (lf 106115691389089) (lf 106115691389089)) (node (lf 8121098345) (lf 6051162634893771505672) (lf 8121098345) (lf 8121098345)) (node (lf 12483387450) (lf 882790196339834906) (lf 12483387450) (lf 12483387450))) (node (node (lf 11208532131) (lf 8043735278220454035508) (lf 11208532131) (lf 11208532131)) (node (lf 729097) (lf 1130491476527284232) (lf 729097) (lf 729097)) (node (lf 2056403) (lf 882806691161735176) (lf 2056403) (lf 2056403)) (node (lf 1080989262411497483) (lf 8781559997477323096102) (lf 1080989262411497483) (lf 1080989262411497483))))) (node (node (node (node (lf 548899) (lf 1116978477548142616) (lf 8191210149419573297200) (lf 548899)) (node (lf 15369347237) (lf 8486511179185817124916) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 1130525561388253192) (lf 1679437) (lf 1679437)) (node (lf 8121024600) (lf 7969885227341442498568) (lf 8121024600) (lf 8121024600))) (node (node (lf 112711552966797) (lf 125351439925272) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 1117019159478976566) (lf 7449485359) (lf 7449485359)) (node (lf 6510288981) (lf 137999044395034) (lf 6510288981) (lf 6510288981)) (node (lf 3260711) (lf 972878683977744396) (lf 3260711) (lf 3260711))) (node (node (lf 83417800140907063963435012) (lf 126454307012636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 531458844581576742) (lf 1080969471202246720) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 15369789603) (lf 138000521297968) (lf 15369789603) (lf 15369789603)) (node (lf 1026906486276390940) (lf 7231844335302459260950) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 6375596059) (lf 8855419034664868462636) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 131956428636256) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 5903633718300100444168) (lf 7584211023) (lf 7584211023)) (node (lf 1080969473014235200) (lf 855771897110446112) (lf 1080969473014235200) (lf 1080969473014235200)))) (node (node (node (lf 7158066364012550996100) (lf 1008905279020367896) (lf 972886383511928902) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1026922976333217846) (lf 15503581351) (lf 15503581351)) (node (lf 647239) (lf 1130500272888872972) (lf 647239) (lf 647239)) (node (lf 7919747166) (lf 101164465160204) (lf 7919747166) (lf 7919747166))) (node (node (lf 1433739) (lf 8855211860285916020764) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 116560715481146) (lf 35737416605713) (lf 35737416605713)) (node (lf 136354476007636) (lf 1130511269347491872) (lf 136354476007636) (lf 136354476007636)) (node (lf 3293511) (lf 84665214124052) (lf 3293511) (lf 3293511))) (node (node (lf 18143619751945) (lf 98967589650476) (lf 18143619751945) (lf 18143619751945)) (node (lf 32438948806682) (lf 136353133035596) (lf 32438948806682) (lf 32438948806682)) (node (lf 1099008066820014244) (lf 1103512763341062206) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 918833289358835764) (lf 101165136936982) (lf 918833289358835764) (lf 918833289358835764))) (node (node (lf 35736342749209) (lf 918833285130797108) (lf 35736342749209) (lf 35736342749209)) (node (lf 1026932878448541828) (lf 9150593986731289870426) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211049) (lf 828750301493461000) (lf 7584211049) (lf 7584211049)) (node (lf 15301927012) (lf 792723701350400036) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 73735) (lf 102261695397912) (lf 909831585313407038) (lf 73735)) (node (lf 101166882275464) (lf 1008918473160097846) (lf 101166882275464) (lf 101166882275464)) (node (lf 647245) (lf 137999849668628) (lf 647245) (lf 647245)) (node (lf 3260681) (lf 6125012663782550487052) (lf 3260681) (lf 3260681))) (node (node (lf 139273) (lf 918820090991263772) (lf 139273) (lf 139273)) (node (lf 132503030833297) (lf 1116994970223198266) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126020317460381850) (lf 1130525563267301412) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 85770966892568) (lf 87967909806100) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 120407194837147) (lf 7527109346167288709164) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144299262110) (lf 9150666036628746534988) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1108012517094375590) (lf 1130525565817438282) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1105974) (lf 747682203357724698) (lf 1105974) (lf 1105974))) (node (node (lf 864779649745649808) (lf 8412580087702768582708) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 4765294601) (lf 1080989262411546724) (lf 4765294601) (lf 4765294601)) (node (lf 679987) (lf 8191102041038283653128) (lf 679987) (lf 679987)) (node (lf 1117012563684425818) (lf 972878685722574886) (lf 1117012563684425818) (lf 1117012563684425818)))) (node (node (node (lf 614411) (lf 1035944469373550616) (lf 8781650087062056714310) (lf 614411)) (node (lf 26941055082509) (lf 868406) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1130491477466808342) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 7010501415318493364236) (lf 3227927) (lf 3227927))) (node (node (lf 3422773267) (lf 9150449837458353291292) (lf 3422773267) (lf 3422773267)) (node (lf 12550824083) (lf 126456722931776) (lf 12550824083) (lf 12550824083)) (node (lf 6510288929) (lf 138000520839210) (lf 6510288929) (lf 6510288929)) (node (lf 9329000472) (lf 122058139484180) (lf 9329000472) (lf 9329000472))) (node (node (lf 17594132414476) (lf 116559775957036) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115624272032) (lf 9150611997831264501844) (lf 106115624272032) (lf 106115624272032)) (node (lf 60480320979018) (lf 7231754255613330292744) (lf 60480320979018) (lf 60480320979018)) (node (lf 1035930178205564986) (lf 738678306798600224) (lf 1035930178205564986) (lf 1035930178205564986))) (node (node (lf 15235080355) (lf 954862084163272756) (lf 15235080355) (lf 15235080355)) (node (lf 58829979623499) (lf 1130494775062216712) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 999900281473581064) (lf 1728691) (lf 1728691)) (node (lf 1117019160754192486) (lf 96764002959402) (lf 1117019160754192486) (lf 1117019160754192486))))) (node (node (node (node (lf 1204357) (lf 954857684640038936) (lf 999895881279586352) (lf 1204357)) (node (lf 125906229502117) (lf 8486529193584326639668) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336164282380) (lf 1130534357481406472) (lf 42336164282380) (lf 42336164282380)) (node (lf 1121531563521802424) (lf 909801898499457032) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7527046286980976582794) (lf 1117019159478976536) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 7527136375461634375738) (lf 4228243495) (lf 4228243495)) (node (lf 5973385241) (lf 1130511268944838682) (lf 5973385241) (lf 5973385241)) (node (lf 3244331) (lf 855760901994168332) (lf 3244331) (lf 3244331))) (node (node (lf 10256524826167014998022) (lf 9150566931048665137180) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136902151184565) (lf 8043735291414593568844) (lf 136902151184565) (lf 136902151184565)) (node (lf 57731139264549) (lf 134703463465030) (lf 57731139264549) (lf 57731139264549)) (node (lf 864785695783780396) (lf 720658410730946582) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 10805829787) (lf 9150593961442522431532) (lf 10805829787) (lf 10805829787)) (node (lf 6778626117) (lf 131956697071716) (lf 6778626117) (lf 6778626117)) (node (lf 7449927759) (lf 7231799291609604079624) (lf 7449927759) (lf 7449927759)) (node (lf 1008918476045942860) (lf 7453376406470775062560) (lf 1008918476045942860) (lf 1008918476045942860)))) (node (node (node (lf 2483101701) (lf 1080962874132037656) (lf 972888582535184458) (lf 2483101701)) (node (lf 11208532105) (lf 1116994970222805046) (lf 11208532105) (lf 11208532105)) (node (lf 6375989323) (lf 1103490769752735756) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 909804095509004300) (lf 3187075) (lf 3187075))) (node (node (lf 1695879) (lf 7527082315773431414812) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795126800) (lf 136351925076026) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909840411) (lf 137999447556128) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178833) (lf 891797393312530452) (lf 3178833) (lf 3178833))) (node (node (lf 396334361072533512) (lf 8486313016404165951532) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 137451504287898) (lf 9150566957436944203852) (lf 137451504287898) (lf 137451504287898)) (node (lf 57731273252903) (lf 1130514570298343492) (lf 57731273252903) (lf 57731273252903)) (node (lf 981883684142137396) (lf 7453367393773962166294) (lf 981883684142137396) (lf 981883684142137396))) (node (node (lf 35736342700049) (lf 1008905279020384308) (lf 35736342700049) (lf 35736342700049)) (node (lf 1630279) (lf 1035947768177016922) (lf 1630279) (lf 1630279)) (node (lf 62129789796400) (lf 7969714090555602108424) (lf 62129789796400) (lf 62129789796400)) (node (lf 868363) (lf 855774096133701668) (lf 868363) (lf 868363)))) (node (node (node (lf 1122439) (lf 1026926274868150296) (lf 1071961172301643838) (lf 1122439)) (node (lf 58826892337187) (lf 14227767350) (lf 58826892337187) (lf 58826892337187)) (node (lf 925773) (lf 138000520839188) (lf 925773) (lf 925773)) (node (lf 3244301) (lf 7231817308207136849932) (lf 3244301) (lf 3244301))) (node (node (lf 9731940489) (lf 85769020948508) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 8043699256020504772672) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376087631) (lf 137999849701414) (lf 6376087631) (lf 6376087631)) (node (lf 98965375057944) (lf 891802890870751252) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 120409073868947) (lf 7822284272944942678060) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565935485086) (lf 126458065109076) (lf 105565935485086) (lf 105565935485086)) (node (lf 66527500755045) (lf 134704670769240) (lf 66527500755045) (lf 66527500755045)) (node (lf 126453166161974) (lf 882790193923702810) (lf 126453166161974) (lf 126453166161974))) (node (node (lf 1008911880453079184) (lf 112162266251316) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5973270537) (lf 1117019159479009382) (lf 5973270537) (lf 5973270537)) (node (lf 2007267) (lf 855758700152176648) (lf 2007267) (lf 2007267)) (node (lf 1080987064931844192) (lf 7231979452087373643814) (lf 1080987064931844192) (lf 1080987064931844192)))) (node (node (node (lf 1155085) (lf 14630469656) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 1026940568519524406) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 1130500273559961622) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195163) (lf 792710503452721164) (lf 3195163) (lf 3195163))) (node (node (lf 14161207443) (lf 8486421093999130017820) (lf 14161207443) (lf 14161207443)) (node (lf 3557179428) (lf 8265123235300205346880) (lf 3557179428) (lf 3557179428)) (node (lf 15101313184) (lf 138001997414442) (lf 15101313184) (lf 15101313184)) (node (lf 774704907143184412) (lf 1071961172301299732) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 87971467575436) (lf 8486457131592242069548) (lf 87971467575436) (lf 87971467575436)) (node (lf 5033746499) (lf 1080980466318524500) (lf 5033746499) (lf 5033746499)) (node (lf 16175177957) (lf 675614712372822024) (lf 16175177957) (lf 16175177957)) (node (lf 102263910383674) (lf 855771894291709984) (lf 102263910383674) (lf 102263910383674))) (node (node (lf 55528894275619) (lf 123157382692916) (lf 55528894275619) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 1130500272620437512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007253) (lf 7305766411889671651336) (lf 2007253) (lf 2007253)) (node (lf 1117024658312331376) (lf 891817184522125354) (lf 1117024658312331376) (lf 1117024658312331376)))))) (node (node (node (node (node (lf 286725) (lf 918820090991050776) (lf 909835981346619434) (lf 286725)) (node (lf 11611185315) (lf 136351522422836) (lf 11611185315) (lf 11611185315)) (node (lf 120410416455883) (lf 1130511267736879112) (lf 120410416455883) (lf 120410416455883)) (node (lf 974951) (lf 8781505937789120135176) (lf 974951) (lf 974951))) (node (node (lf 81000834017446539126980612) (lf 16643981336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129754184654988) (lf 123152416636982) (lf 129754184654988) (lf 129754184654988)) (node (lf 48384216432660) (lf 1130514567211335702) (lf 48384216432660) (lf 48384216432660)) (node (lf 3244321) (lf 909804095509184524) (lf 3244321) (lf 3244321))) (node (node (lf 46731190509587) (lf 8486457122796149047324) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098979476296319140) (lf 8855446067257749012544) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7181475939) (lf 138004682096682) (lf 7181475939) (lf 7181475939)) (node (lf 864776899690758172) (lf 122052770775060) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 1302559) (lf 126455380754476) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 126458467762266) (lf 14161584323) (lf 14161584323)) (node (lf 15906480301) (lf 855758700151996424) (lf 15906480301) (lf 15906480301)) (node (lf 12886007872) (lf 8781442900588476366880) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 1597575) (lf 94565113888792) (lf 104465953521726) (lf 1597575)) (node (lf 10846928735012479320070) (lf 9150666023434607001652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129756131049668) (lf 1130491476795719692) (lf 129756131049668) (lf 129756131049668)) (node (lf 2056429) (lf 675616911396077580) (lf 2056429) (lf 2056429))) (node (node (lf 81605370723245044590002182) (lf 7084324429206577840156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 8412580091001303466042) (lf 16040468655) (lf 16040468655)) (node (lf 8120901657) (lf 1130534358689366042) (lf 8120901657) (lf 8120901657)) (node (lf 3260721) (lf 82466190835732) (lf 3260721) (lf 3260721))) (node (node (lf 10604437638) (lf 1026906484061798428) (lf 10604437638) (lf 10604437638)) (node (lf 34638576115755) (lf 9150539935839179931724) (lf 34638576115755) (lf 34638576115755)) (node (lf 57181383196708) (lf 16845832296) (lf 57181383196708) (lf 57181383196708)) (node (lf 1035922481624170540) (lf 792716001010860054) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 12819095707) (lf 8855473077860397006892) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 16107044970) (lf 125908377182403) (lf 125908377182403)) (node (lf 131957436235982) (lf 5903651732698609958920) (lf 131957436235982) (lf 131957436235982)) (node (lf 1117004867103031372) (lf 882795691481841700) (lf 1117004867103031372) (lf 1117004867103031372)))) (node (node (node (lf 11074084997) (lf 116553870131224) (lf 7305793463174249873470) (lf 11074084997)) (node (lf 11879620745) (lf 1008911876090232886) (lf 11879620745) (lf 11879620745)) (node (lf 13893198023) (lf 137998105378828) (lf 13893198023) (lf 13893198023)) (node (lf 3285391) (lf 6051207673089068548108) (lf 3285391) (lf 3285391))) (node (node (lf 1187857) (lf 8412526031313100505116) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 1008908578226700346) (lf 12953460911) (lf 12953460911)) (node (lf 50033282596890) (lf 1103478676735262756) (lf 50033282596890) (lf 50033282596890)) (node (lf 3285391) (lf 101165807435796) (lf 3285391) (lf 3285391))) (node (node (lf 50031738707987) (lf 918828887084285996) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592315) (lf 8486529206778466173004) (lf 4362592315) (lf 4362592315)) (node (lf 135805726941383) (lf 1130514570432561222) (lf 135805726941383) (lf 135805726941383)) (node (lf 1035926879670681652) (lf 7010483408616565243930) (lf 1035926879670681652) (lf 1035926879670681652))) (node (node (lf 87046201075363972919787536) (lf 8043618184630142189620) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035941177349128326) (lf 8855464099248444571744) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175186096) (lf 7305649318299359805448) (lf 16175186096) (lf 16175186096)) (node (lf 16644104312) (lf 999889284209819684) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 9739988966106397196292) (lf 1008918473160097816) (lf 972885278631592004) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 116555346772022) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 138002265882644) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 7010483400919983849484) (lf 3260687) (lf 3260687))) (node (node (lf 11879587985) (lf 9150422815860589019164) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 8412670166292385923136) (lf 3557187603) (lf 3557187603)) (node (lf 123160269373598) (lf 1130512369261789222) (lf 123160269373598) (lf 123160269373598)) (node (lf 116557292929048) (lf 111055640805396) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 8043618172539877081226) (lf 9150449846254446313516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362584096) (lf 981901274113589332) (lf 4362584096) (lf 4362584096)) (node (lf 66528037642341) (lf 630578715964833800) (lf 66528037642341) (lf 66528037642341)) (node (lf 136348770959414) (lf 891813891624452122) (lf 136348770959414) (lf 136348770959414))) (node (node (lf 3422871587) (lf 918833287144243252) (lf 3422871587) (lf 3422871587)) (node (lf 7047159877) (lf 137997836255240) (lf 7047159877) (lf 7047159877)) (node (lf 2023635) (lf 7305703361494888349704) (lf 2023635) (lf 2023635)) (node (lf 1117015862219309152) (lf 7453376409769309945894) (lf 1117015862219309152) (lf 1117015862219309152))))) (node (node (node (node (lf 286731) (lf 1035913683047514136) (lf 972878686393663536) (lf 286731)) (node (lf 125906229436579) (lf 8855419039062914973748) (lf 125906229436579) (lf 125906229436579)) (node (lf 981897982156300426) (lf 1130514566271811592) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2039929) (lf 8191237149027105013768) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049477) (lf 123152416636952) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 1117018059967332406) (lf 3288719403) (lf 3288719403)) (node (lf 134154714497220) (lf 1130491477735243802) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162407) (lf 7305703363693911605260) (lf 3162407) (lf 3162407))) (node (node (lf 46732801155093) (lf 119857237147676) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307680295) (lf 1035933474525855808) (lf 34638307680295) (lf 34638307680295)) (node (lf 7181459491) (lf 1130514568956166192) (lf 7181459491) (lf 7181459491)) (node (lf 10470121500) (lf 8191048005539336503318) (lf 10470121500) (lf 10470121500))) (node (node (lf 6375612447) (lf 8265123224305089069100) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 125359358771296) (lf 15235342531) (lf 15235342531)) (node (lf 7584211051) (lf 999873890375335944) (lf 7584211051) (lf 7584211051)) (node (lf 105560230330375) (lf 7231979448788838760480) (lf 105560230330375) (lf 105560230330375)))) (node (node (node (lf 1335443) (lf 918833285130780696) (lf 107764488405060) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 12482723894) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129756131000460) (lf 134699569987596) (lf 129756131000460) (lf 129756131000460)) (node (lf 7986864191) (lf 747674506507747340) (lf 7986864191) (lf 7986864191))) (node (node (lf 1433745) (lf 8264916049926136627228) (lf 1433745) (lf 1433745)) (node (lf 1071961176731410598) (lf 8043699252721969889338) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 136354476007636) (lf 1130500274231050272) (lf 136354476007636) (lf 136354476007636)) (node (lf 3350935) (lf 972859988789870612) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 7084360466799689891884) (lf 18143619768329) (lf 18143619768329)) (node (lf 34088820293674) (lf 126457528238156) (lf 34088820293674) (lf 34088820293674)) (node (lf 1099008066820260004) (lf 1130514569895690302) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1080958477897957420) (lf 909828289865531414) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 14966841503) (lf 9150666019036560490540) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182341) (lf 8486511200076538052698) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080995317645164718) (lf 7305604282303086018568) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1026937272601968724) (lf 828759099465662500) (lf 1026937272601968724) (lf 1026937272601968724)))) (node (node (node (lf 13221798021) (lf 136347495350296) (lf 8191246185913173721150) (lf 13221798021)) (node (lf 101166882275492) (lf 954875276826345526) (lf 101166882275492) (lf 101166882275492)) (node (lf 16040714439) (lf 137999446966292) (lf 16040714439) (lf 16040714439)) (node (lf 3178761) (lf 7453160222693544607756) (lf 3178761) (lf 3178761))) (node (node (lf 139277) (lf 9150395794262824747036) (lf 139277) (lf 139277)) (node (lf 11879686289) (lf 1035930175990972474) (lf 11879686289) (lf 11879686289)) (node (lf 1126021967331868874) (lf 1130511269615927332) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9059893259) (lf 909815090625380372) (lf 9059893259) (lf 9059893259))) (node (node (lf 85232590957989897410068490) (lf 94565113970732) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 8855473095452583051340) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108016365720846534) (lf 138001997692998) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 105562444922934) (lf 720660609754202138) (lf 105562444922934) (lf 105562444922934))) (node (node (lf 123705863938193) (lf 105565196386356) (lf 123705863938193) (lf 123705863938193)) (node (lf 581701) (lf 9150666047623862812768) (lf 581701) (lf 581701)) (node (lf 974899) (lf 828753600028393480) (lf 974899) (lf 974899)) (node (lf 1026940571136852058) (lf 882806693175001126) (lf 1026940571136852058) (lf 1026940571136852058)))) (node (node (node (lf 106507) (lf 14227767320) (lf 8191327255104513048646) (lf 106507)) (node (lf 26941055131685) (lf 15033172022) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586579) (lf 16845176852) (lf 6107586579) (lf 6107586579)) (node (lf 3195157) (lf 720652913172807692) (lf 3195157) (lf 3195157))) (node (node (lf 1812111379) (lf 8412580074508629049372) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 119859653066816) (lf 12148170915) (lf 12148170915)) (node (lf 1843297) (lf 1103512761730449446) (lf 1843297) (lf 1843297)) (node (lf 123154362794008) (lf 107764488110100) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 15944730714125) (lf 8486421102795223040044) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691323553) (lf 9150593983432754987092) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030076801099) (lf 630578717441228808) (lf 61030076801099) (lf 61030076801099)) (node (lf 981886982677020730) (lf 891797395594592282) (lf 981886982677020730) (lf 981886982677020730))) (node (node (lf 12013838499) (lf 8265096207105371308084) (lf 12013838499) (lf 12013838499)) (node (lf 860169) (lf 1103472077786349576) (lf 860169) (lf 860169)) (node (lf 2056371) (lf 891813890416492552) (lf 2056371) (lf 2056371)) (node (lf 1117018061242564708) (lf 101166881308714) (lf 1117018061242564708) (lf 1117018061242564708))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742494416699416) (lf 855780693203468336) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 1008905279691817012) (lf 12148056197) (lf 12148056197)) (node (lf 5167996997) (lf 134699302060040) (lf 5167996997) (lf 5167996997)) (node (lf 136905775325369) (lf 8191246156226359771144) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6346382602072256233604) (lf 1080989262411497496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 131948912394294) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769429) (lf 1130500273828397082) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309863) (lf 101164465848332) (lf 3309863) (lf 3309863))) (node (node (lf 1237015) (lf 10469851164) (lf 1237015) (lf 1237015)) (node (lf 531458844581576726) (lf 1116998268758081600) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15504007363) (lf 1130534360165761072) (lf 15504007363) (lf 15504007363)) (node (lf 85771235967004) (lf 7305631311597431685142) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 4228112407) (lf 9150566939844758159404) (lf 4228112407) (lf 4228112407)) (node (lf 46734412128323) (lf 136354475212896) (lf 46734412128323) (lf 46734412128323)) (node (lf 7449960551) (lf 6493929528659879837704) (lf 7449960551) (lf 7449960551)) (node (lf 1116998269764829248) (lf 7969876233336327274528) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 1089541) (lf 1026919677798285336) (lf 999907981276201030) (lf 1089541)) (node (lf 1035923583015338118) (lf 1035930175722176566) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 778319) (lf 138001058463756) (lf 778319) (lf 778319)) (node (lf 7919747134) (lf 855760899175251980) (lf 7919747134) (lf 7919747134))) (node (node (lf 1695883) (lf 9150359765465805717532) (lf 1695883) (lf 1695883)) (node (lf 62126769446957) (lf 8412670162993851039802) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794139) (lf 1130512368859136032) (lf 1794139) (lf 1794139)) (node (lf 3195211) (lf 792718200033984532) (lf 3195211) (lf 3195211))) (node (node (lf 48930482233365) (lf 8043591158634331406380) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911276699) (lf 8486484170782192386124) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 1130534361105285182) (lf 1892455) (lf 1892455)) (node (lf 954862086109429812) (lf 7231979443291280621590) (lf 954862086109429812) (lf 954862086109429812))) (node (node (lf 35736342732825) (lf 954862082686631988) (lf 35736342732825) (lf 35736342732825)) (node (lf 1026937276495052932) (lf 8486529214475047567450) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856913457) (lf 7010483398720960593928) (lf 62129856913457) (lf 62129856913457)) (node (lf 15301959780) (lf 972878685588357156) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 188423) (lf 1116994970222805016) (lf 972881980096708670) (lf 188423)) (node (lf 101166882259080) (lf 1035940071326974006) (lf 101166882259080) (lf 101166882259080)) (node (lf 794703) (lf 16442015764) (lf 794703) (lf 794703)) (node (lf 3293449) (lf 693631311247785996) (lf 3293449) (lf 3293449))) (node (node (lf 3288604689) (lf 954848888547098652) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 9150666026733141884986) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 134701181108260) (lf 1826911) (lf 1826911)) (node (lf 85771235328024) (lf 90162772344852) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 102814874558611) (lf 8043618180232095678508) (lf 102814874558611) (lf 102814874558611)) (node (lf 105565935583406) (lf 119860995244116) (lf 105565935583406) (lf 105565935583406)) (node (lf 1108016365720617126) (lf 134703731245130) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1138742) (lf 7010510430214329516058) (lf 1138742) (lf 1138742))) (node (node (lf 1008894837821505680) (lf 8486367063997741006900) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 729159) (lf 1117018059967381604) (lf 729159) (lf 729159)) (node (lf 64877763379250) (lf 747672311913824264) (lf 64877763379250) (lf 64877763379250)) (node (lf 1026943867054456843) (lf 999900283486847014) (lf 1026943867054456843) (lf 1026943867054456843)))) (node (node (node (lf 1155211) (lf 116555346771992) (lf 1071967769371410506) (lf 1155211)) (node (lf 26391299309580) (lf 16107044918) (lf 26391299309580) (lf 26391299309580)) (node (lf 14698569923) (lf 1130493676490096662) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 7231862344203410636812) (lf 3277079) (lf 3277079))) (node (node (lf 5570256915) (lf 7822338307344378200092) (lf 5570256915) (lf 5570256915)) (node (lf 837768498751226002) (lf 12885770304) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332622901280) (lf 16845832234) (lf 53332622901280) (lf 53332622901280)) (node (lf 131950455947288) (lf 12348882964) (lf 131950455947288) (lf 131950455947288))) (node (node (lf 15944663597068) (lf 8043735273822407524396) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115624206496) (lf 1035944469642133588) (lf 106115624206496) (lf 106115624206496)) (node (lf 60480320978986) (lf 7305541231908302716936) (lf 60480320978986) (lf 60480320978986)) (node (lf 102261695397895) (lf 7305658338692754096160) (lf 102261695397895) (lf 102261695397895))) (node (node (lf 1017911383462019235) (lf 8855392017465150701620) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 58829174300739) (lf 134699301552136) (lf 58829174300739) (lf 58829174300739)) (node (lf 9224480056518695862450) (lf 101164197412872) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 131948912394251) (lf 104465953177642) (lf 131948912394251) (lf 131948912394251))))) (node (node (node (node (lf 1335429) (lf 11543085080) (lf 882809992917844030) (lf 1335429)) (node (lf 125905692565637) (lf 1026919678201331764) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871749) (lf 134699569807372) (lf 130305886871749) (lf 130305886871749)) (node (lf 1121531563521802424) (lf 8191327221019652587528) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7527046286980775231620) (lf 131948912394264) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 7822284280641524072506) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865689) (lf 1130512368456482842) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309867) (lf 8191246158425383026700) (lf 3309867) (lf 3309867))) (node (node (lf 10256632915856673923078) (lf 8412724189696705167388) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16711622837) (lf 8412670172889455689804) (lf 16711622837) (lf 16711622837)) (node (lf 57731139018789) (lf 138001998348358) (lf 57731139018789) (lf 57731139018789)) (node (lf 954857684640038923) (lf 738672805079711766) (lf 954857684640038923) (lf 954857684640038923))) (node (node (lf 10805829783) (lf 8486529189186280128556) (lf 10805829783) (lf 10805829783)) (node (lf 6778691653) (lf 136354743648356) (lf 6778691653) (lf 6778691653)) (node (lf 7449927727) (lf 7305586267904576503816) (lf 7449927727) (lf 7449927727)) (node (lf 1026932871938015243) (lf 891800694129475616) (lf 1026932871938015243) (lf 1026932871938015243)))) (node (node (node (lf 1409392645) (lf 1116991671687872536) (lf 118759604682840) (lf 1409392645)) (node (lf 12416589991) (lf 918839882200645686) (lf 12416589991) (lf 12416589991)) (node (lf 7449731147) (lf 1130512367516958732) (lf 7449731147) (lf 7449731147)) (node (lf 3195139) (lf 999876089398591500) (lf 3195139) (lf 3195139))) (node (node (lf 1433759) (lf 7822230220953321111580) (lf 1433759) (lf 1433759)) (node (lf 91882494649641645491191824) (lf 8265123232001670463546) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 50033349713947) (lf 1130534359092019232) (lf 50033349713947) (lf 50033349713947)) (node (lf 3342673) (lf 909811792090447892) (lf 3342673) (lf 3342673))) (node (node (lf 1269787) (lf 810742498040643628) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 8412724216084984234060) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029808136231) (lf 1103500669115629636) (lf 61029808136231) (lf 61029808136231)) (node (lf 1008905281637974068) (lf 882787997316579350) (lf 1008905281637974068) (lf 1008905281637974068))) (node (node (lf 53330676293657) (lf 1026919677798301748) (lf 53330676293657) (lf 53330676293657)) (node (lf 6912860231) (lf 8855473103149164445786) (lf 6912860231) (lf 6912860231)) (node (lf 132507192107185) (lf 8191075019440519381000) (lf 132507192107185) (lf 132507192107185)) (node (lf 1138794) (lf 8191237164420267802660) (lf 1138794) (lf 1138794)))) (node (node (node (lf 1237127) (lf 1080969471201902616) (lf 8191246189211708604484) (lf 1237127)) (node (lf 58827831877675) (lf 981901273039798326) (lf 58827831877675) (lf 58827831877675)) (node (lf 7584096333) (lf 16845832212) (lf 7584096333) (lf 7584096333)) (node (lf 3293453) (lf 7305604284502109274124) (lf 3293453) (lf 3293453))) (node (node (lf 10805715085) (lf 1116978477548355612) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 8265060184905422045248) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12913153249393756454942) (lf 1130500274633703462) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 9328574488) (lf 91262283989012) (lf 9328574488) (lf 9328574488))) (node (node (lf 6862900449933387776138) (lf 105564659515436) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015844126878) (lf 14227947604) (lf 105015844126878) (lf 105015844126878)) (node (lf 7047274597) (lf 138003608305758) (lf 7047274597) (lf 7047274597)) (node (lf 9329000502) (lf 891797393312661530) (lf 9329000502) (lf 9329000502))) (node (node (lf 1008911880453062800) (lf 8043699249423435006004) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7047012361) (lf 9150666050922397696102) (lf 7047012361) (lf 7047012361)) (node (lf 2007251) (lf 891787497708011528) (lf 2007251) (lf 2007251)) (node (lf 1080987063388209163) (lf 7305766428382346068006) (lf 1080987063388209163) (lf 1080987063388209163)))) (node (node (node (lf 42333143932933) (lf 15033171992) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304007577741) (lf 1035947767908483126) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972254741) (lf 138001058545686) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244315) (lf 101164465340428) (lf 3244315) (lf 3244315))) (node (node (lf 12013756563) (lf 8855355975473992138780) (lf 12013756563) (lf 12013756563)) (node (lf 3557179412) (lf 8486484164185122619456) (lf 3557179412) (lf 3557179412)) (node (lf 123709958062240) (lf 138002265882666) (lf 123709958062240) (lf 123709958062240)) (node (lf 810733703893778460) (lf 909834881834975252) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 10738704538) (lf 954857686116761644) (lf 10738704538) (lf 10738704538)) (node (lf 5570650179) (lf 1117009263874359380) (lf 5570650179) (lf 5570650179)) (node (lf 16175177933) (lf 693629111150739464) (lf 16175177933) (lf 16175177933)) (node (lf 1080966174479351866) (lf 891800691847544864) (lf 1080966174479351866) (lf 1080966174479351866))) (node (node (lf 55528894341157) (lf 125356405981236) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 134702523547656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007221) (lf 7453340364479616499720) (lf 2007221) (lf 2007221)) (node (lf 774704900767711256) (lf 972881979022753834) (lf 774704900767711256) (lf 774704900767711256)))))) (node (node (node (node (node (lf 548869) (lf 954848888546885656) (lf 108858631045162) (lf 548869)) (node (lf 12148056227) (lf 8265123228703135580212) (lf 12148056227) (lf 12148056227)) (node (lf 120410282221763) (lf 1103490769484300296) (lf 120410282221763) (lf 120410282221763)) (node (lf 974903) (lf 7305793433487435923464) (lf 974903) (lf 974903))) (node (node (lf 81000834017453136398098442) (lf 119853881704472) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129753983254668) (lf 1080987063388209206) (lf 129753983254668) (lf 129753983254668)) (node (lf 119311307530437) (lf 1130525562327777302) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277089) (lf 76972793610252) (lf 3277089) (lf 3277089))) (node (node (lf 46732801122323) (lf 954848890023739420) (lf 46732801122323) (lf 46732801122323)) (node (lf 134152768102578) (lf 1026926275271098432) (lf 134152768102578) (lf 134152768102578)) (node (lf 6778806339) (lf 138001058758704) (lf 6778806339) (lf 6778806339)) (node (lf 918820095219302428) (lf 130849266532372) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 2214846491) (lf 11543593004) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 14630600794) (lf 15235326147) (lf 15235326147)) (node (lf 1080994217999302828) (lf 882780298318872584) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 981890281211904064) (lf 891813892027105312) (lf 981890281211904064) (lf 981890281211904064)))) (node (node (node (lf 1204363) (lf 1080958476085461016) (lf 1071961177267748926) (lf 1204363)) (node (lf 10847144907794593103878) (lf 864793387331960886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713499443340) (lf 1103472078054785036) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007277) (lf 693631310173995020) (lf 2007277) (lf 2007277))) (node (node (lf 1187979) (lf 7527046286976412385308) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 864793390150582330) (lf 12819226791) (lf 12819226791)) (node (lf 136904298930389) (lf 1130493677161185312) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309873) (lf 792716001010696212) (lf 3309873) (lf 3309873))) (node (node (lf 18143619768341) (lf 9150611967044938924060) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576115739) (lf 119860458373196) (lf 34638576115739) (lf 34638576115739)) (node (lf 125909316706469) (lf 138004682702958) (lf 125909316706469) (lf 125909316706469)) (node (lf 94565113888779) (lf 855766396733571094) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 14966579355) (lf 9150620983040286703660) (lf 14966579355) (lf 14966579355)) (node (lf 125908377247941) (lf 16643981418) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436235950) (lf 828747002958528520) (lf 131957436235950) (lf 131957436235950)) (node (lf 1008922873824018516) (lf 891802890870800420) (lf 1008922873824018516) (lf 1008922873824018516)))) (node (node (node (lf 13221568645) (lf 442392) (lf 7969876249829001691198) (lf 13221568645)) (node (lf 12416491657) (lf 1026926274868150326) (lf 12416491657) (lf 12416491657)) (node (lf 14966972619) (lf 1130534357749841932) (lf 14966972619) (lf 14966972619)) (node (lf 3293443) (lf 675616912738271244) (lf 3293443) (lf 3293443))) (node (node (lf 1140957193) (lf 8486313007608072929308) (lf 1140957193) (lf 1140957193)) (node (lf 16174686383) (lf 1026922976736215098) (lf 16174686383) (lf 16174686383)) (node (lf 122610245066907) (lf 1130500274499485732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 855771894291628052) (lf 3252619) (lf 3252619))) (node (node (lf 85231410240267290920763402) (lf 954857684640120876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592311) (lf 1026932872340865100) (lf 4362592311) (lf 4362592311)) (node (lf 135805726941351) (lf 1103500669249847366) (lf 135805726941351) (lf 135805726941351)) (node (lf 98965375500340) (lf 7231844337501482516506) (lf 98965375500340) (lf 98965375500340))) (node (node (lf 106113677910173) (lf 837768493851426868) (lf 106113677910173) (lf 106113677910173)) (node (lf 126457193447558) (lf 9150612004428334268512) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175169712) (lf 8191093033839028895752) (lf 16175169712) (lf 16175169712)) (node (lf 16643981323) (lf 891803990382428198) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 9731907717) (lf 1026932871938015256) (lf 999906876395864132) (lf 9731907717)) (node (lf 90068884532267570048622602) (lf 1080980466318344246) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5704933443) (lf 138003205521428) (lf 5704933443) (lf 5704933443)) (node (lf 3293455) (lf 7231844329804901122060) (lf 3293455) (lf 3293455))) (node (node (lf 792721505079361672) (lf 7822284264148849655836) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3959873587) (lf 8486457142587358347328) (lf 3959873587) (lf 3959873587)) (node (lf 1008928926708908190) (lf 1130514568285077542) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 116557561364504) (lf 855780690384781332) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 1286173) (lf 112161729380396) (lf 1286173) (lf 1286173)) (node (lf 4362469408) (lf 8855419056655101018196) (lf 4362469408) (lf 4362469408)) (node (lf 7584161893) (lf 5682227753418909384712) (lf 7584161893) (lf 7584161893)) (node (lf 864793392365174842) (lf 7305766421785276301338) (lf 864793392365174842) (lf 864793392365174842))) (node (node (lf 3422904355) (lf 9150503893848021368884) (lf 3422904355) (lf 3422904355)) (node (lf 7046995977) (lf 1130485978969063432) (lf 7046995977) (lf 7046995977)) (node (lf 2023603) (lf 792708308187611144) (lf 2023603) (lf 2023603)) (node (lf 125351439925259) (lf 891803992664358950) (lf 125351439925259) (lf 125351439925259))))) (node (node (node (node (lf 286739) (lf 85769020735512) (lf 101166881767472) (lf 286739)) (node (lf 12148121765) (lf 9150566944242804670516) (lf 12148121765) (lf 12148121765)) (node (lf 981896882577490058) (lf 1103500665089097736) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121139304) (lf 882780300735184904) (lf 8121139304) (lf 8121139304))) (node (node (lf 112710479093893) (lf 1080987063388209176) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 126450951569462) (lf 3288719399) (lf 3288719399)) (node (lf 134154915848388) (lf 1130493676758532122) (lf 134154915848388) (lf 134154915848388)) (node (lf 3211559) (lf 792710507210866700) (lf 3211559) (lf 3211559))) (node (node (lf 46731190509573) (lf 123155772080156) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307581975) (lf 8855473088855513284672) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504023779) (lf 1130525564072607792) (lf 15504023779) (lf 15504023779)) (node (lf 981870490002604060) (lf 6493974572352735019030) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 2080595991) (lf 8486484153190006341676) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 126458870415456) (lf 14161633475) (lf 14161633475)) (node (lf 7584211047) (lf 74773770174472) (lf 7584211047) (lf 7584211047)) (node (lf 105562445267008) (lf 7969849211738563002400) (lf 105562445267008) (lf 105562445267008)))) (node (node (node (lf 1597587) (lf 954862082686615576) (lf 1071964475802632260) (lf 1597587)) (node (lf 11745419427) (lf 981886979388424246) (lf 11745419427) (lf 11745419427)) (node (lf 1695823) (lf 137998104870924) (lf 1695823) (lf 1695823)) (node (lf 7986733119) (lf 76968632680460) (lf 7986733119) (lf 7986733119))) (node (node (lf 1695889) (lf 8412490002516081475612) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 918836585679126586) (lf 1450033) (lf 1450033)) (node (lf 16644776148) (lf 138001058627616) (lf 16644776148) (lf 16644776148)) (node (lf 3162439) (lf 82470351585300) (lf 3162439) (lf 3162439))) (node (node (lf 48930482233367) (lf 7527082324569524437036) (lf 48930482233367) (lf 48930482233367)) (node (lf 34088820293658) (lf 13691076684) (lf 34088820293658) (lf 34088820293658)) (node (lf 1099004218327990436) (lf 1130525565012131902) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1116987274916986924) (lf 972878684648833046) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 8191210140627843104918) (lf 837768490630168628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026937276964839618) (lf 1008926170412744794) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407076245678) (lf 693629116385280008) (lf 131407076245678) (lf 131407076245678)) (node (lf 15033491552) (lf 7010555471708161441828) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 882795696314450053) (lf 864793387331960856) (lf 891817186803892286) (lf 882795696314450053)) (node (lf 96768164659336) (lf 13690830902) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040845519) (lf 134701180551188) (lf 16040845519) (lf 16040845519)) (node (lf 3211529) (lf 5903651734897633214476) (lf 3211529) (lf 3211529))) (node (node (lf 2214731785) (lf 837755296490635292) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 8855473085556978401338) (lf 16174686381) (lf 16174686381)) (node (lf 1126021967331868826) (lf 1130512369127571492) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1105931) (lf 972865486348091412) (lf 1105931) (lf 1105931))) (node (node (lf 87421711769747) (lf 1116987273641377836) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691405487) (lf 9150621000632472748108) (lf 106115691405487) (lf 106115691405487)) (node (lf 1108016365720846502) (lf 1103512763877933126) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 112159514787894) (lf 738675004102967322) (lf 112159514787894) (lf 112159514787894))) (node (node (lf 123708011454621) (lf 8043645206227906461748) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973270597) (lf 8855473108646722584676) (lf 5973270597) (lf 5973270597)) (node (lf 811091) (lf 7305658325498614562824) (lf 811091) (lf 811091)) (node (lf 119856096428122) (lf 891813892429758502) (lf 119856096428122) (lf 119856096428122)))) (node (node (node (lf 221195) (lf 981901273039798296) (lf 972886378143219782) (lf 221195)) (node (lf 26941055131661) (lf 15301640246) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 138004682096660) (lf 14698586323) (lf 14698586323)) (node (lf 3162391) (lf 738667307521572876) (lf 3162391) (lf 3162391))) (node (node (lf 5570207763) (lf 864776897476165660) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 123158187999296) (lf 12148170899) (lf 12148170899)) (node (lf 6510338137) (lf 1130534359494672422) (lf 6510338137) (lf 6510338137)) (node (lf 125353654517784) (lf 108863999754260) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 18143888187405) (lf 918828889097732140) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 8486529211176512684116) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076604459) (lf 6493884492663606050824) (lf 61030076604459) (lf 61030076604459)) (node (lf 1008908580441292858) (lf 738678302637850656) (lf 1008908580441292858) (lf 1008908580441292858))) (node (node (lf 15235063971) (lf 8412670159695316156468) (lf 15235063971) (lf 15235063971)) (node (lf 7047159817) (lf 1130493675550572552) (lf 7047159817) (lf 7047159817)) (node (lf 1859795) (lf 909828288926007304) (lf 1859795) (lf 1859795)) (node (lf 126453166194790) (lf 855780690384781354) (lf 126453166194790) (lf 126453166194790))))) (node (node (node (node (lf 1106053) (lf 94561624227864) (lf 8191246178216592326704) (lf 1106053)) (node (lf 15369412773) (lf 8855446060660679245876) (lf 15369412773) (lf 15369412773)) (node (lf 5167996941) (lf 137997836943368) (lf 5167996941) (lf 5167996941)) (node (lf 136905708437720) (lf 891787499989942280) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7526974222789667537028) (lf 1117018059967332376) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 136347495776310) (lf 4228243499) (lf 4228243499)) (node (lf 53332287332377) (lf 138001058578458) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162411) (lf 7231979437793722482700) (lf 3162411) (lf 3162411))) (node (node (lf 30238650343447) (lf 131951865233436) (lf 30238650343447) (lf 30238650343447)) (node (lf 531454995955236886) (lf 9150666030031676768320) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15504007331) (lf 138001461477438) (lf 15504007331) (lf 15504007331)) (node (lf 1080949681804935196) (lf 7969714098252183502870) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 6375596055) (lf 8412724198492798189612) (lf 6375596055) (lf 6375596055)) (node (lf 55530505150531) (lf 126459138850916) (lf 55530505150531) (lf 55530505150531)) (node (lf 7449960527) (lf 828744803935240200) (lf 7449960527) (lf 7449960527)) (node (lf 1116998270033264704) (lf 8191237162221244547104) (lf 1116998270033264704) (lf 1116998270033264704)))) (node (node (node (lf 872488965) (lf 1035926877187244056) (lf 108864000032838) (lf 872488965)) (node (lf 11879637157) (lf 102261695397942) (lf 11879637157) (lf 11879637157)) (node (lf 909391) (lf 1130507969470382092) (lf 909391) (lf 909391)) (node (lf 7919616062) (lf 882782497342128140) (lf 7919616062) (lf 7919616062))) (node (node (lf 1302663) (lf 810733698457960476) (lf 1302663) (lf 1302663)) (node (lf 62126769446929) (lf 9150539925943575281722) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232909905995) (lf 1130514567882424352) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260747) (lf 855768595756695572) (lf 3260747) (lf 3260747))) (node (node (lf 48929945329673) (lf 8264952087519248678956) (lf 48929945329673) (lf 48929945329673)) (node (lf 137451705688242) (lf 981896876067078220) (lf 137451705688242) (lf 137451705688242)) (node (lf 61029942616135) (lf 1103490773510832196) (lf 61029942616135) (lf 61029942616135)) (node (lf 954862086377865268) (lf 8191210135125922136086) (lf 954862086377865268) (lf 954862086377865268))) (node (node (lf 53328528777241) (lf 12080037940) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172895966150788) (lf 1026940568922259546) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584210993) (lf 7231844327605877866504) (lf 7584210993) (lf 7584210993)) (node (lf 15436144742) (lf 101166076461092) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 319495) (lf 954868679756480536) (lf 999903577860980798) (lf 319495)) (node (lf 32438747504683) (lf 112157300195382) (lf 32438747504683) (lf 32438747504683)) (node (lf 925775) (lf 16844668948) (lf 925775) (lf 925775)) (node (lf 3178765) (lf 6493947545257412608012) (lf 3178765) (lf 3178765))) (node (node (lf 270353) (lf 981870486713974812) (lf 270353) (lf 270353)) (node (lf 16174817457) (lf 7822338327135587500096) (lf 16174817457) (lf 16174817457)) (node (lf 6510338139) (lf 137999715991588) (lf 6510338139) (lf 6510338139)) (node (lf 94567328481304) (lf 792723697592205332) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 120409073885339) (lf 837764095804915756) (lf 120409073885339) (lf 120409073885339)) (node (lf 105565935583390) (lf 123159530176596) (lf 105565935583390) (lf 105565935583390)) (node (lf 9076870067985174806694) (lf 138002266128458) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 119855827861558) (lf 792718200034115610) (lf 119855827861558) (lf 119855827861558))) (node (node (lf 1008911880453079196) (lf 9150449850652492824628) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 860231) (lf 9150666049822886068324) (lf 860231) (lf 860231)) (node (lf 2023669) (lf 8781397851398063046664) (lf 2023669) (lf 2023669)) (node (lf 1035951068658057312) (lf 101166210678822) (lf 1035951068658057312) (lf 1035951068658057312)))) (node (node (node (lf 1269899) (lf 1080980466318344216) (lf 1071975465952804952) (lf 1269899)) (node (lf 24741830492172) (lf 16643981366) (lf 24741830492172) (lf 24741830492172)) (node (lf 14698569875) (lf 1130494776001740822) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 7305649320498383061004) (lf 3293463) (lf 3293463))) (node (node (lf 10403111059) (lf 8265060165114212745244) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 131954281152576) (lf 1482805) (lf 1482805)) (node (lf 123710025179297) (lf 138001460477994) (lf 123710025179297) (lf 123710025179297)) (node (lf 131950724382744) (lf 999903577189629972) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 17594132365324) (lf 8265096202707324796972) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115221553312) (lf 8855473099850629562452) (lf 106115221553312) (lf 106115221553312)) (node (lf 60480320782378) (lf 7453115184498247565320) (lf 60480320782378) (lf 60480320782378)) (node (lf 102263641948218) (lf 7453232291282698944544) (lf 102263641948218) (lf 102263641948218))) (node (node (lf 1351717) (lf 9150539922645040398388) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 137997836435464) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040053) (lf 1071957875511640072) (lf 2040053) (lf 2040053)) (node (lf 131950724382826) (lf 118759604551722) (lf 131950724382826) (lf 131950724382826))))) (node (node (node (node (lf 1597573) (lf 1008900880973791256) (lf 891817192172601406) (lf 1597573)) (node (lf 125906229436549) (lf 9150611980239078457396) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713566560397) (lf 137998104690700) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905573990584) (lf 972852293282758664) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 139275) (lf 136347495776280) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 105565599039546) (lf 7449600047) (lf 7449600047)) (node (lf 8120967257) (lf 1130514567479771162) (lf 8120967257) (lf 8120967257)) (node (lf 3178801) (lf 891789699013197836) (lf 3178801) (lf 3178801))) (node (node (lf 10256632915856606773254) (lf 8855446047466539712540) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711688377) (lf 8486457149184428113996) (lf 16711688377) (lf 16711688377)) (node (lf 57181383442500) (lf 138002266783818) (lf 57181383442500) (lf 57181383442500)) (node (lf 11543863340) (lf 6493992586751244533782) (lf 11543863340) (lf 11543863340))) (node (node (lf 12819112095) (lf 1026915280154820652) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 15435907174) (lf 55531042086981) (lf 55531042086981)) (node (lf 110620845065368920025317422) (lf 7453160220494521352200) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 112157300195339) (lf 1071944679627227168) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 2483134469) (lf 102258474139672) (lf 1071975470918910040) (lf 2483134469)) (node (lf 11879637129) (lf 954868679756480566) (lf 11879637129) (lf 11879637129)) (node (lf 6375989319) (lf 1130514566540247052) (lf 6375989319) (lf 6375989319)) (node (lf 3219847) (lf 76972793430028) (lf 3219847) (lf 3219847))) (node (node (lf 1695903) (lf 98966515908636) (lf 1695903) (lf 1695903)) (node (lf 11216124835161333678096) (lf 8486484160886587736122) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 51683154083914) (lf 1130494776941264932) (lf 51683154083914) (lf 51683154083914)) (node (lf 3277151) (lf 84669374873620) (lf 3277151) (lf 3277151))) (node (node (lf 50029725442067) (lf 9150395803058917769260) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 1008918473831350348) (lf 1564735) (lf 1564735)) (node (lf 131407143526599) (lf 1130525565414785092) (lf 131407143526599) (lf 131407143526599)) (node (lf 1026919677798285319) (lf 891795196571336726) (lf 1026919677798285319) (lf 1026919677798285319))) (node (node (lf 53330676293649) (lf 98963160481844) (lf 53330676293649) (lf 53330676293649)) (node (lf 12027736546106338197510) (lf 1080983764853407834) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175186156) (lf 720650714149552136) (lf 16175186156) (lf 16175186156)) (node (lf 16107233392) (lf 8781532974780047196196) (lf 16107233392) (lf 16107233392)))) (node (node (node (lf 1368199) (lf 1116998268757737496) (lf 891820485338775620) (lf 1368199)) (node (lf 58827831894059) (lf 1008922871206674486) (lf 58827831894059) (lf 58827831894059)) (node (lf 925793) (lf 138001460477972) (lf 925793) (lf 925793)) (node (lf 3162383) (lf 7453178237092054122508) (lf 3162383) (lf 3162383))) (node (node (lf 11879456909) (lf 7084387479601361141788) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 8486421113790339317824) (lf 1466419) (lf 1466419)) (node (lf 123710025195727) (lf 138001058676774) (lf 123710025195727) (lf 123710025195727)) (node (lf 102263909990424) (lf 999890383049900052) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 8043492070650799079562) (lf 8043645201829859950636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 131955623329876) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 1130534363252768862) (lf 66528037642343) (lf 66528037642343)) (node (lf 131950724382774) (lf 909811792090578970) (lf 131950724382774) (lf 131950724382774))) (node (node (lf 2617548835) (lf 8265060178308352278580) (lf 2617548835) (lf 2617548835)) (node (lf 729157) (lf 1117024657037197418) (lf 729157) (lf 729157)) (node (lf 2007219) (lf 909801896485928968) (lf 2007219) (lf 2007219)) (node (lf 1117015860944044039) (lf 8191210143922015158310) (lf 1117015860944044039) (lf 1117015860944044039)))) (node (node (node (lf 42334217805837) (lf 15301640216) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 119853881704502) (lf 130303739076749) (lf 130303739076749)) (node (lf 48384216547396) (lf 1130507970141470742) (lf 48384216547396) (lf 48384216547396)) (node (lf 3277083) (lf 855760899175432204) (lf 3277083) (lf 3277083))) (node (node (lf 14161240211) (lf 9150503880653881835548) (lf 14161240211) (lf 14161240211)) (node (lf 29140413874196) (lf 981890278997311552) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101264032) (lf 138003608223786) (lf 15101264032) (lf 15101264032)) (node (lf 810733704162213916) (lf 107759119400980) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 87971467575436) (lf 9150539918246993887276) (lf 87971467575436) (lf 87971467575436)) (node (lf 6644392003) (lf 9150666041026793046100) (lf 6644392003) (lf 6644392003)) (node (lf 16175177901) (lf 720650709317615624) (lf 16175177901) (lf 16175177901)) (node (lf 1116994971498381370) (lf 909815090625462304) (lf 1116994971498381370) (lf 1116994971498381370))) (node (node (lf 55528894275589) (lf 126455917625396) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385855918090) (lf 138001058430984) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023543) (lf 7969849198544423469064) (lf 2023543) (lf 2023543)) (node (lf 810733698323546136) (lf 104460584468522) (lf 810733698323546136) (lf 810733698323546136)))))))
set_option maxRecDepth 524288 in
private def p29951 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c414c8071054e188c11c824106aa0d741af81ad0352028c89d90f3184a3084614911b17c544ee6568cc717f6446c63d50f380e209bc065800881471884051843d08861104879913996923522887c2a70d4a188c887835ca26f03a40789103192544d6032800302310af615e80a4a2671964894c6cb0d41002e00582390c4644a40cf913186ee0d52897c6c70ce52c3e5898595161d44b6339912b8d8e198a894c2a721f10af633382bd0c93192435340098526188415c90db0d3e002402a80590c7631e4641869716920994893c56f1909449603780711925002e153862300160d72891cc95031e31ea890cc93031e31e288fccc904da33d288ec6c90cdd002e3528185035a06a40d2819f221e01c414c800b198e31d46478ca719a603542219109025a33241208bee80171a94887829900e2067c0d481ad030a002c6568c7b1a1e110c88d911d17f5442602a9108a23b0904683511b80aa00ec067812d21ab019405290d50c99002e35282a70016443c0f0829900e2067c0d481ad030a017c31186210bd2178413680d906aa08d41af82b90a9a1a7c5a4863b0d2e09942b78c8500aa43ca887c19f034a06a40d6818519e6324c63c8cff19560a4c037805508860354052865f0c761a7c149862306aa0d7c15f867f8b6a340a33cc6c50cfd002e01691030062007431282a700ea0a0c35286230c4208c41aa90c906ba0d7c04c8095017e06140d681a9033e104c0b3841106ee09042e0800b0cf231ec63a8c71190a321c136856f0976264233cc05521e615bc33c89a90b1e268a33cc56f087a188433c826d191e334c66b84bb0b6a2efa33cccad192a2fec687812d019e19e2005c00b18f133366668bef07a6333a879c29900e234346688cb71aa609b406a844321b5002e6558cf3192633fc67e80d5052601bc07884430976002a876c535077d4396311910e8d4b1a9468a862321e60d52352c6a521da189415782828d4b1a940c2911b21da3414038827b1a2a0a340d68d5f219e06a46458055033e32f406a80a50cbe18ec34f826b0572188c86ec35f06a91a9631186a5054e0d72352c6a502ce432469390dd197a0dac0e950dda23643b413d8d151a0a33bc02b828d00e209ac31190e521ba0d52875c17922211a9687586a5223a306a352d11b21da341487c82a719de09ec68a828d00e2188c1aa835f0d4944761238d26a237311c8769117222632f4064806d0c4a3414143911b035a06a40d28d5f1916329488f812d2239447e02a90cf21ca44140528295046e33ba88dd0ed222e0a8c311911aa23b091460d511ba1e60d6288cc6cb0cf5445e3128284a22b111c27546b78292029433d86458d961982005c1490cf619fc31f86450cc21adc052800b07f5444e0cf862305460db41ac50eda1da349a33cc0f100aa01c43118621220a029412b8259028e2b0433c84d70c761a040e1510581e2015488251118c46188403b8160a2030d741518376a1db188c880910b21da3454887c36906a9443631d864d00c9442e311819f06d60d62876cd0521da09b466c9101197a091c60d805301aa4394146807121f206b40d481a51abe322c65290cf025a44260789107814a441633186410ce6046a881c1a5218944068768d0500e2188c05680b305160a9c1518cef1a2a09b41378cd9188e012404a816706aa0d7c1b58cbd0d4a091c60d46a58d4a04cc63746a581aa439402b81c10d021a1c31d86450cbe1a940528457057d43fe11290fd8cea1b1434950fb8232019433786c90c9943b68768621130143b68768d04a1e70da469350ed80e243bc1af90f321da188c1ae828b054e0a8c6778d1500ae434a87cc62306b9426603c9098a1ef192434a50f58a0a15ca879c1ad033e357c26b84fb130543c634a80a50c92199a877c62306a9437e311862121bd43b687290eb997a349c874c62321cf0dac1aa50e5830a188c310818703123294645807721bd438e0f18224a1c313ac6af50df81ee059286ec35f21a5436e15c90d9814a435e34f90d58d92197a869c62101b20ae434f863b0cbe02942188433219943460b48c6ea19f188421f843b219b35445a48d58a197188c05b80b906b9432631180ab015a0d72863c6050c6943163118621218701dc0b250c1889613aa1abc6010c1d0d561ab80bd06a907ce0f881f30be942fe2fb831f0c3142f63008636a1770abc1b150b9818213a285bc5f70c3142d630386368c2f17dc30b50b3839e13fa19cc62306710b2616d82c9018542c62f485db0c5142be2c083a7084942b6303834706252d3e0f6833a969301e422283890821157e2fe83190609156e2af855b0ab215945a7455b96a6156c5a6455f96962d242af8b44a15742841eb8e12a1530aec853c68d214b1b2434f433b8c460cea851c0af017e0752850c3e907aa385a84fc0610785427605a80bb006507be0f681ef0be9426e0308445078542662238410a12f16fc2e382a5212b113c061461d8c121872849c43108c1424607081dd80b601a20ecc0a9016e07620ebc1dd0156075a30fc5f70c3d139660684bb1825138627280bf09c1423e10f820d0065423630184a30c21422e1f984bea1131614314508787e61312842c0ff02bd420e5c9849516bd42063018610a0ff11c42398032a0fb18442e682faa0b30b9c1a0832c9fbf4164826853d1fbd41ee22d845f1685) (ReplayFast.packedGroup 6 0x44c60968064a25b188467e8b4919f544861af82bea22f078c29e822ca1931b1c34850a9825204624d2c0d101962f8a4d1c27304de330a33fc6850d8e1942320c05722f118fe310843d088218ee6738b4919c9028e02a80a5225a047a004c62306aa028c005863f19ce1a942cf89a50c76336c03886211692339422085e10bd2155c06c8c770cfe1894311835f06d632a40c480090b8233ac12e85b50a6e2b3a31dc621169233942208c7700aa0364149862322620d540cf917506be03048bb8cdb00e2029432f863b0b6e1a7c15f40a3934a1a942cf86210146432c89890c922ea02cc06089a31692104400f802f0706440c3208c8319020f4c0348be68c8344943108b4900ae0a4c67a8d1d192e078c220853d031e089c34886410cc62e7e06c80a49347028c31f8d1e8147015c33f863f134a1a942cf8293001618942f485e10146091c2e0854f1346355c2da853919fa452c85449a3848e07dc3118621169245bc5cf89a3041e16dc5678a2119f30b8c17d4b9f8c422d248b78b9f0b6a456412e8d02973f22648a58bf718f204a462b40a38cfe18fc2cf800b0d4a18942f485e10b82153c0518cd70b6a14e41418cc32296268a051c5e90bb21894296824f222e2e7c14180a30b6a162c681826d1345028e03c80a304da09cc67d8c2f1a0614f406d8043179e026428e841f19f12e7e3129173173e0a0c4d1511780b618845a48d57173e16d4051911701b643a60218068973f09b467e467f8c460d5433f863f00161a9431085e90bc233f45a48557173e336a5ecc0bf06b92e7e3108b4919f614f45cf467f8c7e19fc68f800b0cfe1a942cf8cdf0bc217a43108b490aae18942e18d1d0a7a16dc5ec467f80e218fc4d2859f00161a9431286210bd217841b585c10a9e44848be916d21d206246ab80d50cfe2d242208d4ca24318846738ceb169216d4672853717b1439e06a80d117d518fe2cf800b0d4a439c8a8863f0ade448406a90ef06d643a2890c6a50c7e15bc8c0915121ce10f4039859f0526002c33f81850312063c890826f21d20dac31285e90bc217042a79137056a2f6429c8c4521d6328a89bcb0d0b1e2c3a890c1e30c46099434b863b0d3e437415c50e98c4a17a42f085c10a9e45b465d467f80ae0a4c31180a50cbe198c31d86410d3e1a4486f835506be163c15f463fa302454487380570d4a10f4039859f0526036431f8cab0312029433186410d2219fc5fb82471a06330c29c81df044d19fe02b8189014a198c32086910cbe18ec326812d00ca00146818539044d18fe352859f134a01cc21e90e722a2460406c867f226e015c149800b0c4a17a42f0819f22160dac05680c103a6059c31f90eb185e315c1398cc3048e17042a78d0317ee16d429c8129113118fe03986212242324c05286610c7e19ec0a484bb09d633fa33fc67f031243a4655467f80ae0a4c33f90d8a303439c35289a50b3e002c63c856f22f945fe34c9129a2520aea8bec6250bd217842e0854f191245b62da853917b145464d28c7d226245d4060819f0c460d548b6818f032e188464b91511a4145b64d291310c460d541af819f0d4a10f42cf8cf521e630d48758c970d4a33d42b790e7087a01cc2cf82930c4a170c06c85b722d930a61368c28a2f72a542c78a8ea1cf002c8738cdea2f300e403251778c42063c0cb8c9119d245468a89110a1cf002c311917721ce32a28bbc6a50016167c4d28cdb0ade31dc02a843d00e60a4c31280d50312170467585b521b209b465f824717e604b444e51758c4644ea8b9cce70a7a35128b8c6cb0cb1436686c82baa2df14f429c8d4ca2db078c02b86230c422efc8b6863b0d3e437415f516d8cbe1a5c052814304d145ae0248094a2d301c402b81e321be099434791678d961a62895d12b0d2145960e78376a2c7015c86f51618896443a8a5c62322962f62854cce7181a437c06890a89347268c2c680a2a2bf197c3648656a2bb032c13982baa2b701d40218094a2b3188c2c68acca2af010c0c05155887a11046a2464b814a192c33451538cc602928a7c6c70d6145360d490f8a247015c02c8ce4a1bf078c11349a583521b0e02e81248b3f437c2cf8bfb019e448c656459f80161a946838cdd19e6078c8a1829d00ae189431185e90bc2091c2e0854f1a260a0c29c82270d22190436185b3134a167c8a5c25d159d451e06b8caca263188c898514586f60efa86fc6a52286002c66e829d00ae437c0c281a5192a01bc8a350dfa28a002c66e86a5229e33cc87c80c12296437c8a6514b83c60a7402b914b227a32548a1829d00ae1a443208663014a064c8878d0ea29f01c4679514da2860a7402b9147814a198c320869119e6078c8a551238c46451c1aa50df80ea437c8919149a1d632b28a2c6a52286002c66e829d00ae188c3108c3300da33cc1aa9149229a4514052835d0166030486f8cad229e31ec89181972222343c8a8c1cf09cd437e0c38189192a437c63d514f8c4244f464a819309d6343a8a6c1e3053a015c33186410d22452e11385391a254526311835518660324656914786d6341a8a2c06d030a067c05280c91959450e310843d088245066868b491a1544fe0618027024144f603b90dea21f1884275400b8c460a9c005818506b9028e4d285951351002e352910f00160a9c31180a32277067c1ae40a38c46)) (q (ReplayFast.packedGroup 6 0xe40998064a35b01c463c51ab8c4210ec21f8c851692320a8d4c19b034a014c18791951962033c09680650c9a1b2433791a882c7059c0b151a9834a066c658812d030a014c62f80eb0235469e684830f18f5191600a80a50c8a18f28d1d1a31949469602e81ab0241468e1948d04a2bf457c052519d8d96466e33080a4a29b0a942df5129819e031c65482571855429667983291a111af609486bc95230d24548455f8bd217842af4c9b8652051a586c0f102312c1e194826295a701c41314ac7868a0d8a562c053019e06240e08119225e1a1235ec13318e51a7634e86c10cb909ee03a80df04f645aa325c64b0d79203e4078109021a241a407c8750222203a557c3d31935267e34e801512af1b043234853a27a02fc0d385ab190e18c464547798036010c0c181628d2f199c052466d993244f463f42b3824e0bf20b0c2e305f9044e08982b30cda1de489e88531a1231fc02a8161196206244ab80bd017e069c6978cf701aa01c414686971a6a16ac2d785b10a6a43648b4843f19c21524695469788861a5a4abd13d10a631fc0b08cb103120154684899f0c42188c0b2802f19ee255c5578d350d2e10bc21e84111a591a5e146807101aa1a5a557ccb1138e113c69784fb09e22e424e3c62522f1255e6848cf7051a01c406a899f0c4203042088d2d12ae0aa4670916903c614d413285a50d3216c489449579a1233dc146807101aa34d421e86978b6e43620b0c99f10a634243108623033605848758167186e317c03680cb007a020432b86c90d2e255a4dfc5b71a69255e61b806d1a1233dc146826503c607846708ccb0472345a429c6250eee214c4b18375033643ac142477786be188c3bb47798cda188c64c895706be1dde3bb877892af044c3368c9910a60acc64a82910c4a258c1b88c93224a255c1418c91048e078c5f4826501a21a5c85282b892c7188c4b149a98b6e2b424abcc990c4a214c1418239192d214e311885312ad267e3128075050a1ca24b1c777154d19b6159859f22fa3252159c1130566167c08982b30c460d541b48c9685670acc33687770596214e1a4894c8eef0d241a28a488cdb19b41578d3106c617a42ec82430c4a14b43bb823d0bc2258c58382cf05822c4c2ac855f16191dde165831f05ae26a44cf8565135519b6159866d05961ddc4a6466d856619b452487778692345a336c2b3068a345a159c62312ae0b3c16582c1154e0acc8d2862315a217642f485e10c4a08f4121852d146e2b1c1a38d310ab22b342afc54f0aa611342d542b38c460d640d2866c8227157c2cf855f0566044c336cc97222632348c98623049245348cd88528abf0acc08985d90bda17a431286230cda326464b8243191e14b456381fd138e157c8cb466d8c4619b451b877723462a9a3bbc6230eee1dec3108ac10c4a0dcc16282d705aa066c568816121d6030c0e78ac509ae3484223842908ba2aba336c2af0bb217a43128623048614b451b8ac70cd62a9c18f831905ae2b4c4e389bf15a119ae1a383628567044c311919d0cd60acc684866d232f1de4553466d99e644f463d8d09234e188c1ba8a37033619b4187823919b90ace8d386230ef618841598aa7063e0dd451b8ad310a6066c0b081cf211a2b12159d1a70c460acc3bcc347146d0ace15982b1227a188c3bc877518fe33dc8cb826d19c2332c0f1824704d2300462f869b232a04a4363865100c9469e3118371154e469651b91a3868e345a335cc97192a19ac647826d192546860e783748cd7044c8ce8c99192a19ac11c824717d2034464880c11932325414886230ef21dd464982ad03c609a434d86990d8e1b2c34886a121c6437c1a38535233f0afc2d885a48cd70a4431181130ef21dd4649826d0cd6323c5f4823901a2324465181e304d21a6c34c86c70d961a4435090e321be0d1c29a8539057e32942d885a6a33b188c8c9859f1926325c885914d0cd6214c646919b98e204b45f451999a2e465e11c823d199609b46844cd79a5a10f469a411382260d2453949bf83fa159466b466d86de43ac4d18c3304e2331a12bc19b21d5044e197833105d20b9c17182570cda044c2cf8be9192e19ae1248247192a09b4647411384d63264600913d18fe26fc61b80db22b605e462f8cb1024e44f463f80db22b605e4658818918be015408c866f0cea1b24362866b0d26044c871804119c208ec66549bf84e209bc66582451a1119b64df8c99227a31fc8cb8cb1033643ac61b8c5f018e04a43365197a27a31fc067812d0cd944f60d1913c8cdb4654029826b00ca193432786c90d961a3433690e319c2044c61b827104de332c11b8d08822701dc310862318be044c0b3816102c602ac00d8094a32b00e462f49bf80a601c431191930b3e26fc1ac8185035206b40cf8c7119423234067812d023219d43628665231f10d405249bf992e0c644df459fa326188c0d2918f0b3e0d628c9c2ab23230a8c004459f834a188c2cf82c506b9167e0d2859f055643e28c7c1a50c460abc004918d85560d728c5cc930ade327a8c4c4650ba913962728be8a30f18942279178a30b17a42f091838aa616ba8c0c28d051e336a89dd13b06ed45f6157862500120aac87c80bf22f3171c2d55177887e10ec31d515181b6456a628cc51024e31d28a5c2af001130a61b580e103a5268e4d18c29185d) (ReplayFast.packedGroup 6 0x16542d78d5e997f0ca467f4a43861e0a6c5214c4b83c60ca41358262948706840378c4b196a06840c2805301a610cc5214c4b834201bc0c280530c422d2465b83f701a6290e05286630d8e1a4487d4693861e0d14337c62314590016001800d017a188c6488ca922ea33840028cdb065219461a38a2c8b230d1c8d84005800a336a01dc6210c46290c1a48aa0800b000c65480bd22ea33840068c910c460ca454f80bd000632a48ba8ce1052e02fc0028cef0b5616c40d08ce91902071c01d8cdd038b0dbc66f403b801a32440378185015602c402980d1057a09ac137826d185645ac65f4005800632a40d08ce9017a45d43188ce0800700ec8dc8003000a439466f4005a37202fc05e862522f20022001c12d019e014c00286850d8e19443398065025a061402980030235001688281ad025a033c0c28053038a07040b38c4b0cde19d436486c50c9a1a7c332869300ca00d40008005006e16442788d0e8b23061405f80ab017a02c414782b9057e0294113826b0b62164404a85ab188d312e0c2812d001a014c8de811b01d6312a8dec18501e2046a882c1ad21ca34840068c9700de04b4067818500a633d48828295231d46e68c08185237246f409680cf0536058a8ded1b9001a00ec0968c9101e246f456251bb86520d328dcc1b1022a00340d791b9192233848dd91bd82d2314a8ddc00d192204b4067818504520ca466d422981e201bc31f81468077188c1af803b06aa08a48dcc30f230146de0f18cf6a30302fc05b83d907c634ac694867d87020f0a31fc6210cf61b2c3418343838613b4270422986be188c01d8355068e338201dc12d019e00340c28053068608a4648806f161a19bc33a86c90d8a1934332863f014a19f465f803b00c919f6067805300ca00dc615827b2302337231fc0bf017a18842f485e10c7e32046778ce90b5e06b467091b10eee0fdc6738b490aa50d0e1a1822980a604b40c2867d161a19bc364864d0cea1b14349812d019e061405f80bd00a6058c0328295053a001411485350b5e341233ec12d019e00340c28163052a324a1a1c00d02ce04b4067818500a61884648806f01e22c3433a86730d8a1b1c332867d028e05241a18ce716920f64672434380de061425d8ce9035a33843bb834307ee02923d8c071195613ec27887b0a21b014c86a46af852e0a34684411d80a64432006c11d001a066c0d381a5030a02fc05886210d5e33a46978cb919fe348403882970472334c88d914522ef354c5a48d3f882235241c183d31a7d451605f80bd087210f46a48d5f226315242d751298ade354a357c00d0d5e336c0068cc3190204740cd8ca9025a06946709129030a014c038829721a9330e01c8c52990318848bb46af886a04740cd81a500a6320435786c90c9a330c01d9145226232c28a2ccc30076320435786c90c9a04740cd8053228a32ac898c0cf226146d614f8d04a28b320435886c70cc6066c0c2805300c601c414b91b7014a033c873823d1959330e64086b10d8e198c0cd81a5030a014c8a282391986332c6538071052e46d28a2cc810d621b1c331819b034a061467a914500e246dc665514599ea04f408980bf017a02dc31281eb046a08dc8a28d1f0ade45e489a51b780a60a5c65791b5819e02928d6c361057d451605f80bd0c4217a42f08b49138e1532666c6250b8d32063108c81228a333411c8d1f1692349669283dd1a39333605f80b100c618846688b4908220e0c6664cc399ea08e4661514580a6069464090ed228a46a689683dd1a0543b605f80bd016e02c43108d2d16921044695803106f243b411a514580e2320408e819b030a188414b911b196e2d2465d83dd1969320608e813d0226066c0d2818500e632042b78cf719560a7c67a823921fb446c6614c8180a6320487e8535228a44d42a48ccf0472347289accd90472349a87ec0bf017a02dc11a85af03d63362640c073023a066c0d28185017e02f487e85af00e6014c29a91450a9234ac65a8c8119f543f669a8cbd1a0a320614b911a823b003409e8113227a31dc63c86bd190a15bc08e8c8a8d7b02fc058862116921044641838307a6320208ec0bf017a16bc2a48c8307ba3222006c19b034e069489e818500a646a40068c7318fe321c067829b235646b405286630d8e1a448718c78801b066c031800d023a033c8738cac823b46a40cd913d030a047414d81630d7a04b462650fba1c632aa0b1c0530caa1b0434a8225001e001487d400da352066c0d3818500a6047414d8163001a32e409686550d821a548718cfe8cab014c32a86772269058e08e829b2352066c0c28053019e3134655812901d6438c87e8118801b047414d91a9030a02fc05e805302c61b143328693044a08ac0068535014a16bc8d9c443219d058e8d98162a25744ac11551b3a352066c0d384d709f629b20b1c6870cea04748d4819b017e02f431091b10c62290c0b182d70b5632f208ed1a9034a066c0c28053232a32c4067812d00ca1934364866f023946c63108623068a28ba8d7ccb7169232d20b1c1850162014c3108623025a04640e080e902c546a68d491ae90a744f40cd8c73034a31fc1b081a7190e46ac0c280bd014a197c364869f057e16c4429510da21a197a8d7d13d034e321c8d581a518fe0a6c0cd8c73019e061402991ad014a197c364864d1892))) (q (q (ReplayFast.packedGroup 6 0x110c56250d399560684589c63119fd2b1622081a10d7926fe5a48d528d6344940c282bda37a32c464c8d3519ee34bc0ce843518fe029407886610d9619ec35a82bd0ade12ec200837d029a0dfc2c9c62b0656175215ec185086a029433186c70d6243b20a2c003017e02f466685ab0016051415e8361137d0af66668003017e02f42d5800b03620dd40a282bd0cee0034892818500a6434c0069125030a014c2c990da857b02fc05e85ab137e0ad44b180bf017a16ac001858d1a0a09b489a41458362000c05f80bd199a16ac0058375001a188431182bd22722c045548b1304ba34146498cf70c6205140a0834919fe06ac63c812d158944e61b0919919ed0af600180bf017a33342d5800b0cee06c41ba800d030a014c89c91250c460af45548b130b2e468c69a513986c234d421b800d224a061402990d8a20b45546a884391ab143ce69781ab18fd43c61368cf69913197c052495192a20d244a1469386c20ca44a846778d5e0a4467b4037814a436432f86c90d3e46b467b826d1995000e001800587da33aa001c677017e02f434985af0a6a00140ce8037001a014c0018ca1197201bc0678c8921df02fc05e85af0c4217a42f08553169210c46a94c89830a029433186c70d22437c67f40038cee02fc05e86930b5e14d4002819d001a06140298003191a033c21a843fa24a324c0f1834c800719dc05f80bd0d2616bc29a8005033a0614029862100de000c11580d3069a10ec21f91ae8457078c655400380de000c33b80bf017a1a4c2d78535030a014c2f485e1019e154c1dd8c89001e078c896843b0976029433086630d961b1c33d8691029a0d2411550d7814a0d8486b82bea14f0ca455e40038cee02fc05e86930b5e14d4002819d035200dc001818500a619b465891b71a5e01bc0678c89886a0d3233bc0050352322414d8676991300140d48ce1052e336a349c00503521a4c557caaf053a0a7c6704aaf99de0a6c69a469381a600140ce81a9006e1a4c65e8d351abe34140068ca500de061402990cf014a1984365867b017e02c4310832921a2052c524c4bb1ab22d242088d5107061ace1e98d428d27034c00281a9006e0034310869319d234bc6508cff06521acc21e84410d7b44e46a946b399fe078c0068ca100de061405f80b100a6188405286610d961a64134856f22ed1a4e00680bf01621884349811323162d242088c9d07062aba349c693000a06a43188cf68d27034c34946a98a7a437a349c0050c4206a4221818500a601bc05286610d961ad43498b490c621a8e1ec8d2a8d2701bc22186210c4618c469684bb0ade2b0420083118656047e315811e861b0c4418685d48cdf15bc56040058006001463c434da1e2089a002c003006e321c8d58c77000a0034638806f030a02fc05e8053052a0d3464585af0a6a089c34a86c10cce034c052434d800631dc14a8037190e46ac0068c7100de061405e80530c42188c35e8c85097615bc560862b0c620cac63f917518e6033c05286610d961ad4200811f86fa0dfc2ea4115991618842f485e10c4609a456686990aae1b2c5a48661190a10f40524037800606ac63b8005001a31c403781ad18fe0a6c0d08c73019e17840c280bf017a014c31085e9006e322c2d78535044e154c34a8b490d8232143338431014900de002800d18e201bc14d80cf030a014c01b86950d82199c21b80a4806f0a6c1138539191100160f18c788007000c0028037023e19bc18786b3067e0454006834d035e1a4c351434d830a0c3c14d86b300a6068487d86910d8e1aa41a683291955290e310843d088246ba351c33f001a188c0d78d211a1e0dbc65f8a268cdf000c0028037023e0c3c3598053055e034433786a3061e1acc19f81a106ea00ec5218a488d4701bc14d86210c4633fc1948a2f220a28da337c05305360c3c06886a3001a19bc4afc63123451a8e05f80bd0b5e16ac29a85b10d4608aa359c00d07da328a349c66f065233cc67a836f0076050426b88d10392291208fc00d0d2632640018cb1000a46dc08a80bd237a461401b8053023e345c87786b31a6a257c8d380d1214d257e05f80bd0b5616bc31085e90bc2188c2a98b491a5a12ec5508aff059e257c12e8cf68d67003464c91b700a6188414e91b1044e1a5436086b3237234b425d8aff0ade33da877c00d193201bc8db8185015602c402981c706de469c068828f214e34d422190db04d633dc879826d186e45ac66550a7851e02fc05e85af0b5614d42d882270d47429c15f4693817a000c01b800522ea43bc349829519551a4e05f80bd00a632bc1b48cad01a21a4c65e85af0b5614d42d882bf0d461b1c34890df19551a4e2c48008806f000c00680bd0d2646f401b8c9922ea32328dec1a1035a32c201bc0bd00061a4c8c2835f000a43bc33b91b701e201bc0c280bf017a02dc029862101a610d405286610cc61b2c363863d0cf61ad434882270a6a16bc69a853d1a562d2469684bb0292059c01b8379078900de05580b100a600541fd8035006e104c04b8c36a37302fc0588621169210446958379087e0efa8d8c5391a61047e8db80f1030a014c33b811f044919de14a8cf6823f1a543608677023d4616697917519711a4e3498004a20b061405f80bd0c42441411586950d82199c05283f70b2e354c6af8b492309441605f80bd0a6a) (ReplayFast.packedGroup 6 0x2f431083d9023e32745a491311619047e1ec800d000644940c280bf017a014c09f8145033a067c0d090dd137e029433086cb0cf61a6435a8229226218841148b490cd207a452480f1029a0ca41958d2f1a5a047c20041e9991607a469a4229990633ec69581e981e20ca40a64145827e0f640068003224a061405f80bd00a618843118145035a06ac86e83c307fa18fc5a4822918fe19ec3658661014a326c66b8329158207a42cb8cbc98ff05240a580f1065231fa114c0bd017e000c1ec81ad21ba0034892818500a632cc11480a487fb0f0c0a281ad027e0f64310862302ce0ff46678d251692335c1948ac10b2e334a692c4371aa1333e0b383fd078602f405f800307b205140d690dd035604fc0069125030a014c31080a50cc21b2c33d86990d6a43446678b49149203c40a683292301292663f8c850d6210021fec3c3017a02fc00183d9028a06b486e81ab196629221e1c0bd017e000c0a2913107fa18fa0a2c0030786455405e80bf07b243743528299028a439467a43c3a2aa000c0a283d9137e04fc0069125030a014c05290fd21ca1a946928cf50c422d240069125030a014c05286610d961ad409f83c30802347a1e1c0bf016e0de41e150fd8cc21b2c35a867b224a061431090fd029605240088669065234ac69a8b49080234b287ec66921a244d431086230652333c5608b490c6244a2868d0d1197919a68698cf6835319a4052413f87b205140068003224a061405f80bd00a6188409f819f0342450c86e9139137e029433086cb0d3245540d48b49068632d4879c6311aa532d619481e78ade079a521cc87097632121a1cd5f097643320d4c23d1a3904fe1ec8003030a02fc05e8621035206b40d5813f21ba0d0c879863f169244c466b8329193607a45214c9b991610f4642463f835606b41ec800d224a061465a8c83193604b431f50f399f644c465950dda1ba0a5c14c8d2b226234d286eccf719f644c415e4343827e06a40d581ad07b200340019125030a02fc05e80530c42029433086cb0cf61a6464d8b49226208a41a18147001e03c4134912719150d0e0d4813f0452197c3648681035a13540c2862106520d0c65842298cc61b1c339865f0d921a040d68cf7045232aa64dcc8319f634ac0788c9a827f04fc1fe90dc9487290c65e50dd87b210dc669c431219932ce896843d1a090ff61ec8003017e02f48988cce827f06a40d581ad196604fc133c2bd21e504fe0d481ad035632cc0a0816707b200348928185015602c40298621014a198433186cb0d8e19ec34c86b50ce629246678b49027e32f48de8cb70d6215bc1fe8267082601fc135809b184904fe09f81ab030a334a667ccb502d2318a524c00d224a061402980a50cc61b1c339865f0d921a040a28cf7195631e46828a4904f643f2659c16707b205140068003224a061405f80bd226232d46418cfb1a5605ac14b8c3d04f6446c66741a987b200340019125030a014c3119139137e06a40d791450d4a0a64052865f0d921a046599109190e437465c510980060f6489c800d035206bc8a286a5053226fc89281850c4212ec8b58b49196e4424642516b87b200348928185196a320c884c12d221132ce8bb800d000644941ec89bf030a014c89c81a9035e45143528299014a198c36386730c4212ec6598b49196e05a46324cb3827e061465a8cb3190545160a28003001a06bc87283d9017e02f48988d1c8353000c1ec89bf22720034892818500a618840d4914306520a5c05291750cc21b2c33d869922aa051c0078269228a35246af8b49225145161ec916a937f02fc05e8621230a46cc6a49145137d461689884351a9145d61ec81a922aa45d48bbccb902d231a28bad14322d712ec31890cd8c4243328aac3d9000602fc05e8d4da2620fb46a651438c4234ac6978b49097634b289cd12d097633fa879ccf7053234d21a1d0f3025a0d0a86ec12d21ba070289accb102d2317a876c0bf015602c43108625012a026c00f804b08221092869cb131a09433e094811a99a705a46248cb380a604b408d4b0d801a2b16089918b194910062b7840084530034649818500a608a2524ccab001a324c0c28053185e05ac3188cff045306ac63c812d161a08a41a081c0857b0a5c8da41e9825a08a20a2c003017e02f40a281e91a12002c8988d1307ba342a0f4c145017e02f431281e9228645e468a41e9800605146798297001a32541949125030a02fc05e80530c42188c05286610d961a6415e8d0b169234348988d150ade2b040f3c2690c5a12f40f481e70ba91ac614b83290022004c0a683f904d10af60a283dd1a25051605f80bd0c4a45e40a2800d000644940c28053001619dc15e86b10006002c33b8145001a188c6598a4314923234655837506522b145534a43887a290a524c1a1028a000c00586770d6232cc0069125030a014c052865f0d921a7c3188cff1a4208e45248cd2996700340019125030a014c65e8d050342357c86780a50cbe1b2434f9135149309b415c46b18006002c33b8145001a44940c280bf0162014c31086b11966329465e91a3033a06846458d5f01e2433c05286610d9619ec524814c9967014c0068003028a002c33b86b10eee434c562c56f017e02c43108631158a068465b8b49082232d41c183d319652b1605f80b10c4245da521c6211486)) (q (ReplayFast.packedGroup 6 0x53208fc191032634ba07ad12b014900160028003054643e2079c0f501e61752002c11f000a000c31084eb08961a8a08fc0050006047c2178433086e10c465990cc823f00140018621023e13aa0f4c0790819047e0c88005001601bc029844b089e111c55780a50cc21b2c35a811f19ca339c677837b2251047e037819100a6029433086cb0d6a1a64223844b00160f646698d45187a0ffc2b78cfa800b0f64006800507da34c2006c621086a10c435e400586fa0f640028aaf1a7244b43108b4900de064402980a50cc21b2c35a800b001a434c89a819100de002c33086cb0cf60ca40a680e900c2000c09081e8801b0184037819100a60de4009811f0789001600586210c4632fc15285af00c22d2429a800506fe003466d437f8322002c037800300a61884311829b014a198436586b507da355c68183fb082e0ca4622876d01be030a002c37f00090b4e16980c286ff004c0c8806f00a60a6c1a6437d87b2002c03780530c4210bc6258d2f1a56064c5a4844d1a5a2abc1e180a50cc21b2c33d86b5080200441be837f029a164c67b4401880233da625c42f07b2002c03780530c4206446258aaf014a198436586b51a722d246a19131162644d620090f2a2630f64029800b189610bc0378191155e029469c912d0cc61b1c34880bb06f2004c1e38535044d350e33086cb0d3219ec0c8806f219a34143588d42a25b33a43188cee9a87198436586b50cf6064421780af016a002c03790cd1a0a0fec1948413082a105c0a58d43188e059c02580969a7335243188d5098970644217806f089211346a28ce50536029433086cb0cf61a6435a8c3d07f61ac467d4c3d853602bc05a806f0826105420b8d39187a012c67d8c4b013144a62008cdaa14f13ec00586210c46357c65e8d0509e2429a893c29b19b50da61948cfc8017002c310800306d213aa884c623030e0d7465850fd8c42326e03c841086d3326c005844b089e0f646958009000603043118c9b0016112c1b450e5959e163c5684acf8c4645645674c9b81a6326a868c56f146d432e02f82a1018532fe2f485e1197d079e34c81e6993718840058003222a326a3b7c0790c4210441c18025081a1894150876f0185326e00580030c42326c21784ea9a9b0aa48984d3f86c22a9a659c5e90bc20a942d791610aa5326e64d82970322002c037800300a6188405286610d961a641ec8d3f03ce32ca69fc3d90016000c3108d3599a613aa694c2a9230e34961508d4c9a3b014c08f4145832201bc0a24cd38896113c6a841e786520a5c03781e6999f0aa48bc4cbf854a460a64dc00b000618841ec8c9a996b000c8874cb3a182351264dd0c119f531fe1878162961b0a4414d8cdc937f188400186688d671884334c44f09d50516078830f0145002e005866902891a9631286230b6e170c2ca8ad08cd318845a48668828b034c0a243fd8a6e2b32195c53d159905160058d53065634bc0a2800b0012000c31182a3137e0d62195c1450016357c21e806f00a6064414f80a50cc21b2c34c8cb519fd04fe2b685d480170514195813f0d4a1acc00583fc8d670514195813f0d4a0a8463f46a98b72358a09fc145065604fc35480790c42030420883832322450c1e98d288d5301e431080c108220e0c5a486310d66354209fc0d3027e0514586862106562d2464d8cb3236601bc0c983c30532014c05286630d8e1a44354800919c132ce0048d2a99372c341958c7f8c422d24001862306d30f64695835906d23472586c14506561a9631886a4938f0e0c3b7c0df08591a963108b4907b2354231fc53b1ac50f0e3528d348657051425d832b0786464c696432b897605146ac80030c4618c419543c389760c363188d58828b18841e1814500f22d242248d3e828b0f0c6a984bd028a01bc02980d3086218fc14582a9055633a46978cff03c6064405286610cc61b2c36386990d2209a48718571061918fe1e180030c461dbc67f89c7032218fa4e3c3c31aa6000c311863f0b5e14d421880d300de014c14b80a50cc61b1c34883d91a9244c486f8ce8937f0da4690476f87861134334c3d91a9112e606880c718650f0e1e182ab07fa0f0c154828b018202cc25c84bb0326051403786210cd21dbc5a4841107060f641f18d388edf014c67380d3086a078c052834d0cc2198c36586c70d321a4413482250a120c321e1c0030c4218944e3876f00f20f0a3b7c9c70b5605144df84bb0006188c6968359199a444c58684fb196e13c43b74b0da1960b224e3c9bf0976000c3118449065526fe00186210c4a26fc03c8449078710342088025078526fe3348297138e12ec0c9806f00a6290c0698435014a198c3638691137e16bc29a83d91a8a44c4673830f03c608b2524c26f0d25271e02e80030c4218943348297138e01e4224840d08220f0e0618383078610b24e3c4bb032601bc02980d3086a029433186c70d22271c2d7853507b2351489890df19cd271e25d89bf889a0f646a24669897646a20a2c1450cd20aac65f8d2e8cd3000c3118cbf0c7f0d74697432b86ba34b20a2c14506560aac1fec3d922850cae312832b00f21884224840d08220e0c21680250006030c1e1c0df138d0cae0a284bb0006188c8c68d2c8453037c2e34145865204fe1ec9138823f14d41a6400381a6000a006c3291571000e001800d017e) (ReplayFast.packedGroup 6 0x14d468e90df08761a546438c690d820c3c094865482c7320c0b18c628ceb315c0b18c7881e72c3400280030c42327c64884eb000a324c0f18073192a03442c98ca1086a03ca25bc4b70ba90a86063800d0cde031c33a913d0cee003425c8b0d0542339c351cc8518ca058e187812902c519de00280030c4213ac2c944b98006033c068914909710a861bd843900e62c34310862300ee000c0b280e9227a014c052865f0cc2198c36486cb0d8e193431e86730d220a8433b8c77219e314a33bc6210c4601dc001816501d244f402981e3002a00e4624830f21c50a8689e8c5718f20a8466d4675800a0f7465140c7801a0014029842f089e11340698593018e44f431f83d91a8a320c6318073007204a486a463f8d5e19dc67942a182521902063c005089a0f6464e400d800a044c310800d018e0f0c150856f081b34b45a486a2854333dc063c00d000618843128c3d018e0a8431f8c4b00f2103420889c72195031e61e80050006188431183d9018e01e45a48411193a00bc0b240c787b200345578c3d0006188462584eb000a164c35a814b0c42188c03b800302ca03a489e80050226014c039843d0ade336c62b8c7902520c3c08c86750d8a199405280cf018e32ac8758c2e8d6b00142c986210c4601dc001816501d244f40298d051abe1af403891b30cea1b1433280a5019e031c35a463f8c42188c31f4c4b800a2b1261ec00d07b230f4002811321a631142b7814b8c62052a622c3ed1ac530f600281130006334c8b0844719f615bc6a246bd80a6322c63786bd19dd2ae60ca8c8b190a26fe2b78c788d7b0c3c85446b5997a43ac623463b9a0a14f466d400d800a000c3108623054a18ec35a800d000a257c4df82a50d7a16aa4dfc2a50d6a16ac0068003197e0184164803a92bf1884312807700ea01e4611842906fe327a35ec00305b2432a35ac3d9000a113c2c9844d085e034c0298cfb00e20a5c052865f0d92193435a400d854a001400186210c46003431dcc9900ee44440b280210c761134351463f80ee44440b280210c7718ec061400d81a61af4002800307b200346a68c9d00ee18fc888400d854a034c35e85af0a6a30f414b80050226014c31086250c4632fc5a4800d00ee01d46488c9f085210c41f98769069610fa006c62101a61af465f8b4900c20f6415285ab187a0a5c03880050006014c65980c30b26003407280a50cbe1b2435d895f07da355a4afc5b101a6001408983f321260fb46ae84f119751af6002844f0b2611342178c3d052e01c402980a50cbe1b2432683d90d6b00140298c9d227a320c63186b1807204a4032463fa19618ee06f80e50305164e0ca8199190e44f4650400581a600122c8cce1078618842f485e10aae34ac29e8bba87ff33bc31f8d50878b154c55f437d86c22a82151c4eb1a5d00ee2c8803a84cf0d8401d414b8c421af2079c053014a198c36386910cbe1b2434f90e31a3a0d1c8cf4005800a10cc21b8431001a26fc866401186520c3c517400b8c424502002c0050022002400286250022170c1ec800b0006188407982a306fa052c318859282970044133806f00a6002c1ec80050c4a170c079837d0322029433086cb0d6a1a6433d813d0c42188c0a5437d8c420f0c6958cf70b6e2d241be414ba19a34148d186b11586116c1fd40f3800a00441ec8d091a1634540a58cb501e5052e002844b01e718c468740118006188c8c683d9000a002c03780530c42188c4af80110cde19dc2278449089a047c6a28d491a5603cc67d401187b2257c001862115720f141ec895f1572002c03780530c4200446958ce116920a3c6968cf7014a078c3308d1d0d9616bc2d2867b0d6a02cc05685b121b209ac137826d186e332c0248099012a104c0b383ff04ba052a008c0050c4a171c037805307b2257c14880a50cc21b2c35a867b1572002c31086230b4a30f4194814d15860044007845b1a3a0fec31d4c3d87da340a55cc00b00de014c060844f089a047c6728d2b0536029432f86630d921b1c34f8691157214d42d385b10b220afa55ccce500a6437c67d495f800a01bc3128d091a1606442268d4d19e6337458681e31a3a171c2d2476f8b6e0c42337c625199d0df6696856f177d0c463108bbf0b2a2ef2002c003000a0c442178433086e10c48668d4d0ede3512079c32901e50c4600282a1000618841be83110322442488983c589d6047a188c311000a000c15090f886230df4002800307b20c441e2866f1a5e4584695466f8016000c310859389d6100631086231a9233fc6af8b49065219bc6a943c59a9a34a46a4431180de014c1be800505420f6486e80a50cc21b2c35a800b0c42188c20083c519ee0f0c6958b49062234b2200c37d1a4a00121e2c37d000a0a8402f800b027a000c3108623078a0394061895f0ed90f1626a8631214d0dfe20b879886fb001415080030c460d7415143798c42188c55c42a387b20a8c0c8811f089634aa151c3d90546099c005806f00a6188431180a50cc21b2c35a837919ee34ac1e18b49089634b469783118ade10041888ac086f30a8c133806f00a602941ec800b0c4218943118d430c620de41948ac10b1a16fc561437999fe112c67d42a3801601bc02986210c46113c224844d023e0f646958cfb1a923514194829701e72b0405285710c5e1984365867b01e6)))) (q (q (q (ReplayFast.packedGroup 6 0x15bc1a1411d800a06ac0ce81c5096e09241b9811c838f12ec20841c5864a00140e28d57017e02dc1f0867d1a7507162068005017a02fc2d785350b560c940378185054607140d081c70ae20ca41bc8c7719520154078843101ae029433086cb0cf6051c0b382cf21d90de60018379061e18bc5f34379817e02dc31283788ae3068403781851956336c63c843101ae015c18780f4838f1894311842902fe071c19483fd0ae20c3c6548675185515c63118c730cea30820e3ccab19b630bc63c841702d60c3c46941c5881a0c941dd8005017e02dc31281af038a071c01d91390ae20ca41bcc3fd0cfa10920e3c0bf017a16ac0e382d121d90716312837908521a8c19483fd0ae20c3c0e246a38c42336c6179139082e0c3c528440d800a06ac0ce8325077601bc15186a30652193c3578ce903c61032357c19d097600ec1248372881b015c0d5819d017a02fc2d78535030a43bc2068cb88d4713ec3108623195644e467f84f114f20d2455e46778c46310465c867582d6105c470464f89f6000c310862309ca304c5f584f115790ff63108623146e28bc1f98a28864b0c94195c00307fd0c962f08005017e32fc2f485570c460c946738d5922e6193c05f8cbf1ab206ac8794325800a02fc65f86750cee17842f485570c460c941958ce519b633ac194856f07f919de2f085e90aae188c6778c8b1aa20c3c6b1853b234628d233ac005017e32fc0ce81ab096e09241b980c7818e00ea327cc85061e0da451a432b861e0cac1948c78864b188c192863b865243420e2c1c5007516462c8859522f516463108a7d151e0fcc52a44b78006306c3188c1288a3033405143798c4a10a431086231486308408ac417155a0d245284011a2be0212002c5e90bc2188c0088005158a064408f8d2d19c233dc1e191610ade155c69585910a7a050c5664005822a32640028592822b047c002d1610009004689280030d8600445628379022a0ffc31084511ab218c48608d5288a30ca41dd86210c4612dc228863b15820d2c2b7830f19dd18ee1dd84b70c4213ac2b8462f849231f2228c3bb08961144200c571080200ec318836f1a4d15c625d8a43061e33a225bc3290c42188c5178a37097615bc69a8d5e822b000c08a83ff8d46300208ac5e1002217a42ab8379158a1b0c3118329022a339c6428d5922e60c3c51a411586f2004456286c30546449408a437f919e0d1c46f4115865204541bf85e10bd2155c311832b19de15bc3bb8cdf06de2a9a195c623061e320c645834b0655045619486210c460ffc5608a2f0ade045467743ff86524414891837f022a33bc3278ca8822b448c0f1830f190631cc645834b0a7a035c08a437f8bc217a42ab8623146e28d42b783fe86f3004456286c30c4233dc67e8cdb18f23414187832521822c4a192cd050c4217a42f0862319f6155c31d8a3514fa2a3c09fc327097a18b409f40118d86000c31282a50022044c64c8c9f17d232446498c7100b6038c1878325089a030c03a867712bd0c966488c71061e044c2b886210c4600146508a2d14d618bc19284b680231b0c33a837900c20eec2269161054a1884312801101c6030c03a84290d5e34b48a1837f186d1abe310862306521d2c3b6877b0ed2290c1f9830f19cd0de6002801106f21a8e1248d1686f30014311832906f2290c35786a319cd1abe3118a43097633a4351c30f1459004600186210c462fcc5f38c0109ca004233ac2a5000618843128bf719ee33f466d8c7900b6038c1878675089a030c03a875d0eb219de21483f30e9d19d6310800519fe12ec535441189f6104225cc56f21c9114622883bb097234b432ac30d1aa512e627d842f054612e46978ce91abe32e420080570c9f035c8ce81e68973188425d841119620f0c278856f175d10463108623065218c455e84f11979103606b834c857b000c06b8bea85470a8c14b829519c10a8e8938cf6823b000c01d84e50492347c063c4bb1a41003625d803a8017157c2d34005889e32fa001c0052326188c001835d000b1884005840d000a002c3368c9918be04a400684b9232a044c03980c719c233dc31f856f0786047488681971a5e052e227866e823b10bc21c8d4d1a55031e0398005001619b464c800318be04a48888167001a12e48ca86410c9e1b2c32c80c7031232c48758c37082e020a063c00d00163424002866d193218840018c5f025212e4320864d0d92197c147807300a60294217843b0545002e00680c7001604743108b4900f20fc400280030c460f648668c9d02ca00bc20884470295058e68786311a290476224866e8017188406380050006002c88a8592801700345868621018e2d241f8800507b2002c64e8ce501a244f40b140c7800a044c0638c4b227a2ae40638c4b0c42000c00684b9227a0af40298655190a319467e8039025201c408e80a5085e46cc2758d528cab031c62586210006003425c913d057a014c0398655014a10bc21d843d21c1195600281130696014c32f86c90c9a31142b786b118ad0d2e4df8c8a85433434679856f1a2903ce1a58ace818f0034063866f018e19dc06380030c4213ac00680c701e644f425c8b0d00a60a8466d8cc318ee314c67480710252320486a42a1801a031c15080f300ee44f400184b90c42188c0b28021005e2c3433a816307961a8c0f1807100a6) (ReplayFast.packedGroup 6 0x50c0f28d1682870f0c67085e90bc245842ab8d2b0ede14f40a18ace83cb000c60082471996077c147805723620d320e3c30d01db03b408fc1a10d6503d60ef80d908620a3c02b8401069a197c29a86c90b4a1a7c2d881c681db3384037811f1a5e10ec68b8d0900063004123828f00ae342406c8ccb19ee09b486c85b91a61003e00680051a5a32c40078cd70786342406a818719c20a3c02b806f0bd2178431285c10a9e34c4076853922da12f41a680f50ada0794188c6070ba90c3669784bb01db0f0c68485e90bc218942e0854f1a6216d4188400f9a2e342465880d519c20a3c02b80031802003c22782471996077c07685b1221e02f42d78535044e1a34364869f038f43c415d40ed889e18840764163889e18842d880ed8b5602f4275400f9962061c0378d0901aa015c1478d2f0876029433286c50d7e12ec27884dc801b01bc002800303222c34076800f001a06840b18c0d19ce34346ac8057086e03642db80a50cbe1b2434f8263224234320b1c00501da003c00681a102c6000c0e3826317e5071e00280ed001e003431285c302c606841b48327038e17a42f0854f22c245bc18641c78bd217842a781c6864f0c9c6834379868a0ff21a1c62306520d0a1b4c0031836098e070805b03a6455c034416383422c340c8806f06be0dc40b183270b6e036415f86a70d82199c1318400864f18942e180030bb217a42f08bfb19ba091c663854f0a5a344c29c85b3159e2f3c18883270c5a146c195c4bd0ba9079e001862317ee0ca42b789a882c70d7c0018c1b1a2a091c21880d919b20de41368d04801b03b432a81e701da001400681630c6233a42f485e10c4a17042a78d5d0b6a14e4587830d868a2b3a006c00d1abd079e0768655000a0dc400780ed061a079c18681630bd2178431285c10a9e18c46ae85b50a722a44567430d8006176431085e90bc2189460d8cef1abe091c25d85c10a9e14b46b1832b061e322c0ce830c865729f4540855914f50c360018c1b00b6049208ec26d12a9003e07680050c460dd4007811d19ce343465b8361061a354c0d58c85061e0da4513411d801e0014076811d03560caa1bcccef00ae436a195c375161a188c192832b195232ac65e8c73061e18ea195c03b032201bc1b080d512c60fdc1a58055014a199436286ab065615bc0a28cda865706446778d05061e46ea192c623054242948cb400f800a003c21f426986521042131d1612245079e3188ce8827f015c113400f800a0dd40768b0d032201bc2f485e10c4a0ab41bc811d038a016c09f807501b6030c22585c32246155c131832908021984365867b0d3209a400781e3029a079c67742698c4609a42b78cbd06c21aa455442639a0a32ac1b081c78b6e2c3a09fc00501da0dd41bc86250c460a140bf813f08a60014076837506f205fc09f83290c4a0a1420681e300ae2c340c8806f038e1b2c330832a838f0ca4037869903ce098c1378c46827f18843118d05195630bc1b0816b11d6237c09f88ee838b000c3118c1b17ee2fac2b783291a7d047600280ed06ea071408e8115161a0c940e38ce886f32c3431086230542337467990a51a2a1dd45608aa70c620d1c0f38d0f0d961a3c8b091171a1503b607680bf017a0de42d54453995229246154379800a33320e2c00506ea0712076c005161a0644037800301da30346738cfd00ae078c194843f06f2114a25bc0d9231d114e67e8d0d0c4a188c1428c3f04de032c13186990d961984052842908a6254a21fccfd065234341ba8cb706c210463118a9e86fb1994052411d8c4a188c142817f023a0ca41be840d097632e45248c40881b18843118aa112aa0d841378c2486fb18843118cad1866343c0b584bb11c504763108cf3185e32ac67f816b06c212ec4754115800618843118bf717f62fac272832906f903b600280ed022a336c194811d06f2337466d86250c460a142148c2b082e09bc4a9411d822a336c194800519ba1884311837519520d8455084bb0cd233a208ac00501da04743598114880310c45cf4115822a0de60219090822b18941428429022a0ca41bc8625050a18843118c33188212ec4aa89a3048e0dc401d43798c42188c20b8953155a09bc25d8d0e822b18843118c2f19fe12ec08a411d800a03b4586862106ea0474334832580ae064403781c50652078c19586610d961a64131826b06490cae21880a501b2451a192c0db02fa456a0e2c4fb0c4233cc6558cff06c212ec2788afa823b00141ba86210c4a10a40bf86690c4a0a14310862309f6047419486770976238c5568abd1542255403f81b91849047627d8cf3185e32ac67f841706c213c456e40ed961a0644037800317e62fdc5fd805701b210c419481e3014a1984365867b0d32098c135826f04da2f8c5f780750092047406e8be5012a03b40b38146823b0ca431086690c9d0016002811d19322b1464f8431017a02fc2d785351922000c5f48185015602dc0e280cd21d2308a0e2c29b00ae10fa08ec32b023a000c60682491a3d06be31285bf188e358c20b855a823b00140d7811d038a2abc19243438ade465a192c5e90bc2189431185bf0a9e0c9419484b90bd217842a786250b7e188c6778c8b1ac60c3c51a856114710c966828cdb0ae214e468141af823a071419283bb000a06bc8698329080218843118a37145e)) (q (ReplayFast.packedGroup 6 0x345a002c037000a066c8758073027a44f4007811300160dc40b1803b07ee0fcc034863f18fa01540ca80a50476268c6648c5d186a01040658010814b002c0078d0680d3001409e913d001e044c0058371006e066c875862501da10a408e4037801e345c002800b001e047c039813d02260dc401d83f7006e08ec31f80690c7e341c657819500aa03541b0911f21b501a6039913d18e631ec0c58361028500de002813d227a003c089800b06e200ec1fb811f00e600dc0768b0d00d2061408a8d07195e188c06a836121b60294513866304ba1b1c62b8673018d045689e8c7318f6035442940698296016c888818301b601a2007c00b000a44f4001800f181a34b46868c850482091c586805519ce334418781df044a1a54360865d022a066c8759111187e059c08cc06d019609cc01f8080822b0014005800f000630341208ce7048e33440ef8d2d161a44f46428055061e089434686c90d3e343409e81130c460dd465b80d506c2289c15c825d19f9003e03b86210c46046402d8241048e003c0cd80e102ca006c03440f58d8e1b2c34586910d42080c11385590575003e89e803700e604f4007866d19c232c46848d311996062414780d503be03d486280bd017e069c6978435069a14d429c85af078503d60ef828f00e604f408980e918be010407a834d044e0fd40e340f580e614e429d83c31a56113407a400f86ea44f401b811900e604f40898b0d00760fdc1fc83f30316071405581151952329c187822b21f61a543608647189a03ac0074115832a2c3489e8037022a06bc06a8361014a436c32f826b0d92456c34081670381045608a81e506c2268c86d41e59866331c6798271007e00420e2d13d006e2c340c580770c42188c0b280e9038a32a46538c4d061e077c0208225038f00544ab8694838b44440b38195161a44f401b81af01aa0d8405290db0cbe1b2434081c18382049c628826d18ad06be01b8cdd18b6331c8d381df21fe031a0c5d13d18e631ec63a818b01aa0d8486d826d18f104660018c0117f6058c148811882c701cc0cd911102ce43ac89e800317f62f9c4d28be317ca0a4402a8195007a058c04086590d9619842004163800609bc5fb414380b21e34641800d06950466039913d00062fec8738be717d601540ca836117ca03ac0938119034e304c21d91068233000c89e8be700aa01cc310911102ce070434386c50cca0294217843b09d6304a063c0eb024e0462005c003001608f411f8bfe801f010400a400b800a000c00782a307fe066c07290eb027a044c89e80c701da002c0b186250852050a005c5d9227a04f4089819b21d6031c2f0811f0c3217a412286250a5a03b416282d70016157c68f8625085216440d740c786de092406341638c42188c03b816501d2008409e8113227a189415280c3085210bc2278593023a33f46428c3f00e2114208ec11d007503b60768c7c823f000c5ff40c78076000c3128bf3181a2f9c18783f30852031a007c00307fe0014007824901c6047a0a1c1431a3d052e03b86210c461de20a1c03b06960fcc063830f19b615bc677411f86e6001468f803b00b644f409e81130c4a0fcc63e80ed018e43a4214411d87e6031a076c30f19bd031e1bc8a3c806f015402b8c76801f04f4089913d00062fcc6068beb17ce0a6c0c5830f001e306c2b78bf6801f01cc02b8003057a10c405286630d8e1a44007822d03c62fda007c2a5000614d42d7844d182e14ec6044005800600140078be90482325a007c005000600dc00780050c4a031c0768329023a090411d82831a3e047c2e3814b028618942e381a10bc217a48b0854d1a4e1a9456741438c46344c1508d150b662b4208fc3290c42188c6838d21097625541368cc8823b03b419480c7000a000c08f8143023a08e45ff411d80062fec31086250c462fbc141811c8287000c0a584e4823f000c5fd8c0d0c4a306c2e181e681db00140018bf7048233d2063c005047e000c11e8bfe801f003c0028003006f30041208d16801f003c1ba80371a1a32dc67e836104d100de0078375000a189431180ed018e00dc11d8283064a0d0c65e8cd904da1a4a01bc19106ea18fc892862519e63414655843d01aa0d8411d85c11a0616d43c88036822b03540648c32818f0014007837501da19bc2278241018d03b60018bfb022a052c0e2400f800a000c07680050006003c08f8005047e000c60d800317ee08f41b98342823f0014006823f01e7000c60483d7182d03b611f8c00801f08fc606400d889a3532002c625000a003464c8c9f192a2c3403980ed001e10c406c811f0b86325c6528c9100ae000c5f485e90bc2091c647854f1946077c29c80f30699003e076800d193e01cc0028c991942003c3188ca4801f328421a8c990b26324402b8b0d192a000c5f4862501b2003c64b8247191e171c0ef834d04c614d405e85a6801f32642c98c9500ae328425b865f0d921a7c06c835f001e0afa076c00d193e001464c8b0d192a0dd464680ed158a3264648811302860fdc133414380e6058c06a818b00ae435a076c005001a32641ba8c91161a325464680d5193e01cc0c58057194210d4052865f0d921aec1b08ca1191a035464f81130c4213ec2788afb07e6424c007c5b919450036002862500de00346968ce11a12003c07683c319ae071c0d085c301b2) (ReplayFast.packedGroup 6 0x180c470877d0c1e159416587711347084c14048e180ea0b44470496385c223ae08482fc8e9f0b8417e46dd8dba1daa385c07500ee258a36ec957063209ac4d1879100ea0064014807714920dbc1b5870d0dba0974385874f1486271c37388eb0bf608e40a18a3700fe1e823a7c07502820ca45508e3504de3b9a385c25d0eb91b761b5836f003209ac03a80290e161cc436e810918aa38bc770807f04e61d3c0a18ed48e1701d403b8a91028228d45508e2f04e61c2a550c6e711c61bac084873a8e171c2c7718ed5061e08e476e4a919caa3c247ab8f59061e09cc7a982391e9d292638688df0f7b09743de4a4380ea01dc713826f04e23ad41218eb094733a6c1388fba946f390c729830f1cb128d603a8e7b02da3b82513c27104da3a2a4e3c07500ee09c41368e56937f39cc1378fae935301e403a8428934b141429048df91be26940b5816d1d81269646f80751c5e05a473149a3816602c403c835d0009258e0e7817e92bf1254330478d892e1e324abc07500ee0602471c07900ee238a385c95712be0dac75546e78e16258c36d81110dcd258e08581090e6d1c2e36a86ff021a1c2a4afcea11c4a05ac75149579d4a0ca475049558a0a09741f9857892a7043424048ef80ea01dc0bf48eb80ea01dc7288f4f04de3d42471c46f069523862bf82848667097419948df80ea01dc72a8f4302de3aca467c20f050d1de603a80770eef1de43bb8ec702da39923bcc7791e89214e2fe86288f63135c2604791804e02c4090478d88ca12023bcceb702de39623bbc16902d638d23bac04b01311dbe2ca90c68eb3097419646cb882a106474c46c98d9213bc2798f968d93418c2788f948d8f067c06146c5883a18a2360c0e50d7f068406146bd889a098a022c04503b91aee28285228d73105c20a8e368d6b0ad41b146b384da2b4a132c5b70ade09921dbc3810096108c04c8583076d1ac602a91068d5f013401946ad83c209c456946ab815e02b42d546a981160a1215dd1330575068e0d180f781ee0482345c4450d151a9e19f82908d4b09f406f80988d4709742c6900089b7136c2cb86328d3f024c0c1469d8a06148234cc2cb06ed1a5618e83048d270c7c30f46918b1a18d2346c5ef06791a2e1c480a4877315ec2e343af875e007c1dc46898bd218a2343c2e105f51a0e175833a8d0311bc1834331868a0cc233fc2d70b81196630086588cfb085c162467b85c20d1c18a4677841200ca33ac49109f119ce2c685768cdf073c1b9466d82ae0de2334c5130065199e26b84c28ccb1804308466385ae0dda330c4810b961842169c46f06850b0e16182d28cbf13ec32ec1cd0392030a32cc4910c21195e08881748cab01cc03886428c9f0c64162464d85960dc2323c1b902e5190e28285788c831194262463f80ea0374061463d8096025a0ccc1e919360e0c21641918322063c31e419183223c2c0cb8f68832306540c881991e1918f60c981911e6d18ee88e86568c5f03f4175815c84cb09b40f082648c5b175c3144545833e076a271c4b509c514fe29f85450be918762fd8628871b0e341c585f4801f003c810461b870e0ec230cd09709f1102e32684350815176605e81d28b2715f43144591833e074a2b8c3510185156e0d6855a8abf070c04191710d05156e15590948a67112c13145318cfe070a297c3810a5b112c84f452b876a1604214451b869613aa272c381213d13761c083b089a700c41d944d18bee18a2267c2ab0b59133634e8080897b13dc30b41ef83de088225cc44d0702029225bc4331f350996146917f04c9123e155835a891b00b407c83050441122e858833c89130cfc1b2445387020ed21c3c387070a17d2228c27f0c511036100840d0d3510fe232839908fd08968648224802301b4008434d80ae0d3221ec189223510ee0388b06853713543d8414585360512208c29522d1000e00184e4881f0fac850406580a601920a3c06f028d089602b8224810b01b4042426580e209920a4c06f02910536037814c810301b404043bf80b20efa08dc05502350fee03983fa810701b4041408780da021a206c6c70d15102e3648c8888131b1434343ff8d960ffa200c6cb0d110056321801487ff18f400a43fd833e30a21fcd19321f10fde2fb861c87eb01e4204409d80ea027204cc07501310f2e2fc852c861317f418443c980f2102a1e3c079081d08d602f8234878717ec24543798c42133a1b4c62109a10d2e31084d286871884266409780ea025a04ac0750129026e03a809a82430174090433d8bf214aa19bc5f90a650c9e2fc852e864b17e4298430d8bf6123a185c5fb09110c1e2fd848c860b17f418342c58bfa0c2a15ec5fd06090a8e2fb861a8543188c19e42918c460cda134c0772109057e03b815e82bb01dc0ae426780c20f1a131c061079108b6304861684570e2484d4227808e42420f3c003183507960018c12838f000c60841c5800630220e0c003180906be0018bfa8317000c60041658006305a0b1c5810c51048e02e81228297034432041438c52160418c8220824b01d404b9089012903d602b869b01ea1a6208ec11d02d605a471d411d9cd605b4766411580ba067409240ed8b0a1092063c1a109ee0752052c061079501a627b8041834213a201bd0a309d1003e7e8830f1e59002e35686b8800b003c68f8005001e))) (q (q (ReplayFast.packedGroup 6 0x10f41ea8c74887b0dbc030843d08ab0f8c629443d817202a4012801718360b742c2858307650f560308c5718e107161f38d368073031c01c8061024b0fb47ce40cf87da3cfa01cc3d5018e0fb40e2864b019e00e4092843c87ab13b41ea443d80c2017479f41c5818e018402e83ed1e7e031c1f6806100be3f9c3258167018e0fb422a816f00c23a7c05b802102be031c32580a9002e025c0e2827b07da0f8c03085310ce2107c22b8fc3200e01cc21e467187da0f8c620453180c210d42188457083e132482e445780c241a20e2c3ed00c214c40e2867108ae10c483441c58152005c04b80950b0a018402d81c5083e31c4314467180e201cc802453180c20a3c14a8ff088af062409980cf0072014486a445582d201847b6443d852a10f2092c1890a61031e030805b0c9637b40638db908aa13b402d806100ba36740c480eb024e046c8978685180e0714054801701ae070c0b3816f024a35d222ac05b00c201746ce864b1bda031c6dc818901d6049c08d912f0d0a035c1ea81c302ce05bc22a8d7487ab13c41ea445580b601840548017012a09ac6ee80d700b6018402e8d9d031203ac093811b225e1a14338916700be373c05b802100e20a540f186b115a6115419181c302ba05a46d6408382de020a0a2c07103c60ffa041c0c90105031e030805b1902384c02e8d9d01d61b3c61e805b00c201746ce836b1bf6065402f8dcf06de3794147830f018e036422b80a3028a01b46d681791ae9115e02d8061180e071422a843108ae38443ed87850c511b3e02d806100ba36740758c811c26031c0e784f71c2a314436787c518f6320c6f28e170ad2158c2b587b30f6e1efc121850f18360f2a641c05b00c201746ce8197086a017c6e780b9016e0a3c06c80a3061e0d6c6fd40c780be018402d8dcf00ba367405b80a9018e074c70a836f06d6065c6f28dfb051e036418784350d9e028a640c05b00c201746ce812b0dd1314602d8061180e07142538c7b18a218a263fc61718fb17941e14c7b80c2016c63d8e0707c2385a63dc05b079a0f5c7074531825a14c4032408584e6021263cc57b17c53106030905e8c97310402d83d907ae363a230c64b08c13106030805b188131de2c78347218d1bf663b83d90df931de02d806118aa37b263ac06100b607143144c73817602e401290fd22160012638c3e31a6d31be030805b081e31bc1ec8c5e98df018402d90ab1c3d31a60f1834c98cb0a543564c63852a458a62fc061189531760ca8c7e877b15fc3144011851e077c1398011010a0ef432d90c9027d316e1a98dfa98af009400b85fb0bf20ed262ac3ed206d314e1f6905e98a3009400b83b50b020ec2626c5cd05f9312e1f583ed20dd31066c483ed1e01155628783ca837f06fc1a645518aaa178c2a84c3d816e30d605481da984330847a4816d1cd130860b781691cb90f5661083ed07d60f543768061096241ba619c6010c6530863768c21093e1f12610c06107aa016c6108e1298571614049842c98431bb42584c0d83be30321eac6ed07a9306e01280170afa15ec1d943d580b60f5c1ec83d50962387a3c2c0bb004a1e123d7c7af1afe35940b58d7c8f5f1ebc6b4816d1b491ebe0b781691acd14960fe85248f0b15f41e446fd80c2016c6f683d71be91bb63c286e90dda04b4620849109ea1eba376c0b70dda02a437481db0dfa02ec05b805d09d23c623c2c6ed0dd21e143d78c2b18791bd6030805d00b6368c1eb8d9c8de3018402d8dbf07ae36e2376c31f184242dc3048c2b0de2306c02f8c331fa91b8637686f508b215f43704c21863e42dc3048c2b183630d46104c4987b20f5c7104c478b0618a2622c10d090931066208c2b00c2016c70e83d920d91bd6376845f0de9310637484a10f5d30f605b80a900b606f40ed8dbc986f18142c78632986b1edc619c53b208130ae05d80b709d130a60938d96984b309409681331d51309676281291e21308e6f98f3102523bca610c05f00ba016c6e98f2302523b7a60dc0612069305e1a390b48dfb1ebc0de87848da71bf43694c1380c2017c608c50f0aa53036147834c981303f40be429d853a04fa602c04301b60772600c0bf015e076a5ffc0af015a16ba263c4c721852fee25d814c97ef01540cb8696906b03740bc80948e6b0e442fa46e587e215ca36cc6d90dca202c08689028dcb042408888708db320d4462810b13dd1b4e36986e502221b6237ec7350dfa043438447358216042439a4bf380ba44fa5f7c6230c512fae1ce8be98a0a147a5f3c39b0ad2147a5f2cb0f0b9e15ca23dc5cf08f6148a5f1c50f06792e7e2ae8b138a06147a587c4d7097d2c362c2809305092c1e1a3836495a3012c04e4acf959e1d5210dc0750b06086c1434acf80ea0b2c566c20f05012b1610782c4957b127c30847bd9ff23a54137900e8eab1dac3aa87bd0e3d14ae03c80750056006429584268f7b1b741a487bd016602c41ae8ff495732ab43fc4aaf8afa10a2556c2e715530d243ac4aa784e639f2550c07900ee0da2548c417082a392a524c609216d290e2bd8628938f0b5c2e34731892a184236ec31f0f921b744e387310e3d28de08682fc946b15f44d447318596238403a82850502160c0fb8731063233e43a4473183ee0c6451a860319f21cc251ac60f0aca1ed24e3c6dd063e1f2403a874b0e32) (ReplayFast.packedGroup 6 0x3212647c4fb17de177c1488c8b0152074a646c07b0c8d322e16186a919130aac2e24c87858600cc0488284990b0b0c1418285012208140194c8385a2171a354c2c30d52030a3f3c4490fcd222e0dc81b51115320683f83c298f717ec5f746d38da623b263ac0bf06b531ce25883c298e30ea41834c6f83a613ea62fc4e50aa13176310861c98af073c34f4c55892a2e32629c33f0625314617082fe910f221c625c601093a184205dc025017531261578366988313445ce4c33827a190260dc4d1174d2fee2e982fa97cb181c1a3863497a3180424c8610817702ec64d4b178c8204f40c04579872630aa032c0650af127ae1c88b16932f27ac4cb89f2973f12545c84b778c461b3258bc3830679289e22485aa8e631cc45d34a218a1e200a4dfc1b902ed1c461658710932f27d428089ec92bf17dc5f7485b8956187a401c6090a991ffe2c6859516ed1fd626b8b548fd716342ca8a208fcf0b3c2e147db88ca2c3a3eac49313f51f162248457859e1712207c457081d1f06088810d10051efe26b81b909e91eee22485c28f6f02f40ed47b38b1a30ca3d5c11112bd1ea631086288f3f2e345ce879f12211e8e5ae8b91174e24543cfc495022212023cec58f218d1e160cd80c28e730eac216472782220c02192c21306491c7624a87c48e23084c14446d3836e216a33ec6d30cf91bd62b38bea8d9f06f43ff46cd8bf218a2364c1b9162d1a9616785c68d3b1cf438886570f4d19f676784f11e0513ce24085d305f913be24884ef09e61b2423e8ed08ce7125424b883c8cab289c4df465387362e7a042c03f0109051602b81448a0316345f244cb83262fea21dc57d0b8d0a5e14b843a8287069c0a14083807a020a262c5590d39123e0d6848e883b0c6433e440985d60a420e1c1a7083901262bf857d009202bc04d80990e56007c1e340498afe15f40f483c90e56007c04e4001800201b4039804900e23a12024c7390d9a1eec33984130e3a0124280415383d20f2423780a187060c1a024c739000219cc209806d00e2012405783c907060e2474083cd1d050126000806d00e2012422484451d0601b403880a080930004038806d00de1ce43398413009239543c287bb00d607a40a980c3058e1e7a024c739000201b403886730826012400f81c307910126000806d00e21ce4366871d0ce6104c02481c38892111474180a187b235b473e809f84921712024c06d00e201bc72a857b03d20f242658031070608847408e6f1d0e147471783070db1000639c86cd0d4a1eec339841300921c9c280800101ba13ec3dd807300e215ec8058f7f09e219543ea40658b9e1312000c7bb0e4e19cc20980990086026c0b3809f00020284037807300e2402c7af8ddf1dca05e47bf813300ca194c20484f10385012639c86cd0d4a1eec3398413009202bc1e48031003e0e0c1c78727060e140439c8673082602742bd82210de901263dd867308261c743ba809b0132012436786f50a011cae0ab86fd86f217cc19d46f58ce601bc038857b0dfa1bd47a78fa902f213ec7b784f10faa0e7c3d446f58dea0e643d546f583fa1bd237ec07300da106a367c01f0d020f1a352c6cd0e7201b403886a50fea1bf42bd86cf0fcd1a9639c86cd0e561e74039807100da3a14339872708261e7c06f86a50eea010c80183e31bbd1e7e03880730b8a16242bb479d8e7219cc209806f00e2111c1e481e907060e242648f5b079a3d72395c6730e4e104c280c72b0b0e01cc036807104ee106c2bc81f70726140419347278b0615fc32a87ea8e3b15fc3e046fd8fea15fc39346f5873e1c72366c6cd0f751bc61cf841a8dc3073c27d468582ae0f52339c07300e21a142bd85810f3e19cc3d146858d0a1e742be87eb0fce1b3603980710ce51a1637086cd0b0a1a12370c07100da1b3e0fe82768d9b195439346858caa1e7a338c609217d192e2f885528b4f0e7c35d45a5900e126440945318ace15842b58bd0898f0f6422a445788ae42aa207c457081e387a22bc3d91895107607f84c68817265c1cf897687ab11bc1bc436f8bea0e1c14ec5170065089619d835c8287111c26484e6823707ac11a41178b4a03042d3409580960252067c2e10ba900e629e829c8023004437a83d900710046325811b002231ea02fc46508fd005e1bc8c9a8023192c00881270dd10046008803907ae0f6462b86fd00b608946398017019e35e200bc6fd00720f5c1ec8c5700b6009400b83b31af231cc0548017188e0262028c68f027d004601c83d918de192c07586fd007a045c00886f109ee033403683d708660f6402f805b00a2375470d8de118920dec14a8145032e466a008cc57004a005c011822518e630f41b786290dc20f541d984130b0a050c06683d707b2017c02d80511baa379c0088dc887ab03341eb83d900be016c02885291baa386c6f38dc9082e0042112c3d90de1045e08b8025017643f462b8628822f02ec012841d079100460ef828f010a004432d81170449052e0c480d50d61046e09486e8818f062402ec0eb023500e6063806118aa00e462f80c68073192c063805d0071033e211862880bb0f5402e81290d9a033c1b58c3d09ee0fb4094806100be01447f3901920e20a3c069814b032e102a067c05d00c2017c1f68fe72032413c14780d318b90176030805d019d10f615a836687ab)) (q (ReplayFast.packedGroup 6 0xe6420d48db827a1bf2087c72b020a15fc1f883230af615f44518939021e24ba458c9e30816286a3d5c1f70d0d19de45889251176236a206c111081a04443a7894c84b71a1c46a4105820a096c49e8900880f08f485b427b8b121712082c7ab00f204141928407002219a40b385c704f619dc2164669866e0f2c1d5866890670bec2e882df0ae6162414885c5067e42ea3dfc60115791eae12d86230f56134427c849107e220cc33287bf16e51eae31184d10f5525ee4bc867d12f525be16b83708f571a9412d89e916ba1eac4b9896f16e607f44d283e50d7525be300860f093e23ee2b48b6a91a731242e247ab8f5620ce3328b7c8f571eac3328b7303fa26941f086ba8f5719944bf47a7a29a171a3a0c5f10675096e5bb825a8cef0eac33b425b84b6188c60d825b11ae188c620440585ae10ea12dc25b080a19d632c84f8880b1cac3328495121d096e08286a5080a19d4088825b0e821e9c0fe895f18a22a5a3d3c62309a226aa3a0c62309a22f52384c1fd0e4d19d6082840507e219d43df811107e21d3c54682590c8e2a2a33ac105080a044433a869d86020bf42e985cd090614743074675820a10140b9c11102e61eac5c644059402235c1f88675080a01e43a089bd13a6181c5f785dd0bbe0de40ac82c90b82162435386348ceb1efc4de870917c919860dc81b5106509d653288bb16e1096e08887a702e719d433041058e5604140b988bd120e07b41f88259120a096c48189eb0792112413a425b87e2241c12c890503da43d42c48551044619fc473873f11a905ce12d86a5020a05cc4be8b2100fe27cc5b881fd12de09e20b9c25b020a1a941f881ed0d3a234c47d817321e923ee31184d116e5234e1f882590f7e07b45b98b6f15ca130c1e48391100623ec530469d8d3a18044698911922201fc20d896b8c220f943074911963a07f447fc2fb05c22932469c25912f225ec87a85890aa21e0c33f895a8f07088c4a3873f85c242b239ad0f504f2162415785c48d3b27644f783118a0a2f9a082c72b020a0c4448a44ef892208b2188c25b0d4a1cac082869d07e21cfc34e83f10e6a1e0c188840b124e09643388922862323e427788d30a0a07f423d82e106211e0e0f683f10f06102c476892704b2130c49183c90c120e442a688d911f716245f2478383da0fc447f88f9098643d412c83c90b1223ec1c888028e6b0fc439a473f8e561e0c39f48bb83fa1a1a3c1c783081624423c1c8f903fa1034332847d0d751cfe39587358f7e22ba34ec1ed07e2228c464869d13d60f24224827504b2231a34ec3f10d3a2322378c5e7217d1a7645d88c508170e7c321841b04e2169a082c25b0d4a0414205811107e2261c34e807f0de22e6234ec91b168d15de1c7873488170fc412d88c0820b096c08242758aaa154411b85c4820b0414352827508160444277807f0aee195a277c3f104b2103421bcb4b0c8e2d12205c11107e21efc4d082590c8e267213ac27502221034300839500fe195c0bb813d03620de427d846318aa12021cac395081510360fe8300881704443d5830103fa2cf213ac60104ea0e5633a861084eb09d43d5896a84eb04443d582fd08161e0a082c10504b727ac27742598a1216542b94105820a188c1f887bf09a2287a087c40d0c8504160f686a506460fc413a8bef0dfa177c09e8291067e04142ed85d7081a043a0b9c5890cfd043e34e90f50b121532082c07113c224e439f860104b2096c03f863702e605d420d8635031a035c0878105072a10dc322440d873e43d414c841b0b4e01fc03e81e1081a1ab246bc3f10f7f1c2487a4577827a235a13ac6430aee278449c858900fe1efc13a496f855e171a49ec15717de17741bc491b92de295c0fe8c5084ef01fc13b48d786f20e3c27748c1927a28744f2839f00fe106a3f3c93d13ca01fc0b947bf855e17023d3cb9f0cc11e8e088879f85fa1e0e2e984828e1316242df469d93c2278c33ec59521e9191e116849109e513be1e484c3889216fa1c4c1f705f50c9623b815b06f10b461a38a8c8587125433241ed871211141e441d983da076416880bf19360e441c1832483db076405d807903da13ec5f787830bbe0a443f38c8a83db188c26881d903da0fc41618b5709861a741a38a5a89872b8c33e84d7067e0ce409e84c285870b443c181d9017e326c1c1842d00f6188c26883f10586191c2778709034a0cec16f8b8108ca1e7c28285d50c02181c544478383361cc60cf833889df188c26884ef0fb61c765c5908114d51c2619c813d0e12195c487470989de195c32088d72102246a323c1d90c4613443d185cb08ca1cc45d742c383b20b4405f8c9b0706188c26881ed07e2191c0cf89fb09de273416187db0d5342044dc4647817e326c1c181ed07e20ce409e842d00f627ec32088c10c8e273a168c2d10676177c5f742d183b20b440af469d96c21fd485e467d95c62bac26b90bc85a300bc3e28c9a858723343df8a0e83db188c1688283050a1eec2288c9b0bbe00bc19d8291034a057a0ecc6fd02b2056c09e8405080e01e46418c8f03b207b43d38c8483db07b43c18709191a19f20f6c07905861aa4643828303da322414841d980f2101437e81591906323c09e862309a2324433e807b03b21a7233ec2cf0509076638e81d9095a19f2648c079080a1bf40ac815b080e) (ReplayFast.packedGroup 6 0x191e05f86468d6301242fd83f108de1a145f7857f0afa1ac437e88cd13ce0c4449f46fd8d62012423785fb17de15ec2bf86850dfa22d441989268dfb1ac402486fd0bf62fbc2bf898a8dfb012435886fd08de0de42fd8bef0afa15ec2bf813d13422d2c03f889702eb04240ba48338a0a203e0fe81fb83f6148a402cb45062226723e2cc4d0c211e0e0fe868711b91bf60fe846f03f61aea358c0490cb311bc32c83c28c8f02bc637431180fe106c0fdc393060d05ce24883c2820b01341834049820a05cc0fd857d12be01220ecc64712f90126024831116e207644f98b7d12fa07f430082fb0ba225ac29141d983b207ee08283c703f609d62bd89ea83f7012418881fb12fa09d44f9464783fa1a1c532436d8c460332188c36d0afa257c188436d820a0db432346ad863e0b5c12646758af616fa323c10503d2030418880bf06b6112402482910bce191c27d81b111a62b82323c4ab0c2d102e12c89f086230c442028311020a0db60f4844912490c4608281730092102c1b68aeb0c8e0c4456b436d88160414024836d0c8e2d241f881e9078e030405f8449072243d42ca87c516f10f3e1ad829086db0414024836d08160f3c323c57d11ad0f3e2828b4907e207a42248259079e2f9c58f440b8816012433a8b72881701240828b6108160fc432388fb06ad191e26b8667217a04f4234c33f0671102e5b18665094621ba1e7c5bf106615442bf81fd0f050db602489e883b315fc0ec42f9a10207f44a642998afa16fa0fdc1050cad05ce2bd8172819b15f42684049820a0be42bf8001009215ec2be81e9078e02fc2178449006200bc00f8383044204840fd8a0117320e7406681fd130d033676c8fa51f7a39d47908fbf020e043414c80cd032e1ac20fdc10505f2221c20584690afa0f1c00f802f03d20e442248b49100613ec2bf80c1006215ec1108383017e01241f8836d03f6060409e83cf0c8209645da44698afa07a41e38b490722112440183f10afa15fc2bd880488170be4082857d110e15fc1e38031003e15ec110838300922d241f8840b08d213e424886fd0d5a203c32346ad962e1ab237ec66517a911a633a8a2288171bf408282f90afe01242bd857d110e07a427d80c1078e00c400f8221070600bc22480bf16920fc4457836d079f0c8c0fd8167030204f4234840b079e0434320886288d3190423448af820a0be4024857b0afa221c0f484fb09f2124406083c7005e112405f83f106da07ec0c0813d0c8219945dc46fd87e2041417c857f0afa07a422483c70182221c024857b09f600bc05f86fd06db1b840af833906da171237ec02f03f62c5c37e48a7873e017a443c10505f215f41e381e90892030401780bf015e012449281fb03b6060a329c9dd0ca6282a402c259116224ea3edc505019e252a234c46912d11f161ad82910bce153217cc95f05f11ab633a8bc085f3041417c86ad0f8a119433a8a2309f212444a9889e8f8b221c5e046ad85f204141f886ad0fb62e42356cbc105862eba17cc95f0d5a0be408284fb0986326c0cc801f17de20d439ac5df067518ae02683b485f304140b982f8897f096450944798b2a119e3028632881b0e641cac49300bd0be6356810507e2103423c846505f2119c28290f5097e1904315813d072a175217cc4650c021cd4282869d05f2199239acc550cc91c8e23d85d488f30fc423c899508ce07f43438a8288f3180439185050d3a199423c82f98baa11f417c86ba8e470b0c5d5440d8e4610343ed8a18881b119430087db142214142ea82df08191c8e50382c3141d1bf650489dd081624d2356c10503b2195e3e281e883b307641678b0c8c8f261c1e7c1fd1db63b6417f85d3079e1202266c13d0671119e5e387db177110de2eb85db0a991036619833a872b0b7c19d425b8bce17c42a641fb82be043a0b9c9eb0986326a087c35b0671041608781050afa15fc395817303f62c84483897d00fe1bf409e880f02e907ee0b981050e56043c0fd857b120615fc45481fd04b507ee0fd8173020a1cac087857b07e20e5421b81fd081a07f42be88fe886f15f40f6857b0afe0fc44bf90f512f6162440185510be2088c4a3829105c2181c6294395886e29820fdc173021e04142be857b03f60e52206c07f0e6907ee1f881fa872b15fc2bd857d072a07b41f890f512f616242a88783124a256a1cac3f112f207ee300891082e704142bf857d0e56043c49889d9117a01fc2bd89ef0afa27641f8839b0835043e08283f10e56043c48a857d0af615fc5cc840d1181043e1f8817303f6102c082857b0e560e5408788d9086f0b8436c82fc872b07ec087817300fe236c32b41fb82e6043c082872b03f615ec2be88f903fa0c04086880483f7043c0b981050afa15ec384811107e2096421b8601072905ce087817303f6119c19183f108d30e7c87a86430b32169c20d81ff0d5a0334266446782e607ec0878111073e1e7a0fdc1050afe15f4395810f114e04443a7894482e704142bf872b021e07ec2bd88af022205cc32389a083f700042bf83f1118a2404455839f0afe0c8c1f88111083601f41cf90f50c8616642ca87230b4e120c0fd86ad08ce11a44cf49018afa15fc33e896c918b15ec2bf82591339043e082857d0e5615ec1f8810f118a102c480492585ae1712480c57d13b523164f088c500fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bc419d44698fbe20145c883890fc61cac26a88250b1a11a431c482589aa2c1460b8a868fc720942c688390ae61f8a412c38917251ce61f9825887131d042bd833b07960b7c1c440b7816e02e408743ab8b0220941d589a90e7120160ab813d01521f7c5c88b57170211948438b288fc7201457d47d78ca60ad43f1850f0fae27923f1c58108520f2c03d81f704f11f7e13a86230b021342104c209125d15b605784e884eb1ac400a82750e5613542b687df02ae2e9c3f1888d08ba29623f1ca9908d242d23efcbcb179a223454447b38b1a18ca2b6c0150e56135435882750fbe055c054856d092a19f633e84f48adb1ecc22e90830ad91ece59087b316451f7e00a86b104ea2e4c39584d50f662e4213ac1570e560cec2f9834b04ea1aa622383c88d1b0ad4346456da102299a286c82313b1142e11885528327194c59a41758af615520a3c57b066d041e0de8366802b1ac400a80a9137a041c4f389f7087e283a083c0150d6202a44de81070d5210fc84089b2820f005405489bd210226d200ac6b1015205d400a82c3020e116459d41078f6210345a88a5909b6181c26b82e1065615b43194015815205d40b38323143e2a245a187e30fbe274c5d98bcb143a0b841cc8607211617541f9841b139e064c286850b007a041c0a386790029287e24c908114a610fc53c417582ea1efe50f87bf16d1287e3df8b7d10462c920bacb6d14be180c0ba8610943b2d0c4e98bb3210e2f2a50dc17d0302037404c4a1388ca421a508c01d00620ec2504c047049d1ec623287b093d70cf44f2c5130a2224ba075c3a301d51ce63a08581067a0f2c1d18b4f125d03ae60980eb0795023e2c0808f0e71278e2498a888cb319645bd49d3976611945b649cf89062db24dec9bd1432124c4fb49bd893e12644f6499f8932297a4cac9950926127c5b0499596ae12645ca497b80ee02c4059810e84130824334491380ee0cea075c209125d02ee05d8424815302a41d383a5075a25ec07582eb060a255c184831b041a0cec489892f02a230d2075c62312f621a4075896a92f725ec4bec2eb042e0c224bdc0eb12f62814075896d92da18424bdc95f140925b630189b692a7111c274493d8aa6153411985aa8153254c18a896d05d60c14183895706120c6c2388473043e423c0548c3d127925b64a980eb0c4621a44b5c9fb08be280a4b4c4d713f1257e4fd895b894620c24a9c4b10619253648082a1128b067c0be493d8132060a49dc077067124e605380b103b623ba497c9110066246e0aa833a922b129443e491392ae060c0be877502aa02a4019491185e20bcc01948fb91f61842480c17d030203740ed48fb8c0629b246dc5f9148503ae075846f0d0a055c464c34b088e199c274488d8b1a181c319488787060f22411c3f309b514061f98500828708e485b40eb828603ac4438823111a11641d38b26911b135c26d83f3099a0e9c5984887828603ac22c83a7165d194e2ca86a7218d050e0a180eb1046194c5c4845d164d050e07581431046135c857888709b60fcc59884cd8b1a18cc31c85cb067e1334260488788be2e92437c623148521a62bd84d081d703ac5c048638bca121c30b40eb90d20e9c5c883571046218c1d38b4101d62f341f982590ce22f22434cb911046194c5c98863965215ce2c683f30b9215cc19f85cf067204f4843483995ba2f9452948258e820cf2411c57b16ed20165f28a788fbb154c2a784e7889a427a1abc66502eb0fa41ab414382ea111c0a184e70ccf06b419c44db89ae199c587813d0b9611a431b431586da17bc46d41758d0a05d2075c7dd17622c1454382e10c0e0d1c18a8be509b60d8c17e836501d60acc2cc814a900716041d38be28b9316342b985c90c691f9e0fe868714e51ac62fc858117dd1ab628783268d1b0d9c33ec1b102f919665b2865916e919de311803305e20dba33ac2730601196626b8c368ca70c1c2c0868c898715ac2b48bd2871f26445db88bb14fd0db61d383118b020cf20bac8870b0231ea0b8c8bb152d028645d8a848093218c437804901420e3c26140a1809211bc1bc813d0d0a02842fd862307e2130c1b683c709a215ec0b88839119228540db87e682e319dc0ba846f0cb20c443298825036e05c232ccb4710d2042448d4175967e26640ba888c86db0db4261465382122092261c0490142218c23785fb17de15fc34283f10cb22d44494831113550f1e2bf8bee872316bc2e240a180921ac4050838f894e13e2050c0a100921ac441981e9078e007c01884490cea130c2bf822101820e445a48803046a1ab40f480c1078e0e3c05f83f106b60ce409e88050cfa12fc33386528cfb1414411867d03f6199c0fe898e904719f45c7480591f609643338bb4880f135c5c140a180921ac423780a110c607b41e48449100a18242a884070b892016024846f10c602841e484490cea130c2bf83f1100905d603f8174900b11bc3428805104619f44ff48238d0a208c33e89129047208c87a82e10b2a29c2411c50508de43d417e81fb0b2a04240fe8822900b0964402892291ff07f435d48fb84b22f0a46dc3a7060d236626b847891a7135c60b48c591762a22460c4d7172922c60ee8254915f179c15046b18d62218c4374887878e0e0c1c7830690df0f1c1c1838f060e0122431c049106717ec37ec57d17dd) (ReplayFast.packedGroup 6 0x281232cc5f3081902de32c80230f6602dc175833b027a1ec45c547d785d60c223eac0150bff008c5ce45a78bfe169a2ddc9a50b7609b41d547d1842a0c223dfc8d708491ece0118b608f5742044dd4741a0fa07f439ed081129111f635d847d06011cc60fe898a8e3b04f40be46f1940a1bb653b88bb13151a564f4869503fa25ca34ac68714b519f624e887c8cb3008c5ca450d894621b224bc5870c510f262b389a480470f240118479802a2e3213cc27921e90f26011898300460f244fd840783fa1a1c53640a98922185a011c01500462e6400a8023015214342038b830c46208c319858d165603345cd4023804602a423c87e7130d11e63118107092e208c23c80cd12ce194e45d8a4e88f3262445d8a74820f260445d8a6a8153041c0ab840d0bca17cc15080a9216d02ee0fe84c48047041c3118023017625a432980cd1402196423c86711415196641189da8ca713643198a010b1a280a320c157067518e626a863685e7068c09182f30675008e011810689df181c31a4107820e13bc32986410c72194e56c882315e913be083865909de116456d464189ae305c4118a728c73135c60b8a4e8bff07dc18445cb837a2c1a277c4ef182e29aa277c4bf037a2c1c53544cd89ae0a4419d833f027a18dc2e584c0892f135c2664493892e1662234c10d060109e61f882b504f201ec35d8393084d041e32c810712ba13bc60b8948820f11a409e86590c46033424981070ae6305c53a457389ae2e22083c573182e041c26085cb0c6616345394107856a041c43d4573856a041c25f44938c46033457b849315da130457a85cb0f6514363038a6e89df135c4c044d98c0e26da25fc4d710f5124e26b8aec88d32404398817c881b055c464866c87930bac34a43ab8a0a15d21cac3f321e909d60fe82fa841b0e7402f41f9821a1d3a0dfc1fd0b4d03ee08689da802b005405dc1570e56199c19d85f312a60d2a05bc1570d0502a60ab836b02f9023e07d812280470bac18d8304802b1ac4054808f16ae023c01180b7002a2f2c59f8499087d02de5e88bb2802b008c00a82eb011e0cec09e8a1317a22d0a047c0a900461efc011808f09261c72047c02304ea0052011c0b70152188c0df81f9011e160443489a901760e8c011820d142a27444f689370e7a281c50b83ab122204f432083f10fad08360df81f9011e16043118869135202ec1d18023016e02a4106845f13e908360df81f9011e16043118869135202ec1d18023072602dc1ca845f1419008e2c082eb08120cec0d28155041a19a401180b8841b083405c41f983f22ca405481f9037e11a458d8ad709ae10341e4886088d307e459381f9037e02dc13a89cb09ae305c4d9427585d609d419d43c9837a13d20fcc0b7015207e422c8b57097e2ebc1cc8469079112fe232839908fe11a624d887c881b128443640b985d6244c01980b908170d6c20443c985d6244c2fc862308fe118c184821f0022279432985f483f307e450a89ed140e0e641f9805f09de12fa0fcc9f90826103428689f2837f02dc05486b1037e07e44ef89ed140e0e643ea805e83f307e44ee89d90c7209d609e87b083f327e420689f307e6265c26c840a837f0c6c42d40b78d6202dc0ab81bf0e5502de05482f704ea11a405b8b5d170e07e430b85ff0cf902de35883c905ee09d43118869016d064e18f8662816f04f405482f704ea02dc0c984690dda1d042b987ab14b91bb650990bf0bce194e30486531709064e05482f704ea02dc23486b103262c8452b8b370c0e19f626b8637067e1ec409e88af0cf9064e35886f10ce2064c09e86ec8f571fd444646ed8dda163459384d70cfa17fc31946f18d6218e409e819309b315ec3048c790413155426c90b68327082437881928e83208c5b346ed967223645a646598fbe055c3f14599821a13ca26dc2e105fa21640868ae087931d0419d82df05f607dc19383899436012c0c041f989222d742328481021a220a05bc275016e055c39584d50dda0eac0dfc33b0be60d2c22380eb8792007c50d40b788d209d405483890b3202dc29a860901d607e40df858d09b6117456d44db97ca117452841bf9502264c3e88b0105c206fc34341f98cb204f433e40b78b320e2423480b70152136c3d586050b2a18d419f8339027a07e23d5cbbd14fa2bf43abc58d17c9136e26d84d707e611e456f8c1714a9082626d84d70f620fcc23c8b1e816f16641c484690152023c05b813d00ee02ec3ff83a302aa05442c082090be224441e587ab0ead08262c0808f05220d6c05c82088fff135c3d884790ffe298c5f28ae68177023c2c080bb13d5166613a862310d11366026850f07620e0411c855283f319645358aed17ca16545c241bf97ca305c8568b0703f216642cb84d9037d1a362f390b68cb3136c3d884d707e62b5c60b8a4c871311a413a80a9071219643048839027a1a3433ec4d70c2e124433e40eb84ea18242878581011e0cf44d480ea8cb30e2405488d30cb224bc402813d0d1b2efc57f868d1321201626b880491a702a405b813d11a502de05b83aa925f1ec459b845d177d234e32c87b108be2efa1c4c0a9071204f441cc8390f622e1a41ccb6515d2234c5324825856a16ea402c8050c0e305c89b8632900b2a5461b8a8e8fc717cc4a647df82ae19b4333890088d309d423488050c73)) (q (ReplayFast.packedGroup 6 0x2212054c02309220054054857d0dfa13fc27c85df0c820cec0bc84290332100c84c40a9815218042b4860e81731264252886c815302e4054817103b225944d68757129d07660b883c9084102a6011849103b231f405441d983b2008c14f897283b3008c2488c7f0172008c0ec846103b211f424d883083b309d40ec44618936220a05cc023092202e2205c15109d50a7e24d881c84eb09d45af40b9802a13fc175801503920cec0ab840b018213ac27c40238cca0a7c00a8023017211840e784ff002a129c5d3898b03fa1aec1cd8b3288c3005423c84a7174e129c4c585fb0dfa129c1e4c1fd07922ea205cc29f08f2005401180b908c111e6859801488c3129c502429f88c21d0414f4461853e02e44b643a982ae0d2a14fc023053e125405c84bd140a1cc42fd86fd06420f0c1868fb508e201341d9429f8c46008c2fd80b9092a12f424b801509be190448d841309da0ea419084fd08f213ac09080c1015e10bc227844706b60b74811900d1e5e3e2481d903f053e065406a805500e616dc23044fd802a13f41d4c3210751137e2f9830b18e20e84008897b12210ea600a82f31e5e07341868ef1075207746f88129110912f60118c7f092b008c00a84a701721bc2244c0ad01560d6a125c2a7049510865128275127d05c64d581711445106e0e484fa871f17cc1e14279860e08361c08266837f094c022824c81730bac1828319017105ce2ae8bdc8173008c0b98623002a17ec17583090676055c0a883051236244c18e8239017200942388307070e0e0430585510b42168c275865e82e7008c2fd86230c52161c17583090676054448d89130fa205cc01280b882e7081c28684cc821f073c083c3190cc5008e332802281d7133415e4023804603ac17582df140a2d8417d82fd03fa043441440eb871e005431184d10b0e09e420d862309a20e3c2c380eb020e043c1068b86821f0e3c31184d10b0e106c08380eb05d605ca083cb5d020e04f40be80150392043a083c0eb020e0bac0df441b85d628041c780eb05d612240b9c20d02e5043e08782c70b8a0aac19c40eb8be600540ab866d0696137c075438f88360bac0ec8495084208341c7449585d6280220dc01505d6122420d820d13f226041ce88fe89130bac34a4421802a106e31184d10bce17cc0ab866d0696108425e817e80cb26b40fe8a248047008c03284890c82106a244c02300ca2d8220dcb8b114e2cca032c0150c4613442c3806504f3073c0c940658676055c0328b8716ba229c59740658676055c09e806502e606fc45389670ca6276a0dfcb1912e627a40fe8bfb210d05ce5aa8981164e06fc4fc40658676055c09e8173041a2c64570897314b60fcc1cd834700ca0d8c137841a82e72d542d38b26804700540b98023039e190413c84fb08f213ac227857d0cfd11e60a8866684f32e9c01180151752163437084d5080e18ca011cba704f219045c5802316c215f423f83930f7d09e65b086411716008c5d4858d13162be413c847f0a3a16ea203c60714ed05ce2038173041a2d720b9c407041a188c0668b5f0b1a05cc4b944078c4603343208b87171209d44c042f9815e13aa13ac58d02e7159c2dd410796ca25d458d81fd07361aea05bc39d0aba2fa2050c46512e5008e2328b60802b008c23c80a1002a008c537908d10fd028600a85ff0047008c08382eb016e28540508998816f041c2f980b702e609d405b85050046041c2f9880f130509d608382eb00461eac20340b785f209d405b8023091212544bb894b131a180c23287da892b11f430842f9816e1414011810705d60b7c4dd89ed0c0612248c48a0684eb02dc47d8023820e17cc24a8173020e09d432c802305be0be417d40238cb209d401189ab092a041c2f981fa8cb309d408382eb00461994511449584ea041c17580b70cb212540ecc1d913e5196633280b6891319640834275891209d42038505020e17cc40786f90e791226203810705d6256c4b642758ce6101c08382df04ea122439e4673880e041c17580230ce61992203c0231316101c05b8505020e17cc4074407820e0bac3ef42c38bde11c43ee4107820e260c1618107080d0a7628a829c88fb07f423e46119176297a285c5170a150b0e30882c312be1ba2308c30506320b0c33e860106120cec0a8891b0c2212441e18471017119f616181070dd219f45ab46e98cca0b0a286d07f081b0e8418342c3820e008c50c8107004602dc18487e112261432083c40d0dd20b0c08384d70dda1be6251881c8ddb18040fe8637067e0a8417d813d0ba61302374c2c30e821032161c40d0dd20b0c4ad46e9881a0b0c4b646738ce627a2244c49512e5041e2448641020d1226161864113f107ee0fe82fb0ba207ea206c02305861bb43ef42c3891202dc161840c8173081c10a80b889130c2424489130046085410386e921021d4c28646e98922128c1e186e920fd122618283190612008c489850d0df21e540de84890521143610a820720fe31ca266c207042a00ca206c0b70a1a199217fc35b05560a9c2a840b78faa008c17f899b016e231450c42ff85fe008c4c542ff8f6602dc17f82df0be609d40118a2313821414303840d2312283a17fc7b3016e008c32082ff1782135c3d8813d05422a5c19f90b485ff141401187df03fa133454182e10c0e1c8c17f47df8046) (ReplayFast.packedGroup 6 0x2cc19585af0e3e1d142bd85c08e3f02cc05a85af005208d438f89128e8b02cc05a85af0fe21d6c3f7858d068e3812195c0b501662884195857b0b550c3e187871f0fdd0ca603b8ddd065236b238fc53b0fbd0cae28786090aa6050c2aa400f8f9224dc3b5879100f201dc1a2871f0eba0b9c30382bd1282091c11d8949216e003c3a38609100a097439d87451eb21424195494983ee33e24a0c0750ca91d7603a875d04ba39fc7f782731f46091c7fa471f92361c7a3b5c93b0ed524de49d892f0ece24bc3c7874d05ce246c554871a925f01d449d89a30ea9246e03a89a28dbb1b743dc42978fee0a5a48ac0b301621d541a9464b8bce192a402c07900ee17941a547f7814e00640ee47df816602d42d780b3005208d403c8dd10fee375c29b87ee861f1e440598029046a02d42d7830f0fbe1fdc29d875b06921dca3fbcdcb0ade375a3efcddb0ade3812187c0b3005208d403c8dfd1b3e3744402830f0eb50a5e1eb82968fa70d1c6f447b9927619343aa46dd80ee0ce436e468380ee1a0a396c72d0fee09743be461b9ada37041398dd8852f1ee414b87d30fbe186c05a80b109d50ca61948dfa8fbf02cc05880770be6089403b8dad1bba37ec15087de8fa701dc6d680790fa51f7e194877e852f182485b86090ce20c743ef853500ee36b46ee80b3016200640148dcf0aa6078c63185f10d1e459c48a8dc5044209ac19d829718b524566ee81e300ee36b403a8d75016602c41388c65052e0c8c62d47df9bba01d411e82391bca0a046e2826d0e3d1ee648a87b88fa70da43ef87d2922b02d405980290b5e08d4489ce190a72373a480cddd00f2384470c856f0ff228843f746698b0219a247fc031005e0bd23cac57f09a10b961a587950685040e172810305f923264648c14918b23144fb48fb81c20112457c3d907c622ba415c82b108a044440048d991c21d5246bc10b117d234e31385c6915f22bc6a548c987b2352a462c39f13cd17462e882fa915f35040268868914f077c446c28f027d220e023845290d317e42fd8452907f242c08688cc8c2318442df480990622024088886c8e470c644b746c1863e1932269c01d09a5084e10986738b060f2a308c44f0d81141e0d38672872f17e431484230b061dd206dc05300aa01646ce40438086036a196c61107060012101c34905ce0cb2009c5830e45001e1398013000e1a3c8b88401010a080c28383970a3d20e680f853b1f95208e2538616901f20147f490690a7a41d2402c8051fca14dc7f548058a7614e4835416d900a05b40b48e66900b396c0b78f468feb1fd471c47ff9d7205ac76447f59d9605ac75d47e79da638fc0b58ebe8fc705bc0b68f4c8fc300ac1d947df9c2a12ec70847db825a3aba0afc4b502bd0ae6137828d05711f5618d861e8fa3006c3e84795834e05720d5c1ab0d85047e3ca811f1b01014614a80508fa300bc1d947bf806200bc17a83868f7724040ce817c8f6703840ed4317862e06f40dc8808862f21640db88e8828b015402b831680a3051402847b18afe0a0a02ed12f00b91eae154811a87f7013411042bd863a085c34682bc835303840ea40878a7a14e481b400b86f610e402c8073031e06a48cd800b22ce45c41fd8ad30282021a3cac133025a3a9a3a9cfd3061e408a3a0c5f305410cbe171832e8e7b04a40938dbe8e630b8c2ea467585ce0d0418940c7824e031a042c0cb010903d614780f486cf19d41b3472384261552360c2a50d811be67788df102523cba366c4d721691a2605e80bf0b5510ae03a80790855186e03b807906950b1e16385a30b8918662bd89c68a8f1a241e540db81b6026208fc133024e3652012c57b0b8e15ec0128555048a090c08f86cc804b0094289c2450486047c46d4025858e0b6416b80250af60cdc1e583ad0a2608d419081dd04a1122e24884fe804b15ec012848a893f12bc27f40258af600942e3447d8a8e17d210cc1cf0305009616c847d0af6127c10c824504860ec401580250702186c24884ff0392186230dc4af0c3512a61a2883e88fb0ee424f81f704320914121847d07620e04254861ba07a40cc1ee8df0893f0b5c163857b0bf215541e585e90be2178c289861b046a011c24f447d937a1a1c23e449f8642094223ec49f08f91bc605687b6897b066c861421f843e12f2198c25d06611bb66128db31852360a374d17d035d1b8613683628d2b0e9423883068cff3fb45538fa08cfb3fdc806826f1d2519ee80e902b0c6240ba32ac6551fde39fc1398fa28ca701e43294673835a0a82336c347068a2502333c04d0679196617583048ca70e0c01946518ca23b3c6c5812d1d5919463208da102663c5a320c127025236ea308d0fd0009183e4608b8a893f127c4cf42f981560be2305c2ab0b5d053e0a7817d033a0402301c6070cf518061a283648bff1eec0f444bd85da0c12203c407097916ee1c082ec8b4f0d1417187588ae3127c48a44fd815a02ac1ac44df87ae0fb46f644bf879617c418442ed85da0bbc01943c98792240225ecaab0692292a24ac3450ca111f64f18a6888f30d145594361a04640341b08f8888c312fc43e4421953a0d2451f4407868e0d1451d44038c02101a1e4c1a102f902260448182853f26c41a489c284eb06b41ad41d9869e15c2054c023092211e4054419988c22d720b8cb610936))) (q (q (ReplayFast.packedGroup 6 0x2a8a09cc131026e04e4751442b885609c41368e48885739141378f1e86fb0df421588a9021a228a215c109021624c21bec81b0ffa044440a436b8832105471d4225844a0a1a19bc3370a7214ec6a7433799da14dc6714329809621a214bc8c907ae0fb4603421b86760694148417b901a241408688c682bb12a44204141868a0d1c518411d81fa0572089c5c701c6041e02381dc80fb0f641e68e0e804b007401883b480170474012807d00161a0c2b5877c804b044c03e802500160c8c08e821b0ad6041a08ec07d066e0daa089c07d02261a0c194800b0f6a159432287170dee0df421c81b506ca0d043af411380fa0cdc00587490aca1d0a083c07500ee05ec38b872d11bd01f601288ef00fa041c19b86db0016238c6258736820f0094341837d020e1c3405980b106a60a5c3bc410786fa1c1446f86830ece12740a0825d0f1d01f60128a350226047403e849d0d060504083878f0f0e1e043c489550ecd0506083871a80fb009451a8113023a1a0c03c8077093a128c03e89670e521c8436b842b0e3101f60a0807d0905050603b87990ed21b8c2458141036a3d0a03ec07500ee01fc03e861b0de61dec0da81411c9d01f603a86eb00fa06d4731461b80fe01e403a895507e61b7c0da8e6a89471c3c38187130e0e1c544aa86fa893b01d42bf88ce890701e403b87cd0ee21bbc3f4842b828206d41f98f4a823b28d419b80250239044e51a8337004a04742bd8a35043610ac08987070e2a0fcc03c821b0df61c54341870304ba029c00c81dd07da377a089c68300f201dc08989670e521c641f98141193e214a089c68300f201d4241848b00fe044c3bd83f3187e214a089c14104ba044c429448b8ed209743d044838d0601dc24187690282324c429448380f201d403b807f1d0a39541f981410ef510ae34180750e1e1e64390807f00fa30bc429411d8e761bfc399874707e6047219bc61b004a002c19b88e309060474245849d0afa10ac2b486ee8917120c084800b0c360cdc012811d0f8a238c012800b146a1274251848b0f961f641f9879a893b1bac37183f30de5047603c807500ee04743688f4b02de397a241c02511de1c3219bc2f7066e009403a807702f61b9c0058679093a0bf4170869d0ea10cde012861b05ee01d403b817b0dce15ec17e85d305c20c040fb83370726120c3a846798016009433c46d180f201d403b811d1d7919e617b807500ee05ec37387c4893b1bbc24e87ac88570e9c215464591de0096012861b8f8615ac005436b801615ac3a44225803200a411240258162029c30d80250c8a029c00c802911c2088416b88d912760dac45840258bf215ec01288e117de1d52012c0b1014e074c51a864500161834012464586fa02c4053861b92ae074a21cc00b0f1215943c9432980161dc42b2877c84c31a0c3aa4225859e0882035c27104de3b5a005c00b016a00ac84f400b8652089434180b3016200a411a837d06a6002c3bf87670ee60c7414b8838801708941be83290016018c130879700d61e2a1bec683159d098619482250016018c1af837d0f9201ae05980b10d060d4c0148235016a01e403b831d04a210e41078261216e201427585af101e01ac7ef84bb00fa1c821bec0b301620894341835f06a60ca401482350016018c3f9875b063a0d04128837d041e1c9412e87ee865308941948455863a292221cc29706921d321bec3dd1ff50cae11e82808653089434180750652083c10d82810fda0b3c2b387fa86531d943bf8ab90e5d0c3e0948eea844b002c11287c8852f0d141a3874a84c33d9c29d8f54844b255c112425f87ba1152112c2250162029c0e9825e844b02cc0588077217e1b742f3822484bf02d405980b1014e097c5f9807500ee09840ba86d484c304a409983dd1e29097e03a807702ea1bfc3a7870082eb0f740a440f18b0226a203ec76d04ba1f3a035c06b0a7214dc7e3406ba01214ec7e4400b852e02d4059800b00fa01ac122823f02ea0982035c50f0426097c18780b3014e0b740788175046e01aa187c50f016a02cc0588077127608942f382d71279097e287825f04261d52130c5ab0aa1097e28780b301620d4c10980f18166029c16e817504860cac3b287d30f2d01f612f80f1122a0a5c005807d016a02cc2d7871f061e2402078c2970bf2029c059825f001603c443782dc81e30a5c005825f00fa01dc3aa80f10675097e14b8583001601f405980b100ea01dc3888213059e17c419d83530e3e1d143c5407d80ea01dc03e85830e22084c12485f10bc60cec130407d848a092405980a700fa0b742bd83cb0be2178c12f8261a16e02cc0588353005208d43b287970efe1fcc1a0883884bf02cc058807706b60a8203ec0770f720b5c3aa833f06761a343f9879d0ff5002e05980b100ee002c19f807d04be08942f390bf0ff21dbc3f9425f816602c41ad414998421fd2078c71f0bce42fc3f9407d80160a5c2fc80b5016602c403b850f1236245411285e710de24f2035c0b3016201dc3258224801f186c0078d6b04da35ba007c26f04e2370a005c29700f201d40358077125e003c3ae86d10eca1fe43cb893b0f221dfc19483411b52376c6b88dfd1bc6366412f825d04c2032c21c837b031e03c4005837d0c8a0fcc33c807d02911d7614b800f125e1d74195871f0f151d7614b800f016a) (ReplayFast.packedGroup 6 0x44329421f8022087a0ecc01103b11c6e0088c8085db004417647198022244233bc0110ced0dbe008836e8c7f004431f465d802219722adc0110ab50b2600882c88e2f004484740c38022030a019c01100651c561de80228e271764054456383fa158a388c5f721111c3e18c8ac48e1b17f484447078b0a024c1434705a0ce418425d8f6a8e072b4418340eb802203aa25ec4bd03050c2e1d0830a882f105c6b94701871e0c1237fc38f06111bee41184a718f90fd625a83f48dc3416c7f1853b20a10d061a086e120b1061e04981868df31d4c79746f7860e17cc182426988de09a2263c10320b501f6263807d1c2d03fe07f8a1a8de7416c829856f1ffd03b607691508ddf159c56a44c389862f542b38bde8dd701dc3c246e793de0e644f0435984da39c213bc25d04ed035e06c80d71f0102c6058868306b105ae7c18e8f02d63d8a371d07f060d13ae54884eb08323932220c4ff034213e2187c5b30b6e379a08ec30f1bd103460d283350239014e06880530526110486a46df80920b4a36ec1fd19f1021e82180871fad15c60ae8811022220ea035c06b004115664d389ad0ab2268206fc5c70852037c36844cd8be611c423984cd061112862b8888509422e520d3c1a7088e431401790fc8db7179c2f8854e8da310a404a84248d9302bc05f81d28d8f0214899915c82d31f8c73681691cc1006600c87e08d7f0b3c1dc412f825e35ea1bfc6bf06fd0846102821100651afe1a286be83e707cc17a813e8d7f0d2446846af924e159c495469d8d3a20fc085810913ed1a7643c8813022220f234bc347068a26ba09bc137114110467f084111ffd1a3e1718a368d1b3b4c39e8f1a8cf316e42d98f848a332c2428c8ac88cdb223c42e81b9102119a65e686c9125519260b486008c830d141974353817e030405a891106a514660de860080fb0f5c03e42b981960ae2054c5190151008e28c8022818b1614062448d8afa10920b8c01b091904ae0958640817302e40b840278702009a20fc22b08510aee0258383083e0eca040c0cb05760202322c57f0c39186e2ec80148c230b540e583768aab18242aa8239182100de0d080368c17113c2d541438c12143c2aa81430fb917662c28bee8b7717e46234565894e1a4a200c3a718f10ffe0f1829084030ebc1da804b0851040e0818bdd0b2a2f7a081c58d0b1e2f6a003c1df00ae09cc01f806d0d1e001c8b8840107fe04640818200899718442e3442b899610ac72341db81ca076a1c6c8ff0719078e153823480a3078c02845638ba214822a1c2c906e9150616a83768a6316f4314450d82120434473406180c216ea20bc4171c1113ae5488f3a899701ec2158f1d04e63c92254c07b04de19fa251c38d213d11f605685d888ef00b40188a110cd20ed20bdc17b08ee042c088883688ef21cc08489f08137037404d44458c160a4221ac57f18b910ce3468304870f0bbc091434d871a099a15fc5fd216e0c0c2fa4295892a29020b9c53102e615a42b18bce82e714c45eb85190a6205ca145c57f1905063e0da8364830f1614144415d82ba042c08688ca82bb242408489f4829b01e422386be80b301647478e7904da3a1a09bc92b02122892098c4d7172503de37c80f71d5204dc6cb40f7826204ac6c140e9852a186a062c62110a5028e286803280df0aac363405581aa015202dc15d068e0d24427405980b23fcc1388fb280b309cc1378faa804338fc01083ed1ac901561499152804319b407b80210cf2128c71f805507ae38e202ac0c51c52062471f86af0aca38cc1a682471c82016c715402787160c1a010c1870866389402a8059183e307405184450aca11f471685491c8238fc2548e2700de063c34e86970c92008471a83871c620d1c15f40218866389402a8565183a307c222847d1c5a12a4713818f00b201bc34e919b223208cc074802f00360084013867906ba0c8c488813f08ee053421a8b4909d60a2a254c0fd01fe04fa23ec4331c4a00bc23e81970a5a38f223ec059088a14d42b2869d0c3638ba07bc0f71c5911160178266814710cc712805901d211f4217844b088a38f471d819700e61a74051447d805e427a21ac44b088a38f425d8e3a886719e4361413f8a86152c2fa4059827e0164720829308650a2e71e84cb1c75016602c844d030f191471c4059827e0a2c01080270cf2030c717828d1c6210d402c8186886b0b642d4428f8a8211f209fc6d11c59016e0628e29089a04fc29a80a50702016a09fc28f01aa077c09f90f70db638f421a8bf700e612a236dce3f0a5a0e041f08e368cf319e46b286451c7202fc055909f0daf007c0ee469d81a6035c34e46d1852a38ba357c0d501a21a7671480c51ac90afe14982be8cf338fc05f83e71c6e0f742728e38886738c41c3c23d1c650afe2da82be81ef090471940c5844e016e71b83e11c7d016603885491c72016471f80c5015e02ac05680a7070e3594070805b1c5238c421985b9051a09b407b90d8870f152471c83dd1c7d061e71982391c55016e02d80e3018506161c386ae81ef06140c481871c4a03dc713466d9c620924719464587ae38fa30dc07118d10d3629c834d00e238ba1a6c28f069a078c7174565886212a61158e3a89470484712449d85ce1d62245c48b148e0d24552448b868e0d1451944838cda254221cca450692)) (q (ReplayFast.packedGroup 6 0x129c24882c5004e1a5411d864b02e6409430984068163196423c83050bce0a8c1828479016202dc1aa838701ee016c05c902288f302c415fc2c5060a17cc2f685e70be20afc257442188f21082327c4070206409a1dfc56b0ad22252058c0b10e010d861ab88848163027405b8355094e0c14177812306ae101c08e8884813b02dc0eb809d014e1a0c05880450f2201d403b86ed00b61ddc36a409d958a196404e8361016e0d5c30f899506aa101c8114361813a12aa185c3bf134a21d204ec659016e075c1aa864f0c3e0b1418282150be60b7c17782ed061619f404e812309420d82346c855109a0b9c33e464f8c9e0c1233ec35700b620a442a8759113d193e2f390b709610b7606082dc87d70fac6ff43618dda091411d83610df219f44a1417182e2048a2d2d02507ae407a2bac691174d144612e85950ae912964d68bdf15aa2ab454c442d8dfe0c3208ec11d1e5110764d085671359106e3778aca855718843128005065a10b20d7c623234206bc155914a87d70f8c82343e98976386a1d8c68d063704cc3ed430d861a0fa418d42d587c60b521d1c5a509361294485436b875e0c6a18cc36b0d723bf2186c31b07be0fac707428f92fe126c414421f805e0ed2087c8fb058902de18c828f016d03c60d6841a816f107408787d5061a0ec418c80b7074603c410f40b7861a193c02680b707620c6428886ff8efa0ed2288c9570dfd0ec618680b70e1e144418c875507611c3e25e83ae861b0c3405c831b86360f841f18e1e821f02dc257810f096102de18c80b68dd31cf46d142d5879a37ea05bc0b7051f011416a80e106ed098689d837081d71e04447845b10c902de16280b70e1e1e1c130872305ae03ac374828f04a50d760948f2a851f0b5c39182070bfa078c1ae82eb03c60a3c2e247878e1e02dc3c3804d060a09842f682ed0dfe214c1d285868f0f1bdc05b47859142159c44b478188b2117c435453b8f0214e429d90388f033f3c29b8fd88c1b41ec5a98459179902de05b864e863741941f68e0a816f02dc18d82470a3f23ec331431b86320c6c05b82d704a61714006840e863702dc257831b1492046a0cccb7d07322d4205bc0b70632066420e84af0a3e40f2216c42d03d102de05b860d017212bc332831920790ec61d8877d8702103a3a4c103022e41da155c2ab0e91097e12981e306e101f612f807c8ef308e43ee430f861e388a37ac6f507da0f846f546f59bea0f8c81645738dea2ea2022c0450589137e26f85728dff0e8437f458b83be001c44645739bea0f6481b441d863610ca15ec573172502de05b84910faa02e205bc2bd016e10742c586f58ace2e722c5cb6117d62e7215ec0b7095e0c645bf88a11256042c77840b7816e0c6c33882bd022e1de42c585670ac22e5a2c5d0430dea162c5cb477b8ac222423bcc11716b2159c2c690428ee72ad412e8978816f2d7c33882bd174202dc5cd4649910a2e540db89188b9f03045ec451f883a130a0bfc4df02fd0efe1ce851f0b9e11fa1bdcf751eee0dec1df46418c8219240b042258afe01d411282848ee300c416782110f611bfe37f83048edb06dc4b0476b836a1d423b4d099009114363e0850d10ad15c612e8595075505762b8815d10ed110622081d28ecf11f431f419d8d8606ac0ce84fa8d9f191418346618cc21b3a07cc1230d8603e40a7475d8a6613ea3a8c8f1037a247a369c75d11161b4c58146ff8be61d42166c623059911de01484768a23255c37f43118a220c42206c47108191d96312828681eb077c07a44a9855e12a223bc01d08ed1d7e1f688ae872f03741cb421f843e0b123aec8ed101606f448e46cf8d9e230a0bfd02d079a40da087c41d12ae0c64266810f02fd0f3e10d83ce8eb70e741cd8860899715f451a84ca899b13342068542816302cc0584755842a0b123a9c5f3081a1d4663882ec81d70c642f9847308e203aa07fc62501fe17d20fac23103e905fe18c81cf22ca19bc2a182cb05aa00bc00f85870132214c881817e8e9b2e1426b8b8e82370b5c12a825302360a9c1b84543858a0854176830486bb0b5c4b78377033e0b1c1ae41cb815a02ac05781cb06ba150a3a5c29d0aa51c6e3eb8717840e085438d44bf8af6085c25f466587d2199237fc6950dfe0f0c23987168c3b161430e425f84be0f5c1f08e068e931a241ae41a588120cec0d282fe8e770a742a745278bf2149c39d47478086060a16ec0af05b90c461d183108e8b143c60883810fb91d0e1659164889f02fc2278c6e8e77121c2fa46e58d52012206fc2990afa1b9406f47158c461c52372c5890dc91cde0ea83748adb02ac2b647338096060a366c57d01bd13e62be82010919132e27c84cb09fd15060268a0883a307442a046a586921b32322c957099912f64ab84cd078500463e88010882f15fc35242cd8c8a00520bbc36702ed04060808c71006505ae15a816a85830b0416680c2882b105c20a84191aed0ece25e818084a31efc1d9424d84a20934071c0e303b91cb60d187ba8e5323fc2514725844e1c8660281828e3f301413e824e8dc706944a2449f839e127a008c0110dc51bae00886ea899b00442664211802208421a9c01106a5132e00884ca829b00440a64477802211da32fc0110cbd0a76008829c8a8700442a1418580220612037c01100dd028e00880a28ca7) (ReplayFast.packedGroup 6 0x5c40518167031e15f40748a590ec228ec3b18a8d129e2a5c1b281b3037609741b183ab0eb2190c158859705d20fcc35b833081d30114015831d06ae05c407b85b1034a2e741b281b303760b9c30383630c6a18dc14984430cea0514101807101d205ac86c41a58056053c18e819986ae2aea0c7c853031609242e340a382e203dc015831d06ae028c0c788dc814705c407b802b063a053c1ab80b70146063c494849d116905c6015831d06ae053c05b868c8283050421c416b8a06181c31a8675068214e4290414f82d602dc0a782eb033211120b5c04505d602dc0a785a3079d053e022802b0fae02c612185c4808b00ac18e8357175202dc0a7802b063a0bb402280b700560c741ab814f080e004c058816b0d6a13bc4a7416b8b1a1ad44d5414f92fa011207bc0b700560c7420440b386ae2e72058c357162a292c4b28aad1555028e4728855031e2aaa033c319082a04a4275404580560c7405b804502e60d5c08b817102060bac3eb8f07048e0cec05880671c450276199808d834605f2033c1a302523d02030ce0307c6412a022c0b3005601146028247048201840c18309039a179c2f881dd003e1f72030c02b008a09246028acd016e00ac18e80450492091c12083570fae101c1aa8c0506120bbc36d86890d5618bc0e981210eee03dc3578ef91e72049c7c9404580560c7405b804505a2019c10789570fae0c241aa85e70be20d5c203808d00c205aa046c01f011a0cac3ee406785a20114015831d016e17f44ab828f0c8a0d5c0d28355080e062c17c8207042a090c11c8303092e255c1d080a3029e1b0c080816b031614d429f822b013a0c1441a857300cd0be60c585fd06121d4c24b41a5834a0b42147c045016e00ac18e828f06ae101c1aa84af01720c2a168c04500561b3c18e81c6851f02dc1ab802b063a02e401189a106d60b445854045816e02cc17c820f008a0c242f385f1051e096c49e86ab089d0be6022802b016602dc18e8357034a0d54203828f070e130c20d841d04ba0fb46ed428f8a5e191c27241a5816e0bac0cc84e5034906660608290808b02dc059804500fa009c0cc909e850f10ac094800e82d715cc1c340f781ee05aa022c2f9075e00ac2958045041e16141848283050e08f402580610c95011617c834900560c741ab84af016e00ac18e804506aa10b4185821500960a3c1c780f705a90be605b834906aa00ac18e82f8871f0e8c24d8aeb156e06d4300436b97ae1ad4585434980560c743eb8215095e10b20b5c8131142217c0b58828863704b46fc42f9808a12bc05c83ea838f12bc18641998896191a059c02b063a02cc258817309420d5c3a440b3805602dc05982470482066460283090db6060c34487b2833302dc015831d0166091c3eb8199061212c41c7419983ae0d544ca84b3008a3e3c82a86d30636071a059c02b063a066417c80b280cf1bcc033433387621ba46c7431b81ee15ac2b4851917890c1615184c30836107412e8ee31ef6049c79342a39c060c6c7c940b380560c7425880b2838f159c33440b3816e00ac0eb831d038e0a8c05b81c706aa00ac18e819906ae101c0c5870d060a02cc38b42a3861a1f44151430b9bfe0fb482a42a3894212640918650838f00ac18e84b103321a0c38d419980560c7405b85fd132a12cc1b581c706160d5484483570546101c252856703310c2e015831d132a12cc1b580b70bfa0bac30d87d703ee075c259899506ae0cec0d1865101ee0c2c44b430581661d4c18442f9896212f2172c6bd0b7d0b4e169846085ab28e47ff4171822e0d5c1aa817081670d5c05980b505a9019e0338410808b0dfc210804505c90b161628349068e2a6a162ca29068a28f210bcacb04ba26820ccc4b3132a41520b8c40705f10116085805a8057196405b85fd00560d5c1aa82c5008a164c2f090b7080e062c122843a808b01141628217041e05c410a80b708660d541ab840703321bdc1828a1b0e4a0b7c09e811d10aa227c199882883330ebc25780b9033102c6058884d068e217a015c659086600ac08b80b706ae0d54327402b8cb20c1422a80b70056150c05a80b306ae16ac263402b88aa02dc0158027099900ae16285f308aa096c32582a904761a243058a27068600aa266c0b9095e0d5414a902289330d5402d80f720a90b562d58498805702dc0228357080e2b141778123003e00ac1aa90c31436133416a811d017221e402f88888183030463a44c7801601e41aa87f9080e1bca24cc3550ff21cbc3bf87fb080e1a8a034cc0100d1125629c85371fb911ee1eb83e12089106674d841920950a8e5658a8d0546268223cc48508f611fa220c0ad015e16b2204c35715f10a5614a8349092a2a7a1dfc50709d10e1e70183d9209d0be60b984c685cb122c21082f9073a121215fc2bf05ca2dca176c3570206101c86382ec85f3101c24c842085db0d5c0818b1117ca2a4a0ccd0471ffa066415f877305cb0e641ce8b4a857f0e6c1ce8b2485472ab45ea410f888213fa058c8a10f3a226a04ec89f10aa2284351882880cf3ffc80a826f1d35011604e80b1021e13fc15f80b1008a02dc244840900cd03de1df878480cf0c140588045013a129c05780b709123014155810f0bfa17cc17780670b2613ec1ab82f9080e0b940f685a480cf02c402280b70912029c03382ed013a)))) (q (q (q (ReplayFast.packedGroup 6 0xc0214dcc77000101c633f807106b23a22107c255041e1b820c6cd911b0a18c46c640d597ca305c221834705c20d8c1b28687215a03540c6825284ab0a6c5798a71068e00ac4ff836306ca035412a429b805622041588b9705b60c7c1388ba105360db45c7845d16590ac6158802b05b622042b3827117410ac614d8b8f05b60ac45cb90bf0bc2058c596845d11b62e82158c02b13fe0ac42b1898485630a6c16d831f05161a645d081b1171e0b6c349849108ba13d459682ef0e990a6e16d802b0d2622042538b5b13fe043417e802b13fe0b845384271863e0032107c495041d0986120836684af13f4155400180020ada12ac0010835014e000805280ab000402a4253800230320a5c0010295081e00090d883ab1bb444241d189f6156c21c41bf87360ac20d4c1fd1301069e0fe8478834b0424442416b86ae2e2a08cc26f04e63e9a039c07304e209cc6784073998209bc66240718cfe12a41388fac80df108c0c1400186ae00043e3406d821a2d5a000c00100da01c4617912504ae4494039807119fa0a6c0d38cfe800300ac00084d0803b042c418400d85ae01bc331896f06a2003430c828b0b8a00540ea81a917fe094c12a82310a920fec0bf400d80de0b5c2e281d112de0d441a781bf001a04643fb81dd034a00742d0823482330b5c21d828b00720954103817e80df0b5c2e2806f05ae168c130406f823601bc16d851f180a0a2c03782d706be0ee408c8665086219fc2ae816a8233403c74a8ff90f7a0ae435091711f6e0d5c08c893f02123bd216dc357174501be52488d905ae0b6c492837706e2173c03744398afa170a002c6230009103e15e893e83b30764150438790560e1c46a810d116d0c36207820d06190b6e05680af05b60e42013c027213d10ce0ee8047060d10c62ae89a0808b01143fe88190372207a022c0450eda229207bc3ed07c203dc6c3442d886212da215cf131b6e04a47644415809a077a1c2c5d10a450a36086879e83c30a340f086b2850f0a1c0bc86c8855f0d8c67c82af03ee0a0a1b3c50f08290ade1a3866b06ca0adc20d428783360d9a014c0290dc908161c28286826b03f409a41f38a1e19ca0ddc2050375072e2a581f2814f029c0e5441b85c22f9460b8687215a110c0c68c0c882b18243a2832688230f8c77f43d3982a352c1e98d40879720a449f810d12fd0d9e0bc8766864b143445c430b86ce26fa045c08b129d00a60148768850b182441142259b72049c6ce4139905e1a1c42240c5905a1a1c42140918cce0f2a01cc57b0b8e144c01c408786aa0a5418540398af600e200bc0bf015602f40d086eb002d012629d808680530124014408b82722a32024c6210afa214c0488048805315f43d4857d085217741d480290afa08a436840298afa188431488db018a00a416785df044a15f414282910116156c2e0409189921cd4314402988220c94550834308ea2abc0488028882300ac02440f9811e03e21b6d0b710b6178c1b643f38d3a0082152c2a50a6216aa1f5c3e11b0d0e1e085810913690c2e1858386867b0d3c19c42218a1e0cf42728554806300c400f8220841318241048be287671424288424d9fae09341f68dcc876312d464d408184e60a4c2da8080849b09341d98fcc849b0ec412643cf88460eba076c0ed084d0ece1f08fd6849b011c1268245037d0ec605783b11fae0f842728fcc87633f3c1eb8fd6874731b463586288743045c82140098ce20a2c36081170011076e0d081da871f182425741b7836e19b21b9c3f30b910dae1b281b10d3d0d2667c81f706c60abc3d84215836208520c3cac7055e25240c3422f86ae1a720f8c22f03e20f3a143c487076903a6143806b80d603a21a0c4b509c10cc628786090ef10c4e303831285533f147e083dd1b8d08762f28823180211c42f985ef0bd617ec3ee84a30a9a0aa42f288231802075c239846f03020ecc37582cd0d55082e10e820b006506de3a881b70ed62c12197cdef1be612ec6d3432b80560c82109c5bb0bd2084a09cc1fd027100161aa800485eb1ca484f41638bf2058a09cc02b138104d619a82f4825f300422087b70b5904ae3288139025e04ac09a8d92825f04e40978d7e863b0c5c43e406180c20fb41f08df886070c0c251430b87da0f5c6fd421f8036087a184c26304ce02bc36b430582ba163c0bd4303889613ea17cc6791f3e16dc7c1414f829e247a177c6210e210bb6108828085d71a2c106842485d309c47f842e7836a243a168c65308510b260fe846880d7008403582731dc10af645a810910510ac61ce89d8851f10ec1d7807c805300a4019427f8fd62802064c0c90abd09768808372842f178431642158e3a0cba107d04f0a7a3f82103c4d307f5080e231873083eb219c1cc8870805300a43b841bb8a2e06ea0f9c02b03e50406206810083df09fc38f41df805607ba0ddc2f103e906ce47f8576834b0b240ec8370831f112432e40398bf2151a004c2cb0011001e0ef8007007105c63a6858f057905b6311861c8227044c127416b842e2f520a7c45f08b623da03fc97f164a01fc485414582da1ffc010411f823e3b0c6d881291e1d03de0938d9a81d301ac76a4045837a0112051c58f104901160da88ac8057011425f80b70056053c051831d06ae101a051c045082e00ac18e814f06ae03dc05b8355008a) (ReplayFast.packedGroup 6 0x136a101c03915ee2bd42c682550e7200c428486050c66135412c872b07e22a7c1018342851300ac4e68a4112c62162141c02b139a2164520831503f22b820d9ccf903ee1c1a010c021036509ae010841484a30084128426580420e3212fc021054909760108302848b008417a423780420d3207fc02101fd077e01081de842f008438a421380420ef20e5c021039507ae01084a283cf00842c9413f804204fa0c2c0210309079601087be83bb008484441c780421bf20e2c021078d06a60108676834b00841b7417180422fba0b5c0210d8904b60108450822f00842fa408b910a022c20781090f05022e04583008227008430d410586ae2e9a067cf371f2204b4700408b8e9e022a066ca0502122462051c0210c5101be010810503bd00ee0108629039e01ba018c03b00622e0422c80a2806321ec018816b063e073c07c87210dd9028e0518b27004205ac01880cd0e261ac45c140cd839e0c7c33780f104b9028e0b580a309561a4a051c0210062028c30d8b26814705ac0188b27062a19c418f8611019a033c3888b8301462b0c5df8bbd0766264a051c0b70146044c61b8a7d131e2eec55f82e11551044e3a681a90989033e2f58c7109c2045c0ee81e502e2079a066d0bf0bc20332051c0a3137100ee576802b007627e2051c93514022ab44e2403b819e21ec05181bd09da00ec16481fd0d0e33e452e8113087a2a02089c031059a28ba067c87b014606f4583887b014606f401d843d019d028e01d816b022606940e28a79094e08b405141c5834a044c0b581c50df62eac5d6803918ee2ec20e2c1a5022607145d5803917621d5c5d741c5850a05aa0d2c113034a00e45c141a5838a069452e41c590f607e45b3875716c9069643d810d093613ca051c0cf14fa15840514113822621ec01d81fd034a22ec180810d14b9069637d816a822700ec0fe868714f100ee4c081a5004200c417b835f170607142c290890e26061c10b85e9007600141aa811307e22d240c58d1704b209041e241c582d60d7c0e287950cae00120e2ca6b05362e220d2c213130105ce1a28348822700c456081871401038e010871281a707f41c240cf94f600e454040c7819e035205cc0210bb101ce0d2874e80cb0e741464031805627e4535890d12c621ea010c07306ae02e403280310bf217dc2fd86270bfa091c602872105121a741f98c4f18b209cc12080210746044c20e407386ae02e403280310bee17ec31385fd01c2091c0ee8c05008e0a240108073079500863138031051217e42fb83a3189e316463080210a3a09cc4d04083818e18ec04140b980ca17e42fd8d2307c20f5c68c88831a350196032803111a501ee1ab88c480cb0194018824f0bf217ec03d80b9180618ac1c08c0707ae305205cc07b07c2305203dc75f00f6019605c80e300ca0d3c0188d1119aa09b4680406581c600c403280d30172189c14181731a22335468088c9056e1a2c6b082651aa905ce2fc85f70cca1562071c23903d602e401885df0bee1eac0f183ff04be0d5c15c406580ca08e45fe4065982a19942fb85f900622fe42dc8bd70bfa189c5f6828300c902e607180b902e607142a48d61038e335411c8d22838f16dc14985f90bf60f8c6a083af0652104c3638c42838b02e4464417381723052071c0b90062344205cc03101720fb45fc40b987da17e42fd85b907c20f5c6018c07075e0ca4229854908262f840268c1917da0a4c3634073806201cc6188c2704da30b203dc24f006317dc2fd807b01c6071405c8031089a13940e38c0281c700c405c84e7003e038a05cc0b9038a01ec2fc85db0bae17dc2a98173059e0ddc6038245076a0d6205cc07b0171071603d8370806301ec01880b9847e08f45fe4031817217e42fb8627038a092401882e502e6348a018c0b9006217e42fb823702e60cdc1678ba30ad2267211bc36d038b071403d86651829071605c807b0bee189c5d181c505d60aba05cc5db0bae153c05c8436838b01ec2fc85f70bf6071205cc62700f617e42fb85fb047e08dc60c8c1517da199405c841f038b0ebc15f8c028173199403d822b181617e42fb832918062fd428e856f17a901ee03d8627045602e41dd841e817317e42fd83af017101ee2fb85fb00f6352c1ed83b880f717ec2fb83ef07ba12bc6a340318bf2176c2eb85fb0bfa09ac03d8031048a18ac11b87dd04ce07120e3c3e5095e303a05cc5f70bf602e42578d3d07ce356a0e2c3d3038e071460341c787a20f74601407b80f60e0c13583b5052e17dc2fd8329038d0ed63138043076a08ac1ddc32908490ed61248d1b04920f5c69143838bf217ec31383bb18720ebc20f842918760e0c1ec83b5008e2f821ddc3e1188501ee03d85f90bf6189c1bb83bb06b2107c1d783df07c20fb460143df8bf217ec313807b06ee0eec1ac841f075e09241f08d1886b317e42fd862707c20fb469b8359180d0eee1bb807b0bf217dc2fd86271a96107c1d78d4107be0ee62578d5a86ef0eec1bb806307ba23221bbc3d706e330541b6c2491a450d661d7821f08ee011c168434f8bf217dc0b942ef86ae183a15cc407020634ca15bcc15119212e41f18d40855f2fc4603853d1831052e1a282ae81df188c30483a50e320cc429383f6819f181428180cf17ca1d3c1a3860306ca19ac077859d0b36049c0a542b18212)) (q (ReplayFast.packedGroup 6 0x11ac23685d3071a0cac1a386590f3a0eac189838300a207fc3434163822e02cc14882df0806041428285d4825b0ce4311815d000600ac3718181180a05c4096827d06b60c84125415d822607140b1840302ee0cfc0ae8639007505760b1815702ea0cf408283f103da289c12c82db02ba17942f7854c82ef05d4082816302ae0a842f9834b02ba0fc412c82da82eb058c0ab833902c604140ab833b0be6179c2f8834b00620fc40f68137091e0964153855705b5058e0e283a30226045c05981050b1a058c1ca835882c70414280835e82bb0cf41a5803103da289c223825b077d04de13a8338825711240f441178c4616ea01dc15706d1003601d802b001a0e343a7838281df02cc1d183830ace158c15e40cd85c60bf2054c02b0705029e3ad81f4807719c418f800d00673bd41f08eed041a0f5c777400d806600ec015822f063e0e1c0538039001a0a2c36c883111760df2053c03b005600cc117867102f60c7c182815d0ac20e82021c02b045d00ee0e784fb006600ec0bb866e8077073c0be859f014600ec1b081a3000608640538043025600cc25740a7814600ec1b0802b000600cc1e58163015202cc17481fd021a33e415f403b8006086418f86110076301404c877501dd00ce01981cf09f603340198565007202cc0e784ff0922085c0be870b04320a2c0e1830705ae468405381d10ee9033606680330aca08640e78c0502fa068c0ea40cd822e159401580cc822f045c27d41339c420fa46d741178356045a092c12507b20f5c6df4125824a36e208bc56506c2045c18385e50bd617cc12e8137026610ac1f183cd1b7104ce09981271b360f346ce4137822e0c1c2f585f30bca09742f7856506c200ac1238c05043204dc19381750166049c2b38f3d079a3cfa0bac3270166159c7cc83cd1f39045e08b8c05043200ca08bc52f0aca0d8407fc33307da0f5c11240fd8a9a0b6a066c361039e0332019c565005603341b0400f9dd216dc783400b81fe218c2878609074e0e941d6801315a2072c08b80130c121d140058719046200cc07e867114920cc4120823d02ea427c273835305f20fb400742f983ae011424182f90eee22ca0bac1d702ea0f7445541cb8c4a050a07fc01310c60e9c07f86710712143c30481cb022d0e260f68004839703fc1d283ad00161c642f686710c120e9484f8745180230240e540ff8c120e9c1d283ad0016142c01980ff01fa0e2207fc50f0c1203fc0a143dd801e0f7408c43ff9c020f7482643d582b606a20dbc6d30ace06da0bac1750f5d0af614b82bd07a90bee16682fa87f300ac063883082370c7c08d43f7805627521c7c4af071e42da1f9c1a109c50fbe0e080ba83d312d40f44379896a430a018c37900610da61b4803086970d2c018415982b200c20adc15b0061055e0ab803087d718840184081807e0202138c02b04e10036015800c81ff006c07f42e9820a0cdc556832884df1a9c348426d81ee0d8208cc26f02323a0c1368e8c8233046417443e5a0223d8425d9012805300a455741858fa206121efc30709550816035820487b707f417dc2fb05c70b8c17082ce84df3e9c73b826f1f610f5614b874f057105860b0810906c10dbe1b681fd06dd0bbe26a86df05dd0d5e3428030861706e4185408b86ae022a066c357019901fe1ab807e83ab0d5c0ea43cb86ae0f2a1e9c35707e50af61ab82bc878f0d5c30643c586ae19221dec3570ddd04de1ab813682070d5c08143bb86ae23021dcc3570f490ed61ab87e487670d5c3fd43a986ae2d821d1c35717510e361ab8a76870b0d5c5ca438386ae28121bbc35716490dc61ab8a5886df0d5c4b8436d86ae279a1afc35716650d661ab8b42869f0d5c490434d86ae24aa1a1c35713ad0cde1ab89c886530d5c4e0431586ae27da181c35714d10bd61ab897e85d70d5c4cd42e586ae2ac2168c35712b10b3e1ab8a3a857f0d5c55b42b986ae253a15bc35715310abe1ab88f2854b0d5c4c5429786ae24fa144c3571199095e1ab891883e70d5c46e41ef86ae242a054c35701521ac45ce407386ae01ca0e0c46f006106be2c38170835b02bc311825681e31a0401840bb868600c2044c3d5006100ee3498625039e00ec39080ba8007000c16591a10b9e07143a1831f06ae100c19f85751751000e0e7808903820b2c8d081cf18ae1c840788213086a15fc2ff859f07f200c40d6800281e3073c16591a10e161c840d780a301e2030c15381ef043107063a18177863e127a07bc1b5021205da008c02d002102ee27d84a701761bd403e802b0c2a08ac296844b071607cc07b883102ca09741228289070e07040308347063e14320e0c1ad01a2146a0b2c16507c2070205dd1a5005e02ea144c3a9081605f207bc33301ee0fb41f08db6840b0c644b341df8a82093c10281de8507113412242039b5612ec704404d875e013410f858505a107ce0f983ed07d507ce2088d8e81df007c05dc52d00f902462c1850f03e62f8c04880ef09ba1552032c06515ee02ec520820315e200ac45d89cc8177105c4ae406580ca117c577406590b2102401589cd04062bc405d8255050a019457040bb805627341418ad904062bc405d895d01720a543ce428384062bc42b3839b17d22bd2101c40905062b6401589cd15ea0a244748203002618244ae8a4105c22aa454f80151046) (ReplayFast.packedGroup 6 0x43c14280651406095463b89b6821f00244fd80650372040e58389b681fb040c07e80090006129c27f810f01c20c32081c003050a03f64fd845913b503be0048064819b1bec00140b789ca08ac84f801f0716424407780ba8167296c436802b12c627a2036c14502920f440b487e6801b06fc373400980060024349800d095500de03689fa8013000c18f80088017000c01c800a8013000c06680f7041a02cc2b280b7001218742dd87d10d3219348518227006e067c0a983ef02be03f2004c009000503de5248002816f02dc07b80030ce2033408d882705ae17140818bff020d046e0018271131103de05b80030aca117c4c140b7800619c405980b70aca03dc1388033025a25ac084811a825b280c08489168237117c48740f781ee101400180cd01ee0e9c05b88310ce20e4c082852510fd041608288950aba2262082c5670ef503de00180cd0aca03dc11380eb0207000c338811a81ef000c2b2819301d5033600180cd217d03be115909f01a600bc0bb40b380060c7c05940d381a6037c1f683e10405037e1f683e11c19034e09983e30e0902ce00180b3216e03362f283068167000c18f80031492184408380a9841a137a04dc10d0275025e10683e3203901ae02d842106fe120c085806a81170f6479f407f83860cea03dc4d710f900c630f80038056000c032803107060e8c14d838c806300e4018407387d6084a018c07300060a5401580310705014611583ee806301ec028803101660d7c1cd807f0166034c1a482a480f70664039c02b070602cc03d800300e600c40e8839b01a501ee001807300fe02cc06382b880a3000c0288073029a00ac077405180560e0c02881990706051c03f405184ae01fc01880b30c820b941de839b17d20412018c0a900f600c400180730166014403f403180560a94001836100f602cc01882af068607f4158403181660414282836100f6095c06f803080f702a403d808b02ea0a92045c14d0332061c03fc00300c901ee0a6819880a3095c0b080c7059d00c60da843d01ee280a001c00d000600c41c286a5071900c601881988007000c0e08c7280630144018816d000500c6082805100f60e8c00184030b1a025c31984d507760fbc044815b00620fc487a80b30d2a082a028c02b00a204d41c1808b01650146028800310060f1c03dc07f00a2000c4198401016601ec01583db070501fe001802b05ae01fc177840304f618ca03fc10500fe00ac30c80b300f60d7c1c181fd01360b3c13b81f28137041403d8aad033101fe001802b0c3202cc03d838303fa0bea03dc28b05490146028828b054a01ec30c805080f700ac006805105b6041405980030c0a1654319857105de0662028c00d020a0b6c0288003077613541f783f104b10146081846705b5010e05e90b8800702a400183a90296095c088815c800701ec028819900f606cc03d812d0006010c1b0868f16ae11741bb407b825a003403d810500fe0bd4556830280ff056403dc1350331010e09683a30516052c021813500fe01ec17a82bf19f207f430c80b280f701fc0b1807a80ff00ac194814b008604d40158337025a0e8c1458297155a041203dc02b0746052c03f89fb062a0d844de878d090a0fac46d81e700f602ca03fc14b008604d40664043805608bc02183a3029612b44ca8c6703cd010e0a5807f008612b44ca83c51d9d01fe09683a30516026c0158383005604b41d1828b029608bc1e9899509e601fa0a5c00d0259051e1a282150c0104b609683a3020a01943ab838c825b052c0158147062a04b417a807302e60afa096c14700560c5401c80b3025a034a0a3c02b028e0e0a0b1c10d06c1052e015834315c2051e0b1812d80ca00ac0e781d9025a0afc18a817305ea0afc01c8174825b02a40e781d9025a15fc2bc8147073e1afc059414782960b92096c1cf028e04b401c80b305920d82096c12d19f20b420a3c39303ee051c05981fd0549073e0f481ed03ea0e4c152802b03de0e0c0e7825683eb07b401c80b3073e07a40158361045e07d401c80b309e60c0424884cb06dd07d61b68289087606d462441ef805627ec1a782eb0e121c9c05981f7028d07b60f4802b05ea07bc136831483d301cc0cc802b02e60e0a0ecc62311b605320e7c111061505764ca84f282b31a3c1b0413580a2005208bc3d906ba3bba07ec32f07b240d47b284bb206103461eb83d91be9025e0ae83b8806301cc0188159015602fc0ec85f305960d4405e834b022e0dd2018c073001a00ac03981cf012e0b2c03980b905e217cc02880d1006204d439b40dd8be2179c2a7844d0c9500c61a586a90061025e0f4801f039e014405c80d1012e0a02068c07305161aac08285f10bce17cc028828101ba0dd4068834b07e207b412c80fc83d30b2c03941cf839e01cc14583a2839f0414201826e80e70714015838300a2073c0828073039623ac1b041cf839e0d320eac1570061074617b837106de1a1a0e7c1f305360aba0e5c2df0b9a09ba0e1c21b02bd06ae1cd8b1282ef066c0af41758dba02ca039c34d00e60ada0b1c28d06c105761d9845d076905361c680b3025a22ec054412d80a20a9208bc0c3029a067c3a0803080a30414028833f025a055c311815d0426000c03283a306e60dac1af405182ba000c3118213025a055c0b183a3020a163408b80b300ca))) (q (q (ReplayFast.packedGroup 6 0xd6017800f02e205340cc84f700420094000817902aa109c2c382c70cba168404f85c5016208f4027873a804b01dc03c87f7006d0086007819903da00040108025075e0774049804d0ec900860cc800f03da00041d780350042043a01ac035005e066400781ed00020ebc10f81c9218a079c0a6816b044e067427b81b1009208f40a5825f18bd012610f90c500560ebc01283fb072612440ef82230056012401d808a80930de402f80e316b100d60cc800f03da000401a83cf030100d6051818100430aec002400f829a075c255800f00d200f410e8306801f025c0a680210956075c118802b000206641138019110e1f442438063001e06840ac863f09c60d2c0ab80a303ca0bb42c3400f829a075c01084ab090e221c04b8167017600bc0eb8231044e018c27280010fa200642698115033204cc2d5893d04b6154414e8185047a00d4025804900f6054c0988567001d01261548081009241e482b8e211e0a406c83881950252014a040c3d71d3a405c0409072812f053425581d7059a010404b814d0956075c01e821d07bd00860a681130956075c0cc81330082026401e802101e100f61168c05007a01f2010c02b0556109c01083b08133075c0898097844e13940434071a2ae034a000c039029a143c0cc807109ee000410180b712790006017814d033201c40f680a50c4a05240a38039033a004c015850f092214d40e481cd012e02643ee822504661ab40ba813507260e5c0004099805e16040a48147002600ac01c8535003e026450d8157018a1ab41c98001800203a4050847f12e5000602f8000818b00bc2c081490056143c0cc81f7047214a412c854f0456162405480c5087e04e2054c0670152064c5f28a4c815300ac23280fb0901029610483110285025e0178071033207b4009802b039a05240a3819d0362189404b825900fa088c11c83970115025e0178625002600ac0a481470a1e066414182650a9e089411186ad076e022e04580e903de0d940b4816105c20c4a045c17700b619541b2815c80e300bc009802b0a1e00e40cc816d03ae08843128015048a24f2031c02f02ca442c1964001832620c4422800110ed003e007804902520c3a024c08b1b4500c607780fd03b60b9a017c0310d8602fc07b8123005e029401680bd046a09542d78048807b08ac272803781a60da2019d05707da3802018c0ef01ee09540188039006629d45f28595174900ce22f8031007200f45c98a6d0b1e15841a3902504de410a018c03301de018c015803d006201c44fd80370e9d01c62e58063805626dc018803d14da124c52d4033908e21fc1fc80ee806300c40778847007a00c401980f7020a0d1c60b902504aa01ec06084cf038209840f18048806700c443f81630bc21794018802b1062084c0fd881c806303dc01e8033026600c40eb826300d208c408b8063025e01c411382750cf501c6611811d0c6237da031c26302c60e442f282d9060e0e4c08380d104d900ce07b86ed0612018c1eb8f331f16049c01940639e563e1c0938eee807b09dc0bf803d0612098c06080971bd100f6018815b005602a4019817f007a202405486ed023a0764121403d8062056c01580a900660e1c0bf8063049a0834054803102b613b401e8f2a80c73014015823b047e01c4140837c807b3014031901f1d22076401e824304da3e1c093816f0312201c1cc80c8841b05ec29e8be501dd05fe015803102b602a4019801d870e0d1c106824b003a064a054c271015209dc138827b0eba05fa13dc27104ee01f413d80c104c509ee01881c909ee09dc0b1807d0bca179c115826704c200bc069829106f109c66028271044e060a138c277061230140c181cd04ea09c213bc03102b60e3a13ac3cd07c240da138c06304da0f5c81640a98062056c1c780a883e315741ce8b1283c705dc0f881e284df0304267426da052041c6f6413383b204ca130c22b0a6602ea12ec0bf02bd09660cc8c10841f0864107414f829e116422f88fc830f01940c34257816624120f9c1990a1501ae0e9839d03e50026004806a8497002419241b7801206da0d6c00907ed024600481ac80070244001424380121642118c0090de1001600480048287050c001422f86ce000a116c009050d011600480448443088400140878012021a104c209000508760018009043907c600481f0844b0cc4001412f801204ba10dc0090e59030600480c0828300240a0421980120a5210ac00905890836004850c84170024369420380121b220ffc555000507d6004847c83e70024245405b8012016a0f7c009090507b6411800283d300243d941db80120c5a0ecc0090911075e0048c0083a7002421041d180120f220e7c00905fd070e004894c837f002449c41b990c6000a0dac617000506ce30a800283331824001419380122b820c3c009117105de004835482eb00241ad41738012074a0b6c00903ad05a6004894282c742dc0014161801224b20aec0091031056e253800282b300240ed415389ae2e320a6c22d0005052e00482dc8293000c1238260828f000c11e824306cd05160598902827702cc46a4069801201a209bc347136d04d60ab8338826700242a2412d80121a5c14f411b816622f2087c423014503f6004831c80a314bc02840438012055c1ab8043026d019600180fd021e129c26580030012) (ReplayFast.packedGroup 6 0x2e01b83070086005c003819903da00f4117800b0036016401280450249010e01481af003d00fe0038199006e007c3118047034a001c012864a8067005c003819903da06dc02a4029807e00a401c8007033200f401b83070fa2006401980430b8a16842d180270186039c02380250e95010e0038017003e16f400d85510db601fc0284033800e066401f8029007200dc18387d1024207b401e85c70b7e00742d0802709d2221c03182d3006500a6015801f081a00a201fc017006e007c01f80b9060e15f41148094807f005c00f8067038a2b42018c017000e066401581ed00b9005e01e817d000e06640f6801f007e086c0df8043007a00dc0aa801701ba00941a083070306012c0d483c1006100fe01e817d006e0c1c0038199003e055400b85f1034607b40218341007a13942a980250063018c03d8032802f001c0cc801f03da06fc01e80370c460c1c39981a4800f00f402b8065003a01a4018800700ca005c602806b04c600f400f832307ae39a47b88f8101ae00fc13980251eea03d40f08f7c800f019400b8c0500d6098c01e8f9d1f063dcc73683cd1f32041c01280ad1ef20e4400385a91f3d01ae0328037015e10ca034c065007a1c82033c037060d019601b827900ca00f400f8341006601ec179806280cb019c1f7868b00c9019e0218533009101960218049807a0102021c043003d00f601b801f00ce01240ad803d03aa055c0e8403d80ce007c024815b00ca00040eb826307e600cc08982cd0079019e01b83c302b605b2032c0e100bf10cc01bc01f0c4617942f981b903da00dc000816d046e070c0a881e900f901763308186806f017402f81c10bca07b41a08473037217cc00f862300fa08ac0f5825d006d017602f81c10bca07b41a081b9003e044c166821b01d6017401ec4d7007a116c5c9405f980a060c03285e500be009416180bd017e00741c881ed00ce053a032c05f017e17940dc81c108e2019c1fa81ed003e188c2f981eb180a00ac231806500da04f4260803d00f6042418c406788e207040dc83b101d9017e602818304d217cc19d801e80b739b47bc8f830b163dca020c031024900ce01983d707da3852019ce2107b241c200fc17700b613b400f80010432075c02082630066135c044819b03d2021a019c05f209a415c11383d12091007e024805b09da007c1a0856d038200cc08383de80670124010801f00b613b41a083eb010e00ac132852c803f01240108177003e17ac2f785f3090e023c23882190065017606f83328067018460280250fba08dc23d8e9b08323e4c79c80831df1007e02e80330432007a031c0ff0011007e29a802b0092008402d817700c600746028017004a00bc00f855108f630140238107015a02bc0488251087616aa031c063024900ce02480210056016c2768177045600141f78245015e02fc361821907be041c276806700f600ca033c2a3019e0fb42788db480bb0124010802b00ba1a2c133800504c9017602d8177060e0174092821900c713c402fc3ff20ad01760bb801d020e009405680af072216ac107405b80b603340a0405b819a016c01c802b01de29b44fd80c71719016e536860717261a445c8405782b613fa02ac0590089014e0598906809f0e64146404d809a1654539404d809a16540158a00809b03bc1a383630b361cfc02b860305c21d3c1a3836503120acc02e805480930f0c2f281b4807b135c594402f829200ba01dc147005d000e001802e806b07fc0174025848200ba010c1b3005d0076124802e803708f40174017848e00ba007c0b31151002600483d707da3622004c0251b1d00060a6800f03ea05b4010819903da000400483af0a56087c113820309ee02dc0f9819d002e0a3c49e801b00960a7200dc02b003601341fd4017805e06640a6800f02da07b40008009075e080c27b80b703ea08f407285510aa605cc2d585ef0a2a005c27c401b80560a3c2d5828101b6006c00e818d07da00961ec8f008043067c0ba401b8caa0df477d8ef71dce3aac77c84430b660a4c0cb80d9040d00260178199029a003c0b6820309ee02dc0f681f50a6a00f403e82410492091c1fe80e10aa2192c37585ab0542105c0048020801f00bc00d800f180a09241238280804311ec00fcfe11d363eec2c59014801f006c0a68199001e13dc010802503920674000849102ca01f4115803702f2007c0dd8155006a00ec1e0909d0422013a01dc19900fa08ac00f803b185607b4015865f058208cc156824f0b1207dc0548139014e017a01ac0c1066a07aa00fc177003e018200dc02f029a066400784f7004206740158001006a05dc0298005003601f4122844d006e028c0bc801f084e01242c386cb0162259c1f082d4809337e41f6904a803f109c02d80670429006e0178053000a003c01a8177004207240a6819d09ee06640f6802b000214d460282410492091c84884270036007c3ee85ef01760de40c880630e0a08141eb8049048a10bc034805b025a04340e9406987ca3f6c74b8fb90196094a031c17700d61b2c32a896680a700bc007803502ee00840cc81ed000208ac03e8c050492091c029806b079a0f84827405380920f5c0bb805903de412a024c177023207bc8224035805e008400781c9006a08ac03e81cf0482192c14840358042053400784f7007600d4038909101a5)) (q (ReplayFast.packedGroup 5 0x1c01c80170036046c00c800d11ae000c242811a8033000c00d8019000e03bc14c843b0d9a162400e822b00122f941c3401b800620c40038039003628d42be8299099610ec0e387a7004200740968177031601840f282830402063c008401b9062005c00380390036085c4fe401b8006001c01c800d075e04b40bb904b00360184184847a8037000c0038177025a00e400683af003220c40008f8d01f21d1c18d8f348033105c003401381de20c44fd81bd02050046001807d09f6087c8d28062801700e4003c00b000e03bc015883110960d1c44e876f01a9002e0158007106203bc14d8846800f00ac0018011001604345af80030022002c0868193000e1d5c0018b5c802326dc008834701dd004600180110016280c4f4810b117e0064046825501de006c2b389fd005e004c01d811f056a24ca00dc721066500662b087210139005e001849b13d100464db8001140609fc000879d17ca06b2005c02b0016280400884d90d22280a008c13701dd0036001800c80170044005874f14e61a3c17e81cb145900463a78a7480171d3c003ca5b0007000c05f80270016005c003819903da0122005c0030156017a001c0190fee001c0cc803700060c1c00c8c05003a002c401801f0c4602e41358029007a00cc00d802500220f5c7b84025803600a40038003100600dc1838199003e188c05c826b0032301400e8033001600f41eb8f80802300a40038003100600dc1838199003e188c05c826b0032301400e8033082600f419180110cb61a6c04281e11cc500460058029000e000c4018037060e066400f8623017209ac00c8c05003a103463881a9005a1c64019803d00221b0c08083d5076210b40128535229e4324453837a8037007c01b8003000e066418380190052200c31180b904d6301400e8033004a14d401e805a8033002c01b8003060e001c0cc8803003e188c05c826b0052005c0f6803d024a082c01881b7008a07f47e183d91b910046005803700060c1c00381991006007c31180b904d6005c014803d015e052c083809500660492005c03700060c1c00381991006007c31180b918e206d4206802909ca02d4057814b0e32041c09f81de8007001c0cc8037003e188c183800309ca0e0405a800b0e8a0eb438c813e801700dc183800309ca02bc08380170c7a014401487d10242057c00b8007033207b401e80eb029e0ccc1f687ae800700dc1838029002e001c0cc81ed007a007c0058075180a1c0c0258003024a00440db8121066603aa005c037060e005c003819903da00f400f8623001616ec3e88019007e0102005c00b006e0c1c0038199003e188c03785290069) (q (ReplayFast.packedGroup 4 0x4443f4017801e004c5958399001a0a3443f4005800e002403980030002115c34f812b000a084a009c007082e03bc001814d0922003c1ce800d034e3114006801301aa205a007c0030012001c0cc81b5092200340778013002e105c011801901aa07f467c800e8033003400980d50031005e077800d0026035400f4003802e004c01080ef001a031c0014017801a004c00b889103f22a2a00bc00d00260e7400b828d1091000e0018a628043000c5b7401f8006298200cc003128d003e0018a2a8013000c00c800d001202cc1ce87a28013001c00c800901de0034007801f018e200200fc39d051a0032007c00311ea014c09d839b17ca1aec2c481fd08ae003a00cc003001200340a2801911f2013c405401980060082004c003004a00640048013124600040068145003e1b64405820b01363b4c1f384848013000c003801300320094491800109f610ec00d801d0db20022012c003003200860a2800d0222004c279801f8922126c0a688908033001c00180130032095c1ce80030026095c006817b0f3d00660008019087613ec00e801b01e6079a00dc52f0456123200cc0030956053200bc00d018e03ba009c017002603ba00bc017001629ba00bc1f1000615740268605027618d40d581d301c62932009c04d17c9003600980031062) (ReplayFast.packedGroup 1 0xac005800d01de0024001800f029a12440098005000200542cc88931042169c42840018026000c0038001002e10ec27d801d0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29951 : (runProg 6 (evenMask 217) (s29951,get4 s29951 0) p29951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h43 h46 h54 h58 h61 h63 h64 h74 h76 h84 h85 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29951 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4736 u76 76) u91 91),(R Z7659 u85 85),(R u1 Z4 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5386 u43 43) u107 107) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1897,Z5996,Z1897,Z1897⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6853,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z268,(R (R (R Z4871 u43 43) u76 76) u107 107),Z268,Z268⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5485 u91 91),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6204,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3469,(R Z6974 u85 85),Z3469,Z3469⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z5012 u43 43) u107 107),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5629,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2507,(R (R Z6486 u85 85) u116 116),Z2507,Z2507⟩,⟨(R Z4064 u91 91),(R (R Z7156 u74 74) u116 116),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z5277 u43 43) u107 107),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R (R Z5789 u43 43) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2815 126),(R Z6737 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4428,Z7437,Z4428,Z4428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4778 u76 76),(R Z7735 u28 28),(R u65 Z25 65)⟩,⟨Z915,Z5409,Z915,Z915⟩,⟨Z1960,Z6036,Z1960,Z1960⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6881 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4901 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),Z5513,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2260 36),Z6284,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3546,(R Z7037 u74 74),Z3546,Z3546⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5040,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5713 u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6560 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4224,Z7207,Z4224,Z4224⟩⟩,⟨⟨(R u71 Z740 71),Z5301,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,(R (R Z5808 u43 43) u107 107),Z1743,Z1743⟩,⟨Z2857,Z6760,Z2857,Z2857⟩,⟨(R Z4540 u117 117),(R (R Z7502 u28 28) u85 85),(R Z4540 u117 117),(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4800 u76 76) u91 91),(R (R Z7766 u28 28) u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z1004 84),(R (R (R Z5434 u43 43) u91 91) u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1996 7),Z6092,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3322,(R Z6900 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z332 71),Z4944,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),(R Z5562 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6354 u85 85),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3756,(R (R Z7070 u74 74) u85 85),Z3756,Z3756⟩⟩,⟨⟨Z609,(R Z5208 u91 91),Z609,Z609⟩,⟨Z1554,Z5735,Z1554,Z1554⟩,⟨Z2652,(R Z6622 u116 116),Z2652,Z2652⟩,⟨Z4290,(R Z7292 u116 116),Z4290,Z4290⟩⟩,⟨⟨Z779,(R Z5325 u91 91),Z779,Z779⟩,⟨Z1803,(R Z5833 u117 117),Z1803,Z1803⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6794 u85 85),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R (R Z4611 u43 43) u107 107),Z7549,(R (R Z4611 u43 43) u107 107),(R (R Z4611 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4849 u76 76),(R Z7806 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R Z5467 u91 91),Z1041,Z1041⟩,⟨(R u40 Z2054 40),(R Z6138 u74 74),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3384,(R Z6930 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z365 71),Z4968,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),(R (R Z5608 u43 43) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6416,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨(R Z4006 u76 76),(R (R Z7107 u74 74) u85 85),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩,⟨⟨Z649,Z5240,Z649,Z649⟩,⟨Z1614,(R (R Z5759 u43 43) u107 107),Z1614,Z1614⟩,⟨(R u36 Z2672 36),(R Z6710 u116 116),(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨(R Z4361 u91 91),Z7344,(R Z4361 u91 91),(R Z4361 u91 91)⟩⟩,⟨⟨(R u1 Z817 1),Z5367,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5954,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u121 Z2954 121),(R (R Z6827 u85 85) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4666,(R Z7603 u116 116),Z4666,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4742 u43 43) u76 76) u107 107),(R Z7672 u85 85),(R u1 Z10 1)⟩,⟨(R u84 Z894 84),Z5391,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1919,Z6004,Z1919,Z1919⟩,⟨(R u121 Z3046 121),Z6857,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z287,(R Z4881 u76 76),Z287,Z287⟩,⟨(R Z1128 u94 94),(R Z5492 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2183 u110 110),(R Z6228 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3489,(R Z6982 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z452,Z5018,Z452,Z452⟩,⟨(R (R Z1339 u74 74) u94 94),Z5640,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R u57 Z2518 57),Z6500,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4082,(R Z7176 u85 85),Z4082,Z4082⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5282 u43 43) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R (R Z5793 u43 43) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2825,(R Z6741 u74 74),Z2825,Z2825⟩,⟨Z4448,(R Z7449 u28 28),Z4448,Z4448⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4782 u76 76),(R Z7741 u28 28),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R Z5420 u91 91),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6048,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z6886 u74 74),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4927,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5518,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6300,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3609,(R (R Z7043 u28 28) u74 74),Z3609,Z3609⟩⟩,⟨⟨Z548,(R Z5052 u117 117),Z548,Z548⟩,⟨Z1461,(R (R Z5718 u43 43) u107 107),Z1461,Z1461⟩,⟨Z2605,Z6572,Z2605,Z2605⟩,⟨(R Z4240 u117 117),(R Z7248 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5307 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1756,(R (R Z5814 u43 43) u107 107),Z1756,Z1756⟩,⟨(R Z2874 u117 117),Z6770,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4563,(R Z7509 u85 85),Z4563,Z4563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4808 u76 76) u91 91),Z7773,(R u65 Z67 65)⟩,⟨(R u84 Z1013 84),(R (R Z5439 u91 91) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2019 71),(R Z6104 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3326,Z6906,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),(R Z4948 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1217,Z5574,Z1217,Z1217⟩,⟨Z2336,(R Z6364 u28 28),Z2336,Z2336⟩,⟨Z3866,(R Z7074 u74 74),Z3866,Z3866⟩⟩,⟨⟨Z621,(R (R (R Z5213 u43 43) u91 91) u107 107),Z621,Z621⟩,⟨(R u63 Z1566 63),Z5740,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2658,Z6644,Z2658,Z2658⟩,⟨Z4304,Z7300,Z4304,Z4304⟩⟩,⟨⟨Z788,Z5338,Z788,Z788⟩,⟨(R (R Z1816 u100 100) u107 107),Z5844,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2939 57),(R Z6804 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4616 u43 43) u107 107),(R Z7577 u85 85),(R (R Z4616 u43 43) u107 107),(R (R Z4616 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4855 u76 76) u117 117),(R Z7821 u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨Z1049,(R Z5471 u91 91),Z1049,Z1049⟩,⟨(R u57 Z2093 57),(R Z6160 u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3390,Z6939,Z3390,Z3390⟩⟩,⟨⟨Z387,(R (R Z4982 u43 43) u107 107),Z387,Z387⟩,⟨(R u57 Z1254 57),(R Z5613 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6440,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R Z7126 u74 74) u116 116),(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z653,Z5260,Z653,Z653⟩,⟨Z1637,Z5766,Z1637,Z1637⟩,⟨(R u36 Z2680 36),Z6716,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z4380,Z7367,Z4380,Z4380⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5373 u43 43) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u40 (R u36 Z1835 36) 40),Z5968,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u121 Z2958 121),(R Z6839 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4680 u117 117),(R Z7621 u116 116),(R Z4680 u117 117),(R Z4680 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4748 u76 76),Z7699,(R u1 Z16 1)⟩,⟨(R u84 Z902 84),Z5397,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1923 u117 117),Z6016,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6863,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z292,(R Z4889 u76 76),Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z5500 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,Z6244,Z2242,Z2242⟩,⟨Z3501,(R Z6994 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z459,(R (R Z5023 u43 43) u107 107),Z459,Z459⟩,⟨Z1359,Z5645,Z1359,Z1359⟩,⟨(R u121 Z2541 121),(R Z6526 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4094,(R Z7192 u28 28),Z4094,Z4094⟩⟩,⟨⟨(R u7 Z719 7),(R Z5288 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5798 u43 43) u107 107) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2831,(R Z6747 u74 74),Z2831,Z2831⟩,⟨Z4457,Z7458,Z4457,Z4457⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4790 u43 43) u76 76) u107 107),(R Z7748 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),(R Z5424 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6058,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u63 Z3231 63),(R Z6890 u74 74),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4933 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1184,Z5540,Z1184,Z1184⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6316,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3645,(R Z7054 u74 74),Z3645,Z3645⟩⟩,⟨⟨Z555,Z5198,Z555,Z555⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5722 u43 43) u107 107),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2611,(R Z6596 u116 116),Z2611,Z2611⟩,⟨(R Z4256 u91 91),(R Z7254 u28 28),(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩,⟨⟨Z758,(R Z5314 u91 91),Z758,Z758⟩,⟨(R Z1760 u100 100),Z5820,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2878,Z6782,Z2878,Z2878⟩,⟨(R (R Z4595 u43 43) u107 107),Z7515,(R (R Z4595 u43 43) u107 107),(R (R Z4595 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4817 u43 43) u76 76) u107 107),Z7781,Z88⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5456 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2024 u104 104),(R Z6116 u74 74),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3353,Z6918,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z340 7),(R Z4953 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,(R Z5581 u117 117),Z1223,Z1223⟩,⟨(R Z2345 u110 110),Z6380,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3966,(R Z7079 u74 74),Z3966,Z3966⟩⟩,⟨⟨Z628,Z5222,Z628,Z628⟩,⟨Z1582,(R Z5748 u117 117),Z1582,Z1582⟩,⟨(R Z2662 u116 116),Z6652,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R Z4332 u91 91),Z7309,(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩,⟨⟨Z804,Z5345,Z804,Z804⟩,⟨(R u36 Z1821 36),Z5855,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u57 Z2946 57),Z6812,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4639,(R Z7591 u28 28),Z4639,Z4639⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4862 u76 76),(R Z7830 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R (R (R Z5476 u43 43) u91 91) u107 107),Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z6172,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3424,(R Z6949 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z398 1),Z4988,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),(R (R Z5619 u43 43) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u40 Z2463 40),(R Z6450 u85 85),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨(R Z4030 u76 76),(R (R Z7133 u28 28) u74 74),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5266,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5775 u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2738,Z6722,Z2738,Z2738⟩,⟨Z4400,Z7404,Z4400,Z4400⟩⟩,⟨⟨(R u65 Z851 65),Z5377,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R Z6844 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4700,(R Z7636 u85 85),Z4700,Z4700⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4771 u76 76),(R Z7716 u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z906 84),Z5401,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 Z1937 40),Z6026,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6868,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z296,(R Z4895 u76 76),Z296,Z296⟩,⟨(R u7 Z1145 7),(R Z5506 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2256 36),Z6260,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3519,Z7003,Z3519,Z3519⟩⟩,⟨⟨Z514,(R (R Z5027 u43 43) u107 107),Z514,Z514⟩,⟨(R u84 Z1431 84),(R (R Z5708 u43 43) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2560,(R Z6538 u28 28),Z2560,Z2560⟩,⟨Z4200,Z7199,Z4200,Z4200⟩⟩,⟨⟨(R u7 Z725 7),(R Z5294 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1723 36),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u63 Z2840 63),Z6755,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4524,(R Z7466 u116 116),Z4524,Z4524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4795 u76 76) u117 117),(R Z7753 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z998 84),(R Z5428 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1990 7),Z6070,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z6894 u74 74),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z328 71),Z4939,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1203 u20 20),(R (R Z5551 u43 43) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2308,Z6340,Z2308,Z2308⟩,⟨Z3670,(R Z7060 u74 74),Z3670,Z3670⟩⟩,⟨⟨Z564,Z5202,Z564,Z564⟩,⟨(R (R Z1497 u85 85) u94 94),Z5729,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2620,Z6604,Z2620,Z2620⟩,⟨(R (R Z4279 u43 43) u107 107),(R Z7263 u116 116),(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩,⟨⟨Z774,(R Z5319 u91 91),Z774,Z774⟩,⟨(R Z1764 u100 100),Z5826,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u40 Z2897 40),Z6786,(R u40 Z2897 40),(R u40 Z2897 40)⟩,⟨(R (R Z4604 u43 43) u107 107),Z7531,(R (R Z4604 u43 43) u107 107),(R (R Z4604 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4829 u43 43) u76 76) u107 107),Z7795,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1027,(R Z5462 u91 91),Z1027,Z1027⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z6126 u74 74),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨Z3373,Z6923,Z3373,Z3373⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4960 u91 91),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u84 Z1227 84),(R (R Z5599 u43 43) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u63 Z2411 63),Z6400,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨(R Z3986 u76 76),(R Z7087 u74 74),(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩,⟨⟨Z641,Z5233,Z641,Z641⟩,⟨(R Z1603 u127 127),(R (R Z5755 u43 43) u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2667,Z6672,Z2667,Z2667⟩,⟨(R Z4340 u91 91),(R Z7334 u85 85),(R Z4340 u91 91),(R Z4340 u91 91)⟩⟩,⟨⟨Z808,Z5363,Z808,Z808⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5863 u117 117),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u121 Z2950 121),(R Z6818 u85 85),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4660 u117 117),(R Z7596 u28 28),(R Z4660 u117 117),(R Z4660 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4866 u76 76),(R Z7852 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5481 u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2140,(R Z6188 u85 85),Z2140,Z2140⟩,⟨Z3441,(R Z6957 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z427 65),Z5006,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1296,(R (R Z5623 u43 43) u107 107),Z1296,Z1296⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6464 u85 85),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨(R Z4042 u76 76),(R (R Z7143 u74 74) u116 116),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨Z680,Z5271,Z680,Z680⟩,⟨Z1659,Z5781,Z1659,Z1659⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6729 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R Z4407 u117 117),(R Z7421 u116 116),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩,⟨⟨Z869,(R (R Z5382 u43 43) u107 107),Z869,Z869⟩,⟨Z1888,Z5986,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6848,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4716 u117 117),(R (R (R Z7650 u28 28) u85 85) u116 116),(R Z4716 u117 117),(R Z4716 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4738 u76 76),(R Z7661 u85 85),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R (R Z5387 u43 43) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1898,Z5998,Z1898,Z1898⟩,⟨(R u57 Z3022 57),(R Z6854 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z269,(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),Z269,Z269⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z5486 u91 91),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6208,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3470,(R Z6975 u85 85),Z3470,Z3470⟩⟩,⟨⟨Z446,Z5015,Z446,Z446⟩,⟨Z1316,Z5632,Z1316,Z1316⟩,⟨(R u57 Z2509 57),(R (R Z6488 u85 85) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4068,(R Z7167 u74 74),Z4068,Z4068⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z5278 u43 43) u107 107),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1692 65),(R (R Z5790 u43 43) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),(R (R Z6738 u28 28) u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4430,(R Z7442 u116 116),Z4430,Z4430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4779 u76 76),(R Z7737 u28 28),(R u65 Z26 65)⟩,⟨Z917,(R Z5413 u117 117),Z917,Z917⟩,⟨Z1969,Z6040,Z1969,Z1969⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6883 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z313 7),Z4921,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1163 71),Z5514,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2261,(R Z6288 u116 116),Z2261,Z2261⟩,⟨Z3547,(R Z7038 u74 74),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5042,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1447,Z5714,Z1447,Z1447⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z6562 u28 28) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4233,Z7224,Z4233,Z4233⟩⟩,⟨⟨(R u71 Z742 71),(R Z5303 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,(R (R Z5809 u43 43) u107 107),Z1744,Z1744⟩,⟨Z2858,(R Z6762 u116 116),Z2858,Z2858⟩,⟨Z4543,(R Z7503 u85 85),Z4543,Z4543⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4802 u76 76) u91 91),(R (R Z7768 u28 28) u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z1007 84),(R Z5435 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1997 7),(R Z6094 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3323,Z6901,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z333 71),Z4945,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1212,Z5563,Z1212,Z1212⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6356 u85 85),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3821,(R Z7071 u74 74),Z3821,Z3821⟩⟩,⟨⟨Z615,(R Z5209 u91 91),Z615,Z615⟩,⟨Z1555,Z5736,Z1555,Z1555⟩,⟨Z2655,Z6628,Z2655,Z2655⟩,⟨Z4292,(R Z7295 u85 85),Z4292,Z4292⟩⟩,⟨⟨Z780,Z5327,Z780,Z780⟩,⟨(R (R Z1813 u100 100) u107 107),Z5838,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6795,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨(R (R Z4612 u43 43) u107 107),(R Z7550 u116 116),(R (R Z4612 u43 43) u107 107),(R (R Z4612 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z141,(R Z4851 u76 76),Z7812,Z141⟩,⟨Z1044,(R Z5468 u91 91),Z1044,Z1044⟩,⟨Z2083,(R Z6144 u74 74),Z2083,Z2083⟩,⟨Z3385,(R Z6934 u85 85),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z366 71),Z4971,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z5609,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2449 u107 107),Z6422,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R Z4008 u76 76),(R (R Z7109 u74 74) u85 85),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨Z650,(R Z5243 u117 117),Z650,Z650⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5761,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u36 Z2674 36),(R Z6712 u116 116),(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨(R Z4363 u91 91),(R Z7351 u116 116),(R Z4363 u91 91),(R Z4363 u91 91)⟩⟩,⟨⟨(R u1 Z823 1),Z5368,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5956,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u121 Z2955 121),Z6830,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4667,Z7604,Z4667,Z4667⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4745 u76 76),(R Z7675 u85 85),(R u1 Z11 1)⟩,⟨Z897,Z5392,Z897,Z897⟩,⟨(R Z1920 u117 117),Z6006,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6859,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z289,(R Z4883 u76 76),Z289,Z289⟩,⟨Z1129,(R Z5494 u91 91),Z1129,Z1129⟩,⟨(R (R Z2185 u74 74) u110 110),Z6232,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3491,Z6983,Z3491,Z3491⟩⟩,⟨⟨Z453,Z5019,Z453,Z453⟩,⟨(R (R Z1340 u74 74) u94 94),Z5641,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u57 Z2524 57),Z6508,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4084,Z7179,Z4084,Z4084⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5283 u43 43) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R (R Z5794 u43 43) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2826,(R Z6744 u74 74),Z2826,Z2826⟩,⟨Z4452,(R (R Z7451 u28 28) u116 116),Z4452,Z4452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4784 u76 76) u91 91),(R Z7745 u28 28),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),(R Z5421 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1975 u110 110),Z6052,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 Z3228 63),(R Z6887 u74 74),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4928 u43 43) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5519,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z6304 u85 85),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3610,(R Z7044 u74 74),Z3610,Z3610⟩⟩,⟨⟨Z550,Z5054,Z550,Z550⟩,⟨Z1464,(R (R Z5719 u43 43) u107 107),Z1464,Z1464⟩,⟨(R Z2607 u116 116),Z6576,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4243,(R Z7250 u28 28),Z4243,Z4243⟩⟩,⟨⟨(R u71 Z749 71),(R Z5308 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,Z5817,Z1757,Z1757⟩,⟨(R (R Z2875 u117 117) u127 127),Z6771,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4567,(R (R Z7510 u85 85) u116 116),Z4567,Z4567⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4810 u76 76) u91 91),(R Z7774 u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),(R Z5441 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2021 71),(R Z6108 u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3328,Z6909,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z337 7),Z4949,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),Z5575,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2339,Z6368,Z2339,Z2339⟩,⟨Z3868,(R Z7075 u74 74),Z3868,Z3868⟩⟩,⟨⟨Z623,(R Z5215 u91 91),Z623,Z623⟩,⟨(R u63 Z1569 63),Z5741,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2659,(R Z6646 u116 116),Z2659,Z2659⟩,⟨(R Z4316 u91 91),Z7301,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩,⟨⟨Z798,Z5341,Z798,Z798⟩,⟨(R Z1817 u107 107),(R Z5848 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2940 57),(R Z6806 u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4624,(R Z7588 u28 28),Z4624,Z4624⟩⟩⟩,⟨⟨⟨Z194,(R Z4856 u76 76),Z7822,Z194⟩,⟨Z1076,(R (R (R Z5473 u43 43) u91 91) u107 107),Z1076,Z1076⟩,⟨(R u57 Z2100 57),(R (R Z6162 u74 74) u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3412,Z6940,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z389 1),Z4983,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),Z5615,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6444 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨(R Z4020 u76 76),(R (R Z7128 u28 28) u74 74),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨Z654,Z5261,Z654,Z654⟩,⟨Z1638,Z5768,Z1638,Z1638⟩,⟨(R u36 Z2683 36),Z6717,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨(R (R Z4388 u43 43) u107 107),(R Z7375 u116 116),(R (R Z4388 u43 43) u107 107),(R (R Z4388 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z840 65),Z5374,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z5972,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u121 Z2959 121),(R Z6840 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4683,Z7622,Z4683,Z4683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4749 u76 76),Z7702,(R u1 Z17 1)⟩,⟨(R u84 Z903 84),Z5398,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1924,Z6020,Z1924,Z1924⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6865,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z293,(R (R Z4890 u76 76) u117 117),Z293,Z293⟩,⟨(R u7 Z1139 7),(R Z5501 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2253 36),(R Z6248 u85 85),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3503,(R Z6997 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z461,(R (R Z5024 u43 43) u107 107),Z461,Z461⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5647 u117 117),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u121 Z2542 121),(R Z6528 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4100,Z7194,Z4100,Z4100⟩⟩,⟨⟨(R u7 Z720 7),Z5289,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R (R Z5799 u43 43) u107 107),Z1712,Z1712⟩,⟨(R u63 Z2833 63),Z6749,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4460,(R Z7459 u116 116),Z4460,Z4460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4792 u76 76),(R Z7750 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z950 84),(R Z5425 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6060,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z6891 u28 28) u74 74),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z325 71),Z4934,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,(R (R Z5542 u43 43) u107 107),Z1196,Z1196⟩,⟨(R (R Z2294 u76 76) u100 100),Z6320,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3649,(R (R Z7056 u74 74) u85 85),Z3649,Z3649⟩⟩,⟨⟨Z557,(R (R Z5199 u43 43) u107 107),Z557,Z557⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5723 u43 43) u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2612 u116 116),Z6598,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z4272,(R (R Z7255 u28 28) u116 116),Z4272,Z4272⟩⟩,⟨⟨Z764,(R Z5316 u91 91),Z764,Z764⟩,⟨(R Z1761 u100 100),Z5821,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u40 Z2884 40),(R Z6783 u28 28),(R u40 Z2884 40),(R u40 Z2884 40)⟩,⟨(R (R Z4598 u43 43) u107 107),(R Z7520 u116 116),(R (R Z4598 u43 43) u107 107),(R (R Z4598 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4822 u76 76) u117 117),(R Z7785 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5457 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u40 (R u36 Z2031 36) 40),(R Z6120 u74 74),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨Z3355,Z6919,Z3355,Z3355⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4955 u91 91),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1224,(R Z5582 u117 117),Z1224,Z1224⟩,⟨(R Z2346 u110 110),Z6392,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3974 u76 76),(R (R Z7080 u74 74) u116 116),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z629,Z5224,Z629,Z629⟩,⟨(R Z1600 u91 91),Z5750,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2663 u116 116),Z6664,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R (R (R Z4334 u43 43) u91 91) u107 107),(R Z7320 u85 85),(R (R (R Z4334 u43 43) u91 91) u107 107),(R (R (R Z4334 u43 43) u91 91) u107 107)⟩⟩,⟨⟨(R Z805 u76 76),Z5346,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u36 Z1822 36),(R Z5857 u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u57 Z2947 57),Z6815,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4644,(R Z7593 u28 28),Z4644,Z4644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4863 u76 76),Z7831,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z6176,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,Z6950,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z404 1),Z4989,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),(R (R Z5620 u43 43) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u40 Z2472 40),(R Z6452 u85 85),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨(R (R Z4036 u76 76) u117 117),(R (R Z7134 u28 28) u74 74),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5268 u43 43) u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5777,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6723,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4404,(R Z7409 u116 116),Z4404,Z4404⟩⟩,⟨⟨(R u65 Z853 65),(R Z5378 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1879,Z5980,Z1879,Z1879⟩,⟨(R u121 Z2963 121),(R Z6845 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4704,(R (R Z7641 u85 85) u116 116),Z4704,Z4704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4774 u76 76),(R Z7730 u116 116),(R u65 Z21 65)⟩,⟨Z908,Z5403,Z908,Z908⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6028,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R Z3120 u128 128),(R Z6872 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z297,(R Z4896 u76 76),Z297,Z297⟩,⟨(R u7 Z1146 7),Z5510,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2257 36),Z6264,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3521,(R Z7007 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R Z515 u43 43),Z5034,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1433,Z5709,Z1433,Z1433⟩,⟨Z2564,(R Z6542 u28 28),Z2564,Z2564⟩,⟨Z4204,(R Z7200 u116 116),Z4204,Z4204⟩⟩,⟨⟨(R u71 Z733 71),Z5296,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1724 36),(R (R Z5804 u43 43) u107 107),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u63 Z2842 63),Z6756,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4528,Z7468,Z4528,Z4528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4796 u76 76),(R Z7755 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),(R Z5429 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1992 7),Z6074,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,(R Z6895 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z329 71),Z4941,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u20 20),(R (R Z5557 u43 43) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2310,(R Z6344 u116 116),Z2310,Z2310⟩,⟨Z3689,(R Z7061 u74 74),Z3689,Z3689⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z5203,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5730,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2623,Z6608,Z2623,Z2623⟩,⟨Z4284,Z7266,Z4284,Z4284⟩⟩,⟨⟨Z775,(R Z5320 u91 91),Z775,Z775⟩,⟨Z1765,(R Z5828 u117 117),Z1765,Z1765⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6789,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨(R (R (R Z4607 u43 43) u107 107) u117 117),(R Z7537 u116 116),(R (R (R Z4607 u43 43) u107 107) u117 117),(R (R (R Z4607 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4832 u76 76),(R Z7796 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1030,(R (R (R Z5464 u43 43) u91 91) u107 107),Z1030,Z1030⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z6128 u74 74),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨Z3375,Z6924,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4962 u91 91) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,Z5600,Z1228,Z1228⟩,⟨(R u63 Z2415 63),(R Z6404 u85 85),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨(R Z3988 u76 76),(R Z7088 u74 74),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨Z644,Z5237,Z644,Z644⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5756 u43 43) u107 107),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2668,(R Z6694 u116 116),Z2668,Z2668⟩,⟨(R Z4352 u91 91),(R Z7335 u85 85),(R Z4352 u91 91),(R Z4352 u91 91)⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5364 u43 43) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 Z1827 36),(R Z5864 u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 Z2951 121),(R Z6820 u85 85),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4662,Z7597,Z4662,Z4662⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4868 u43 43) u76 76) u107 107),Z247,Z247⟩,⟨Z1114,(R Z5482 u91 91),Z1114,Z1114⟩,⟨Z2145,Z6192,Z2145,Z2145⟩,⟨Z3443,(R Z6971 u85 85),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z428 65),Z5007,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5625,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z6468 u85 85),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z4056,(R Z7144 u74 74),Z4056,Z4056⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z5272,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5783 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2809 126),(R Z6731 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4408 u117 117),(R Z7425 u85 85),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩,⟨⟨Z873,(R (R Z5383 u43 43) u107 107),Z873,Z873⟩,⟨Z1893,Z5988,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6849,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4724,(R Z7653 u85 85),Z4724,Z4724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4740 u76 76),(R Z7667 u85 85),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),(R (R Z5388 u43 43) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1899,Z6000,Z1899,Z1899⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6855,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z270,(R (R (R Z4874 u43 43) u76 76) u107 107),Z270,Z270⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R Z5490 u91 91) u117 117),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6212,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3471,(R Z6976 u85 85),Z3471,Z3471⟩⟩,⟨⟨Z447,Z5016,Z447,Z447⟩,⟨(R Z1336 u94 94),Z5635,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 Z2512 57),(R Z6492 u85 85),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4072,(R (R Z7170 u74 74) u116 116),Z4072,Z4072⟩⟩,⟨⟨Z705,(R (R Z5280 u43 43) u107 107),Z705,Z705⟩,⟨(R u65 Z1694 65),(R (R Z5791 u43 43) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2818 126),(R Z6739 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4434 u43 43) u107 107),Z7443,(R (R Z4434 u43 43) u107 107),(R (R Z4434 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4780 u76 76) u117 117),(R (R Z7739 u28 28) u116 116),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),Z5415,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6044,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 Z3197 126),(R Z6884 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4924,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5515,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2262 36),Z6292,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3548,(R (R Z7041 u74 74) u85 85),Z3548,Z3548⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5043 u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1458,Z5715,Z1458,Z1458⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z6564 u28 28) u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4236,(R Z7227 u85 85),Z4236,Z4236⟩⟩,⟨⟨(R u71 Z745 71),Z5304,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,(R (R (R Z5811 u43 43) u107 107) u117 117),Z1746,Z1746⟩,⟨(R (R Z2872 u117 117) u127 127),Z6764,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4548,(R Z7504 u85 85),Z4548,Z4548⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4803 u76 76) u91 91),Z7769,(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),(R Z5436 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2016 71),(R Z6096 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3324,Z6903,Z3324,Z3324⟩⟩,⟨⟨Z334,Z4946,Z334,Z334⟩,⟨(R u84 Z1213 84),(R Z5568 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6358,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3823,(R (R Z7072 u28 28) u74 74),Z3823,Z3823⟩⟩,⟨⟨Z618,(R Z5211 u91 91),Z618,Z618⟩,⟨(R u63 Z1557 63),Z5738,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2656,Z6632,Z2656,Z2656⟩,⟨Z4296,Z7298,Z4296,Z4296⟩⟩,⟨⟨Z783,Z5332,Z783,Z783⟩,⟨(R Z1814 u100 100),Z5840,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6799,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4614 u43 43) u107 107),(R Z7564 u116 116),(R (R Z4614 u43 43) u107 107),(R (R Z4614 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4852 u76 76),(R Z7813 u116 116),(R Z162 u20 20)⟩,⟨Z1046,(R (R Z5469 u91 91) u117 117),Z1046,Z1046⟩,⟨(R u57 Z2089 57),(R Z6148 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,Z6937,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z368 71),Z4977,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),Z5611,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6424,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨(R Z4010 u76 76),(R (R Z7112 u74 74) u85 85),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨Z651,Z5245,Z651,Z651⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5764 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2677,(R Z6713 u74 74),Z2677,Z2677⟩,⟨(R Z4364 u91 91),(R Z7355 u28 28),(R Z4364 u91 91),(R Z4364 u91 91)⟩⟩,⟨⟨(R u1 Z825 1),(R Z5369 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1832 36),(R Z5960 u74 74),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u121 Z2956 121),Z6832,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4668,Z7612,Z4668,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4746 u76 76),(R Z7693 u28 28),(R u1 Z13 1)⟩,⟨Z899,Z5394,Z899,Z899⟩,⟨(R Z1921 u117 117),Z6008,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3071,Z6860,Z3071,Z3071⟩⟩,⟨⟨Z290,(R (R Z4885 u76 76) u117 117),Z290,Z290⟩,⟨(R u7 Z1132 7),(R Z5497 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6236,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3498,Z6985,Z3498,Z3498⟩⟩,⟨⟨Z456,(R (R Z5021 u43 43) u107 107),Z456,Z456⟩,⟨Z1352,(R Z5643 u117 117),Z1352,Z1352⟩,⟨(R u57 Z2525 57),Z6512,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨(R (R Z4088 u43 43) u107 107),Z7185,(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩,⟨⟨(R u7 Z714 7),Z5285,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R (R Z5796 u43 43) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2827 63),(R Z6745 u74 74),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R Z4453 u117 117),Z7453,(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4788 u76 76),(R (R Z7746 u28 28) u116 116),(R u65 Z31 65)⟩,⟨Z943,(R (R (R Z5422 u43 43) u91 91) u107 107),Z943,Z943⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6054 u85 85),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u63 Z3229 63),(R Z6888 u74 74),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4930,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1177 u85 85),Z5534,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6308,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3613,(R Z7049 u74 74),Z3613,Z3613⟩⟩,⟨⟨Z551,Z5195,Z551,Z551⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5720 u43 43) u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2608 u116 116),Z6580,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4244,(R Z7251 u28 28),Z4244,Z4244⟩⟩,⟨⟨(R u71 Z751 71),Z5310,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1758,Z5818,Z1758,Z1758⟩,⟨(R Z2876 u127 127),Z6772,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4568,(R Z7512 u28 28),Z4568,Z4568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4811 u76 76) u91 91),Z7779,(R u65 Z71 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5454 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2022 71),(R Z6112 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3351,Z6911,Z3351,Z3351⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4950,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u84 Z1220 84),(R Z5577 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2342 u110 110),Z6372,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3895 u76 76),(R Z7076 u74 74),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩,⟨⟨Z625,(R (R Z5218 u91 91) u117 117),Z625,Z625⟩,⟨Z1574,Z5744,Z1574,Z1574⟩,⟨(R Z2660 u116 116),(R Z6648 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4320 u91 91),(R Z7305 u116 116),(R Z4320 u91 91),(R Z4320 u91 91)⟩⟩,⟨⟨Z799,(R (R Z5343 u43 43) u107 107),Z799,Z799⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5850,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u57 Z2941 57),(R Z6808 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4628,(R Z7589 u28 28),Z4628,Z4628⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4859 u43 43) u76 76) u107 107),Z7827,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R (R (R Z5474 u43 43) u91 91) u107 107),Z1077,Z1077⟩,⟨(R u57 Z2102 57),(R (R Z6164 u74 74) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3413,(R Z6944 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z392 1),Z4985,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R Z5617 u43 43) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2454,Z6446,Z2454,Z2454⟩,⟨(R Z4022 u76 76),(R (R Z7129 u28 28) u74 74),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨Z657,Z5263,Z657,Z657⟩,⟨Z1640,Z5772,Z1640,Z1640⟩,⟨Z2731,(R Z6719 u85 85),Z2731,Z2731⟩,⟨Z4392,(R Z7381 u116 116),Z4392,Z4392⟩⟩,⟨⟨(R u65 Z845 65),Z5375,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z5974,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u121 Z2960 121),(R Z6841 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4688,(R (R Z7633 u28 28) u85 85),Z4688,Z4688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4768 u76 76),(R Z7703 u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),(R Z5399 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u40 Z1925 40),(R Z6022 u116 116),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3107,Z6866,Z3107,Z3107⟩⟩,⟨⟨Z294,(R Z4891 u76 76),Z294,Z294⟩,⟨(R u7 Z1141 7),(R (R Z5503 u91 91) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2254,Z6252,Z2254,Z2254⟩,⟨Z3505,(R (R Z6999 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z493,(R (R (R Z5025 u43 43) u107 107) u117 117),Z493,Z493⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5648 u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u121 Z2547 121),Z6532,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4108 u117 117),Z7195,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u7 Z722 7),Z5290,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1717,(R (R Z5800 u43 43) u107 107),Z1717,Z1717⟩,⟨(R u63 Z2836 63),Z6753,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4462,Z7464,Z4462,Z4462⟩⟩⟩,⟨⟨⟨Z35,(R Z4793 u76 76),(R Z7751 u28 28),Z35⟩,⟨(R Z969 u91 91),(R Z5426 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6064 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z6892 u74 74),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z326 71),Z4935,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1197,Z5545,Z1197,Z1197⟩,⟨Z2295,Z6324,Z2295,Z2295⟩,⟨Z3663,(R Z7057 u74 74),Z3663,Z3663⟩⟩,⟨⟨Z559,Z5200,Z559,Z559⟩,⟨Z1485,Z5727,Z1485,Z1485⟩,⟨Z2613,Z6600,Z2613,Z2613⟩,⟨Z4274,Z7257,Z4274,Z4274⟩⟩,⟨⟨Z770,(R Z5317 u91 91),Z770,Z770⟩,⟨(R Z1762 u100 100),Z5823,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2885,Z6784,Z2885,Z2885⟩,⟨(R (R Z4600 u43 43) u107 107),(R Z7527 u28 28),(R (R Z4600 u43 43) u107 107),(R (R Z4600 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4824 u76 76),(R Z7792 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5459 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R (R Z6122 u74 74) u85 85),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨Z3357,(R Z6920 u85 85),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z342 7),(R Z4956 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1225 84),Z5584,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2401,(R Z6394 u116 116),Z2401,Z2401⟩,⟨(R Z3976 u76 76),(R (R Z7083 u74 74) u85 85),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨Z631,Z5227,Z631,Z631⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5753 u43 43) u107 107),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2664 u116 116),(R Z6666 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R (R (R Z4336 u43 43) u91 91) u107 107),Z7323,(R (R (R Z4336 u43 43) u91 91) u107 107),(R (R (R Z4336 u43 43) u91 91) u107 107)⟩⟩,⟨⟨(R Z806 u76 76),Z5347,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5858 u117 117),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6816 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨Z4651,(R Z7594 u28 28),Z4651,Z4651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4864 u76 76) u117 117),(R Z7842 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z5478 u43 43) u91 91) u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2126 121),Z6180,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,Z6951,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z405 1),Z5002,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1282 u91 91),(R (R (R Z5621 u43 43) u107 107) u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6456 u28 28) u85 85),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z4038 u76 76),(R (R (R Z7135 u28 28) u74 74) u116 116),(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5269,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5779 u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6724,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R Z4405 u117 117),Z7416,(R Z4405 u117 117),(R Z4405 u117 117)⟩⟩,⟨⟨(R Z859 u85 85),Z5379,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1883,(R Z5982 u85 85),Z1883,Z1883⟩,⟨(R u121 Z2964 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4711 u117 117),(R (R Z7643 u28 28) u85 85),(R Z4711 u117 117),(R Z4711 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4775 u43 43) u76 76) u107 107),(R Z7733 u28 28),(R u65 Z22 65)⟩,⟨Z909,(R Z5404 u117 117),Z909,Z909⟩,⟨Z1956,(R Z6030 u74 74),Z1956,Z1956⟩,⟨(R Z3121 u116 116),Z6878,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z298,(R (R Z4898 u76 76) u117 117),Z298,Z298⟩,⟨(R u7 Z1148 7),Z5511,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2258,Z6268,Z2258,Z2258⟩,⟨Z3524,Z7019,Z3524,Z3524⟩⟩,⟨⟨(R Z518 u43 43),Z5036,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1435 84),Z5711,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2576,(R Z6544 u28 28),Z2576,Z2576⟩,⟨Z4215,(R Z7203 u85 85),Z4215,Z4215⟩⟩,⟨⟨(R u71 Z736 71),Z5298,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1726 36),(R (R Z5805 u43 43) u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u63 Z2843 63),Z6757,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z4531,(R Z7472 u116 116),Z4531,Z4531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4797 u76 76),(R (R Z7764 u28 28) u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),(R Z5432 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1993 7),Z6076,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3319,(R Z6898 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z330 71),Z4942,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1206,Z5559,Z1206,Z1206⟩,⟨Z2313,Z6348,Z2313,Z2313⟩,⟨Z3696,(R Z7062 u74 74),Z3696,Z3696⟩⟩,⟨⟨Z599,(R Z5204 u117 117),Z599,Z599⟩,⟨(R Z1499 u85 85),Z5732,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2632,Z6614,Z2632,Z2632⟩,⟨Z4286,(R Z7270 u116 116),Z4286,Z4286⟩⟩,⟨⟨Z777,(R Z5321 u91 91),Z777,Z777⟩,⟨(R u36 Z1771 36),Z5829,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2908,Z6790,Z2908,Z2908⟩,⟨(R (R (R Z4608 u43 43) u107 107) u117 117),Z7543,(R (R (R Z4608 u43 43) u107 107) u117 117),(R (R (R Z4608 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4835 u76 76),Z7800,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R Z5465 u91 91),Z1032,Z1032⟩,⟨(R u40 Z2044 40),(R (R Z6132 u28 28) u74 74),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3378,Z6925,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z362 71),(R Z4964 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,Z5601,Z1232,Z1232⟩,⟨(R Z2423 u43 43),Z6408,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨(R (R Z3992 u76 76) u91 91),(R (R Z7095 u74 74) u85 85),(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨Z646,(R (R Z5238 u43 43) u107 107),Z646,Z646⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5757 u43 43) u107 107) u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u36 Z2669 36),(R Z6704 u116 116),(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨(R (R Z4356 u91 91) u117 117),(R Z7336 u85 85),(R (R Z4356 u91 91) u117 117),(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨(R Z810 u76 76),Z5365,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1828 36),Z5866,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u121 Z2952 121),(R Z6822 u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4663,Z7598,Z4663,Z4663⟩⟩⟩,⟨⟨⟨Z265,(R (R (R Z4869 u43 43) u76 76) u107 107),Z265,Z265⟩,⟨Z1118,(R Z5483 u91 91),Z1118,Z1118⟩,⟨Z2151,(R Z6196 u28 28),Z2151,Z2151⟩,⟨Z3445,(R (R Z6972 u28 28) u85 85),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z430 65),Z5009,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5627,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6472 u85 85),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z4058,(R Z7146 u74 74),Z4058,Z4058⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z5273 u117 117),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u1 Z1677 1),(R Z5784 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2812 126),(R Z6732 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4412,(R Z7427 u85 85),Z4412,Z4412⟩⟩,⟨⟨Z882,(R (R Z5384 u43 43) u107 107),Z882,Z882⟩,⟨Z1894,(R Z5990 u28 28),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6850,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨(R Z4734 u76 76),(R Z7656 u85 85),(R Z4734 u76 76),(R Z4734 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4741 u76 76),(R (R Z7671 u85 85) u116 116),(R u1 Z7 1)⟩,⟨(R u84 Z892 84),Z5390,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1902,Z6002,Z1902,Z1902⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6856,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z271,(R (R Z4879 u76 76) u117 117),Z271,Z271⟩,⟨(R (R Z1127 u85 85) u94 94),(R Z5491 u91 91),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z2164,Z6224,Z2164,Z2164⟩,⟨Z3472,(R (R Z6980 u85 85) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z450,(R Z5017 u117 117),Z450,Z450⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5639 u117 117),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u57 Z2515 57),(R Z6496 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z4080,(R (R Z7172 u74 74) u116 116),Z4080,Z4080⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5792 u43 43) u107 107) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2821 u117 117),(R Z6740 u74 74),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4440,(R Z7446 u28 28),Z4440,Z4440⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4781 u76 76),(R Z7740 u28 28),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z5418 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6046,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 Z3204 126),(R Z6885 u74 74),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4926,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5517 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2280,Z6296,Z2280,Z2280⟩,⟨Z3550,(R Z7042 u74 74),Z3550,Z3550⟩⟩,⟨⟨Z547,Z5045,Z547,Z547⟩,⟨Z1459,(R (R Z5717 u43 43) u107 107),Z1459,Z1459⟩,⟨Z2596,(R Z6568 u28 28),Z2596,Z2596⟩,⟨(R Z4239 u117 117),(R Z7229 u85 85),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R u71 Z746 71),Z5305,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1755,(R (R (R Z5812 u43 43) u107 107) u117 117),Z1755,Z1755⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6769 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4562,(R Z7505 u85 85),Z4562,Z4562⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),Z7772,(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),(R Z5437 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2018 71),Z6100,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3325,(R Z6905 u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z335 7),Z4947,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),(R Z5573 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2334,Z6360,Z2334,Z2334⟩,⟨Z3854,(R Z7073 u74 74),Z3854,Z3854⟩⟩,⟨⟨Z620,(R Z5212 u91 91),Z620,Z620⟩,⟨(R u63 Z1560 63),(R Z5739 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2657,Z6638,Z2657,Z2657⟩,⟨(R Z4300 u117 117),Z7299,(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩,⟨⟨Z787,(R Z5336 u117 117),Z787,Z787⟩,⟨(R (R Z1815 u100 100) u107 107),Z5841,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6803,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4615 u43 43) u107 107),(R Z7571 u85 85),(R (R Z4615 u43 43) u107 107),(R (R Z4615 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4853 u76 76),(R Z7815 u116 116),(R u84 Z179 84)⟩,⟨Z1047,(R Z5470 u91 91),Z1047,Z1047⟩,⟨(R u57 Z2091 57),(R Z6156 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3388,Z6938,Z3388,Z3388⟩⟩,⟨⟨(R Z386 u104 104),Z4981,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1248 57),Z5612,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2451 u127 127),Z6428,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨(R Z4012 u76 76),(R Z7119 u74 74),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨Z652,(R (R Z5259 u43 43) u107 107),Z652,Z652⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5765,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u36 Z2678 36),Z6715,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z4372,Z7363,Z4372,Z4372⟩⟩,⟨⟨(R u1 Z828 1),Z5371,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1834 36),Z5964,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u121 Z2957 121),(R Z6837 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4679 u117 117),(R Z7616 u116 116),(R Z4679 u117 117),(R Z4679 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4747 u76 76) u117 117),(R (R Z7695 u28 28) u116 116),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z5395,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1922 u117 117),Z6014,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z6861 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z291,(R Z4886 u76 76),Z291,Z291⟩,⟨(R u7 Z1135 7),(R (R Z5499 u91 91) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6240,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3500,(R Z6990 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z458,(R (R Z5022 u43 43) u107 107),Z458,Z458⟩,⟨Z1358,Z5644,Z1358,Z1358⟩,⟨(R u121 Z2535 121),Z6524,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4092,Z7191,Z4092,Z4092⟩⟩,⟨⟨(R u7 Z716 7),Z5287,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R (R Z5797 u43 43) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2830 63),(R (R Z6746 u74 74) u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R Z4456 u117 117),Z7457,(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4789 u76 76),(R Z7747 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z944 84),(R Z5423 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1977,(R Z6056 u85 85),Z1977,Z1977⟩,⟨(R u63 Z3230 63),(R (R Z6889 u74 74) u85 85),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4931,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5538 u117 117),Z1182,Z1182⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6312 u28 28),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3642,(R (R Z7051 u74 74) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z553,Z5197,Z553,Z553⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z5721 u43 43) u107 107) u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2610 u116 116),Z6592,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4248,(R Z7253 u28 28),Z4248,Z4248⟩⟩,⟨⟨Z754,(R Z5313 u91 91),Z754,Z754⟩,⟨(R Z1759 u100 100),(R Z5819 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6777 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z4594 u43 43) u107 107),Z7513,(R (R Z4594 u43 43) u107 107),(R (R Z4594 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4813 u76 76),(R Z7780 u116 116),(R Z87 u74 74)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5455 u43 43) u91 91) u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2023 71),(R Z6114 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3352,Z6917,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z339 7),(R Z4952 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),Z5578,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2344 u110 110),Z6376,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3939 u43 43) u107 107),(R Z7078 u74 74),(R (R Z3939 u43 43) u107 107),(R (R Z3939 u43 43) u107 107)⟩⟩,⟨⟨Z626,(R Z5220 u91 91),Z626,Z626⟩,⟨Z1581,Z5745,Z1581,Z1581⟩,⟨(R Z2661 u116 116),Z6650,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R Z4328 u91 91),(R Z7308 u85 85),(R Z4328 u91 91),(R Z4328 u91 91)⟩⟩,⟨⟨Z800,Z5344,Z800,Z800⟩,⟨(R u36 Z1820 36),Z5854,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u57 Z2945 57),Z6811,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4636 u117 117),(R Z7590 u28 28),(R Z4636 u117 117),(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4860 u76 76),(R Z7828 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R (R (R Z5475 u43 43) u91 91) u107 107),Z1079,Z1079⟩,⟨(R u121 Z2115 121),(R Z6168 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3422,(R Z6947 u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z396 1),(R Z4987 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),(R (R Z5618 u43 43) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u40 Z2459 40),Z6448,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨(R Z4028 u76 76),(R (R Z7130 u28 28) u74 74),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨Z663,(R Z5264 u117 117),Z663,Z663⟩,⟨Z1649,Z5774,Z1649,Z1649⟩,⟨Z2735,Z6720,Z2735,Z2735⟩,⟨Z4396,(R Z7399 u85 85),Z4396,Z4396⟩⟩,⟨⟨(R u65 Z847 65),Z5376,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1838 36),Z5976,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u121 Z2961 121),(R Z6842 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4696 u117 117),(R Z7634 u85 85),(R Z4696 u117 117),(R Z4696 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4769 u76 76) u91 91),Z7715,(R u65 Z19 65)⟩,⟨(R u84 Z905 84),Z5400,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u40 Z1928 40),(R Z6024 u116 116),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6867 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z295,(R Z4892 u76 76),Z295,Z295⟩,⟨(R u7 Z1143 7),(R (R Z5504 u91 91) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2255,(R Z6256 u28 28),Z2255,Z2255⟩,⟨Z3517,Z7001,Z3517,Z3517⟩⟩,⟨⟨Z499,(R (R Z5026 u43 43) u107 107),Z499,Z499⟩,⟨(R (R Z1365 u28 28) u155 155),Z5650,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u121 Z2548 121),(R Z6536 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4112,Z7198,Z4112,Z4112⟩⟩,⟨⟨(R u7 Z723 7),Z5292,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1718,(R (R Z5802 u43 43) u107 107),Z1718,Z1718⟩,⟨(R u63 Z2839 63),(R Z6754 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4464,Z7465,Z4464,Z4464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4794 u76 76),(R (R Z7752 u28 28) u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),(R (R Z5427 u91 91) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6068,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z6893 u74 74),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4937 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1202,Z5549,Z1202,Z1202⟩,⟨Z2306,Z6328,Z2306,Z2306⟩,⟨Z3666,(R Z7059 u74 74),Z3666,Z3666⟩⟩,⟨⟨Z561,Z5201,Z561,Z561⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5728 u117 117),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2619,Z6602,Z2619,Z2619⟩,⟨Z4276,Z7262,Z4276,Z4276⟩⟩,⟨⟨Z771,(R (R (R Z5318 u43 43) u91 91) u107 107),Z771,Z771⟩,⟨Z1763,(R Z5824 u117 117),Z1763,Z1763⟩,⟨(R u40 Z2888 40),Z6785,(R u40 Z2888 40),(R u40 Z2888 40)⟩,⟨(R (R Z4602 u43 43) u107 107),(R (R Z7529 u28 28) u116 116),(R (R Z4602 u43 43) u107 107),(R (R Z4602 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4828 u76 76),(R Z7794 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R (R Z5460 u91 91) u117 117),Z1025,Z1025⟩,⟨(R u40 (R u36 Z2036 36) 40),(R (R Z6124 u74 74) u85 85),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z3372,Z6921,Z3372,Z3372⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4958 u91 91),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u84 Z1226 84),Z5598,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u63 Z2404 63),(R Z6396 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R Z3984 u76 76),(R Z7084 u74 74),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z635,(R Z5231 u117 117),Z635,Z635⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5754 u43 43) u107 107),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2665,(R Z6668 u116 116),Z2665,Z2665⟩,⟨(R Z4338 u91 91),(R Z7332 u85 85),(R Z4338 u91 91),(R Z4338 u91 91)⟩⟩,⟨⟨(R Z807 u76 76),Z5350,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5860,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u121 Z2949 121),Z6817,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4654,(R (R Z7595 u28 28) u116 116),Z4654,Z4654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4865 u76 76),(R Z7851 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z5479 u43 43) u91 91) u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2128 121),Z6184,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,Z6952,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z424 65),Z5005,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R (R Z5622 u43 43) u107 107),Z1288,Z1288⟩,⟨Z2487,(R Z6460 u85 85),Z2487,Z2487⟩,⟨(R Z4040 u76 76),(R Z7142 u74 74),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5270,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5780,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6725,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R Z4406 u117 117),Z7417,(R Z4406 u117 117),(R Z4406 u117 117)⟩⟩,⟨⟨Z864,Z5380,Z864,Z864⟩,⟨Z1885,(R Z5984 u85 85),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6847 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4712 u117 117),(R (R Z7648 u28 28) u85 85),(R Z4712 u117 117),(R Z4712 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4777 u76 76),(R Z7734 u28 28),(R u65 Z23 65)⟩,⟨Z910,Z5406,Z910,Z910⟩,⟨Z1957,(R Z6032 u74 74),Z1957,Z1957⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6879 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4899 u76 76) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R (R Z5512 u43 43) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2259 36),Z6272,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3545,(R Z7020 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R Z519 u43 43),Z5039,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1438 84),Z5712,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6548 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4220 u43 43) u107 107),Z7204,(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩,⟨⟨(R u71 Z739 71),(R Z5299 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1729,Z1729⟩,⟨Z2848,Z6758,Z2848,Z2848⟩,⟨(R Z4539 u117 117),(R Z7488 u116 116),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4799 u76 76) u91 91),(R Z7765 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),(R Z5433 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1995 7),Z6080,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3320,(R (R Z6899 u74 74) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4943 u43 43) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u20 20),Z5561,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6352,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3754,(R (R Z7066 u74 74) u116 116),Z3754,Z3754⟩⟩,⟨⟨Z606,Z5206,Z606,Z606⟩,⟨Z1553,(R Z5734 u117 117),Z1553,Z1553⟩,⟨Z2651,Z6620,Z2651,Z2651⟩,⟨Z4289,(R Z7276 u116 116),Z4289,Z4289⟩⟩,⟨⟨Z778,(R (R Z5323 u91 91) u117 117),Z778,Z778⟩,⟨(R Z1791 u43 43),(R Z5832 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6791 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R (R Z4610 u43 43) u107 107),Z7545,(R (R Z4610 u43 43) u107 107),(R (R Z4610 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4836 u76 76),(R Z7801 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,(R Z5466 u91 91),Z1038,Z1038⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z6136 u74 74),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨Z3382,Z6926,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z363 71),Z4966,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z5603,Z1235,Z1235⟩,⟨Z2429,(R Z6412 u28 28),Z2429,Z2429⟩,⟨(R Z3996 u76 76),(R Z7104 u74 74),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨Z647,Z5239,Z647,Z647⟩,⟨Z1606,(R (R Z5758 u43 43) u107 107),Z1606,Z1606⟩,⟨Z2671,Z6708,Z2671,Z2671⟩,⟨(R Z4360 u91 91),(R Z7337 u85 85),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩,⟨⟨(R u1 Z814 1),Z5366,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5869 u117 117),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u121 Z2953 121),(R Z6823 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4665,Z7602,Z4665,Z4665⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4870 u43 43) u76 76) u107 107),Z267,Z267⟩,⟨Z1121,(R (R Z5484 u91 91) u117 117),Z1121,Z1121⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6200,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3446,(R Z6973 u85 85),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z431 65),Z5010,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5628 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6484 u85 85),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z4060,(R (R Z7150 u74 74) u116 116),Z4060,Z4060⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5275,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1678 1),Z5786,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2813 126),(R Z6733 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4416,(R Z7428 u85 85),Z4416,Z4416⟩⟩,⟨⟨Z884,(R (R Z5385 u43 43) u107 107),Z884,Z884⟩,⟨Z1895,(R Z5992 u28 28),Z1895,Z1895⟩,⟨Z3018,Z6852,Z3018,Z3018⟩,⟨(R Z4735 u76 76),(R (R Z7658 u85 85) u116 116),(R Z4735 u76 76),(R Z4735 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29951 ok29951)
