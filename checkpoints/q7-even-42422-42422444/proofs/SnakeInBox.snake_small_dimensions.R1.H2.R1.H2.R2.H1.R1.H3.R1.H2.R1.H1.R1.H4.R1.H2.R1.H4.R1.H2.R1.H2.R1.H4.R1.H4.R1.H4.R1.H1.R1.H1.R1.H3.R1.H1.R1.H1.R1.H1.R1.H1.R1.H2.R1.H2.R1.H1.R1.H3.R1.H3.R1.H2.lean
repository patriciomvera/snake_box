import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s33130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348502523958) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 1035933474257109050) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300426) (lf 138004682096744) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958565) (lf 7969876227838769135638) (lf 958565) (lf 958565))) (node (node (lf 1138699) (lf 1080983766665396314) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 8855473095452583051340) (lf 95119232770189) (lf 95119232770189)) (node (lf 14094467220) (lf 972878683709308936) (lf 14094467220) (lf 14094467220)) (node (lf 3277089) (lf 882793493264105504) (lf 3277089) (lf 3277089))) (node (node (lf 11879456905) (lf 1008892085552283676) (lf 11879456905) (lf 11879456905)) (node (lf 101716973625493) (lf 137998105182220) (lf 101716973625493) (lf 101716973625493)) (node (lf 1585320401457315920) (lf 7231844329804901122060) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359063) (lf 1071965575314260038) (lf 3359063) (lf 3359063))) (node (node (lf 981871590588432522) (lf 8855337974269622157364) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13758963909) (lf 1130514568150859812) (lf 13758963909) (lf 13758963909)) (node (lf 13282160193960349040712) (lf 6493992585651732906004) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 1035913683047514123))) (node (node (node (lf 1138823) (lf 131948912001031) (lf 1138823) (lf 1138823)) (node (lf 15369412773) (lf 1035947767908483130) (lf 15369412773) (lf 15369412773)) (node (lf 129756131049668) (lf 7969660047360073564168) (lf 129756131049668) (lf 129756131049668)) (node (lf 2056429) (lf 8781650060673777647638) (lf 2056429) (lf 2056429))) (node (node (lf 81000834017453136196747268) (lf 1080989264223535204) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3154468903) (lf 8855473108646722584676) (lf 3154468903) (lf 3154468903)) (node (lf 8120901705) (lf 909801896888844296) (lf 8120901705) (lf 8120901705)) (node (lf 3440941) (lf 7969786163542802956324) (lf 3440941) (lf 3440941))) (node (node (lf 12013756563) (lf 918828887084285996) (lf 12013756563) (lf 12013756563)) (node (lf 3959775259) (lf 1130525562193559572) (lf 3959775259) (lf 3959775259)) (node (lf 15504007363) (lf 765688907835981836) (lf 15504007363) (lf 15504007363)) (node (lf 3457381) (lf 972885277557784644) (lf 3457381) (lf 3457381))) (node (node (lf 1302559) (lf 119852807700534) (lf 1302559) (lf 1302559)) (node (lf 127007486173379) (lf 1130534359494672422) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906480301) (lf 891794095449096212) (lf 15906480301) (lf 15906480301)) (lf 1008900883859898412))) (node (node (node (lf 1409392645) (lf 1116998270033264704) (lf 1409392645) (lf 1409392645)) (node (lf 11879637129) (lf 1117024657037197370) (lf 11879637129) (lf 11879637129)) (node (lf 14966972619) (lf 7305604282303086018568) (lf 14966972619) (lf 14966972619)) (node (lf 3514795) (lf 8191102050933888303130) (lf 3514795) (lf 3514795))) (node (node (lf 647199) (lf 8412490002516081475612) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 138002266234954) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558297154224275530) (lf 6493920523659648335884) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359035) (lf 7453376409769309945894) (lf 3359035) (lf 3359035))) (node (node (lf 86871553228934) (lf 9150449846254446313516) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362477601) (lf 1130534358420930582) (lf 4362477601) (lf 4362477601)) (node (lf 1892455) (lf 8781559983183671934988) (lf 1892455) (lf 1892455)) (node (lf 3441009) (lf 8781650087062056714310) (lf 3441009) (lf 3441009))) (node (node (lf 14966579351) (lf 981894675969933366) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 108864000139334) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957436039342) (lf 6125039690877872898070) (lf 131957436039342) (lf 131957436039342)) (lf 981883684142137396))) (node (node (node (lf 1105927) (lf 1035940073810214988) (lf 1105927) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 8265123239698251857992) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553901350691461298454544) (lf 6272640657369000624136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3260687) (lf 828753601639006240) (lf 3260687) (lf 3260687))) (node (node (lf 7600842271574581133446) (lf 864776894657544220) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174817457) (lf 1130525561388253192) (lf 16174817457) (lf 16174817457)) (node (lf 6510338139) (lf 7305586270103599759372) (lf 6510338139) (lf 6510338139)) (node (lf 3293511) (lf 909820588586516522) (lf 3293511) (lf 3293511))) (node (node (lf 1269787) (lf 1080962874132054068) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 1130494776672829472) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846534) (lf 7231817312605183361044) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3506557)) (node (node (lf 1008894837821505680) (lf 1117012562409111606) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 118760746303624) (lf 1130514570432561222) (lf 118760746303624) (lf 118760746303624)) (node (lf 811091) (lf 8781397859094644441110) (lf 811091) (lf 811091)) (lf 105562444922934)))) (node (node (node (node (lf 548869) (lf 112159514787898) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 981894675969933370) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 6272523563778688778248) (lf 44535388921925) (lf 44535388921925)) (node (lf 2039929) (lf 7969885235038023893014) (lf 2039929) (lf 2039929))) (node (node (lf 614411) (lf 1026943869671735392) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 8486511200076538052698) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973270551) (lf 7305793433487435923464) (lf 5973270551) (lf 5973270551)) (node (lf 3227941) (lf 891800694129475616) (lf 3227941) (lf 3227941))) (node (node (lf 1543675923) (lf 9150611967044938924060) (lf 1543675923) (lf 1543675923)) (node (lf 101167217803412) (lf 1130485979774369812) (lf 101167217803412) (lf 101167217803412)) (node (lf 15101313240) (lf 720652913172807692) (lf 15101313240) (lf 15101313240)) (node (lf 3391835) (lf 122058139484240) (lf 3391835) (lf 3391835))) (node (node (lf 15944730714125) (lf 8412697181293080428596) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571875973) (lf 1130534359360454692) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076801099) (lf 747678907372978196) (lf 61030076801099) (lf 61030076801099)) (lf 1116978478823964700))) (node (node (node (lf 1204363) (lf 136347495383051) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1026943867054456890) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 6272568599774962565128) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 6272613645666841002010) (lf 3162371) (lf 3162371))) (node (node (lf 6346382602072256233604) (lf 126450951569419) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 9150666049822886068324) (lf 7449468967) (lf 7449468967)) (node (lf 8120967257) (lf 999873890375827464) (lf 8120967257) (lf 8120967257)) (node (lf 3178801) (lf 7305676356389798494246) (lf 3178801) (lf 3178801))) (node (node (lf 3557007381) (lf 94565113970732) (lf 3557007381) (lf 3557007381)) (node (lf 532539) (lf 1130493676490096662) (lf 532539) (lf 532539)) (node (lf 57731139264549) (lf 8781415867995595816972) (lf 57731139264549) (lf 57731139264549)) (node (lf 3309929) (lf 999906876395864132) (lf 3309929) (lf 3309929))) (node (node (lf 6375612447) (lf 7114014774) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177416278150) (lf 1130514568553513002) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584211051) (lf 909808493958610964) (lf 7584211051) (lf 7584211051)) (lf 94567328989228))) (node (node (node (lf 4630683653) (lf 1026930675263766600) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 8265123235300205346880) (lf 12416491657) (lf 12416491657)) (node (lf 16040845519) (lf 828750301493461000) (lf 16040845519) (lf 16040845519)) (node (lf 3227913) (lf 7305676349792728727578) (lf 3227913) (lf 3227913))) (node (node (lf 1302673) (lf 8043591149838238384156) (lf 1302673) (lf 1302673)) (node (lf 11216124835161333678096) (lf 1130484879457419272) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12765570287405265141786) (lf 7453151215494289850380) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244351) (lf 909818391173873702) (lf 3244351) (lf 3244351))) (node (node (lf 1543675913) (lf 8486511174787770613804) (lf 1543675913) (lf 1543675913)) (node (lf 12953452704) (lf 1130496975293464602) (lf 12953452704) (lf 12953452704)) (node (lf 61029808365607) (lf 6272568606372032331796) (lf 61029808365607) (lf 61029808365607)) (node (lf 3252619) (lf 1071967769371410506) (lf 3252619) (lf 3252619))) (node (node (lf 4362346525) (lf 109958276907062) (lf 4362346525) (lf 4362346525)) (node (lf 57729259970569) (lf 16845832272) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856913489) (lf 7231844335302459260950) (lf 62129856913489) (lf 62129856913489)) (lf 1035926877187244043))) (node (node (node (lf 581639) (lf 1080976070084001868) (lf 581639) (lf 581639)) (node (lf 94569476931722) (lf 8855464086054305038408) (lf 94569476931722) (lf 94569476931722)) (node (lf 1794259) (lf 747672311913824264) (lf 1794259) (lf 1794259)) (node (lf 3490073) (lf 7305703374689027883040) (lf 3490073) (lf 3490073))) (node (node (lf 3288473613) (lf 1116978477548388380) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 1130484879725854732) (lf 3691421747) (lf 3691421747)) (node (lf 778319) (lf 5903651734897633214476) (lf 778319) (lf 778319)) (node (lf 3342667) (lf 972878686393663536) (lf 3342667) (lf 3342667))) (node (node (lf 50031738707987) (lf 1008905279020417076) (lf 50031738707987) (lf 50031738707987)) (node (lf 8338874188302428700867) (lf 1130511269347491872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720617126) (lf 7969687075554907602964) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408255)) (node (node (lf 1335331) (lf 1117018059967332406) (lf 1335331) (lf 1335331)) (node (lf 50032947060803) (lf 1130534361642156102) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056439) (lf 7969759134248457289750) (lf 2056439) (lf 2056439)) (lf 112159514787894)))) (node (node (node (node (lf 548883) (lf 123154362794042) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 1080973869248479290) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1495239061920104516) (lf 8190984947447971807240) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905775325369) (lf 8191264178321450680342) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1663115) (lf 1080987065200279648) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907596) (lf 1035947768177016922) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1540282755513466950) (lf 8191237149027105013768) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3227943) (lf 8191327234213792120864) (lf 3227943) (lf 3227943))) (node (node (lf 5570256915) (lf 9150666010240467468316) (lf 5570256915) (lf 5570256915)) (node (lf 1396146124410372118) (lf 1130494775867523092) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15101264032) (lf 738667311682322444) (lf 15101264032) (lf 15101264032)) (node (lf 3318163) (lf 1071975470918910040) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397517) (lf 8486529193584326639668) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412634141899923931268) (lf 138001058676774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1630363545429098538) (lf 792714903646765076) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 94567328596012))) (node (node (node (lf 1597587) (lf 900825487919087680) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1117015860944044090) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 7453160220494521352200) (lf 7449747535) (lf 7449747535)) (node (lf 3252619) (lf 7305631313796454940698) (lf 3252619) (lf 3252619))) (node (node (lf 7527046286980775231620) (lf 1117019159478976523) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 137997837049864) (lf 16040468655) (lf 16040468655)) (node (lf 16711885001) (lf 999873891047030792) (lf 16711885001) (lf 16711885001)) (node (lf 3326257) (lf 882806693175001126) (lf 3326257) (lf 3326257))) (node (node (lf 12147990677) (lf 900814488306401324) (lf 12147990677) (lf 12147990677)) (node (lf 3959873567) (lf 101165137043478) (lf 3959873567) (lf 3959873567)) (node (lf 13134604253569890156580) (lf 792710507210866700) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3441003) (lf 8781560015069509140550) (lf 3441003) (lf 3441003))) (node (node (lf 253975) (lf 918839882200645686) (lf 253975) (lf 253975)) (node (lf 57729259987013) (lf 1130534359763107882) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211023) (lf 1071938082557263892) (lf 7584211023) (lf 7584211023)) (lf 1116987274916986924))) (node (node (node (lf 11074084997) (lf 1080973869248479243) (lf 11074084997) (lf 11074084997)) (node (lf 101166211170440) (lf 8855419045659984740416) (lf 101166211170440) (lf 101166211170440)) (node (lf 53331750395977) (lf 7969714090555602108424) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195149) (lf 101165405175834) (lf 3195149) (lf 3195149))) (node (node (lf 1433739) (lf 864776894657511452) (lf 1433739) (lf 1433739)) (node (lf 16174686383) (lf 1130493675550572552) (lf 16174686383) (lf 16174686383)) (node (lf 120410684874907) (lf 666609717644263436) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 8781650069469870669862) (lf 3547567) (lf 3547567))) (node (node (lf 5972877321) (lf 98959939256372) (lf 5972877321) (lf 5972877321)) (node (lf 4765294659) (lf 1130512368456482842) (lf 4765294659) (lf 4765294659)) (node (lf 13208364209916567371814) (lf 675621313334919188) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3539321) (lf 1071975465952804952) (lf 3539321) (lf 3539321))) (node (node (lf 87046201075363972919820304) (lf 1035940071326974006) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57730333745161) (lf 16845832296) (lf 57730333745161) (lf 57730333745161)) (node (lf 1657386792662138960) (lf 7969714098252183502870) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 1080962875944468532))) (node (node (node (lf 1630343) (lf 1008926172627337306) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 9150620998433449492552) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 7453250292487068925960) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 8781442900588476366880) (lf 3277083) (lf 3277083))) (node (node (lf 5435957257) (lf 8486403079600620503068) (lf 5435957257) (lf 5435957257)) (node (lf 12148170915) (lf 1130493675819008012) (lf 12148170915) (lf 12148170915)) (node (lf 123160269373598) (lf 6493947545257412608012) (lf 123160269373598) (lf 123160269373598)) (node (lf 3490125) (lf 909834889216999492) (lf 3490125) (lf 3490125))) (node (node (lf 85232590957989897410068490) (lf 8043645206227906461748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 1130525562998865952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 828750302298767380) (lf 57731273498697) (lf 57731273498697)) (lf 136348770959367)) (node (node (lf 6644080675) (lf 131948912394294) (lf 6644080675) (lf 6644080675)) (node (lf 99739700883462732043010058) (lf 1130534361910591562) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 909828289865531414) (lf 2056419) (lf 2056419)) (lf 123154631229494)))) (node (node (node (node (lf 1138821) (lf 7114014727) (lf 1138821) (lf 1138821)) (node (lf 125906229436579) (lf 112157300195386) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886871749) (lf 828743704423596040) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905708208312) (lf 8191327228716233981974) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 80999653353768227677749252) (lf 1035953265466703883) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 9150612004428334268512) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 7969885227341442498568) (lf 1777753) (lf 1777753)) (node (lf 3195179) (lf 828753601907441700) (lf 3195179) (lf 3195179))) (node (node (lf 14161191059) (lf 9150395803058917769260) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 1130511268542185492) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 828755799320117260) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 8191246189211708604484) (lf 3514795) (lf 3514795))) (node (node (lf 87971467575444) (lf 9150666023434607001652) (lf 87971467575444) (lf 87971467575444)) (node (lf 6912794691) (lf 137999850012710) (lf 6912794691) (lf 6912794691)) (node (lf 16175177933) (lf 972878684514615316) (lf 16175177933) (lf 16175177933)) (lf 981879282806915083))) (node (node (node (lf 872488965) (lf 105560230330375) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 1080990361923141690) (lf 11879637157) (lf 11879637157)) (node (lf 6375989319) (lf 675614717875765256) (lf 6375989319) (lf 6375989319)) (node (lf 3326211) (lf 6493992588950267789338) (lf 3326211) (lf 3326211))) (node (node (lf 647185) (lf 136348770959466) (lf 647185) (lf 647185)) (node (lf 1071953480082866342) (lf 137999850315814) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 52232909905995) (lf 5903624713299868942348) (lf 52232909905995) (lf 52232909905995)) (node (lf 3473717) (lf 972878685722574886) (lf 3473717) (lf 3473717))) (node (node (lf 3691241495) (lf 94565114003500) (lf 3691241495) (lf 3691241495)) (node (lf 450607) (lf 1130514567211335702) (lf 450607) (lf 450607)) (node (lf 129757741858980) (lf 999900281742016524) (lf 129757741858980) (lf 129757741858980)) (node (lf 3285391) (lf 8191327255104513048646) (lf 3285391) (lf 3285391))) (node (node (lf 10805829783) (lf 1035933474257109046) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453641) (lf 138000521101360) (lf 44535120453641) (lf 44535120453641)) (node (lf 110620845065368920025317422) (lf 6125012669280108625942) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 900818890580885556))) (node (node (node (lf 13221601413) (lf 981896878281670732) (lf 13221601413) (lf 13221601413)) (node (lf 32438747504683) (lf 8855473088855513284672) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192721) (lf 6493992579054663139336) (lf 62128917192721) (lf 62128917192721)) (node (lf 3326221) (lf 882790196339834906) (lf 3326221) (lf 3326221))) (node (node (lf 1695879) (lf 1008892084880850972) (lf 1695879) (lf 1695879)) (node (lf 16174686381) (lf 138001058430984) (lf 16174686381) (lf 16174686381)) (node (lf 1126020317460381850) (lf 6051207673089068548108) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3342661) (lf 101166478917674) (lf 3342661) (lf 3342661))) (node (node (lf 5972959241) (lf 1008905279020384308) (lf 5972959241) (lf 5972959241)) (node (lf 13624713411) (lf 1130525562596212762) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 5903651739295679725588) (lf 135805726941383) (lf 135805726941383)) (lf 3391869)) (node (node (lf 106113677893777) (lf 1026940568519524406) (lf 106113677893777) (lf 106113677893777)) (node (lf 119310502109321) (lf 138001863278660) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507124990128) (lf 6493992586751244533782) (lf 132507124990128) (lf 132507124990128)) (lf 3892756491))) (node (node (node (lf 9731907717) (lf 1035947770391609434) (lf 9731907717) (lf 9731907717)) (node (lf 1351106279510458380) (lf 9150593979034708475980) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14564237461) (lf 882806691161735176) (lf 14564237461) (lf 14564237461)) (node (lf 3522845) (lf 972878685319921696) (lf 3522845) (lf 3522845))) (node (node (lf 9731940489) (lf 8412697168098940895260) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703188) (lf 138001058463756) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1843297) (lf 7453178237092054122508) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 1071964475802632260) (lf 3244369) (lf 3244369))) (node (node (lf 711654513434574986) (lf 9150449850652492824628) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13490495683) (lf 1130496975964553252) (lf 13490495683) (lf 13490495683)) (node (lf 66528037642341) (lf 720657309608706068) (lf 66528037642341) (lf 66528037642341)) (lf 85771235573788)) (node (node (lf 11208532131) (lf 918839882200645690) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 138004682096720) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 101165136936982) (lf 1859763) (lf 1859763)) (lf 7113981963))))) (node (node (node (node (node (lf 90117) (lf 136348770959414) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 105560230330426) (lf 12013854883) (lf 12013854883)) (node (lf 981896882577490058) (lf 5460866824533992112136) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958517) (lf 8191237156723686408214) (lf 958517) (lf 958517))) (node (node (lf 106507) (lf 1117012562409111563) (lf 106507) (lf 106507)) (node (lf 130303739125925) (lf 9150621000632472748108) (lf 130303739125925) (lf 130303739125925)) (node (lf 14497120404) (lf 999900281473581064) (lf 14497120404) (lf 14497120404)) (node (lf 3326241) (lf 882793494874718240) (lf 3326241) (lf 3326241))) (node (node (lf 11879587985) (lf 9150593952646429409308) (lf 11879587985) (lf 11879587985)) (node (lf 101167217918116) (lf 1130525561656688652) (lf 101167217918116) (lf 101167217918116)) (node (lf 1585320401457315872) (lf 7305631306099873546252) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424599) (lf 111063023091786) (lf 3424599) (lf 3424599))) (node (node (lf 1286173) (lf 8486421107193269551156) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 137999715794980) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282196222757368004680) (lf 738671708118220820) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 85771235967004))) (node (node (node (lf 1204359) (lf 131950724382778) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 119853881704506) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713499443340) (lf 8191020976244990836744) (lf 112713499443340) (lf 112713499443340)) (node (lf 2048236) (lf 1071939182069088278) (lf 2048236) (lf 2048236))) (node (node (lf 112710479093893) (lf 1117018060974129252) (lf 112710479093893) (lf 112710479093893)) (node (lf 385067) (lf 9150621013826612281444) (lf 385067) (lf 385067)) (node (lf 729161) (lf 8191264170624869285896) (lf 729161) (lf 729161)) (node (lf 3457325) (lf 792723701350400036) (lf 3457325) (lf 3457325))) (node (node (lf 14161240211) (lf 981879282806997036) (lf 14161240211) (lf 14161240211)) (node (lf 1414162721943142426) (lf 1130534358286712852) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 7969759128750899150860) (lf 15504007331) (lf 15504007331)) (node (lf 3539301) (lf 999906875724660804) (lf 3539301) (lf 3539301))) (node (node (lf 2214846491) (lf 123151745237046) (lf 2214846491) (lf 2214846491)) (node (lf 927851487757353094) (lf 1130500274902138922) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1080994217999302828) (lf 7969885233938512265236) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1026915279751708683))) (node (node (node (lf 2483134469) (lf 981894675969933323) (lf 2483134469) (lf 2483134469)) (node (lf 12416508041) (lf 8265042170506912530496) (lf 12416508041) (lf 12416508041)) (node (lf 16040714443) (lf 693629114774667272) (lf 16040714443) (lf 16040714443)) (node (lf 3383707) (lf 6494019610548032061466) (lf 3383707) (lf 3383707))) (node (node (lf 81605370723245044590002182) (lf 8855211860285916020764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 16845283408) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558297154224275482) (lf 828743704692031500) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440955) (lf 7969885243834116915238) (lf 3440955) (lf 3440955))) (node (node (lf 10134634630) (lf 9150485875051465343020) (lf 10134634630) (lf 10134634630)) (node (lf 106115288670369) (lf 1130491477735243802) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 5682272796012252938260) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457393) (lf 999910174259544138) (lf 3457393) (lf 3457393))) (node (node (lf 999887088878043286) (lf 1008916274136809526) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 57729796874309) (lf 138001998348358) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080995317645164718) (lf 6272613643467817746454) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1008905279020367883))) (node (node (node (lf 73735) (lf 112157300195339) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 9150593976835685220424) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461164236816) (lf 828753600028393480) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3293455) (lf 7305676353091263610912) (lf 3293455) (lf 3293455))) (node (node (lf 1187857) (lf 918820090991296540) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 137997836943368) (lf 16174686353) (lf 16174686353)) (node (lf 794719) (lf 675616915288408076) (lf 794719) (lf 794719)) (node (lf 3342663) (lf 8191264189316566958122) (lf 3342663) (lf 3342663))) (node (node (lf 50029725442067) (lf 1116991671687888948) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235342531) (lf 1130496975696117792) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720846502) (lf 7305604288900155785236) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539325)) (node (node (lf 1008911880453079196) (lf 123152416636982) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 118760746287240) (lf 138001997496390) (lf 118760746287240) (lf 118760746287240)) (node (lf 811059) (lf 6494019608349008805910) (lf 811059) (lf 811059)) (lf 109960223064118)))) (node (node (node (node (lf 286731) (lf 119855827861562) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 1008916274136809530) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 6493884492663606050824) (lf 44535388921869) (lf 44535388921869)) (node (lf 1693419988130267224) (lf 8191246163922941165590) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1155211) (lf 1035951066443415563) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 1008926170412744794) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376022039) (lf 7453367386077380771848) (lf 6376022039) (lf 6376022039)) (node (lf 3326245) (lf 999887084515360800) (lf 3326245) (lf 3326245))) (node (node (lf 1812111379) (lf 8855473069064303984668) (lf 1812111379) (lf 1812111379)) (node (lf 3691405351) (lf 1130488178797658132) (lf 3691405351) (lf 3691405351)) (node (lf 123709958062240) (lf 6272631652368769122316) (lf 123709958062240) (lf 123709958062240)) (node (lf 3440987) (lf 12348883024) (lf 3440987) (lf 3440987))) (node (node (lf 18143888187405) (lf 8486484157588052852788) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369609413) (lf 1130496976098770982) (lf 15369609413) (lf 15369609413)) (node (lf 61030076604459) (lf 6494019607249497178132) (lf 61030076604459) (lf 61030076604459)) (lf 810742494416699403))) (node (node (node (lf 1335435) (lf 136348770959418) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 1035951066443415610) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465227) (lf 828744803935240200) (lf 5436465227) (lf 5436465227)) (node (lf 3187075) (lf 6493974574551758274586) (lf 3187075) (lf 3187075))) (node (node (lf 7526974222789667537028) (lf 126453166194790) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 909359) (lf 1117019159479009382) (lf 909359) (lf 909359)) (node (lf 8120901705) (lf 74773770665992) (lf 8120901705) (lf 8120901705)) (node (lf 3211569) (lf 8191120071929467584550) (lf 3211569) (lf 3211569))) (node (node (lf 10537312403) (lf 1080958476085542956) (lf 10537312403) (lf 10537312403)) (node (lf 532535) (lf 1130494776001740822) (lf 532535) (lf 532535)) (node (lf 57731139018789) (lf 828759097855049740) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342697) (lf 909835981749305414) (lf 3342697) (lf 3342697))) (node (node (lf 2080595991) (lf 131948912001078) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 138000118448170) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929871) (lf 972858889278717972) (lf 62129856929871) (lf 62129856929871)) (lf 1080958476085461003))) (node (node (node (lf 4630814725) (lf 1026930672914726923) (lf 4630814725) (lf 4630814725)) (node (lf 12416589961) (lf 8412697187890150195264) (lf 12416589961) (lf 12416589961)) (node (lf 1071978770998051014) (lf 7231844327605877866504) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3293449) (lf 7453250302382673575962) (lf 3293449) (lf 3293449))) (node (node (lf 1433745) (lf 8855247889082935050268) (lf 1433745) (lf 1433745)) (node (lf 11216124835161333661712) (lf 1130485978969063432) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 122610245066955) (lf 666609716033650700) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277119) (lf 8781559997477323096102) (lf 3277119) (lf 3277119))) (node (node (lf 5972877333) (lf 8855446056262632734764) (lf 5972877333) (lf 5972877333)) (node (lf 106115221553312) (lf 1130500273828397082) (lf 106115221553312) (lf 106115221553312)) (node (lf 56631493189671) (lf 828744804740546580) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408249) (lf 118754235842640) (lf 3408249) (lf 3408249))) (node (node (lf 6509830173) (lf 1080973869248479286) (lf 6509830173) (lf 6509830173)) (node (lf 57730333810761) (lf 138003206307928) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856913457) (lf 7305631311597431685142) (lf 62129856913457) (lf 62129856913457)) (lf 98963160465419))) (node (node (node (lf 1122439) (lf 1117004866834595916) (lf 1122439) (lf 1122439)) (node (lf 95668988559498) (lf 9150611991234194735176) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728707) (lf 8781397851398063046664) (lf 1728707) (lf 1728707)) (node (lf 3162395) (lf 792721500716531744) (lf 3162395) (lf 3162395))) (node (node (lf 5435957261) (lf 7379562406379015110684) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 1130485979237498892) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195727) (lf 6051225687487578062860) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375437) (lf 999895880608383024) (lf 3375437) (lf 3375437))) (node (node (lf 85231410240267290920763402) (lf 98963160514612) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 1130512368859136032) (lf 1613893) (lf 1613893)) (node (lf 9076870067985174806694) (lf 693635713455046676) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441023)) (node (node (lf 2617548835) (lf 126450951569462) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 138002265931850) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 8191120063133374562326) (lf 2023651) (lf 2023651)) (lf 119856096297014)))) (node (node (node (node (lf 548899) (lf 123154631229498) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 1117002666804314170) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12248998395249496195084) (lf 630578721601978376) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712122584) (lf 972859988790345750) (lf 16712122584) (lf 16712122584))) (node (node (lf 1155085) (lf 1117015861950873696) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 8855473103149164445786) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1540282755513466902) (lf 882780300735184904) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3309863) (lf 972865487422292000) (lf 3309863) (lf 3309863))) (node (node (lf 10134659219) (lf 7527082324569524437036) (lf 10134659219) (lf 10134659219)) (node (lf 12953526453) (lf 1130496974890811412) (lf 12953526453) (lf 12953526453)) (node (lf 1859683) (lf 828753600296828940) (lf 1859683) (lf 1859683)) (node (lf 3375457) (lf 1071978769453793374) (lf 3375457) (lf 3375457))) (node (node (lf 86322065875085) (lf 8855464075059188760628) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1130511269750145062) (lf 1630279) (lf 1630279)) (node (lf 1630363545428901930) (lf 882806691967041556) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 900814488306286599))) (node (node (node (lf 1597603) (lf 981890281211904064) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 125351439925306) (lf 15503515811) (lf 15503515811)) (node (lf 5302214727) (lf 675614716265152520) (lf 5302214727) (lf 5302214727)) (node (lf 3260675) (lf 7453205266386399789082) (lf 3260675) (lf 3260675))) (node (node (lf 139275) (lf 131948912394251) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 137998105485324) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930377) (lf 8781650052977196253192) (lf 136904298930377) (lf 136904298930377)) (node (lf 3375413) (lf 891813892429758502) (lf 3375413) (lf 3375413))) (node (node (lf 12147925125) (lf 918828887084318764) (lf 12147925125) (lf 12147925125)) (node (lf 483383) (lf 138001058545686) (lf 483383) (lf 483383)) (node (lf 13134604255219358924836) (lf 882806691430170636) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3457387) (lf 972886377069412422) (lf 3457387) (lf 3457387))) (node (node (lf 6375596055) (lf 981890277923356726) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 138001058758704) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960551) (lf 972858890352525332) (lf 7449960551) (lf 7449960551)) (lf 98965106638900))) (node (node (node (lf 13221568645) (lf 1080973871060746312) (lf 13221568645) (lf 13221568645)) (node (lf 101166882275464) (lf 1008911876761583680) (lf 101166882275464) (lf 101166882275464)) (node (lf 62127843418185) (lf 8191075019440519381000) (lf 62127843418185) (lf 62127843418185)) (node (lf 3244301) (lf 999900282681540634) (lf 3244301) (lf 3244301))) (node (node (lf 1695883) (lf 900805692213346332) (lf 1695883) (lf 1695883)) (node (lf 132504104607919) (lf 1130494775062216712) (lf 132504104607919) (lf 132504104607919)) (node (lf 1126021967331868874) (lf 8781316788803793485836) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178821) (lf 7969786166841337839658) (lf 3178821) (lf 3178821))) (node (node (lf 2214764553) (lf 864790088797044788) (lf 2214764553) (lf 2214764553)) (node (lf 5033730115) (lf 1130514567479771162) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 7969669061156398088212) (lf 131407143526599) (lf 131407143526599)) (node (lf 3187075) (lf 1071978764487688286) (lf 3187075) (lf 3187075))) (node (node (lf 106113677910173) (lf 112157300195382) (lf 106113677910173) (lf 106113677910173)) (node (lf 119310502125765) (lf 138004682702958) (lf 119310502125765) (lf 119310502125765)) (node (lf 1657386792662138928) (lf 8191075027137100775446) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1116991672695062580))) (node (node (node (lf 1122313) (lf 1026940568519524363) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 1080973869248757832) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564352197) (lf 8191120055436793167880) (lf 14564352197) (lf 14564352197)) (node (lf 3293467) (lf 882806692772347936) (lf 3293467) (lf 3293467))) (node (node (lf 3288604689) (lf 8855355975473992138780) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 1130494775330652172) (lf 12148170899) (lf 12148170899)) (node (lf 1008928926708908190) (lf 828747003226963980) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3539277) (lf 107764488208452) (lf 3539277) (lf 3539277))) (node (node (lf 87421711769747) (lf 8412580087702768582708) (lf 87421711769747) (lf 87421711769747)) (node (lf 11953940559313576148996) (lf 137999447556128) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642343) (lf 7231844334202947633172) (lf 66528037642343) (lf 66528037642343)) (lf 774704907143184412)) (node (node (lf 2886000675) (lf 136347495776310) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 138003205521488) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 101165136740374) (lf 2056403) (lf 2056403)) (lf 126452897726518)))) (node (node (node (node (lf 1204357) (lf 9060565050) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 1117004865827602490) (lf 12148121765) (lf 12148121765)) (node (lf 112713566560397) (lf 7305577260705321746440) (lf 112713566560397) (lf 112713566560397)) (node (lf 16711876792) (lf 972859989864153110) (lf 16711876792) (lf 16711876792))) (node (node (lf 81000833945388945089052676) (lf 125351439925259) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 1080987063388291168) (lf 3288719399) (lf 3288719399)) (node (lf 6510288969) (lf 8191246156226359771144) (lf 6510288969) (lf 6510288969)) (node (lf 3244331) (lf 7453250307880231714852) (lf 3244331) (lf 3244331))) (node (node (lf 10403111059) (lf 94561892745260) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261812) (lf 1130512368053829652) (lf 136352328261812) (lf 136352328261812)) (node (lf 15504023779) (lf 7231889365801174908940) (lf 15504023779) (lf 15504023779)) (node (lf 3375461) (lf 891820485338775620) (lf 3375461) (lf 3375461))) (node (node (lf 87971467575436) (lf 105557411708982) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217785703672605851654) (lf 1130522264866586662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 999900282278887444) (lf 16175177901) (lf 16175177901)) (lf 981879286095626284))) (node (node (node (lf 1409359877) (lf 105562445267008) (lf 1409359877) (lf 1409359877)) (node (lf 12416508069) (lf 1117019159478976570) (lf 12416508069) (lf 12416508069)) (node (lf 7449731143) (lf 6272586614173472079880) (lf 7449731143) (lf 7449731143)) (node (lf 3350935) (lf 6272640667264605274138) (lf 3350935) (lf 3350935))) (node (node (lf 385035) (lf 1117024657037197323) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 138000118751274) (lf 1450033) (lf 1450033)) (node (lf 52232909905947) (lf 6051198665889813790732) (lf 52232909905947) (lf 52232909905947)) (node (lf 3506485) (lf 999900283486847014) (lf 3506485) (lf 3506485))) (node (node (lf 253975) (lf 1116987273641410604) (lf 253975) (lf 253975)) (node (lf 450591) (lf 137998776270870) (lf 450591) (lf 450591)) (node (lf 125909249589412) (lf 7453367388276404027404) (lf 125909249589412) (lf 125909249589412)) (node (lf 3309935) (lf 972886378143219782) (lf 3309935) (lf 3309935))) (node (node (lf 14966595743) (lf 105560230330422) (lf 14966595743) (lf 14966595743)) (node (lf 57730333745223) (lf 1130525564072607792) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957436235982) (lf 6272586621870053474326) (lf 131957436235982) (lf 131957436235982)) (lf 900818886352863243))) (node (node (node (lf 11074183301) (lf 1026932871938015243) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 1080969471202246720) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553310987325458780586000) (lf 7305649318299359805448) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162383) (lf 891797395594592282) (lf 3162383) (lf 3162383))) (node (node (lf 1433759) (lf 1035913683047727132) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 1130512367248523272) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956382669815962) (lf 6272568601973985820684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162439) (lf 1071957877793341482) (lf 3162439) (lf 3162439))) (node (node (lf 1261056276323024916) (lf 1026919677798301748) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 14161584323) (lf 137999044902938) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 6051225691885624573972) (lf 135805726941351) (lf 135805726941351)) (lf 3416479)) (node (node (lf 123708011454621) (lf 1035947767908483126) (lf 123708011454621) (lf 123708011454621)) (node (lf 972888033719779464) (lf 1130522266879852612) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507124990128) (lf 8191093041535610290198) (lf 132507124990128) (lf 132507124990128)) (lf 9328607286))) (node (node (node (lf 13490004101) (lf 119853881704459) (lf 13490004101) (lf 13490004101)) (node (lf 1351104630041640972) (lf 8486529206778466173004) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14497235140) (lf 891813890416492552) (lf 14497235140) (lf 14497235140)) (node (lf 3178785) (lf 999900283084193824) (lf 3178785) (lf 3178785))) (node (node (lf 10805715085) (lf 8486484144393913319452) (lf 10805715085) (lf 10805715085)) (node (lf 11363716796102272647188) (lf 1130511268005314572) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690018385) (lf 693631315408535564) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260753) (lf 108863999836230) (lf 3260753) (lf 3260753))) (node (node (lf 8043492070650799079562) (lf 7527172400960118521908) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907571876035) (lf 1130500274499485732) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454227529) (lf 7969714097152671875092) (lf 62129454227529) (lf 62129454227529)) (lf 864776899690758172)) (node (node (lf 11476967587) (lf 981890277923356730) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 1130525566756962392) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 1071957876451164182) (lf 1728691) (lf 1728691)) (lf 9329000502))))) (node (node (node (node (node (lf 155653) (lf 105557411708939) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 1080969471201902650) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 5534653800828964536328) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130791) (lf 882787997316579350) (lf 16712130791) (lf 16712130791))) (node (node (lf 221195) (lf 1117012563684425818) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 1117004865827848268) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376071239) (lf 101164197412872) (lf 6376071239) (lf 6376071239)) (node (lf 3178789) (lf 891800692518862880) (lf 3178789) (lf 3178789))) (node (node (lf 792721505079361672) (lf 8486529180390187106332) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 101167217918100) (lf 137998105378828) (lf 101167217918100) (lf 101167217918100)) (node (lf 1585320401054597152) (lf 7453205258689818394636) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490135) (lf 1071967774337515594) (lf 3490135) (lf 3490135))) (node (node (lf 18143888236565) (lf 8855355988668131672116) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369576645) (lf 1130525563267301412) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860044872) (lf 6272640663966070390804) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 1116978477548142599))) (node (node (node (lf 1335431) (lf 136347495383047) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 1080983764853276730) (lf 125906229502117) (lf 125906229502117)) (node (lf 129756131049612) (lf 666607518621007880) (lf 129756131049612) (lf 129756131049612)) (node (lf 909407) (lf 6051252716781923729434) (lf 909407) (lf 909407))) (node (node (lf 112711552835717) (lf 1117018059967332363) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 1080989262411546724) (lf 7449468971) (lf 7449468971)) (node (lf 991321) (lf 909801898499457032) (lf 991321) (lf 991321)) (node (lf 3506477) (lf 101166076264484) (lf 3506477) (lf 3506477))) (node (node (lf 7748434236364146507923) (lf 1008900880973873196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362559543) (lf 1130488178931875862) (lf 4362559543) (lf 4362559543)) (node (lf 1035953273856082082) (lf 8191120057635816423436) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424615) (lf 107759119499332) (lf 3424615) (lf 3424615))) (node (node (lf 2214846487) (lf 125351036928054) (lf 2214846487) (lf 2214846487)) (node (lf 8486430125394151096454) (lf 138001058709546) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 8191246162823429537812) (lf 1957999) (lf 1957999)) (lf 1035922479140667403))) (node (node (node (lf 4630618117) (lf 981894679258415176) (lf 4630618117) (lf 4630618117)) (node (lf 12416589989) (lf 900825485704495168) (lf 12416589989) (lf 12416589989)) (node (lf 14966972615) (lf 8191047997842755108872) (lf 14966972615) (lf 14966972615)) (node (lf 3178761) (lf 828755800259641370) (lf 3178761) (lf 3178761))) (node (node (lf 1187979) (lf 9150359765465805717532) (lf 1187979) (lf 1187979)) (node (lf 11216124826914795126800) (lf 138003608412254) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1558297154224209946) (lf 7231790286609372577804) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473723) (lf 8191246172719034187814) (lf 3473723) (lf 3473723))) (node (node (lf 10604437638) (lf 8265060173910305767468) (lf 10604437638) (lf 10604437638)) (node (lf 12953518256) (lf 1130493676758532122) (lf 12953518256) (lf 12953518256)) (node (lf 61029942616103) (lf 5903633724897170210836) (lf 61029942616103) (lf 61029942616103)) (node (lf 3482023) (lf 111057654382666) (lf 3482023) (lf 3482023))) (node (node (lf 1318945) (lf 1026930672914726966) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 138002266783818) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407076245678) (lf 6493974572352735019030) (lf 131407076245678) (lf 131407076245678)) (lf 1026919677798285323))) (node (node (node (lf 188423) (lf 112159515033676) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 8486529204579442917448) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 7305658325498614562824) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 7453250305681208459296) (lf 3326223) (lf 3326223))) (node (node (lf 1140957193) (lf 981870486714007580) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607889) (lf 1130534357481406472) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510338079) (lf 8191029985643268849676) (lf 6510338079) (lf 6510338079)) (node (lf 3162443) (lf 909820590197129258) (lf 3162443) (lf 3162443))) (node (node (lf 50031738724379) (lf 864790088797077556) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 1130500274231050272) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 7453178241490100633620) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359103)) (node (node (lf 1008911880453079184) (lf 1117015860944044086) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 1130525565549002822) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 828755799991205910) (lf 679987) (lf 679987)) (lf 109955995058187)))) (node (node (node (node (lf 548875) (lf 119852807700491) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 1026930672914726970) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 7305541231908302716936) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307144808) (lf 891795196571336726) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1269899) (lf 1035951068926492768) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 8855446081551400173658) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5570617367) (lf 882780299124572168) (lf 5570617367) (lf 5570617367)) (node (lf 3162407) (lf 87967910199328) (lf 3162407) (lf 3162407))) (node (node (lf 1812127763) (lf 1080949679992946716) (lf 1812127763) (lf 1812127763)) (node (lf 3691405335) (lf 1130491477332590612) (lf 3691405335) (lf 3691405335)) (node (lf 15101313184) (lf 7453223273088327909388) (lf 15101313184) (lf 15101313184)) (node (lf 3473755) (lf 130854232637520) (lf 3473755) (lf 3473755))) (node (node (lf 1279038238836817932) (lf 8855419039062914973748) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13758931077) (lf 1130500274633703462) (lf 13758931077) (lf 13758931077)) (node (lf 58830516477995) (lf 7453250299084138692628) (lf 58830516477995) (lf 58830516477995)) (lf 810742500255236140))) (node (node (node (lf 1597579) (lf 900825487650652224) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 123152416636986) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 7231799291609604079624) (lf 5436465223) (lf 5436465223)) (node (lf 3195139) (lf 828750302701420570) (lf 3195139) (lf 3195139))) (node (node (lf 7527046280383705464964) (lf 1080990361923141643) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 9150666050922397696102) (lf 11879702699) (lf 11879702699)) (node (lf 15101272265) (lf 8191327221019652587528) (lf 15101272265) (lf 15101272265)) (node (lf 3244337) (lf 8781415882289246978086) (lf 3244337) (lf 3244337))) (node (node (lf 12147925139) (lf 1116987273641377836) (lf 12147925139) (lf 12147925139)) (node (lf 532511) (lf 1130496975025029142) (lf 532511) (lf 532511)) (node (lf 13134604255219359170628) (lf 7453277316283856453644) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3359083) (lf 8191264204709729747014) (lf 3359083) (lf 3359083))) (node (node (lf 253979) (lf 136347495383094) (lf 253979) (lf 253979)) (node (lf 1646665) (lf 1130525563669954602) (lf 1646665) (lf 1646665)) (node (lf 62129856929839) (lf 999880487445594132) (lf 62129856929839) (lf 62129856929839)) (lf 1116987274648551468))) (node (node (node (lf 9463472261) (lf 1035937872303685643) (lf 9463472261) (lf 9463472261)) (node (lf 101166882275492) (lf 8486484164185122619456) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535523156041) (lf 7305631303900850290696) (lf 44535523156041) (lf 44535523156041)) (node (lf 3326217) (lf 765696604417376282) (lf 3326217) (lf 3326217))) (node (node (lf 1695889) (lf 9150395794262824747036) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 1130488177992351752) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066907) (lf 7969660049559096819724) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309887) (lf 999890383050244134) (lf 3309887) (lf 3309887))) (node (node (lf 2214780937) (lf 9150593961442522431532) (lf 2214780937) (lf 2214780937)) (node (lf 106115221553312) (lf 138001058578458) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029808136231) (lf 7305586274501646270484) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424633) (lf 122052770775120) (lf 3424633) (lf 3424633))) (node (node (lf 53330676293661) (lf 1117002666804314166) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852041) (lf 122058139672670) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856716849) (lf 7453205264187376533526) (lf 62129856716849) (lf 62129856716849)) (lf 98965375500340))) (node (node (node (lf 1237127) (lf 1117004867103031372) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1035937872572366920) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 6494019600652427411464) (lf 1728659) (lf 1728659)) (node (lf 3195163) (lf 8191147090228696973344) (lf 3195163) (lf 3195163))) (node (node (lf 2214731785) (lf 8043645193033766928412) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 1130488178260787212) (lf 3959873587) (lf 3959873587)) (node (lf 123160269373646) (lf 6125012663782550487052) (lf 123160269373646) (lf 123160269373646)) (node (lf 3440973) (lf 999895881279586352) (lf 3440973) (lf 3440973))) (node (node (lf 85232590831888008332066826) (lf 1116991671687921716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 1130514567882424352) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 6125039689778361270292) (lf 62129454243941) (lf 62129454243941)) (lf 3473791)) (node (node (lf 2885984291) (lf 1080990361923141686) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 1130525565817438282) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 882806692101259286) (lf 2023635) (lf 2023635)) (lf 123154362794038)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353654517818) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 981896874993221690) (lf 12148056227) (lf 12148056227)) (node (lf 1495239061920104460) (lf 5534689829625983565832) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16712122552) (lf 999881586957221910) (lf 16712122552) (lf 16712122552))) (node (node (lf 42333143965709) (lf 1117015860944044043) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062946280693858444) (lf 1080983764853407834) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1540279456575832086) (lf 7453376393276635529224) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3326247) (lf 999887085186564128) (lf 3326247) (lf 3326247))) (node (node (lf 10403094675) (lf 8412526040109193527340) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184565) (lf 1130500273425743892) (lf 136902151184565) (lf 136902151184565)) (node (lf 6913040483) (lf 7453232280287582666764) (lf 6913040483) (lf 6913040483)) (node (lf 3408225) (lf 130854232637544) (lf 3408225) (lf 3408225))) (node (node (lf 88521223348365) (lf 9150611980239078457396) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630151028807) (lf 1130512369261789222) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630361895557480490) (lf 891813891221798932) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 900814492534374444))) (node (node (node (lf 7158066364012550996100) (lf 1035933474257109003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1117018059967332410) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 7969669054559328321544) (lf 6375989323) (lf 6375989323)) (node (lf 3293443) (lf 720660609754202138) (lf 3293443) (lf 3293443))) (node (node (lf 253969) (lf 131950724382826) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 137999447662624) (lf 16040452267) (lf 16040452267)) (node (lf 136354476007624) (lf 5534689831825006821388) (lf 136354476007624) (lf 136354476007624)) (node (lf 3391797) (lf 909828290939273254) (lf 3391797) (lf 3391797))) (node (node (lf 810733704834072708) (lf 981879282807029804) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 483375) (lf 1130511268676403222) (lf 483375) (lf 483375)) (node (lf 130307497435301) (lf 909828289194442764) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506539) (lf 999907975236288582) (lf 3506539) (lf 3506539))) (node (node (lf 778271) (lf 1008911876090232886) (lf 778271) (lf 778271)) (node (lf 48933703852103) (lf 1130512369932877872) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076833871) (lf 8781650059574266019860) (lf 61030076833871) (lf 61030076833871)) (lf 98965375074356))) (node (node (node (lf 10000375941) (lf 1117002667811340360) (lf 10000375941) (lf 10000375941)) (node (lf 101166882259080) (lf 1026926275271098432) (lf 101166882259080) (lf 101166882259080)) (node (lf 62128917192781) (lf 720650714149552136) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260685) (lf 1071957876719599642) (lf 3260685) (lf 3260685))) (node (node (lf 1302663) (lf 918820090991263772) (lf 1302663) (lf 1302663)) (node (lf 12953460909) (lf 1130496974085505032) (lf 12953460909) (lf 12953460909)) (node (lf 1126021967331868826) (lf 5682272791614206427148) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195205) (lf 792726999885283370) (lf 3195205) (lf 3195205))) (node (node (lf 5972959253) (lf 900818886352879668) (lf 5972959253) (lf 5972959253)) (node (lf 5033746499) (lf 137999044706330) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 8191029990041315360788) (lf 131407143526567) (lf 131407143526567)) (lf 3219847)) (node (node (lf 123705863954589) (lf 1117004865827602486) (lf 123705863954589) (lf 123705863954589)) (node (lf 110514274869385) (lf 1130512371275055172) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192107185) (lf 720658410730946582) (lf 132507192107185) (lf 132507192107185)) (lf 1116991671687872523))) (node (node (node (lf 4899020805) (lf 1026940571136852058) (lf 4899020805) (lf 4899020805)) (node (lf 26941055082509) (lf 1117002666804592712) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564352149) (lf 7305703361494888349704) (lf 14564352149) (lf 14564352149)) (node (lf 3326235) (lf 891813892027105312) (lf 3326235) (lf 3326235))) (node (node (lf 5436088337) (lf 9150503880653881835548) (lf 5436088337) (lf 5436088337)) (node (lf 98968060313746) (lf 1130496974353940492) (lf 98968060313746) (lf 98968060313746)) (node (lf 123160269275294) (lf 7231817308207136849932) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178833) (lf 999906881764573252) (lf 3178833) (lf 3178833))) (node (node (lf 120407194837147) (lf 8486367063997741006900) (lf 120407194837147) (lf 120407194837147)) (node (lf 11953940561512800755716) (lf 1130534359092019232) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454243913) (lf 7305631310497920057364) (lf 62129454243913) (lf 62129454243913)) (lf 810733704162213916)) (node (node (lf 3422904355) (lf 1117024657037197366) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385855918090) (lf 138003608223824) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 972878684648833046) (lf 2056371) (lf 2056371)) (lf 126450682740747)))) (node (node (node (node (lf 1335429) (lf 7114014731) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 1008926169741606970) (lf 15369347237) (lf 15369347237)) (node (lf 130305886871693) (lf 7453151213295266594824) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056411) (lf 8781623039076013375510) (lf 2056411) (lf 2056411))) (node (node (lf 81000834017446539126980612) (lf 125353654567012) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 401455) (lf 1117015860944126048) (lf 401455) (lf 401455)) (node (lf 8120967257) (lf 891787499989942280) (lf 8120967257) (lf 8120967257)) (node (lf 3309867) (lf 7969759141945038684196) (lf 3309867) (lf 3309867))) (node (node (lf 12013723795) (lf 864785690750533676) (lf 12013723795) (lf 12013723795)) (node (lf 3959840811) (lf 1130514567077117972) (lf 3959840811) (lf 3959840811)) (node (lf 15369789635) (lf 7305676342096147333132) (lf 15369789635) (lf 15369789635)) (node (lf 3391845) (lf 909834882237677636) (lf 3391845) (lf 3391845))) (node (node (lf 86321998758028) (lf 109955995090998) (lf 86321998758028) (lf 86321998758028)) (node (lf 127007083520195) (lf 1130525563401519142) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676941) (lf 101165002719252) (lf 15906676941) (lf 15906676941)) (lf 1008900880973791239))) (node (node (node (lf 2483101701) (lf 1080969471201902599) (lf 2483101701) (lf 2483101701)) (node (lf 11208532105) (lf 131948912394298) (lf 11208532105) (lf 11208532105)) (node (lf 7449862223) (lf 828747002958528520) (lf 7449862223) (lf 7449862223)) (node (lf 3416479) (lf 828753601236353050) (lf 3416479) (lf 3416479))) (node (node (lf 647179) (lf 1117024658312331376) (lf 647179) (lf 647179)) (node (lf 35737416622125) (lf 138000521404464) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232909840411) (lf 6124985642184786214924) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522869) (lf 101166210678822) (lf 3522869) (lf 3522869))) (node (node (lf 450583) (lf 8043645201829859950636) (lf 450583) (lf 450583)) (node (lf 11732417493144888000542) (lf 1130525562327777302) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 1062975421309026468) (lf 8191264172823892541452) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342703) (lf 8781623065464292442182) (lf 3342703) (lf 3342703))) (node (node (lf 10671579287) (lf 1116998268757737526) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964745) (lf 138000521297968) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957436235950) (lf 828747003898052630) (lf 131957436235950) (lf 131957436235950)) (lf 918833285130780683))) (node (node (node (lf 13221666949) (lf 1026932874555457612) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1116998268758081600) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 101553901283135817486237712) (lf 8191093033839028895752) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3211535) (lf 909811792493494298) (lf 3211535) (lf 3211535))) (node (node (lf 1695903) (lf 1080949679992520732) (lf 1695903) (lf 1695903)) (node (lf 132503030833297) (lf 1130514566271811592) (lf 132503030833297) (lf 132503030833297)) (node (lf 1826911) (lf 6493929530858903093260) (lf 1826911) (lf 1826911)) (node (lf 3211591) (lf 7453367404769078444074) (lf 3211591) (lf 3211591))) (node (node (lf 1261056275651919880) (lf 1035926877187260468) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 15235326147) (lf 1130534358689366042) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 6272586620770541846548) (lf 131407143297191) (lf 131407143297191)) (lf 3441021)) (node (node (lf 123708011454609) (lf 119853881704502) (lf 123708011454609) (lf 123708011454609)) (node (lf 110514207752328) (lf 1130525565414785092) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175186096) (lf 828753600967917590) (lf 16175186096) (lf 16175186096)) (lf 105562176487478))) (node (node (node (lf 13490069641) (lf 119856096428122) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292645) (lf 8855464088253328293964) (lf 97318390292645) (lf 97318390292645)) (node (lf 14497235092) (lf 909828288926007304) (lf 14497235092) (lf 14497235092)) (node (lf 3211553) (lf 101165808025632) (lf 3211553) (lf 3211553))) (node (node (lf 11879456909) (lf 8855419025868775440412) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461588500) (lf 1130512367516958732) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332689952801) (lf 6272613637970259607564) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293521) (lf 999907981276201030) (lf 3293521) (lf 3293521))) (node (node (lf 981871590655615114) (lf 8412616116499787612212) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13758931139) (lf 138001058660388) (lf 13758931139) (lf 13758931139)) (node (lf 66527500738633) (lf 720657311219318804) (lf 66527500738633) (lf 66527500738633)) (lf 900805696441352220)) (node (node (lf 12013838499) (lf 1008911876090232890) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 138003608305758) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1126035161941164210) (lf 7305793441184017317910) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 131948911968267))))) (node (node (node (node (node (lf 286725) (lf 105562444922938) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 1116998268757737530) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 6051162634893771505672) (lf 1679437) (lf 1679437)) (node (lf 16645021926) (lf 891795194960723990) (lf 16645021926) (lf 16645021926))) (node (node (lf 352267) (lf 1026943867054456843) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 9150666036628746534988) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376071191) (lf 1071957875511640072) (lf 6376071191) (lf 6376071191)) (node (lf 3195173) (lf 8191246169420499304480) (lf 3195173) (lf 3195173))) (node (node (lf 1204243) (lf 8855464061865049227292) (lf 1204243) (lf 1204243)) (node (lf 99517749035156) (lf 1130534357749841932) (lf 99517749035156) (lf 99517749035156)) (node (lf 123710025179297) (lf 8191075021639542636556) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359067) (lf 118759604551760) (lf 3359067) (lf 3359067))) (node (node (lf 18143888236557) (lf 9150503893848021368884) (lf 18143888236557) (lf 18143888236557)) (node (lf 13490495621) (lf 137999715991588) (lf 13490495621) (lf 13490495621)) (node (lf 13282196226605860028488) (lf 828753600833699860) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 1116978478555529244))) (node (node (node (lf 1597575) (lf 136348502523962) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 1117012562409111610) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129756131000460) (lf 5682272789415183171592) (lf 129756131000460) (lf 129756131000460)) (node (lf 25636487262) (lf 6125039693076896153626) (lf 25636487262) (lf 25636487262))) (node (node (lf 112711552966797) (lf 1117018061242564708) (lf 112711552966797) (lf 112711552966797)) (node (lf 385063) (lf 1117018059967381604) (lf 385063) (lf 385063)) (node (lf 6510288969) (lf 972852292208951304) (lf 6510288969) (lf 6510288969)) (node (lf 3522861) (lf 828755801064947750) (lf 3522861) (lf 3522861))) (node (node (lf 1220629) (lf 1026915279751790636) (lf 1220629) (lf 1220629)) (node (lf 4362559519) (lf 1130491477466808342) (lf 4362559519) (lf 4362559519)) (node (lf 1876069) (lf 765688909446594572) (lf 1876069) (lf 1876069)) (node (lf 3178857) (lf 972885278631592004) (lf 3178857) (lf 3178857))) (node (node (lf 270367) (lf 126450682773558) (lf 270367) (lf 270367)) (node (lf 1035937878814244998) (lf 1130512369530224682) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856929895) (lf 891794097059708948) (lf 62129856929895) (lf 62129856929895)) (lf 94565113888779))) (node (node (node (lf 2483200005) (lf 1008916276754251848) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 8265060184905422045248) (lf 11879620745) (lf 11879620745)) (node (lf 16040714439) (lf 693629116385280008) (lf 16040714439) (lf 16040714439)) (node (lf 3211529) (lf 7231889373497756303386) (lf 3211529) (lf 3211529))) (node (node (lf 1187975) (lf 7379508363183486566428) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 1130480481410842632) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1558295504352788506) (lf 7305577262904345001996) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522875) (lf 8781541983078813581350) (lf 3522875) (lf 3522875))) (node (node (lf 2214780949) (lf 8412724198492798189612) (lf 2214780949) (lf 2214780949)) (node (lf 12953518240) (lf 1130494776270176282) (lf 12953518240) (lf 12953518240)) (node (lf 57731273252903) (lf 6051207677487115059220) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359091) (lf 8781650089261079969866) (lf 3359091) (lf 3359091))) (node (node (lf 6509830175) (lf 1035937872303685686) (lf 6509830175) (lf 6509830175)) (node (lf 57730333745221) (lf 12348989520) (lf 57730333745221) (lf 57730333745221)) (node (lf 1974385) (lf 828750302432985110) (lf 1974385) (lf 1974385)) (lf 1026919680415924276))) (node (node (node (lf 319495) (lf 1080976068271767563) (lf 319495) (lf 319495)) (node (lf 95669055742090) (lf 1026930673317609544) (lf 95669055742090) (lf 95669055742090)) (node (lf 745555) (lf 7453232278088559411208) (lf 745555) (lf 745555)) (node (lf 3408153) (lf 8191120068630932701216) (lf 3408153) (lf 3408153))) (node (node (lf 2214731789) (lf 1008892084880883740) (lf 2214731789) (lf 2214731789)) (node (lf 8855301943827497320592) (lf 666609718516678668) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 778331) (lf 675616916899020812) (lf 778331) (lf 778331)) (node (lf 3195211) (lf 101166881570864) (lf 3195211) (lf 3195211))) (node (node (lf 50031738740763) (lf 981883680853540916) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 138001058627616) (lf 15235375299) (lf 15235375299)) (node (lf 1108012517094375590) (lf 693635711844433940) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3383707)) (node (node (lf 1008911880453062800) (lf 125351439925302) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829174317131) (lf 138001997692998) (lf 58829174317131) (lf 58829174317131)) (node (lf 1666395640378834994) (lf 7453250300183650320406) (lf 1666395640378834994) (lf 1666395640378834994)) (lf 109960491499574)))) (node (node (node (node (lf 286739) (lf 119856096297018) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 1035937872303685690) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 7453115184498247565320) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307144792) (lf 8781541974282720559126) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1400971) (lf 123152416636939) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907620) (lf 9150593986731289870426) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375923735) (lf 7969876220142187741192) (lf 6375923735) (lf 6375923735)) (node (lf 3211559) (lf 1071944679627030560) (lf 3211559) (lf 3211559))) (node (node (lf 3422773267) (lf 1116978477548781596) (lf 3422773267) (lf 3422773267)) (node (lf 3691307031) (lf 1130493676355878932) (lf 3691307031) (lf 3691307031)) (node (lf 123709958062240) (lf 7969732107153134878732) (lf 123709958062240) (lf 123709958062240)) (node (lf 3490139) (lf 999917876880851032) (lf 3490139) (lf 3490139))) (node (node (lf 88521223397525) (lf 9150566944242804670516) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543813) (lf 101166210785318) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545429098570) (lf 765693305882492948) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 94567328563244))) (node (node (node (lf 1335443) (lf 900825483422728203) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109417990) (lf 1080987063388209210) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6376005711) (lf 7305586267904576503816) (lf 6376005711) (lf 6376005711)) (node (lf 3227907) (lf 7231844337501482516506) (lf 3227907) (lf 3227907))) (node (node (lf 7527046286980976582794) (lf 1080990363735162982) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 1117024657037197418) (lf 11879702695) (lf 11879702695)) (node (lf 16711950553) (lf 972852293282758664) (lf 16711950553) (lf 16711950553)) (node (lf 3309873) (lf 828759099599880230) (lf 3309873) (lf 3309873))) (node (node (lf 10537312389) (lf 864785690750566444) (lf 10537312389) (lf 10537312389)) (node (lf 3959873583) (lf 1130500273559961622) (lf 3959873583) (lf 3959873583)) (node (lf 13134604255219359170596) (lf 7969786150348663422988) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3391851) (lf 909835983359918150) (lf 3391851) (lf 3391851))) (node (node (lf 6375596059) (lf 900825483422728246) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 138000118644778) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584211047) (lf 81370840432660) (lf 7584211047) (lf 7584211047)) (lf 1116987273641295883))) (node (node (node (lf 10000343173) (lf 109958276907019) (lf 10000343173) (lf 10000343173)) (node (lf 96768164659336) (lf 981890278997311552) (lf 96768164659336) (lf 96768164659336)) (node (lf 62128917192783) (lf 720650712538939400) (lf 62128917192783) (lf 62128917192783)) (node (lf 3178765) (lf 882806692369694746) (lf 3178765) (lf 3178765))) (node (node (lf 1302667) (lf 85765799723036) (lf 1302667) (lf 1302667)) (node (lf 12953460911) (lf 1130491476527284232) (lf 12953460911) (lf 12953460911)) (node (lf 122610245001371) (lf 8191020978444014092300) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 999890383721447462) (lf 3350935) (lf 3350935))) (node (node (lf 5972959255) (lf 8855473077860397006892) (lf 5972959255) (lf 5972959255)) (node (lf 1597507) (lf 1130511268944838682) (lf 1597507) (lf 1597507)) (node (lf 13208364209916567371846) (lf 7453160227091591118868) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3449251) (lf 999917871512141912) (lf 3449251) (lf 3449251))) (node (node (lf 6510092321) (lf 981896874993221686) (lf 6510092321) (lf 6510092321)) (node (lf 57729796874249) (lf 138003608961118) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454063665) (lf 720658409120333846) (lf 62129454063665) (lf 62129454063665)) (lf 1080962874132037643))) (node (node (node (lf 1368199) (lf 1008926169741606923) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 8855473093253559795784) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 7305676339897124077576) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 792721502327144480) (lf 3244315) (lf 3244315))) (node (node (lf 3288473609) (lf 864776897476165660) (lf 3288473609) (lf 3288473609)) (node (lf 3959840803) (lf 1130491476795719692) (lf 3959840803) (lf 3959840803)) (node (lf 1008928926708908190) (lf 6272586616372495335436) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457357) (lf 891820490707484740) (lf 3457357) (lf 3457357))) (node (node (lf 85232590957989897477251082) (lf 7379562419573154644020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11953832472922519257092) (lf 137999447359520) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500755045) (lf 6272613642368306118676) (lf 66527500755045) (lf 66527500755045)) (lf 3506559)) (node (node (lf 3422855203) (lf 1117019159478976566) (lf 3422855203) (lf 3422855203)) (node (lf 58829979607107) (lf 138002266128458) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 891813891356016662) (lf 2023603) (lf 2023603)) (lf 123151745204235)))) (node (node (node (node (lf 1106053) (lf 126453166161978) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 1035940071326974010) (lf 99517413499043) (lf 99517413499043)) (node (lf 1495237412451287052) (lf 5682263782215928414216) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905708208312) (lf 82470352060438) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 42334217805837) (lf 1117015862219309152) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 1117012562409242714) (lf 1433647) (lf 1433647)) (node (lf 1540282755513368598) (lf 891787498379329544) (lf 1540282755513368598) (lf 1540282755513368598)) (node (lf 3162411) (lf 1071944679627227168) (lf 3162411) (lf 3162411))) (node (node (lf 12013707411) (lf 8855247897879028072492) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 138001058529300) (lf 16711622837) (lf 16711622837)) (node (lf 7181475939) (lf 6494019602851450667020) (lf 7181475939) (lf 7181475939)) (node (lf 3490145) (lf 891820483728162884) (lf 3490145) (lf 3490145))) (node (node (lf 720662262378037388) (lf 1116991671688314932) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6912811079) (lf 1130514568285077542) (lf 6912811079) (lf 6912811079)) (node (lf 16175177957) (lf 101165002522644) (lf 16175177957) (lf 16175177957)) (lf 900814488306286603))) (node (node (node (lf 1089541) (lf 1035933476740448320) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 126450951569466) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 8191029983444245594120) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 6272631660065350516762) (lf 3318163) (lf 3318163))) (node (node (lf 385041) (lf 136347495776267) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 137999716098084) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 101166210482214) (lf 3424565) (lf 3424565))) (node (node (lf 1237015) (lf 1008900880973905964) (lf 1237015) (lf 1237015)) (node (lf 483359) (lf 1130512368188047382) (lf 483359) (lf 483359)) (node (lf 129757741859012) (lf 101164465651724) (lf 129757741859012) (lf 129757741859012)) (node (lf 3539307) (lf 108858631127110) (lf 3539307) (lf 3539307))) (node (node (lf 10805829787) (lf 1026926274868150326) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874311) (lf 1130514568956166192) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449960527) (lf 5903651740395191353366) (lf 7449960527) (lf 7449960527)) (lf 98965375107124))) (node (node (node (lf 11074117765) (lf 981896874993221643) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 1035933474525855808) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 6272631650169745866760) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293453) (lf 882790194729222170) (lf 3293453) (lf 3293453))) (node (node (lf 1433735) (lf 981870486713974812) (lf 1433735) (lf 1433735)) (node (lf 11879686289) (lf 1130500272620437512) (lf 11879686289) (lf 11879686289)) (node (lf 1126021967331803290) (lf 5903633720499123699724) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227973) (lf 891813892698193962) (lf 3227973) (lf 3227973))) (node (node (lf 5972860937) (lf 981883680853508148) (lf 5972860937) (lf 5972860937)) (node (lf 13356277955) (lf 999883787524096026) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 675621314945531924) (lf 127008828350631) (lf 127008828350631)) (lf 3375485)) (node (node (lf 123708011454623) (lf 1008926169741606966) (lf 123708011454623) (lf 123708011454623)) (node (lf 119310502125705) (lf 1130514570298343492) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175186156) (lf 6272631657866327261206) (lf 16175186156) (lf 16175186156)) (lf 1116991672963498036))) (node (node (node (lf 9740205138888510980100) (lf 1035947767908483083) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351106279510458404) (lf 9150666034429723279432) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14161584277) (lf 792708308187611144) (lf 14161584277) (lf 14161584277)) (node (lf 3490077) (lf 101165807829024) (lf 3490077) (lf 3490077))) (node (node (lf 5436219409) (lf 8265123215508996046876) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703204) (lf 1130500272888872972) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610177917086) (lf 7305604284502109274124) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211601) (lf 107764488405060) (lf 3211601) (lf 3211601))) (node (node (lf 120407060603027) (lf 8855301945472603127860) (lf 120407060603027) (lf 120407060603027)) (node (lf 112713432342723) (lf 1130494776941264932) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500755017) (lf 7453205263087864905748) (lf 66527500755017) (lf 66527500755017)) (lf 85771235541020)) (node (node (lf 6644129827) (lf 900825483422728250) (lf 6644129827) (lf 6644129827)) (node (lf 99740291233317385788735498) (lf 16845176912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 999900282413105174) (lf 1859795) (lf 1859795)) (lf 126453166161974)))) (node (node (node (node (lf 1597573) (lf 9329000506) (lf 1597573) (lf 1597573)) (node (lf 12148056197) (lf 1026940568519524410) (lf 12148056197) (lf 12148056197)) (node (lf 130305886822541) (lf 666607517010395144) (lf 130305886822541) (lf 130305886822541)) (node (lf 3113076) (lf 999881587628425238) (lf 3113076) (lf 3113076))) (node (node (lf 81000834017453136398098442) (lf 1080989262411497483) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449485359) (lf 9150666047623862812768) (lf 7449485359) (lf 7449485359)) (node (lf 794713) (lf 8781541966586139164680) (lf 794713) (lf 794713)) (node (lf 3375405) (lf 765702103586127908) (lf 3375405) (lf 3375405))) (node (node (lf 14161207443) (lf 900814488306368556) (lf 14161207443) (lf 14161207443)) (node (lf 3959840795) (lf 137998642053140) (lf 3959840795) (lf 3959840795)) (node (lf 15369789603) (lf 7453250294686092181516) (lf 15369789603) (lf 15369789603)) (node (lf 3424613) (lf 909834883848290372) (lf 3424613) (lf 3424613))) (node (node (lf 87971467526284) (lf 112155286782006) (lf 87971467526284) (lf 87971467526284)) (node (lf 127007486189767) (lf 137999850209318) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676909) (lf 882786896194338836) (lf 15906676909) (lf 15906676909)) (lf 1008900880973791243))) (node (node (node (lf 4630585349) (lf 1116998269764829248) (lf 4630585349) (lf 4630585349)) (node (lf 12416589991) (lf 136347495776314) (lf 12416589991) (lf 12416589991)) (node (lf 13893198023) (lf 7231817306008113594376) (lf 13893198023) (lf 13893198023)) (node (lf 3482023) (lf 7305658335394219212826) (lf 3482023) (lf 3482023))) (node (node (lf 385055) (lf 7527046286976412385308) (lf 385055) (lf 385055)) (node (lf 62126769446959) (lf 138001997799494) (lf 62126769446959) (lf 62126769446959)) (node (lf 50033349713947) (lf 6272559594774731063308) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359031) (lf 1071957877524906022) (lf 3359031) (lf 3359031))) (node (node (lf 86871553228934) (lf 864785693569187884) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 137998776467478) (lf 1581121) (lf 1581121)) (node (lf 129757741613220) (lf 909804097522712588) (lf 129757741613220) (lf 129757741613220)) (node (lf 3408241) (lf 999907975907491910) (lf 3408241) (lf 3408241))) (node (node (lf 14966579355) (lf 918844280247222326) (lf 14966579355) (lf 14966579355)) (node (lf 57729259986953) (lf 1130534360165761072) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080995317645164718) (lf 8191048005539336503318) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 981883680853491723))) (node (node (node (lf 13221798021) (lf 1035940071326973963) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 9150503904843137646664) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487312) (lf 738665112659066888) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3244303) (lf 84669375315994) (lf 3244303) (lf 3244303))) (node (node (lf 1695919) (lf 1116978477548355612) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 137997836746760) (lf 12953460881) (lf 12953460881)) (node (lf 6510338139) (lf 828744804203675660) (lf 6510338139) (lf 6510338139)) (node (lf 3227975) (lf 8781541985277836836906) (lf 3227975) (lf 3227975))) (node (node (lf 1261056276323008520) (lf 98963160481844) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 13624729795) (lf 1130493677161185312) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 6493947549655459119124) (lf 135805189808295) (lf 135805189808295)) (lf 3473789)) (node (node (lf 864779649745649808) (lf 1080983764853276726) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 972888033719779464) (lf 1130534361507938372) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175169712) (lf 7305658333195195957270) (lf 16175169712) (lf 16175169712)) (lf 105557411676171))) (node (node (node (lf 900799099506311300) (lf 1080983764853276683) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 9150611993433217990732) (lf 97318390292621) (lf 97318390292621)) (node (lf 118761350267028) (lf 101164197216264) (lf 118761350267028) (lf 118761350267028)) (node (lf 3244321) (lf 7305793446681575456800) (lf 3244321) (lf 3244321))) (node (node (lf 10805715081) (lf 9150566931048665137180) (lf 10805715081) (lf 10805715081)) (node (lf 99517816152213) (lf 1130514566540247052) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287299617) (lf 828750301761896460) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342673) (lf 108864000032838) (lf 3342673) (lf 3342673))) (node (node (lf 981870491076804746) (lf 8486403092794760036404) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15369543875) (lf 1130512369127571492) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642313) (lf 6272631656766815633428) (lf 66528037642313) (lf 66528037642313)) (lf 981870490002604060)) (node (node (lf 15235063971) (lf 1026926274868150330) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 1130534363252768862) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 991349) (lf 882787995705966614) (lf 991349) (lf 991349)) (lf 131950724382774))))))
set_option maxRecDepth 524288 in
private def p33130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27cc0db82f702fa1af40ed86d113c61d447bb50bb811a18742f489bb068e06dc30a817d13e6076c2ff89e30952183e307861ea16f023430e85f50be642dc181895f13ba26ec3018347038a06dc0c0817d022a076c4f184e10c3e1d643ad87150a06126423e50b78bea42dc53e89baa16f17c4310895f13760c644f990b72173083c29c89e6a16f180c17b86bd0da21d447af50b5a00e0d32859c24b04922d2c1378b44838f03d406181c708b53f460de8fd0a163023430e8115032605fa857c31312bd401e07d9006a15b05340a48b0d1ffe2ba2855cb490b162d4a278c4f1159942a63108449214f177c2e050a58be217a4851c5670b8942861aa8014a13f053456a509d887210d4843509b81f241227e2c0c9019e3f12585d09b16162ba40c28aec9617062c0c38b0aa1372c345a1818915dd2c3e5878147165142662de85c50b8e10a480850718ea61a5a5bccb7920e22bd284bc61d14fe42560a68b36a12718745d48a7f174d424619f82c8a11f07cc2a68230a11b1d243485073965a41cc589508b81de03a45634b7984ea09c45bc46498e921922844c58b172d421e5cb8a7f1729421630e848f09ee2e72841c0f7018542063b386c0a0ff04f44f5507d974e41ee2478baca0f3187483bca7f17c541d607980ef159d295e52b85af14b141ce0a48ad4a0331a6480c82c4a0e309bc578506f809e3e4a836c9f10b5e27aa835cb970a9a2f82834c7550ca13f367e682c4a0cf2e542a18b9ea0cb15342a28be6a0c718745a38b530a9a29fc5a8506181ee2e627b6c5e70c3e3db43a3505f9ec21c6a82ecbe320a62fd27c6cf8d0a5d416e02b80a8a0b3021c03381f32066097c34790578eaa1a6280ad0150d2141560339032a0a7111481250518186026c827c65b0ea6193a826c0590159412e074827505894126045804d0151411e2d48a368db70134027819c8c5700e431b8077045a1914009862b0db60e6a822c43708762f8231dc6e3018618ec33246378d1a1a4c31586370c8a1b8480750438cbe030a804d009053e18748058b49174e2eac56a843b0b9a2a4c51c81670c63030c32d865f0c5618c432286df201f403c03b504181860e6c32f903f8e921b7a81ec28104cd40ee34987110dc140e60338069172940de116903583d209aa819c1f3045940c60368144a05f096c51c502d805e09aa815cfff16c940a630e843708762edc53f8bb4a04f038401481409fa302347e850258c3a13da811c5cd0b962fda810ca7f17c9407e2188baaa03b2d4453f8b52a02703dc2189012a0234044061501b8ca240663aa86aa94b3296c2d98a58a02f18842ec50158e92197a809c0c30b9a404633182c70d5f18dc357500f80120e6a806c58b1671402e04280871691402607b80ef15bd40168028b7ca00f022c0ca8fc4a00b09bc5d250038116060c0c280a900aa2c3a338c7390ce14006100826a9fcb3f943464fff83223faa7fec7530d193fee3aa866c9ff30a547fbc1fb04d53fd622084f69fe71d4c36d4ff1885a01a40d780c30cb618ac37a8fef89be116a7f6c66d0eaa19727f5c61d011a05f27e3cfc7030e022c5834fe9829a2d027f3c113027d3f963a986449fc712f45f88a7f091e2fa27f0c0df09ed3f7e7e48bf89f1302447c44fdd8c6e1a4a7edc5170b1e190e321872c9fb31da4397c75b0e5d3f5e34980c30c6e198a7e8c61d1fa13f560468fd09fa707cc1154fd1823606027e7c2c31f9b030c7e5c6a90ea6196a7e4c61d01ee0b0c354862b0cb6030c215842d0e853f1e0c18185030e2c8c5838fc580aa02a27e1c61d087210d43a1cbe914fe2fc231fc63f0e853f061108a7c9f7f18747dec08d03013eee22284f69f7317c42f485629f530e0423d42059f521b02101c203040a17f27dbcfab0a01383e7078ddf0a8a38327dac3190c293ece25886129f6301f41ee4f758396140a31ec63d0eb23dd27d7c74b0d6b1d6c35a4491872e12427d6c0df09e91d963b286438c861d5e3ab861e9f5719a438a46bf8ece1afa3aec75d0c3d3ea63b386b28d6f0be40ffc61f03fe1ada334c63d0eb2187a320c6410cd11c1e3b387069f4f076c28847018ece1c02172c74f0d6d0b4e17282d301c13e9601780310a493e8e24f8a87827a124a541c2b304c92a06257861294ff024421f835f080929f6189830294f729ec53e856d0af22a0a53eca870ade2a0253dca7f14fa15cc53d4fa19f42329c1db8c989f433e5c65583bb192d3e7e1628f9d8d1a3e6e3a986a89f33033406e81e09f2f0f2c1da8c9c9f2b01c41d14f9380d603fc03f4f9181a6036401a4f8f8c0214cc7c6c61f0e3e07fe3a7875c83fb07f40ff85fc9f1701c421f83a29f1311042024f87860204d27c2c0710c2618141d54f83837613ba30cc6050c31117e215845e83cf03fc03583d900fd078e0f380c903c53e06259861a9eff040c1734f7d8db63dee3a986f49ef30ac42e144f195ba12f457044ed89e20374276460f8eb218f43a5860e9eef12a43074f758bfe187a7b9c5f30c453dc61f584c11edf187c3838f6d8ece1d5a7b5c2b504cd1c763ad871c9ed309dc7b3c61f0d461d143af4f658b42188a7b1c55d1ead3d863b387649ebf17fc252860e9ebb048c0bd4f5b88d611b401a4f598bfe183a2d6c5ab0b5a030a7abc201056608da7aac4df08ce1302305c5ff0c1529e6229845714f1) (ReplayFast.packedGroup 6 0xd6411b8b350a8243be1d9839aa01f037406d80630b8a15742a08b37167e0efc807500189fa11827cdc1b7037e3f440d080db00c643c47cd8b27167a03b415390eb200243bc061865f0e921a4481ac0db019e3f4c1159035165940067e88f9b054e06dc59380ed21e2018c1a48b2f06821f7c40d4f9b836e01cc87d8f9b01da41d45b24f9ba1e206dc0df8fd10342018c1538f9b029a2c345b890b115de020c88286930e224002882c0db019e3f4c115903516c543ee0db81bf21f6440e0a68b70a20340d45d650ff82922c3287ec43d1f8543ee27390faa02b405411750fba1e206dc06e80db0c3a43e431289b3029a0b842e08b74a1f3187487bc329134143d65b68a7f16d543ce5b190cf16bd43c618781b71fa2018c59380ed054e43c41a490e70682206c199880490373f440db8b27068206fc59e90eb0342036c061865b0ea61aa416485c7103543c67e881bf167a43ac15381b7164e03b40d080dd01b6033c031861d21de030c32d87530c9e43c457580391f362c2408a817f0306026c20384011672102c59d50f19fa206dc59390b102a62c22877c08701062cb4876d0db15d543ae30e843508722ce453f8b36a1d310d406150e7861e2cba34ec7110d3943965bd8ba3011e3fda871c11321c1437e86f8b5ca19f07ec86750e180da07040a050df86422ec286ec405176d1b5e3a486d68dc71b3c37150db811609fc13350d9a09e030a86bc75521ab19740614fed8642030c7f6816a9ef7030c2308f7b0cb5434e1908ba2a1a3023c4ee50cf811e09f41344f9b82923e6a866c33313d90bde2f885e905ed432e190816aa193192432950c786420972862c46709be130a859c08704b918362ff860ca0270ab413550018cc6030c2178435087241e45b64f9b82a62c9a5c3c6ff0d9e1962519c69d13cf1c4432b4287811603f4143905a93bb0804159826a92531c4431a481b9fa203740df85c10eb72cf43128b408eb3187c3a5875b0eb11d3600d804d033e05fa384c75b0e111c163a7874c8d83198c06146978e0a1c643b7425985d60be20bec2590d8205f434b47a98c42429a0bec7a90c3a17c42f486210ff224a485d834506920c640db818102fa3ffc01781db05220a54135823b043a037c15a856309e6176440d861d066627744f989e313ce27ac83684e10ade3d4a40dc61d144628fc5168a33146e13842b78bfc8d2f1a5c3fcc33f170e42ca34bc25912521b045a5829d0c4242ec1a287f91692402c863828f168e09240f98acd04be03bc34b8f9b05851fe6360881b1696096415982b5168e2d740339001053a0ccc19b87f920262d52800cb5d169618845aa85db127f173451e493992720ca449f481b8d8209648008b472182206c8628348a0031ea480090c78c4224a4147823b169924a649489389037096436087a921820cfc1a2831910351ea6310808f01160a443d450c58c3a06e40dd81d7164a2d6418789dd09c2278a40dc6c116960a7412c881b217e1a343a986a9058603dc5aa50c396ba41663128b5890370ccc3608b4b053a09643108939103626a451f830f164a04fc017826b16920a3c82c821d16b615bc51950c1970e42f285fc0671fa608ac81a8b48a1772e1c50146c184b21b045c382d512530ccc4944b8786660ca44dd46c192720b5485e42f78ac6159c22385c084b30bdc12c85f50be218843608b4d048a2d1429c8a33041e25ac53e90bc8d831b044d48b870656280a5c3c81b103e18745118621068e0b3c17082df036e28f40be8fff01c2076c51684e1179e11042128bc908aa2862360c5f10c42091429c89a914660cac501831906260b8451f896b170e28f217bc2590d820bdc85e826d05de2e8c7e88b2f217e0d244d481b721760c3c11d8b8c85ef42fc13682ef103e18748598a0306320c4c1a489a9147e25ac0db85ff05d205f47ff81db16f228b41068f771f5e0bda85fc345217b280c859c32b13511b065a68b4b04b2207c136861d2166032c06d80df0d822d14137827516922bb413482b5003a2d74054862516b213cc80b8a3d0582280c40ec1db06911b0612c8b4b2166207c136823b04922b3407786c1168e037c5a5829d103a20645a482b903e6098c34d86990e921d5434886ab1fa640cc195854121730b242e385baa1670a7412c881d103e20641368267169209bc8598b45159a08ec0778b4716b607cc131869b0d321d243aa86910d563f4c819832b0a8215141648b5d0b8e16f285bc2eb215f180c17b42ef811a0bba360c1fb04d10966199825885df09a4133802f01b63efa12cc259217e1b043b386b304da0bbc19490af216e02344dd8345059e099c5d250b784da2d2485b808f03d209a2857c5f10c4226ec857860305ee083485c42ef84b20bbc85e50bf84b20c8c17782ed217b0bac85b8329217a42bc4dd50bd811a18742fa89bb12be0d1c18281b7022a060285bc26d0c3a2d24047826904ce00cc10080df052e0ab415a8405168e2d2c5ae8b5300ce08ac04484370d261c443318b5501ee0cdc061425984b242dc1998329217a2d34859823b048a2b345a38b5b1696018c0778fd30d1a1d4c35482c90b9e2d5285ecb45169a17c431085391376279c10790aea16f0ccc85b4b87841e15e45c350bb84ae0d0c7ff8b7915ee09cc5bd50b7811a0c7430e8329216e083485d8245137642bc18c83490c06)) (q (ReplayFast.packedGroup 6 0x18742d64fd78b16288a7cec137037216d6076912a8b5b2db4190858b097a288a09bc1d5026e2cd40d080db019e018c5928b2b167a02142d690eb0b6a2cb413580331f3a2d041548fd713ce03bc07290ed165d3f5e06e80d50a8215341d58b369f3b04dc59a8b2503aa2cf406780dd01b616d45968b2b04ce43ac2d680850342018c2e285c10a821a6c4f3829b05b22cba4f3cfd7045916d609b81d5167a43ac59585ad166a2c9404281a101ba036c03182a10b6a2d042e28541045a1a4c388866301861a6e0788b3a8b6b04dc0ea8625167913a65a0861d0be217a41318a370d3215ac3aa8a7f0cba2ce421b80c283ab04dc0e08b2b0b5a2cd45928085054e06ec59380ed0bd2068406e80db00c618742f881d50ff2448c2748b410b8a1504116856716761a4c53f87111672198c21580c289d316b459a8b25010a0a9c07681a100c613a434987110cc6030c1f6843b212e2ce2274c2a7045a151459f41d5826e070459585ad166a2c9404282a703762c9c07681a101ba036c031861d03aa08b42a085b50b8a2cbc5a0854d166e29fc59c84370186196c32e87530eaa193c34c84e9165a0c842c582628b6b16b459a8b25010a2c9c07681a100c60aec1a490bb22762d042da913c8b5b036c06781e903e609ac59641d580c604dc0e08b35164a2cac0dd8b2701da075404282a70342037406d86930d1a1c443a986630d521a6c8738349059242ec2e385ad0b822d0234dc1c1026e06ec59380ed166a2c940428b2b054e068403186930e22198c06186910e921a6c32b80dd01b618742f885e909d22cb40f9832104c616dc5a085c50ace2cec53f842b167113a659a81c1164a02140dd8b2701da036c067826721b609b488a8aea83ab021415381a101ba036c067861d206a1a4c34887110e92198c36480c3067a0c84596826b0066101459c842b167504de0d080db00c6053482d90f9054e0c3c85f8f9d03aa039409b81bb225e4414577869121b61d245b186c9223d04de1878137166a070c4f3830f09d143ce3128bb089d3187427184e72252075c4eb41d5861e42fc04282a7026e2cd40d0806321e6070c4f381d503d608ac34987110cc613a406150f383420c3c15390bf00c606ec89791050d261a4438887490c961b2419e832121e600f45b78077079e2dca89bc61d086e10ec87a49e7966a070c5e78bbb068644a44f3899a9f3b053482d90f9061e42fc1538063057603bc7ce9141225e44dc5ff512f861e42fc0dd8349225244bc4dd5137810a0a9c30e9143175a0c844d091371351450e0d080dd01b6033c30e826b04ce00cc13684051f9e10dc5f6514180c60a9c18780ef1f3a42fc0428b350342036c06791410c4a3f7c86f912d84da099a7cec0dd01b617142e085410b8e3e7411750bf854e2cd406d80cf225a42fc34987110cc6192c59a81a100c62d545ad80f1085e0f3c061800300ed075606d9141064243948a183432252059427088d103aa26d28a1cba5219e2df28a0c61d227f139c4d0513d8552018c07780c30cb6197c3a987490d521a44164822d0b8e169c2a08a56a2770a6c06e80db0b8a17042a085c7045a3e767ce82c8a27309ac5b15135874a0eb403b512b81e22dba87cd05b029a2cd403182a7061e43e43fc912b225a02148979135177603bc89bc1a101ba036c30e9137045e1a4c388866301860fb42db8bed17fe29fc852513781ba036c89b5135861e0a9c06e80db00c644d43888693045e44de2a085b30b8a2ffa89ac0630c962f3c1228b8517fa2fd401e83cf01e201da4f3c085054e036c0678063064205945d6826b04ce436c0f4826d160608ac07280390132279c349512f861e0a9c897513383e60c84898c26d04b944be0dd808522622dac5b781bb0342018c078842d225d44c60dd80850342018c30e8a7f16da0fb45b780f1225f030c32f87490d224412896cb5903762d0a895c30f09ce43e282dc14d166a18745a38b6103762e7482d9123097a2e5c53f848f1729448e19590f8a0b705345b081bb173a427406d8b35168e02140d080dd019e018c30e9123174217042e3905b171609ac133803304da10145cb84bd22520b6c5c680ef053a4042894c61d224f26cc19989faa0b705345b081bb173a2cd45a3861d0642416c27389faa0b7036c0a68b61054603748918ba10b82171c0dd8b9d213a074c82d8b8d224b0d0c5c8505b966a2d1c04281a10192033c03180ef202209b4138826f15e6416c5bb5123829a2d840dd91218c4a2e727c3c05b1f0d447e190833ca23b1924356511b86ae0e8a88cc4f909d9445601c9114a22f15042e25115830e0262889cbb1219e2e22888c5c5177d440e043808921f53e6e57790b116192cd659a81b7037e3e6c881510f81ba036c219843717ca2ffc886c55d0b89403e2c58bec9f372cd47cd81b7201e05345b0509d8c3a4272885c2ab176144261a082c8a20f18745c08a7f091e2dfa87dc48f2125403e8078b35036e18740a68b6d14fe123c5b5500fa1a22cd40b0817d036e403c2c5814d16c543c65c4823b17a5403e59a81b701ba036c80785c5091e15740a68b6aa01f05345ba4b359f3605840be81b7037e3f440d0806316562c9c59e90d101da43ac59680870546030c32d865f0ea61d2432286df166a2ce42c5900f16812cd606e80db01aa033c031861d14fe101459b8033069e) (ReplayFast.packedGroup 6 0x123c5a05153891e2ce28a8c13721a22cd48a7c17d21562d728a6c58b07ed452e3128bf0a29318945d65147863e3db289dc13721a244ea84fd09f16c5451683d8b2ca2170a8c88551438186450632d87530c8a018c82dc03f076601da7f4c6e3087610e45ff81bb03823fa45ba46e38dc610e42168bf5037607045b7814d16751b8e06e80db0b82171c2e28541026e2cd4868900b0342033c031861d0dc62ebc5fb82a30772030c89e865f08ba1d2420386df08020e6c1aa8bee8dc7037406d85c50a822cd409b90d1019e018c30e83bf22821b8c82d839b091e0d3c1aa8405167206e45b6505ba016068436f87490cbe030c1518b630372123c59646e380c6033c06e81a1026e434459a900b01b617142a083bf227a17042e3905b03762eb43718bf4a0b7450403180cf01ba068409b90d1166a402c06d85c50a820efc89e85c10b8e2d8c5b786e38546118406184f90cca1b8c82d514180c6033c06e81a1026e434459a900b01b617142a083bf227a17042e3861d2286450423084f920b61b7c3a4865f01860a8c2768baca0b7018c30e839b06aa13b482d5141877e037406d85c50a822cd409b90d1201606848a0514380c6033c06e81a1026e434459a900b01b617142a083bf227a17042e3900122832eac15185b0a27b187437c86ff0e921b3c36f86650736030c1a78355054644e62028ba8a22313f47bd50fb8ea61bd488c84609fc7192437c448b8916037406d86211fc640a48538bbe9fc704dc868848b17460a8c59a8b4b06422af480581a101ba036c031861d018619743aa86991fc62ed453f8bb7221a2efc2c58a2304c612fc878c1f703ea3db286ec2a306420044009817107de098a7f1cb35026e4344805848b17460a8c0d080630186197c3a486df01ba033c30e8bbd077e3f8c1cd834f06aa43727f1c0dd01b615042a191108917037406d8621214e122a7e1cbfd091e2cfa318c3bf0b63018c318448b891604dc868829d0b622cd480581a100c63f0c80f80c31fc6197c5a18b6306921d241908a030dbe162c87d501f886e407a7f1c1bb0b6204dc868829d09163f0c59a900b0342018c061865b0ea61aa43128bad179e08ec7f18b849f872cd409b90d1201606840318b75176206ec5ff8fc30186196c3a986a921e23f8e13782c2891704dc868829d0b622cd480581a100c618742458b5d16ea437c0dc81bb16822ffc0868fc3018619743aa866d1fc605c2245c063166a04dc2d890d1053a402c0d087f90916162c80f80c30cbe1d2436f90fba03e037406780630c3a18942d9905b03762db453f840516d60d3c1ac839b07662da282dc0dd019e018c30e8bed14fe10145f2834f06b2416a80fc61d226e10f489c430d861a3db2245d00b03422d8c5a48abb203e06e40dd80c3165a2eb432e87550cda43ec08684bd0b1205c418f848b1ed944e621d81bb20413f7e53f8bec8b630d047ce813701ba036c2e081c5069244e489e90d1053a2cd480581a100c63f7c59a813721a2402c0d080630b623f3a89ec2c12176037406d85c1026e43442d48bb104de43c289cc1c5026e037406d8f9d0b820d2486891390682281452d825b1762427e312909ea27707040ea5139826e434406e80db1f3a170414e81c506922cd40d080630682402c8088a0514b616dc86f5045a08a2fa42198bf0a1eb196c061509f80e62eb40e0909f165942fe0038076923b24bc199891ca13b0d04190892e9f3b18842ef41d5829a2cb209bc137037243d45b080ed166a2d1c04290bf0342018c0ea8b9d213a030c32d87530dea037406d8f9d0b82171c5cf8b99220313f41e78460a1eb42fc06e80db1f3a17142a081370372075459a806321ea2d645b8808501da440489ac0dd01b6171430e85f10bd2159c5fa8a7f08562fb2880c1a10186197c3a4869101b6033c4f39033220143d685f80dd01b63e742e28541026e06e459a81a1019e018c30e90f5168603b480e912b04d600cc0f4840513ce02245a9512ba0162d2488ac1f313cd407630e84350872407287ad0bf01ba036c7ce85c50a8204dc0dc81a100c618740429115225e44ac4f38435087243d2897c0db019e07a40f99138a22b021485f80dd01b63e742e285410342033c031861d0be217a40768567072629fc88a81e9001e07cc1359093086a12f4061865d0cbe1d543a4866d0d2205c4199822ea22b279c21790f9886a2faa877c0c306823f2e7e582c8a1db0ee423050eb8642287285fc2a701ba036c7ce85c1019e0a8c14e8b8b171a425e16c82669f3b3e7481ac2ab054e2e827cecf9d026e06e40ea8b350342036c0678063206a2e845ae8b7517fe3f0c04280c30cb61d4c3228685212e2ec4135826703d207ec1368b89007a279c03b82130ae2300284bcb3516ba02140d080631f86030c32e87550d3219b406e80c9019e187419081f304ba09b47e3816f097a2fc453f8401080a2fa4203835917be0ecc7f88bf8a06b3e740ea8b350c3a18945ce8b59206a2eb41909097086e10ec810d02117d9425e81a8bad03e62cd45ac80850342037406780630c3a030c32e865f0eaa1d2434c86df04c6162c5f68a7f080a2f941a783590a9a416e8778bdca06b2cd45ac80850342037406d80d5019e018c30e826b006607a40fd8405170a2fb401e843713ce030c2a0854d0cb62f943a9864522690c2e1858f6c8b5b))) (q (q (ReplayFast.packedGroup 6 0x16dc5ba4fc7864205ba245d00f03aa017430e910f09160c8451185b7220d122e887900f01b6037409b805d15e22c640e081d509162cd4868900b03420324031861d018619743aa866d0d321b9c7e3909f14fe44c6898913b821a0c840b85131967243748a6509f8642427a887d09515e1403e06d80dd026e2bc48868fe895e304dc57880db01ba017458c4af195e204dc245805d17e6075459a90d12016068403180c30cba1d5434c866d20160684807816f06422c2a807c1a101922c2c7e3861d0642427c5118a7f0c4a403a7e3cb751f8e0c841368171001e0972585d0f317592bc609b805d17e62cd4868900b0342037406d806315e21bfc3678b1915f7199406141d580ba122c59a813721a2402c0d080dd01b6018c30e81d503762c643718bf3018619743aa869915f62c2c53f8bc3219643c63128beca1970c842c584bd097e098c56290f0a03f2cf425e8b3897872ffc25e8742961708fc5e14afb966a04dc868900b01b6037402e81d51632068403181bb17e6030c32d87530dea033c30e85c1221a171c5f38be517c60f3c25e845d16162f820eac05d026e037406d861d15f6070458c81d51fd229fc886900d029a407a806cb41086e2ce27f4c1c11fd12c6615190d1174e443488541d583aa2bec0e0805d166a04dc868900b0342037406d80630c3a030c32e87550cda1a6458c8a7f221a4254865816b001e0434131900d1681432e57d8321212b04dc868913b16c52c6659b8ba7021a432a0eacafb0382075458c9095203f407c5ba509580ba441c218843720f24252883c743220310ac5fc462f8e9218ba0eacafb038204dc8688b1922162bec0e08b1902ca060c02e848b166a04dc868900b0342032406780630c3a030c32e87550cda1a6437381d5213e29fc8808b7516da43742c583f304c2101c04b826d015e2bba880c165030607042458b35026e43448058185030e05345848aeb050e459284fc18316d606140c38b1b15fa0a1c7e2913116fd075609b90d103aa2d8a58cc05d026e037406d910d163142560a68b389fd3017458cd09516d52bee09b805d17e643443718b3520160684031861d06420a8c0618b190cb619743a987550dea19b434c8af102d6003c1318afb17ca2ffc53f900e95f7017457d4bf381ba036c30e8bf321fa2f948878fde97e744345f2842f17c52c660c1813721a2017437182a306422cd480581a100c61874061865b0cba1d4c3aa86f50d322bc457d8be517fe2dc453f8185030e2fb45908b030b163f14136826095f712f431287438c3a1d0a578c05d026e037406d85c1221a171c5f28b6b17ce44045f146e3a12612f45d6405d9fd21b8c2458b35026e434480581a100c6442c061865d0eaa19b434c8b1915e206e40dd875b00ba2bec0b59145001e042c086825d161209b411c9007165209cc5754afb837606e409b90d115f51d6e8058afb02e204343ad4afb8642451202ec183166a04dc868900b1fd2068403186e32216030c58c8af1037606e432e87550d3219b42458165228a017457d823917e643fc136825d213e07b459450ff81ba0324067861d0c4202a4057801f00b210142104bf3a2ae123c5754afb812606248ab848f161101760d08137166a4344805848b1fd21b8c885806301862c6457881b9037645148ad865d0eaa1a6406e80cf0c3a188411c8bf300ba45948b0909f04da3f1457d915f0849427e59a813721a2402c12e826103da2e245c2858b220d2fce09b86e3166a43448058fe90342442c01c915b213e0ef41dc8bf308f22f6284fcb35026e43448058fe90342018c371910b2007030c5b4c65b0ea6191403b4b198dc62cd406e80cf0c3a4544202914106b22d3a578c13721a21b8c578909f17612bc65788b35026e43448058fe90342018c371910b018619743aa86990cda122c190816b001e097413690029617101c2004af1966a04dc868900b1fd2068403186e32216030c32e87550d3219b406480cf03062da45788b0b21fe0c848ad8171001e042c12e8b1904da016405450ff96c606145894af196d2060c59a813721a2402c7f481a100c61b8c88580c30cba1d5434c866d0916032406790ff064245740b89163001e017412e826d01522bc41dc8b00a1ff060c59a813721a2402c7f481a100c61b8c88580c30cb61d4c37a80c9019e2eac5b183b9030e2bd402a80ab080e072c22d4b6996d214340e0916722d243fc5935169830a0534584516796d214340e084f9026e434459a900b0dc6442c7f481a100c6030c32e87550d320594245915d22c6060c32d87530dea0324067805d22ca05345b78aef077202ac203845a96d318742768b68a2cb2cb45758b291f8a44c60f69130a2c7061c5b18b5f03da09cc12e4b6989161b8c59a915d0306070c5b48185030e458c59186251641458e24581370bea044c02e8135047e0c0a8b0c0dd0192033c30e840101562bfc25e8b0280bb04dc86886e322163fa459a900b0342017402a915b15f52da609b90d10dc6442c7f48b352016068406e80cf0c3a2dd45b18b7122b616b45b4915f86b210128aec239026d400e57883bf047e2f42578cb35026e43448058fe90342018c371910b018619743aa866d0cb61d4c322848b019208e403b8005007200f40b58b5f20062bc28adc06322854566031803700ed455e59e8b21160604340c4816aa2ab) (ReplayFast.packedGroup 6 0x42fc826854317f942fe15280910c3a0d3c009840304c6101c2d4845c8b6300842738bff0c3a058c53f8be5087602440428bad13ba2e74154854d217e06b42d850bf89ce2eb407790bf055a2eea2d8d1550c3a29fc2d88be4a2ab187453f8be507722fd20b1c4e702c645460788bf4a287150c51b5141973a2ffc2f885e917ca436e2b590cb8a9a28da2a4c2ad21b5058e2738bed0042139c5ff8437010a018c0d682ab018619743aa869902c643448658bac82c700842738bff086e02140d680630556030c32e87550d322e740b18bad0b160c840f9826282c7139c5ce802117fe10dc04281ad00c60aac06184bf02c62eec185c30b0b962ff21f4c5891ed90c2e04782ab0186197c3a48691158a3f34136826903d2279c11585490615058e047865d0eaa18b432d87530c9e139c0428063055a436c133826b160609b40f480391efa02641f48163002944ee2a18bf6a273173c600513181fa109a887c5471801416e0318be920b62f7a879d0d121e5441e2a18baea17f03bc07280f117562ee486d8b009efb00e404e4bdd8a9a16c25b4c54317dd059e2a48f6c804318740b38021012229fc2218401080a2f94203834f06b22f7401f83b317ea021403180f1085a2da414b81ad20052da621680f10b8217142e3854108ba3df48264b3581de10cc318402182ce2fb425f8ac5004202140318bf501e210ac59a8297056e0ad45ce8bad03e606b4061865d0cbe1d543a486990d22098c7e9858d06152cd60b38bf5166a2da45d681ad02ce42545f6500d8856018c1aa900ca12b17142a0842b01e2021403182a30186197432f87550e9219b434c86df0d2243748268be5221a40cc5ce504d80c640361dc839a96d3170402e8621011e099c135802501c20b742ef4b3582ce2fb45fa8167088e2f941dc8355019a034c21580f10042021403181ad026e2eb415180c30cb6197432f87530eaa1d2437a86990dbe0e6c2a085bd0b8e117420383eb0812102c1308bdd160609b4826413780c627741358b9d03f60a9c09b8b848b6b03bc0728af682d303bc21c85470c61059e0b382b705620a5c06f80d1097612f40d78021010a018c30e81690b6a29fc2008405080e0d6459a85410b76171c5b48bb917c62f64077843922852da60d7808500c603c42178b6901862f5432d83c50ea63fbe37a845c966b06bc0428b3517722f8c5ec80ef08720ecc2d84b35835e021403180f1085e2da488a8b948b6b018c5608beb172e03c421781f30186279c32e865f0eaa1d2434c869104c608ac28c830a82d3059c15a80d7097a06bc0b4416780ba187431081670122110c2008405004e2cd20b3c1670546425425e81af00420214031901f17d60434078842f0186196c32e865f0ea61d543a486450dea19b434c869102d616d42e085c50b8e150484f8be1221a2e5c18781f3046116d65f580f101a603342238be1077240347f7825c82cf12f40d780850c3a059c2da80910886009c20250a184e2427284ac06d0042017430e86210b6a0a8c84a8091088610042028b3581c20d6459a8426a12b12f40d7808500c62fac078842f0186196c32f87530e921bd434890950b8217142e38541213e2f848869033172d427e21780f10772137c2305095810a12f45f580f1035e018c21780c30cba1d5434c866d0cb61d4c37a864500da017406980cd088e2f841dc900d04ba3fbc0b581070281403603190be9fdf060c310826d1fde02a4057805908413fbe5f5842f15fe025c7f745b5897a06bc0428167201e05a62da909282cf2fac5d4842f011e277413581d503d24032010c16702d2008484a4b3581fa1ea2010c4bd0c3a0c8459a80250042009c06b80d904d644e284ac08506422eb404789dd056a403c1358b9d17da07a40fd82a7170a00f45fa806301e210ac4f380c30a8219742e28755088e18b48508be4966b12f40b3808506422cd4371808f13ba0ad413581e9201a403e04782b504d600cc30e8443080940360318be117d62e5c22380f1085e0a9c7f8c5c51fd315044f34b358642059c2dac5b5087212f4042805d0c3a18840ea809108861004202840700660d642138b3501f62da407082b5175507560318ba917d6023c4ee82b501e207522dac439097a021402e861d0c4216d4048844308021014203803306b2109c59a8b6917560ad41354b69810a03c41dc8ff0966b0a5c14e80e104d603f45d145b580c62db45d48beb01da023c4ee82b503ab09ac1dc8b9703f60a9c5c08137818600f45b4405d966a01740788b5500ba03c409b80dd01b618740ea81bb0b6a41e47f48bf3201a403c5f68bff06423f5a807c62501b6037409b805d01e216d45f98bf8a01b036c06e813700ba03c42da8bf303aa06ec8688b0a9fd316d40ea81bb01b6037409b805d01e22fcc5e1907921e2075425e805d01e206ec5fa4bf3a21a2f8a578d15517fd1a6e8788bf08b6b07540dd81b900ba03c434d848b891e2fd20eac5b500bb04dc59a80dd01b6187402e81d516a229fc886915083ab017459a813721a2402c0d080dd01b6018c0ea848b037206ec58c8bf3018619743aa866d0d321b9c578910d0c3a2bc453f8b0b22623f1e89d8b4095e32cdc89d8ba68917075402e8b35026e434480581a101ba036c031861d15e2070458c900f09163fa453f90951f8e19b43aa865d018640341908a23029a)) (q (ReplayFast.packedGroup 6 0x6b4061865d0eaa19b41cc810307ee024420280270062038415681410eb50fde32f87490dbe19743aa86e7072610b4010808507ee41348c1906b0a9a0fc48c3d14d081646165c5854915e5460e32f87490dbe10b41fb904d2303443c5d043f786aa1a6a1ccc42d07720e4c851865f0e921b7c32e87550dce19b432d87530dea06b42f485f10ad618748758399012210042028407069e11742d7904c873314341dc842d072600840428399209a41ac2a683f7173a2d842d39000a1d71434010861d17fe2dd48b184fd21d50e6601080850c3a00441aa839902da2db40e58a88a2ff1d4c37a917d89c611828bdc3b9085a01748be903522f602140d68063018619743aa866d01be034c01081610eb62bc409b826b091e07a48b58b2aa2fb06b406f80d901a610b4042805d00c645f406182a3054e2e745c5848f04d62cac0178140a2fb110c216805d0cba197c3aa87490cda1b7c0ea904d1f8645ee06c81449f873f0c2a38b9d091e2caa0eac1ad00420214008835502e20c840ea5179869e0d545f591778c3a45d60488404a2e740242d78a3c83ef197c3a486df0cb61d4c37a83b90c3a40342a68b8d09da17340fb5009a08e28e25c9d009010a018c5c98bb722e317347e65009853e0aa45c64a1980c601cc5d18b8b0a9a40221edc6210126102c2128a190b66285a0b3c0390816026c32887550dee2772010c02100ba059c07883db223145be18791658b1626a288cc4dd20b92f6e2228be287b700840b380ed01ca03c4580808b01de2ee489d832101c60174039861d0be217a41c9911909e645a4851916517f215ac2008b6f1732106c283854d17b60f6c507516980de0abc07051198042110488c51658726428c86dcbeb17f2162c86d513b960215245d551319762152458350a38be217a4851511982ce03c407280ef01720084031902517d62ee458083550a922eac0fa87550dba446489d839aa23303c488ac3bf17ed07d633686990dce07d286dc3930be217a486d8b9897b3024430e8441080a0d641a78031004e2f625edc3bd07662f6a5ecc08500ba018c5cc8bd903e600fc1d980770c8a1d4c3148015021a04fc59d41678c3a008402e8ff502cd4436048861d080a0d6401384010c420abc89880e082cf008402e861d02ce10a427b50ed856e4432342c34114050fce2f885e905621714829856682cf059c15181ad0042021402e80630c3a030c32e87550cda1a6437383f321da07d434250ed87e6008402e861d21532acc27b4ff18c3a017427984f9056e42a45f3c2af17e644342e085c708c20f3c5f34b6980c63fa255bc0631fe12ace222844917d10fce0b382a3010a06b403180c30cba1d5433686990dce43b40fa8beb077202140d680630186197c3a486df0cb61d4c322826116d24132130c063001201da0fbc4f908c107d619082a3035a021425f90dd0b160fcc131881f04c2101c00781ed03ee07d4136816b0306025c7b68ab3156e015c0585107a0d64452876c0210c4243b488c910717e211248acc2b7214d44660b382a3010a06b403180c30cbe1d243489119172e40cc2a38beea1db059c1518085035a018c061865b0ea61bd4010805d0c3a4594157910717e211242e084f30b8e2fac27c90eca20f059c1518085035a018c061865d0eaa1a6432d87530dea1914190802100ba187488383b913ba101c1f5840b22b2207c13084f704da033422480ad160d45961c980210be217a488c8bf10892428e15890a2a233059c1518085035a018c061865d0eaa1a6432d87530dea0c84010910700ba18744ee83eb04c613dc0f984491741441e02e861d09ee40962248bf893bb18741dc911908b5059e01089dd02cd3f862168baa91d70d0447549dd8c3a01747fa4167804201748ab916513ba0aac0d68021010a0174031861d0186197c3a486df02ce43445d48b7f22d12e6e02e902496ff43445d591072019059e4ee802100ba18748b38b9b02ce1a167dd8be082cf00840d68085042212fc0b3421180ba18747dd8b9482cf0aac03180c300ba18747f0808f00ba1874133826b04da07a40fd8fbb0cbe1d24348865b0ea61a141558063157e2dfc01e8211045a08ac17481669737023c1558085035a018c061865f0e921a4402e839317262e5c835822d045e07a4187826b1672035c0a24b93810a018c061805d0c3a0d548b78fe1011e19743aa862d0cb61d4c322808500c609ac0f481fb16ee00f400a807702160ef41d98b11173611e45c9516f811e018c02e861d0a9a13dc06f826b22db07a44f3516b80c645428b3c2ab010a06b403180c30cbe1d2436f805d0c3a2ea45c5916722d33eec5d351678a9a40345d549dd8042455c02e89dd22cb414c82249dd9762023c4ee9035035a021402e80630c3a030c32d87530c8a40f47dd8be8a07b40f41dc8bf8a07b023c02e80630c3a01dc01c803d09ee2c1c5c480df2079458e32f87490d222ec404789dd174240d402e806322260ab40f5826b04560094017830f22c304fc5a0515f853a0a9c5c6515d8c420ad4853503780c62e545d3808f056a40da8abc61d00ba058a2d8c61d02c7112427b40218042139c0b182a50b6145462a689e6854b454404281ad06420a928aac6210b9a176c85fc5b314790a9630e8a7f22aa2ffc5f2843b054a018c061865b0ea6197c3a486df0cba1d5434c86f517ea) (ReplayFast.packedGroup 6 0xcd415281111413018c2e28bab0a8245e45fb82a3077e4102152c335026e4344042806314122b0c88580c30cba1d543738335158604dc8688021010a2dfc1528441204a43e45f54ac388922fd2504c335026e4344010806314120cd40884a09810a18742218beb15863f7c5d5410f8642043a19ac1ad17ba04dc157808500c60cd458c80c30cb61d4c37a8a0916d63f5e868802100ba18745f3c4f717ab18745f28bad17fe29fc1908fd717d92dae8768ff117c92826042806317ba04dc15783351632030c32d87530dea2f545ee8137055e4344037802100ba18748768be7174e13f41908b6b101e3fa219acbdd026e43440428063066a282488580c3212b19743aa86e7026e434402e861d09ee0a96010808517fe2eb415290f917d928261dc8393026e0abc8688b9b004201cc30e8bad212a0c845048bec866b04dc868808500c60cd488580c317ab2f7409b82af21a201bc010816100ba18745ea810301c2203c31290de97ab137431290ea90b3102c42c4335826e0abc5ee85c50a8217042e390d100de0084042805d00c618745ea810301c2024440781d5066a030a5eac4dd07720e4c010808500c601cc30e850d222a2f545b180c306420754504c80f14121004202837707b9445630e84fd200221c489e50f986aa4532545c4e31515405630e84e314392f760d6813721a22f74885808500c6030c80a80210c3a18848c4862521f20c8451185a90bae289287ccbad088a2e9a80ac1ad026e43445ee910b010a018c061865d0eaa19b432d87530c8a40541dc802116fe0c84879c171000a01da5bfd0d1175a110432f87490dbe43448b18b7f175140565ee80850726137422583b901a6008430e90150642456c504862517be0d641c08402a02b43cc09b4bdd826e4344010808500c618742218447035a2f7455f8ba717c23f7e19082a3021f288c061858d0cba1d54336810f02e12f7604280631fbe030c151813721a22f745d24fdf97ba0ee42218449026e0abc32d81d50ea6150437a85bd0b8e11842718bce97bb08fc09b4bd585462d8a0eac65f0e921b7c32e87550cda07548264ab7a02a030a3adc2a11fa504de09b805d0c3a1d6c21484f70c3a2adc87e8bff087610dc7ef9132956f10a430e90a314fe43e45fa475b8eb604dc5cd80210c3a17c42f480d301be11142248441204a2f6c5cc8beb0ad615345488a210b160ca42d49167149a2a4c4eec2db04cd1d6e0d68085026e1d6c4ee805d21460ac42e0807105ba2e645d582a703e62ada3adc1370eb627765fa81118c4a2fe2087c111021e3db23adc1ad026e02140318443088e2fac5cc8be306aa0a9c061865f0e921b7c1fb911507350fde2a38bf684c31d543734137826e01741308429085a10c421583f30e85098609b805d0c3a098427b43f5811e0ab4070439981221002130c1ad026e00840428063088a112422090350186196c32e87530eaa1bd43738261172a2e5c5d08355230e2772130c085035a018c061865d0eaa1b9c34c865b0ea6193c220844501be034c010826107722acc5f083f707ea0fc42c580090eb5098604281ad00c6030c32e87550dce1a6432d87530c8a17a422485f1088a15ac22080d900420e645f083f704c20fc21ccc085035a018c061865d0eaa19b4010805d0c3a0e6419081711442041c086854d22c10e6604281ad00c6030c5ee9162826f0e6409b8b058c3a10bc2159020826f04dc1cc8b05206a44cc5ea918c9fd3040c0704bd58c3a29fc04281ad00c6030c32e87550dce00845ea8fe922f646440d68085004219743aa866d064205c4083807100ba3f1e0a08fc69fd30eb40388085035a018c1a780131fd20e925eac61d14fe19743aa86e70cda06b40108085230645fc190816f0306464402e90eb17aa2f4a8bfc61d14fe45ee32e87550dce0084042918f22c52f56081917a960b06b4042805d00c6187485182b10b8217140388a7f0b8e150416e8bd5160a2e745cf8b8b079e0a8c061917f0cb52c160d68021010a0174031861d054e030c32e87550dce46541e78bef175e0fc42058321160a203c07e80e0a32b018c061865b0ea6191403b800713cd2f560d6808500c600445ea8b9d173e0f3c5c591950546030a16ec08f04ce0b7407051958042021402e865b0cba1d4c3aa86f50cda1184800816d09f22d840c19193820607825eac013035a021403182a713cd04de214839900420214031861d035a2f5481a80c30cba1d54373913314fe462409b918f23234534878518f8c4a2fb45d683f10a92102c58141378732018c0108bd5085202140d69035018644cc8c68137075a197c3a4869101b20d3c00983a70a8208b28c4c65d0eaa1a6433681ad010a1d0c8b190dd231146365ce918b8c4a2e8209bc61d14fe19743aa86e72306462431281ad0852037c0698021010a04da8c4c65d0eaa1b9c33681ad085203340698021010a1d0c8b183f10642101c204840b02de2f7c583818300b202aa09bc13717da45345d651838cb61d4c3228260a2f70d0c0ef513397ca18945f44bd5835a10a406f80d3010a110c2238be1172a0a9c061865b0cba1d4c3aa864f0cda1a6437383f707e2002486e875b974e15241338afd04da02721fbc2a7019a034c04284070812102c5ea8afd0a9201645d3913301590e661c9917b214640d42168021010a058402e80630c3a)))) (q (q (q (ReplayFast.packedGroup 6 0x424c21a9157175907de214915c83ab07dc0ea801102220084190861d144618842ed8bdd17f107de0fb90d100222eaa0eac011035a021403181d503ee0a74061865d0eaa1a6433682110022044401080850c3a0c84407817102de003c085818304ba09b4138826f163e2c045c186df00b603340544211a1a22eaa0fbc1ad03aa021403186e7206a030c32d865d0cbe1d4c3aa87490d5219b434881f70422008400890350c3a0c845119079157e2dae8448ba0957f06b40428021064205c4083861d10160174031903316fe3f1a108c1f70dce2afc5d0821122412afe0fb81ad010a018c37390350186196c3a986a903aa00845b5808f157e2f7c06b80df0a822f9c5bfc61d0b6616bc5bf8a2297cf075404280630186196c3a986450e862fa45f98077075a0ea25b5c1f70dce00845d8909307ca459c5b54bdf811e030c32d87530d52279c0f4912304d209b41614abf811e3fa40ea41f780221b9c088802103ed2a56134826d1f9907de2f485f1072615ac30e86211732176c5fc854d03ee2a4a548c0630186197c3a486910cb61d4c3548fd316d20cac85c46e7802206b404280630dce0a8c061865b0ea61aa45488a0903aa00845cc81f316d23f7c2dd4a918dce0a8c008808500c62e640f981ad07ee279a373c1d500222e645d582a7011e0ad413381ad1fad0756008811117710046008842d086210ac58291570e85043e190830f1341004600881d50042017430e8abf021e4344373862517cd1b9e008810f21a2442c04280630042075408886210bb606b4061865d0eaa1b9c34c866d0cb61d4c32281610c3a2a52087c1ad002240d404280630186196c3a986a9021e044431085db0042187454885cd144a2dfe19482c895232dfc0478011206a021403180c30cb61d4c322802103aa044431085db021e2a440388abf0e862fcc03b83ad078a446c5ef4bf3810a018c061865d0eaa1b9c3368021006e0024002803907e205b45f98b07080e060c13680b096ff004481a861d157e017427b8b7e957f043c0088ff121a2442c0d6808500c6030c32e87550dce1a64336865b0ea6191486881110c4200442ed81d50042058430e9037088a2afa81bc61d17d22e9c2e6832114493fc60d68011021e40d401081d50022044431085db1522111406f80d316fe3fa61338fd784da2fce04280630042448c7e74b7f810a018c061865d0eaa1b9c34c866d0cb61d4c32281110c4200442ed81d50042058430e8abf97aa189454ac7431762437c86e8fd7144a114c1f84a918be217a45f4856b1fe1043e088801103aa2ed45df810f17362dfa087c111088a2dfa008c1d50222008404280630c3a2a4400890d10dbe0a742218447035a2afc5f0810f174d00460d681110c42177c042806303aa2a4414e80c30cba1d54373866d0cb61d4c3228bf3004218742dd8a9506423f5c0b88a250022003c2298b6907e2421a54ac1d515222fcc2e082b5152a0f3c5d74bf38042021403180df088e06b45ca82a70186196c32f87530e921aa43488bf30a8216f47efc5c722460b225f9cb9500c640cc81b4a91822202143108bb5035a111c8ae90ed17462e348af81f316d2177c2dd41f78b522a420eac1ad03aa3fa4868910b010a018c061865d0eaa19b432d87530dea191401081110c42176c5f981f7077201747ef861d17621734230862509f213cc5d64fe9822207540fb8021072617a42f8856b0c42176c02e861d09ee2f6c7f88af100da3fa27f8c5cd14313fa602e814515e12f6e5df8b7f8c4a2eea0eac11103ee1b7c0d681d48dbf18848ac41d58772021403181d50546030c32d865d0ea61d54322866d1fbd0756088915f0dbe07dc1dc808500c6030c54a900f056a445c0ea4a95810a018c061865f0e921a4432e87550cda196c3a986a90c8a00845c5919500ee150400280070b7605c411585c7064a0b2236fc1111746403c15a8bda83ef06b4010811103ee43445bf910b0772021403180c30cb6197432f87530eaa1d24322866d0dbe2a547efc3211faf0084042806321e52fce30e90d3177e288c5eec5a914492a5631085db0c3a2e8c5d885cd152a18942d98bad201a11045d44b7f835a2dfa5c9cbbb091e2cba5bfc44301be044404280630c422e4c1518b7e9727110c0fb90d101be044404280630c422e8c14e8b7e83ef06b40fb4a198c3a2a542d98a9283ef04445ee90351432095c042806301860e4c2f485f10ad618842ed83b917e62e4c5ce8ba108820c840fb906b20112fce12b903523162e4e0428063018619743aa866d0cb61d4c322802102c2465403b854d000a437c0b84a198c42044406f80d302c20ee45ee8a1904ce09ac0fd829504da00cc1c9808500c6030c32d87530c8a1bd45f98fd708962e4c81e4fd787720e4c30e8403080e106c22e85cd20b528661c985e90be215ac31085db14322ec25f9cb8d21ca2efc0f5916a97bb06b422180df17b7044404280630c42457c5bfc0c303aa0a962a081378bbe16f2088c05d026e4344157811108520a945bf8bf321fa008402e911917a92dfe152842908660cd68868bea854b10a4216843108561d0c876910d17c104460d682a5066a04dc15790d100422c645f981111fad2c665ed8a0916322dae3128bd496332fe4504c44717c50a9619a8137055e43440428063054a282488580c3212a021409b90d1055e) (ReplayFast.packedGroup 6 0x17430e80d3088e0b5c7e88181022a2c6c01080df01a6187402e82d7030200bc13583f3022a3f44008844907ee04dc2a0833487e70a8c14e8ba2866b2f7c5fb8bab17d62ee40438b34826f188409b42d7802211241fb8fdf088e10a406680df01a601740318b4b16a62d545ac8b51053a022419a82110772030c20384090816150432d8b4f15da16f43a98059015a171c37a826d08c2400484c84f916860cfc0f240218802004402e861d1fd200840488a7f080a2d44018818080433fa4010840100ba0b5c1f982ad0c3a023402e8181022a3f447f88b9b20431874046805d030204547e8801102fa162c7eb4ff18c3a023402e8181022a3f445f942d7802201745a88ab300e2023c156826705ae03827f4c40100ba187427b80210802004402e861d1fd2024420280311f7e430a7f4c021080200440be805d05a63f441f982ad16162f642c58fe1a2a62fb25eccfd115e10fce30e83f2956700448a74401802210045b980df01a6008402e861d15662d547e88181005e045413590771fc12dce06f80d3002205f402e861d204a11045aa8beb0302162c017826b17552ace200801116aa2f645fa480b84d63f82200c0d30042004402e861d0802202c1fb8ab321a2442c5b98fd103020454868801102fa2c2c5f9858b16ff18945bf4ab38022100440583f7004240d47f4480b81be034c008817d00ba2acc82984411016162c5f04fe981be034c02e861d16e63f440c0802f022a09ac7f08a7f16372c6c59b4fe1802205f47eb8bf30b162e6a7ebc07320e52dce078842901be034c008817d00c618745a88b5d14fe42ac5a990cf0a92099c0448b4515da09b4061803d0816413c04e44018bd200842008b6b01b21874069805d030200bc2f8839301be158411b4b6b81be034c30e805d030200bc13581151fa200440be8b7308822dac0d88b4116723f0e2c58b2c96d7442c008817d17be18ac5b5854d17e72d04591c14916452f7e078842904222e6e59c814916392dce7e8839301be034c30e805d030200bc135910b022a00c41dc80f10852004403183f70896100c2038abf228a021c061865b0ea61bd4271845a957f2cf40a48b208c572ec42a68b8a880300440be8b5d08024344315440180222d7415583b901e210a40be8b470a9a1004315d0ab08824162200c01100c615243158aec85a7004486140218562004402e861d157e100455f80210022216416982b116e61702169c2b1157e1704010805d214601c41698bdc90b31874310808d01160244576842510b22d4a5b9c05d05c645a255fc01116e62afc5ef4b73888e034c7eb4abf802211242218abf16e64344008844907ee10a406c80d31fbe0ac402e861d17363f440c0802f046e150410882a322892e6e5b990d1002211241fb8429019a034c7ef82b116920a8c19a8211080e10242058541169e2bb42de805905b202b25b9c0110892110c55f801108920fdc21480d30562017430e8b731fa20604017826b17362f9e15182a717152e6e7ef8fc304212dce008844907ee10a47ef8b47054e084431dc54716b500867ef82b10022017430e8bf3004210065aa83f3811a3fac0c08023022a2f9c07040219fbe2fcc008805d0c3a100401090ed16a202347f5818122d204545f3402185623f7c5f985c50a8200841518257002205f4031861d0c42428c53f83f3011a022c5a38b53084a10ac1f58809066e44aa1f9c61d1fbe2fcc8518a7f00e2100415885c10b8a150401082a3010e004402e806307e603841fb8b050206030c32d87530dea18ec5cb8bef079e465231dc5c71fbe00440be83eb08be11741e78bfd09fa2dca200c2b11fbe2fcc2e085c700420a8c043801100c6187421683b917360fdc061863b0cb61d4c37a909f08ba2d645f68407011a10027efc01100ba03b407280f116de2c047ff8b5497e7004422483f7088e110c21480d300420a8c1588fd717e62f7a7ebc01100ba18747e3cb511fa2060459b81151637052458d4bf3802218ec55fcb5317da3f448a940218562004402e861d004243445a4808d1fd6060408a8abf22d22f9e07e8103033d2afe0088b491fa22cb40468449088e2eb4247880a94133fcc322402180420ac4008805d1412428c2e285c100e20e4c2a082dd21262eac5c58baf011210ac15383cf20a60fdc8ca4a0980420ac400880d3088611242238abf101628241fb82a708520ac4008863b17bf2d545618bd99fa2123c59d480b8022017430e8b5110162e9a55fc01100ba18745a3880b17152826008805d0c3a2d4c5d4880ba05a060231dc01102fa0fac19a43f7836206d459e8fd116b10cd604483b900c6084406185410cb616f43a985c71fdd084603180890c7640320eacba1221e2fa2010c0e501e244ea008c05d0042004407780e501e2075430e85f10bd22ee45fc913b064218945118bf50b1616cc5f58a2114fe110419a856a83ab004407880e501de038c010805d0c3a2ee4580913b05620c84045880b01c2075411f8bc883ab111c504861d0be217a45cc83f70ace2882008c011157d04461a089fa802308440ea801100ba18740888be314fe2fac21a905c822304440ea84290dbe0044219843917d62f645fa4bdda24644a2108c211157d2e0e1a0912896ff18748104abf83aa004430e8bf9087610dc5f18a7f17d51b9e8148bbe8423075408881f71fc2)) (q (ReplayFast.packedGroup 6 0x162c3fc8b910686280a42cc30f166e2d0420090ca89d30c8430e8859144626842c584e9174121661909045207207542748ba117322acc5b044e9a07207cc1878b37164e2cec5a084010a9a03d427441d58bd217c42b589a9134e162c0ea480980222b4c565916f15c918ae087914f206218745d48b8b165a2ec418783e91f7645221f4cbb1157618742f885e9174e15ac31589a713b627ac18ec31f097e0fa2087d03100221884158810f02fa2d4c5668b47164a2d540358101061e0c7422380e101162c6442c431d964a00845a8848f16b10b5e18e82d6821f40c45888ac300e2111c82982b10c42043c08080e10116109430e83210fb6203c40f8809203e0fac1878b9695872f9c8058021021e0084851832115862c8c80f8b1b15212c8e30e8bdd13420d0c09e8b329637188480f84bd173a2f9418789a907d612244cf8bfb084a108402681e6958740e42868b1b203e2b0c548ca9117c12c6e30e89a1202a2e741878b3c958710a425e901f173a2dc4561810d061e03d44d180c30cba1d5433681cb02d5043e008861d15a62b2c278810e96230ac4008861d0c422b545d48b8b165a01ac080830f1622111c070808b0ff61fac58cc42507d61fa2588cb2d004241f2405c80b17fd2afe16780e08e870c843a1858b0c4a45023a1c5e90be215ac5f48bff097a1d0a405c50d10162fe254ac58b22e5112e22583930d3614342148be7152a2e745ff8b7117ea2f540338ab381ea435c0fa4a95897a2c64405c61d0642189450e84fd16e91d0e30e83210c4a4604510463b8ace16f22dac0f513cd12e65f580f516d9122e0088acf01ea2b7a202cacd04962d3219ac01117ba13c41258bc505a712f45e74167897a2f7209bc25d001e07cc0b88b97097a2e7202ec2f70b7900ee22486de8043112485140118042004402e861d007604dc03790d107e612e4169861d14fe02441f2801100ba059c3a18b51030200c4202844116fd059e30e809100ba018c2da816703020cd40188115080a100c2148441080e2e4c5f9848b0186021c59691031759122e32d87530dea122c1dc862d8b9a11720b3c01100ba18745928167091e13dc5ac45b580ba3f440b391770062050225cc4430dbd04de30e803b0022017409b82d39fea0fda09bc61d007629fc048801100ba3f1c010803b22be04dc30e809100ba0b4c7e88181006210145b584410917122c59d42d3a2be04dc1f2801100c62d745a58b4720c610ec077816722ee0d645a783b3232a18dc005822c82cf110416941378c3a29fc008805d00c6110c807917700620d647df8b4f16962d445a38b49007e0ecc07780770c8a1d4c346863b206500ee09b803b21a22acc30e808d00ba060408a8fd1173604dc01d90d115661874046805d030204547e8801102fa43442008b230b160524589403b807604dc010801100ba187481a81671fa212e40d883f71f762cda25cc021026e00ec81a81670c3a023402e8181022a3f445cd8137206a008401d8167097216d421b91008b6b0bbc30e808d00ba060408a83351fa22fcc2da862d0112018c061865f0e921a4432d87530d52193c136801102fa0b147e785a72246279c11783eb000e07ac187809d16520a0457545b5965e052458a44b98c3a023402e8181022a3f448108bf282cf004402e8b5d15662d2c5a98b51168e022421b816720a60fda0b3c0ef011e00440be80630186196c32f87530e921aa43488167164a0c3c55b822b0b4e07a454a416781de023c0088167005e09a413682c50b9a2d520b3c05d00e2050201dc137004200ec8688ab3066a2acc30e808d00ba060408a8fd10726411425c8b9b0c3a017427b8089002205f47e884010c3a023402e8181022a3fac0c18b7302ce42b225ccab31fa200440be8fe1080241ec2c58af088033f0c5a04169976e2e8c2c58bbe807704dc0108011206a05a401d83f70b6a2dac5b9403b804204dc81a81690c3a023402e8181022a00bc7e884b909ee04dc81a802102d202347e8861d00ba060401781150972100409b8021206a05a47e88abf066a0e4c822803b17260bbc136880a957f02247f04a91891e2fb2405c3930bd217c42b5806317b23f3c7e6854d208e0c9455b403b82d202347e883350c3a01740c0802f022a12e41c9904500c600ec5858ff1010e441a25cc0df101505a61c985e90be215ac82280110c422d745a98b470a9a05a42ed8337866e40220b4c54d011200445a580ef0c622d6a09bc021026e1b7c09b85b5026e017430e84f7004204dc25c808d1fa2017430e8181022a05a4316cb2b02922c420b4c021026e05a425c808d1fa2017419a861d0302008c08a87a9056a00c48af8fd716360eac5cd81f3010e2da421a8abe8973457c008805d0c3a2d4c5a384f7002245745a481f301122d2c07783f716b2407454842d789723db20b4c13700421b7c09b81691fa216d401083350c3a023402e8181022a0b5c15a803b173516d6008805d0c3a13dc1fb433580ba03b4077902b0b6900ee1aa84330112457c02e8fd100c6030c32e865f0eaa1d243168691066a00ec200d085165500ee30e808d00ba060408a81071fa2018c0f9801500762c241878fd2866b1874046805d030204547e88fd682d304dc010801116a61b7c01080111696017430e84f700222d1c044829d07ee2d640b48b5a85af0e4c85241378042) (ReplayFast.packedGroup 6 0x44aa1edc19500fe091c092839d041600d219ac0dd01b6238c2e041c381d6279a087c10f00222b741258bc4821f008406d80cf080a09ac019826704da070c0dd85490336433c12b85e9066a043c1f480850342037406a85f10c42112c21285d70ac614e41d283d70c261b24578833311aa0c3c5cc83db23091b2631085d717f22c1c600840b14f5101601081c3066a043c81a840507d116d62c590bc880b10142f885e90c42175c2b185b506422a542f885e90ac618842eb8ba11682300418789a70c5e26ac210857507aa26722dacbb11716236c2a28bae83870cd408783e9072600840e185b504ae15241c985f10bd2158c4e945b596160c84561861d135226842c58bc2866b00840e081b9021e2c94125834706690e8e25e86251015043e1f480850042068406e80db019e17142e085410b8e043c5cb8bef00ce0a9c1d18b39021a0c3c371832103e616d41188bed0d261a440dd87110e922db433986c902d6072488f46e3a12e2ea22dac30f0c3a0c8489f43a397d60e4c0d080dd01aa06e40e08b6d09722fb458280c30cb61d4c37a9001075a0f0c88d8bd6821f008406e80db0b82033c84b85b50042036c06e85c50a8217041f4808503422f9c08781bb0dc6236c19083a316562e645b08065021a10ac07a80c30cba1d54336816b0306238e16c90fe874706ec00883a3061e2c4456543a383e6019c06d80dd0b8a15040d080d50c3a188431789a9134208c421083ed0d260d5c38886630186122c1ea83a291b706ec04281a117562d8c5c58b2d085603d4404c067061e2ada371c621084a066c37183210c5e23541878b9916c2202457948d5964e2cec4048aea8dc72eac5b18b8b15ea2cb42058187061e2352087c5b507d20e4c01080dd01aa004431081c3021e236c5ee84f10dc62acc190862f08420f5488d48db81ba036c2e081d305b643fa087c6211636109446d83210c5e2acc187810e91b718745d58b8b15ea1b8c205830f139d16d601080dd01b617040679097004207040dc83e9072602145f388db06421d0c4718b9d03e616d2471c1b9097a2f7412583468b6b019c0e081b901b603742e28541034244d45b885b517e9236e286861d17562d8c3718bad09fa275c1998a1c90b32c0c5b88bf51013061c20588e28e871434008861d09e22b8456f8acf09fa2872317c61d135226841f5899e87d317a401080dd214617c42b580db019e0fa45cb8bf120d6216406e90a317e2070487843e98042037485190350bd217c42b59045207202140d080db019e27443a181bb13ba0fa412b90cf0a92099c135819b04da07a440488db172a2cac5b0918516ee0d5408681870086039c00a862f0131236e1878b37164e2bac2a680e713cd2026404906720ca202630e89a713b6059446d43e98bd217c42b583e910122e545c58b9f0642162c8a149dd8bd217c42b5861d17422d045f4830f1802151c4d389db21be05942a4819b11b51d0e4e8802101ba428c06d80cf0e862c2c562826693a3008406e90a303720704592824b068e0b4e1698bdc90b32ce418789a713d60c8419485a9175226e44ee89ec90130c3c42c832116590fa61f4862b86424592202c01115aa0c84404410fa24a2f72010c02100221012010c021021e152412b89d10726414c3158fb913a62dfc5f849d38c42175c2128b1b13a62bc4559830f14322e642e48b9e95e32d3c560c5b320d9274e5d0830f0c3a2fe48988bc30816273a225c01115ca10dc569806708952746010810f0a9218742f885e90c4215ac3158af109ba10944e98ac1172e2ce45f8906b061e276c4f589d108ce3dc24e9c6210a92109404790cf055a099c136826b010a06b45a485e90be215ac81c81e904ae2c8c4e98afd04962e4257ec30f16762bac19983da93a7152412b8b4f15fa46144e98b98969f18745a789da95fb15345f18afd13a7102c2d989d2969f27ac1f589d0964702145a08bf92262444c5f4810d16452bc6010869b021e023c1568267004218ac562cac515662d3a562c5e90be215ac30e8ac517422e545ce8b9f097a150c4ed4ac58c3a2b144ed906515e22fa2562c4bd097e2ffc562906513d6269c2c491469693411481c801108962b72315c10f011e0ab4315826a964b004457282dd8c4a2b82010c10f011e0ab413582dd0892111c0108b5916a218ac2478b248043043c16e844700410b7604782ad04d6009416e85c08043043c04782ad04d600843158b4915232a4459c4b49804240e40428549011e0ab413581e904ce09b48678b1b021a2d2425e8b4f85aa2f725a4cbf517ca2e145818b2386aa010c20580eb013a0054317c62f0ca52c6e31084250c3a407c59d8aeb1633102c467ca150666273a315c02f004a04fa225c01115a62b7c5688ac7054e010c20580eb03ab436404e410f821e07540d6914e83ab06b41fb90530041043e8059031021e453c31581d50c3a112c5f886251f762fb2225c32107261874467844b1632288c200858b061e2e8258cc393119e187427b8ab29623092c599444b872611142258ac395662f545ee862506862f4a559c4bd203e0c3c5ce48cf864218744d089a9097a162c8548bfe83ab17a408785f10ad618ac8a79031064207545cb8b3917e241ac18789a683ab18ac087914f20622f9c80581d489d3233c19588e083ab0c8427481d50bd217c42b588591742))) (q (q (ReplayFast.packedGroup 6 0x4dc190825d063a2dd42d68b70863b0d045ed425d8c3a27ec50184bd0b162ffa0b7c021021e457c0d680850c3a05bc5cb8bb716da0d04079825d22962fb427b8429063909765db8b6d06822fc41a4862117520c8450181f58b52176c502416f80420d24087915f035a021430e816f03ea0a9412e8b6116ea13dc0339137011e037c1338b6f04da03dc8b843358b120c2e8a3899a84bb457c30e8341061613dc5d085f10bd2188422285db173215ac12e430b81e60d040d680850c3a0c2c21b84f7063b019c04780df04ce09b47e7430b868206b4042861d09ee0ae6033808f01be4094133826d1f910a96010810f05720a948c642b996ea18945b842a5869218741a082a50572293c2d4901714a10ae60798625097e10dc03381ad010a0c2a152cbff097a2e0a0fad15f035a021430e8b8d0dce2efc3128bbb03ea13da0fbc067045907d60338b65011e037c222826b17722ed40f480f522a1073604786211ff2099a0b7c0210692043c8af81ad010a17c42f48621057207340b781c300d607dc04580f901c210a422285db207215ac18e8321054a216432e87550cda1a6419a800f03e605c40fa8ba0866b098c2c58b75068244e4502431d97622d8c5d5834104bb173452c41f78042043c1a481cd0c420a440cd81f7089600840878349039a066c0fb83210c420a44371816f0c3a13dc0f980670642457c0d680850852111412e87550cba0fa4152d0db17c5097619080850d3207d412e8271160d07de30e8bb115762d8c57a8341030e23b4470831d11dd070e0088ae515aa2b3c2c583210d0905be010810f069204dc0e1811122be05bc1d18b9c839b457c30e8169171a2e8c86986e7177e20645118a030c4a0cac0fa8bbb0eaa1a3c829908f1769043e0108621021e023c15a826704d600940fd8295039a03ec0fb86210042043c15a80dd214d07de07084470be217a431085df0c75073608782b5011e099c136802122be06b404281cd172e2edc5b68067068203cc0fb8fce839b008408782b5039a03743d441cd8c42023c15a826704d607ec14a81e9004a09b48af81ad010a00440fb81cd0892038407c844d15ad07361a4915f035a021430e8335089a03e407084470a1a40e41528b9916c207345ce42a5810a06b48af84050cbe1d243488621054a08b2226c01115a62b3c83a806706823f3a19ac61d16ca2eec25e850d177213f452483291439043e08780dd01b60cd42e0444b96c24284579433580423e7209bc02106920cd2087c02122be06b404280110c42043c56e8b971752019c0f9832111b6113409b844908960a3c1248bc4826f0c845cb8067176e457c0d6808517da04dc3aa865d17d6202e07b842f018504de0088add01fe02143368699026e09b482490070306202c58e444d97522edc0088add0c420a4457f827101d2097434c87550cba030c5f58425085a24cc5f0844d081e24c41ea8bd691b72ea41908bb70c3a0d245b6834102c6235630e89fb09ce2fb21edc6610185070e31082910336070c19083db0dc612f45b890a116051b8e30e89fb126a0d041388aee87b718745b28af71776061c25e88e4838718745d18af516c62eb40c38341097a23b2088c0110c3a2b5456b8acf09e20c84088410f8042188408781c317160c841ed86e308922354225828f04922e4246acb8d17162e643108291084a2bcc205827112651b8e5c583210dc62e721edc1c317160c840108b8d0c3a0d245b0834113f612f40b18b9c8387008408781c30b620f6a42cc42b2105112e026808b01fe01ac2f885e90c4202b4210807f07aa177c2b385ba87b7019c8af81ad07b6112c19081f30dc62fd421588588dc70f6c026808b01fe188425e86e304920a3c056842103ce142480a485981fe02145dd80f7018619743aa866d0d3209741369049200e060c590880b821605aa225c04d011603fc035915f035a02143108ba3175a2eac07b8435097a030c371865b04921d4c03f828f0dea0eb40568baf080e173c22e43db8c3a1884148842507b60c84405844b17722fd413884bd1269202e31082910c3a2bdc58184bd126a2de412486e3868a2f72225c61d081624cc50a8271097a2eea1edc61d15ea2eb45d584bd1631070e010810f22be18741a481c302c605be07c8067035a021419a832103e6101432e87550cda1a6412e826d20920f6c0c1816f02d6043480f440587d22ee45b78bf501e643a21f4c42b018603dc07a8b6487b703e403590491fce066219ac50d0c3a2e8c5b18bad175607361a084bd09fa29220e1c0210692187431084250336058c31082910c3a14340e1832110b212f44728a15143a27ec49a8097039a2bba0e1c50d17462bd45b18bad1756102c1a084fd148d043e8af81ad010a00445698adf15aa2b5c03380f708560c840f980c30cba1d54336869904ba09b4138826f158e2b440458057021e401c07d8ac90152042c0c1816a821f0c8430e81630e85008601080cf01b606840878b53168e022403382a70386453c5ae90cf0a92099c21b8b4515da09b4021833503aa03ac5aa433588162d520e1cb47054e019c5a980890342037406d80cf0b8a2d542a0842b066a15241358aed03d2070a19acb5316aa10ac06d80dd0b8a15048518b4700222b340d080c901aa033c2fa85f10be60fa407580f515da2d0c026833503720f6a1f4c2a700ce) (ReplayFast.packedGroup 6 0x4040e342b9809e0ae2105c20b17890ae6046861d0e99082e5ee840107d604441878b8b0b162e820e3c34700422f9c5e285f10bea082c5ee806b1fa2043c0b0817d011a188404483ed07de0fac5d28b3302d204442128421216201345c881f31fa61a4c38886630c6a1bf403f83ad06ee00d40838015038e2c340238b5e838f071c5e4425d97ba2f140fac3eb166605a4088416f87d604420b4c30f1721044620289b0821f01940338b2a807705840be8fd1011a00445698add159e2b2c15381a7061e00ec572858b15aa0ab4135802f1f7e06fc16e403b8112019c00882b115be122c21580c30cbe1d24348803b046207a40f9826b15a900ee15880110a8217142238ae30a8e2b6a010c011004200ec5668243169900ee087802121a2188408881f5064205bc121823d051e2f1412e85df007605a431085df037617a42f890530ac22f4c5e49155201105a65de8169177e2ee42e48a3c84bb0c8430e8bb3179e12f449a826f16f905be0fa832102220084868801104ba0ae40b7823b15b105be0088ad70c3a1884568828f02dd04fe0dc813e8573004401d84f084bb004456b8add0c422b942ed82b883eb0084868801115aa090c5d2411180420904088416783720382088c011047e2b62087c10f06920084868862102222edc5b68ba906820c8450188d5007607d45f84111821e0d2401090d10c4204440b382d3047a0a3c12e83e916ea2e24137909c85a706b41a490d107e6402c3108ba317622d8c21b80f3068217645d785cb107a43ba0e1c0f301ce2bda0b3c021021e0d2408886df0892090c1694111a1a2004456b81110076070a087c0210022059c087802104820044572801121a22b5411f834707d1043e01082af021e11242e085c7026e4344805861d035a0c745d48beb09722f845f782a300d210b41db80c321f6196a18ec1ad00420abc08784490b8a150409b90d1201609040088ad509162b7c56d8ae3054610ac0348355054b0edc820416784822b72087c02121a209040874137888e43b2087c01115aa0c843a140218c4200840878b531696457c0448137054a2d5421580f702ce176c5a68b5d168e019c0088acd0be217a41248b450ac62d6c0f58545066e279a152c137021e2d4c044802116b20a943128b5c854b2d6480e83f7168e019c8af8b4b00222b343108b5501ee202c32d87530dea0a945a68249168a177c5ad81eb0b9e279c18e830b8a82036c2de42a587ee2d2c0338b591016196c3a986a901ee0cfc15282c8826f043c5a3806716a60224010915f169605f41a48b43034e0d04079830b026e453c5ae808f086e030c32d87530d523f3c884826d0b4e45b41344137968e05f409b83a387da2e0a09bc089026e03cc0d3806721dd0cd60478f6a861700840878349168e457c5a58b4301e62d4c04481a700ce2d6480e80c30cb61d4c37a834116b22d0c0798b5302fa18745aa850d09fa29241f5845f054b173c5ad4167837616c209bc4490c3a171c2e080db09ed043e0428021002206b48af810f026e059c0dd82a515ba2e5c5db8bf117d6019c21880f70b9a030c32d87530d521bd4185831d81fe01ac0ef81e50db613e419a430ba1222eda152c021021e04dc0b381bb054a0e8c18584370c42176c8af81ad010a0044225831d15a641845cc806b01fe17340ef81e50db613e403f83ad08c21bfc367866510b20ca4410431d8042043c09b81670c42176c15281bb07460c2c22585f10bd2158c82990650639112e2f885e90ac6408c52c430b86162eca202c3290c5d0fa619085b48747457c0d68085177e2e845fc8067085603dc061865b0ea61bd407b801115ca03fc03581df03ca300436d84f90b9e0cd603f83ad08c10a9631085db22be06b404285f10bd20d14152830b0ac6408c19a8333217e402219acac113d90c7e06185cd1f950c2e31085db002217c42f48ad7171a2af45dc824916f6158c29c8bbd0a8a17248048aa114320c7c29484bf1ed90ae60088ad515be0c842c5893e854b0cfc30e81bb00222b945df8ba117f203fc124842b01ee2e2415283a3160e09b413790491762076c15c84f282cf043c34d830b021e00840b38bdb0c4a2e742f885e90c4217642b18bfd0b96151452c831d865240220b3c16717fd0c2e087869b00420d1409b810f061644841858bdb0be217a431085d90ac618945fe85cb0a8a4334804430b802218742f885e90c422b945d08bff049212f42ec85630a72300418e830f168206e4185431d93b6277c2b689d886170044572806b02890a965c480e904ea0e8a0b7c26f126904de087802122be06b4042834902de033c06d8137172e2edc5f88b6d00ce0d04079914b17da070459c90bb061e266c19085b70b522ea48969010826f05bc06d80cf00420d240878621026e07041528267063a2d8455a8b75164e0c3c18587f9065217642d489aa863b09b45ee84bf22be06b4042831d068203cc85d83ed0746162419a8ab916560c3418543a397420cd60338fce863b2e3455e8bbf21ce0c2c3fc83290b523e744d5430b97ba12fc19a90ba854b0d248af825d054a2d845b18b75164e0c3c31542a597ba12fc0d68085068203cc85d83ed0802019406186610e721b2c152858b0b122aec5c5830f06150a960d68ba117620c3c88f425d82d2434c85e41378042043c09b82a517b504de0108349021e)) (q (ReplayFast.packedGroup 6 0x22487c4679885a413233bc0831ef919b61e68f9680ef018c03b45318c0214c20b5c08502d508ae033822a813b020c04e425f810e097a0b6c08502d905c60428170873701a41cd409981060262118c067046108be033822e87e302241f8409b8106026a04fc083013d0bee30182fa85f3180c17c42fd8c060bf2131c08704c514ce30085328a5b1804296452f8c0214ba335c74f0e4919963a787028cc71d3c38f46618e921a2232fc75321e9134e3a984d28cbb1d4c372465b8da21b1a328c6d10d7918ee36886a68c731b4433c46358e321c5a319c7190e1d18be38c86f08c571c6433b46298e8a1cca30fc7450ddd179e3a2872089af1d9c26b45db8ece1cb22ecc6cf0e7916de367872a8b6b1b3c37f45b18d9e1b622d6c7110e75162638887288ad71ce434045498eaa1b52294c7550d0d13c63b1861e89b71d8430f44d98ebe187a26bc7470bcd005631c801489ab18cc00a44d38c52005225fc321035a0a8c19e44b980ce1d6a12cc60304b1122e3028fb288bf023c54143fd81220ff2058c08b016102b604580ac889b01bc7b143ff81220ffa201c091080508de037823684d7023c1354265811e0992133c08f04cd09a604782688897187426a44058c3a135a200c61d09b10fde30e84d2874b01c41d2407f80d601fa055c08b015502a604580a8815f022c057414180da05021f9c08d1eb905ee046817a82f302340bc417f811a05fa1f7c61d09b50e9e03883a6875301c41d443ed87ca00821f4c6050c250eae1af8f8a83cf014c0f343a380de3d5a008c01115c90dde0088ae0866f004456e431d80222b6a16ec01115910b5e0088ae285a7167431142b980da3f9a12ec113028701b40a1422d8e8a1a8a105c6230b3a0c4c113413f80da04fa0fac1f5030e061466441f59a0a06246bb414580da06e40a241cd8376141c0f041818a0e078a0bec071075505be0dd84f682d3141c087c1bb09e9030e7cc84f481431c44366405d8d9e1ba201dc7530cd500860508bc500ba00840db8feb031e3ffc04481611fa202840be803b068a09745ee83ed07d6030c86883f3166601940d8810f047a2de45be8b1715f2011c07481d4821f00ec0508bb2818700840b08fd1014205f401d834500ba06dc7ff862102d210940b7405d804200ec05081c7011205840be834517ba0fb402e90d1047a0fcc06183f317662d9c0d8806501e60d048028fce818702247e88b27165e0b4c1a0820a80bb00840b08fd1014205f401d834517ba0fb40e38089011a043c0b4915f03ea017406180db034206045d981cd16ce3fdc07983411f9e266c12d8147162507360108621216210920c0cfd1164e2cbc079881a81873f440b0817d03ea0ae4035808d0c3a17d42f886211fd606040178115033e0c1407c80a7044e14dc1c1807e814300ec0108fd10022028456e8bb71672090c124915f00ca2e5c5c0830f03d608ac34987110cae030c0db8fff1fd62bfc0c18111810603a413a80430131030e010803b0142004456e8243172e09245c081eb22be3f4459c8065061e08ac34687530d522edc0b0817d06922db4079834113360b0c12d826d05de2ea2050c16102fa3f44046861d0bea1884044811100d6090c124810f00ba06dc7ff80ff1fd6060414a8183031e006c177830700fe2f9c06180a116f2073419f81db011218740d8822d1f9e10a421a83ed09e62e741878922845b03dc0748b00839b17a40f2831b038712cc30940a197ce188414a810f011218745c68b1515ee2dec5d190e7008e09cc0f5822b12461a4c1f587110cae0282061c10f16562cbc59f8b2915d62c245bc81eb01d2010404c86530ca21d243aa86890d221aac109822d0ada0b1202ec3491fa2043c044816102fa457c5ee83ed07de0fac16981b105ba036c0e18b6516c22d7c187912f220a1a4c38886630c6a030c0748f9b021201720e1c1b122be3f4408781c321620b5a0e1c1c3039a0c741a08b791f9d0c7657b8b7b174609cc02181d485bb3f44087915f05a6023430e8181020e045416e8b6116be2c3418781eb008e08ac17bc01512521a4a16ec61d011a060408a81b122be3f4408782d785ae03cc1a08fcf04da0bbc0a38b0f04de2c4a16bc14716290b4e7e88b27165e2ca40d380f306823f3c136826f05de2cb2088c08902c205f47e8801115ae2b2c12e829d00ca06c41a49075159e04441a082ef04da0e8c7e7425d811206dc7f5818f03063ffc7e8801115ae2b2c8458ac715920a7403281b10082097404c86510eaa197442c8ade84bb0044136827105de2b52105d0d100d220e459b8137080104467e8801115ae2b2c56783410222051c564411180222b5456b8ab10c3a18848588115158e0a447df8271127224f40df892f0b1a0b5c570403b802200ec11f824115b1017602380148077008401d808d0c3a06dc0c0802f2026040c7ff816102fa3f44088816900ba09743108425041501767e8816102fa06dc7ff81110bd2071c30a85f1048e188429c8169059e0b8402e82f7178a18842128af10d9104461a1824b0221097630e808d0302008c0b0817d1fa2188415880e1084a11242238a9102df05bc5ee416982d22cca0e3c01115b104465ee80110c422b4c56e8acb061e0fac2128110807700840b08fd102fa00ec1258347038e1524310842504b907d60fa8bdc838f008401d824b048e) (q (ReplayFast.packedGroup 6 0x9c46ae409590060cbc19887b10116023c57087b103061dc419f8091011602040148019011e0234122821b052204d43eb85a1025222e44368cb71aca357c04a83e71f9d2b8616a828c95bf136431f85d095a322f444b8091011a22e456885a110da0fac22a8e5c95a3022c0478ad095bb166c1484adb89b2179c2964ad98116023c0468cef1c52062c6ae4ad786660ca43f0474f88661d3a56ac6430b212b4e0b2887c95a30b541484acf8a2e15e42974acd84360a4a565c2eb0d6d2b2601480cf0281236e2ff88da958f13844074ac580b202b2561c6030cd1081e10382090bf92b0626f8abd8e121c542814abb810e0a643604ab9854e06d48214ab781fa09fc0564ab58832188a559c103156306ec0704a95888e0ea213ec27d10712a46028807e94d315f42bc8a6e8ae715cc2bb856f14d128ce28b85309433102c2048cc4941333340a88cb493bb03ec66549a984de42ca364c58b0d9124d625e83f0915b09c445648b1879a0f1470048ad813228cc85948a9835604340b548999fc61172084c109021a32da445c1ed04e642ca12fc29903da09bc12f48778876150c1cd485fa0360b1242cc5cd0591046e0de811b0281213621f8a18906b18cc3b788218b52189a40dc28901fa02b240ccf610c4d1fd628a852e8e1b18d43b746f385aa0d3231cc3190c35179610d8302899304540bc418d8992063440d8898899318e43798089010618bc31989351f5211ec504885e831b17944588639031a21dc04280890c2617a423384e709921c3431489dd0c451e962fb85368c73063443b8085011218e444584e113421c2c33284671f461fd231cc5e5095e22c20c6c61d031a188a160c4691f5106360c688ad0106021c31c88990b3e27743d287370c7609e42f288b105760b0441a8319068918e60c688ad0112021c31c85a11152217c4e987350c5e1794458808901061ea420a84171116114c1b5884d09661f26234847a8c7318047b387a5031a22b42f288b10106021c13d8279041e0aec16087c9106a0c541a2418d8c7218740c646398c3a18e445688590c451d9e314880a8c73187431186390ece222c4d487a91132217c30088208ecf179445884af142918e6375861f0bb6277440c418d8c46166c2cb87670f4a226439b86390c76063250cc35f07491bce3798a190bda11ea50cc5e50c2622c2379c6f314321e942d086230bca22c42f48612950714b4331873094332864379836b024e0e2c44c8a830f92179445883170c352a0e0418087041e09ec35082e50cc60bec2f185308f03165c2ef418d824e02140418087031a09ec3c0820f15211bce1b580830112217c50c84170de618e430f8a82952304c43e44a83824e0214041818d0f0204c43e48a7b8c06136252cc5f10c45293e1748a478ca242ba50cca191099288e2fc853c9043190c4104a19942a21dc23e8465126a1c2c27386650946124c09e87f48bcb183c2f284a1109917962f2860f09320224041848308fa0dac1c0893510be1c3430f8416942b11a423e4a0986d6105a502c4690901277604480870b2e27744564a03844a0c1a4fdc38b0901164e3ab85db0b2526a604480870b3a165c42f88ad11521ea44d489d293d70e1424149e784420c224cdc4d90c521652315c38b0a7917964f38877024e17fc042808901061d5c3ae84db0e0e0b9431584c7031a17944cd878093cf17fc4e889e7115a190c3b349e78bfe022404387570bb6277645489d38b52164a4e8c61d0c45273e0ed83469353176c37549a189c2131249ac085011211942348934933704c417c87c8927f04bc240493d8a3e147401a493988d20fda49ac4c710ed24ce0e2850c926304c4183492f8e0a3d7a494c63b04f5238e1c2847a91c3119c26348db8eb2182a46ac2eb064521663b385970bb622643008756907b0ad441cc1fb04c920862ce88a90ec622623d4c08901061ea240dc60109b51d8e04480870ec5206644c880b8c02136224ec49d0c1f17fc30747f985aa0d123d4c45508291d9e04480870b2e226445487638a2e16523b0c0670dc240fc7ee9043001607da3afc089086e197a3adc08b01f603823aac35707a63e523a9c1b1035a06d46df474f86aa0efc3a6c39b141201da3a4c03f01de1d1e1e48076867b0a741a086c101420cf23a2c0e9081a011404e44cd809a02aa1f9c4cd07e51d0e06680cb0b811cf62e485430b711cee09081788e7304540db818f02f11b2613781ed0d911cce25b84ee8e5b1cb421784391e551cb67a1842d1e59154e2a985590bf91cae1b183610bf91ca604382a31fd91c967f281f68e430f5c03f471f885e197a38cc1ff05f5059e03681668e2f036c0ef47118b32188a387c321035a05aa381c4ff08b51bfe222817c8dfb11141d446f186ae1bbe2228f948dd3103c04d46e782a63992372c3571f291b8e14d85450b963e7c0fb46df8cbe3fba36dc1ff215d1b661ab817c8dab15040be41fd83fa089a368c64900ed1b3e2958d3e8d33151c34c90548d9b151c1a8839a8d97111c07046c98532406412f435d8dea116a1adc35d06b617f2145c0570516107c05646c7835e197a35ec28b0c451a9e31a85008d470eb425a469ba11a08aa34cd03b0735075604181d48d27019c4f3469180ce2ada346c0891669084621982108c6f01a431b4689810e431a343c42f20011a1614e91088d03) (ReplayFast.packedGroup 6 0x2c0c0a681531a952c0e6b881491b8d2c066198147183d2bf606a80c71e122be42588f0900d632a4580831915f92c06038814d1d2a3a1c1df813d0fc52bfe0a68e7a95fb01c40368e1f1c16374c1df8ae2903330dc40c8c5295f30c640f24819828e308a3bac0d501b213d43c888190ee91fce6418df70292366a3bac0d501b213d403687750fe52bde5798ecf1d8a150c7684af395e63cfc2a28f4095e7151c2a68f52903301c40378f4d1e6a151c766471390321c4a577c0711df92bb600b80250b3a16841134ae58c063eda3eec7ed039e1f72568cad11f452b8e42381cf10592b760a681531aa12b660a68e849447167c1128a2306052b4e28d856695a31c043894acf85361a4a31bc63703ed2a0e0f582a903ed291e22d88ad8da21be2450c04d01f201fa438c4470749219606e80cd03c9214e06680cb0b8919ce1ac83fc82d7042c0c4816c801f0c84138867302d6001400788528ce719cc338869d0caa1a24003809890a70a64456482386ce17f2118c2a10461205623c83e08fff047c0a047f1871e016c29e47eb80da409a3f4c4b11f511f4628b852c871313841c485e10b1e3f64313438989c220d41c447cd8a3614da3e3c5a90a2e2a0c2c747c185e604b4183438989c213021bdc37b071200d23dac3450576174a3d0cef9190e0ecc78047418cc61d023b9c5170a5e1c8e52387228b1b163418647518116023c2cf822505251636045808f05aa086c14644bb84360c22186c7510ee620ac3d080950fb62b2441185ff01a60344048808f011a19a43b4881f0b8216a46fd8edb1e0a3954313858d061a137425d846507de203a3c6c72500ed1dce3a880950f6a185406980d10c0a1dcc27688170f1a207c2e285b31e251ed625780950c351d4619987508f4302543cdc2e106891e4630286148f1b139c27188708eeb04f46fb477381a6033c048808d0bda13d41f747518ea21dcc3f8808b011a1dd43bb819b033a071409884df0f6a127c30187839f56140a3bac1650fe212dc06980cf011a13bc86284df0c662d5c26d4751812a1dcc3c1877702ca1d443c7477387ce1faa3a8c08f011a1dd472243238b2e188a180c2e10bbd0bee0b290c485233d64561874a812b2b2418c809506460bec148878f06021e0c24e87a086030f9c3cd83130f1a02343b983010252059409e8d4285db0be432887511eb10a4616a87c10bfe022c0478291051a167c10687910ffe228445a82ed0a2e0c4c3e890b70d721acc32885e709ae1d44297853108ca3ddc2be836b1122214c3dbc4ad08f51e4610683131ebe1d2c38e86b5216e1f3456787c68c1b179c35c42fb86460c6404a808b011e1e443e0882305f61d2c306857905aa20543bcc21d05190bee1918791063202543ed82fb0ef21ad43db47c18116023c16d8adc8f6f0c4c3db877185d204a417c433185d20be2180c02900320c4c09a42fb8bfe1e0c1988813041a1dfc09383010f6e0ba43b882fa8eff022c046819c86470c6404a8ac906461dfc3ed478381160234576477f812200a400c808f06261edc174877f026a1de409482f90d661c041f3880f094a04f423384931a92353c25e8afc8eff1edc17485ff0116023419781db10263ddc3a586b515c60be2191c319012a0c4c19183330bfe1ed45728aca8ee33ebc7bb4323862609b418c809515de2b24045801900560234569834306461dc412d877506422bcc568823b04162be404b88648eeb096c3fd4771868600a400c813504da022c047802b0ee21ed40948cbf1b16025c13a87e9041635fa3b8c029003204d4045808f011a1dd40b28af70efe32fc13a87708eff0f9c09487c08ee31dc46bf830f047636123baccef1b76390c18782751c7608ec71b43238116023c04687770eea0bb43bf8783064633bc72186c304ea0b9485b477f894a04f43c180c50122023c0468de91bce07342028deb097a1dfa569c02900320c4c09a8ac915a61ddc56c8aff0f07096c3c14aff8052006409a808f15fe04f46a44aff81a6033c06280910032023c1f3877f15fe04f46e14aff828e054c0aa8de7185237a425e807f1bd612b42774ad9811e02343c1825b1b7635740a38e2895a700a400c8313026a2b24045808d15b22b4c57e8aff19aa051c6744ad386260f9c0148019026a2b6412d8ad295ff09c4139818b1c5609147124afd8116023465b827104e6357c1228d5a95f333541878cec95ef022c0478d170312362a57ac1ff216d2bce045808d04e609bc6784af18122022c2124ad9811e2b645788187031235ba578cad90116023c65f818519f92bbe048802095a72b4c3c14aed83b6066a575c3eb09812b96045808d15c7049c0ce4ae19a8632d40c38d448ee335241908d42812b20ac04a87710f120594442c88507cf024404683e68ee3200c176808b011a0c4c3eb8603033a049c35b432f811602340cd40958116023404a87890ee20cc43d8832f0116023c0468ad11172096c67782751c852b46045808f011a33ac71b82711c711dc618987d710060bb41068245216e1acc1a4908103b60c8c3b887b104b622e23b8c0910116023c04682910b362b4444283e788d21002198c08b011e0234146832f8686066a04ac095065e060c04580290032023c0468313026a1f5c0948cb71ab609cc6ae432f8306022c0148019011e02341228313026a1f5c0948cb71abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117a1cac04b078614ac1b8420b8882133c279413983f208da06cc5bb01be16f2030c29d01ee173c7bd402780da01ac0138061162e30ca06ac6530cc2084a030c0d5004e01b41dc83bf1c2d009e06a806107660ee41df80271e4901863518027804e0eec06a83ed00c205241d680d900d6313c25a8507091e32a206cc4af091e1dd2030c14707d9009e1f6814700c203541db83b900d61f740138afd1825009e1d680d5076e0ee40358027002e0e4460987dd018e005c58780ac80c303541dc83bb07da2b8c02080d9072a0eb40138017004a1a6c3ee8b2b0686188c29a8391080e168410580eb076e0ee4037806b00c231a463b813918bd14d607583b7077201bc03580610a6a31a46528c7718be102c09c469b87722c3206cc69b004e03648bb86228d370364013841907fd0e560358b0d0a0e123c588413983d60a6c59783950ca604e434d45059f561412590c4cf02f52c7604180891a2904ee0a48dee81ab0fb409d80d495fb107c311413b829201c4036813a863b2bf41e283c91e6d04ee70383cf1c19035e0c580e7013503560358071192e03543368c9881ab01ac0388c9701aa0fb40368c2f18f60c741d68027002e04f40a3813b189a141c64d862301ae16842cf83910d45035e217806f00e201ac6328b1d054e2d0c037807100d6319406b8061004a410c84684b916412d0e06b807100d600940438b2184ca31ba58ec0d7018e01c4035801701d603dc6068c75015a16641a182e695f317b423e48478bee12023d2c38b0f4a120206ac06b00e20fb463d806b00e201b461783ad01aa031c4238c99096a051c57c8c4c8d4701c403586a31912325c1e18c9c8d4701ac3518b3919251a8e1d883af16410fb658e86a300e201ac1f68c89193a01c40358b3f8786325a59cc3b7167d0fb61f686a3163a123c036806b185a0ec461c4b259ee6120258ecb2507920f1458e8b38965f09d404e4b25963a1a8c0388afd95fa3c5a58ec3bf07660fb4351806d091e3812351c3bb08f201ac35183ed00da123c60a83bf1aad2c2e1db8c248a9f16bc2a74ae380d62c2c5718b1d18fd2b8e58583b915c52c2e035807118f62c2c77d47dd81b2009c355d17700410ef62478e1a877701c403586ab0cda0eec3ee8c9687770eec1de8caa8d571aac59787dc8d5701c40358fa1195d0fb63558b2507da2cda5a0c1f30d252cde1de8b2f877e0ee47a54b2587da1f743554ad98a8a2a0a449c2a120a91f760388b2c8d570fb4038806b1f423274038806b1f4232bc038806b1f420ed465544a18a521aaa1cac29b03d609d40ea809d072a194c84681f687db1f74250889315b22c941d7806b08f2324a19bc3ed066d2c963ee84a111262b64590c06b19552b6603583b7076211e4646489389421f74038806b192e224c1e184791911224e250806b00e23272250c4a111260ecc1e2807100da3cd4703850715b12c761df8f0a96170f3c77f48938fba224c2504afd879e3c6a449c47900e201b444983b91e3237f42838b2491273c8c6ff8507029a3a02250cb1d0942224c1df8afc9127036406a84f51615128658e86a301b2035403884a11e722c8423d46a3965e1f72250c6a30eea12844494b2f80e201ac23c8b37165e2cb464b4b3788f201c40358b2d19312cbe038806b0cd92cb659683cd079e3cea596cf3307a23cda3eec07100d61f7460d8da1079e369a3eec7dd07722cba3eec06b0fba307a351c4f909361a8c59683ad0eea12d459b4b3f8762323259bc06b194d2cd628d8538965b2cb43518b37167e2bf424d8b3495fb0ef457e8f4e967f2cdc23c8b3916770ecc7924b3980e23cda59bc3ad0eea0f441df84b5166b036406a807109ea3ce2596c6a3165a2cbe1df8dae965b036406a807109ea36922b4c5690bd61592595c0d5018e0792594c1a51c4d2c9e6f6814d1ce52c8e5918e310312340a591c18b030a33da351cb23079e0f3435183ad0eea01c425a8f3a964b053473f4b23893601c4351806b19322c761d68b1c814f16840538426964311a42774b1d8eea12d258dc1eb159d1a8e3ba806b076e0ee41da86a3195d2c6606c802715dd2c561aa83f091471eb43e9820f11452c263a586b5215d14ce107853295df16641ff4ae380e201ac63d83b719091f76038806b184a0edc60d477596121dd43ee813d09621f8a3eec77501aa2bbc06381e516121f742588ae28fbb036406a806d0fb91d3600980070e991f7627a8dd28eeb035457780c703ca1dd458a8b0d162e04f43ee4b1780e201b40358c39076e30ba58ac07100da0f3c1dc8e0d029a3a22586c07100d631541db8c4c95df2c242588b0d06321dd40358afd15de2c461dc83b719612c363f1813d16192c3e2cf8622961b01b418c8afd1bed2c26587877516122bf4038806b195a0ee479c4b09961a2c3c06a80c700da2c2418c81e515c61f8c09e8dd0961f211c586c07100d60f823bacafd0ee9211e24f84a3108d2bf606c80d509e91dd63ba831915fa2c340368e191616035406381e5029a3a42586cafd161a2c3c5884b138a920dba588cb0b00da035406381e502b2374a587c3190ee92c3657e8151161701c4036806b195a30dc2448c9a9613036406a806d16122c2c0a884f51bed2c2e06c80d509ea3c3a584c0d901aa01ac27a8c82960f32040a78c2a95fb036406a84f515f92c160a38c2a9607) (ReplayFast.packedGroup 6 0x8243d18083010e022468f84c70b3e0a0c44f8d0d0ec61cd431786cf082d082602b80b3017602240418d3d0106022410486251a8108262cd80830112021c19a8d1e816709e420a80bb04f6131c20386030baa1e8c13c84150176175402b84c7080e020c04385970166033426283ff0066007c1ac835f044e346c68e8d0b1a420ebc7d88402816709e420a80bb0baa015c26384070106021c1b68209088610fc68e8083010e34a46908643016600340018083010e0ee403b86451fe621dc693420980ae021c041808504f2131c20380bb082a1754104836d19de2c6413d8081073205d407082d10ac90db61b680df04cd0db61ff803304d10826104827900ae105405d8083010e349426384071a42134400f836d07fd134602b8083010e348413c841501763494263840709a20db6221843f1a3a0db4321cc091a3218ee12585dc86db02cc00183b906da01da268c083010e0214677839907fe13440188359026a1202201c84b041e1e5a1b6c0b3017a020c043864d0b6a118434384f91f3233f2104c279082a02ec2ea83b304f6131c203836d01be0ad41ff835f04110db61d984c7080e099401983ff088610fc104c089010e15a40c686430a321652057c54d0c6d015e13c8415017609ec26384070c060db420187a300ae03ec286827b0806022404180870b2e08247718ee11cca13f43cf863b110d015e13d8403098e101c0568055009a02bc0428089010e015c7258c711b1a06443734057880e02b400e83b304ca0ab420380ad009a015c1274403898e18840448083010e167c2cd86bd050a227c74d87630e6a18bc20b852b1dc90db613c8415017609ec2638407080603341cc83ff003e0d641b2844b06da02c40c984808807131c20385d5158a100c05645d584f60db6301873084f7131c0448083010e22cc37585971136083c13d86a10d3e1a9438287070c5e105c1b5836d109e1d9c44785d508f611a43dd45d589623d7c45b4593810a021c46a4403803e01545028402898b032c066826500660ffa05dc41504f2131c04280890106021c26e80bb11661bac2cb889b041e09ec350869f0d4a0b94383862f098a105c43d836b08d21e2a05dc279082a13743018083010e1e9c3d480bb0b26083427889290dd9164e0428089010e392c0df80831a3e165c30184c70e62101c0408e9b0aca03f440d8ee51dc22b1400b804d1dba31c41e2852b10960f74168844501c1159604380890c0617742d28592817709e420a86030e6202ec104c0cb04cd02ee13c8603082a1cc41d987a90f4e165c00580bb0112020c3d58b1d041234b43d781fb044e099469f805100be0ad46078d3b1a821d242a2872484130214041808919f206fc1d98b1d0baa0ab469f8d4104ca15140128209031a0fd422285648f5f020c044808519f206fc040824f00d6177422482b501c11eae1d984c7080e02b400e804d00ae0994156824e8f5309e420a8603098e1cc420380b3001a000c05e80850112020c043844107fe0e64019801f06b20d7c267826919de391c72480ad01f2393461d83af00ee19147f9839b0a32266a3d3c603098e1cc420387a38f56168c26c80890106021c116861f0c5209ec20b8595041a0dac289853a8f3311143aa47318b3e166c3e1889e8ddb131c042808901061bb43d585970f461d8c39887350e0a18bc3198417098a0dac1b687990f2e11a423d84b11ebe1eba376c4c7010a0224041859f0b36227c3b187310e6a1c143178633082e13141b5836d10fe2144234847b09623d7c45d46eb9166166c3d3441584f21bb437584dd098e180c0428089010613643ab861f0e0e1ea420b84c5111e0dac43d84150f911bb613c86eb098e1bb43d4888f082a14223ddc0891eaa21ea376c61f14f5182e107827a882b126437584c7095a12bc0448083109e22dc229857f082a182c38286ec8f17120409382fc8ecf12b428446eb8112021c4e986438c06190a263c6030112021c26385970b3a218c433864313a5131e263860310b6166444f889b0c861e2a31dc763041e24a439b44c78c0618ec37585a1098d18ee0438083041e09ec31d860309e11bae30187c30f4d131e3e1886284f309e43de859d0ecd09e6044808304f21eec26387cf08a6105437585db10161f2a13cc2790ecf1d9c3e247c38c861d8a13cc4c70f9e09e404480830b3a1f2c3de880b0e621cd431487050c5e1db43d484150f86173c2e68b170a121264259860b0fa92c5e26e86269017131c3e7878b8112021c4e944c78112020c2cc85970f961ef43e287630e6a18bc319841706da1eec26387c30f163d543df478b8f96165c3e287630e6a18bc04480830b321ef420b836d0f760dac398870508d211ec24c84b11eb21f523b3c7cb0ece1d8a13cc083010e202c3e7859b0b2e1e2c3e587c50ec61cdc31d82789017022404387cb13a61cdc31d86290106021c13c878b0b3e202c3e24b118c0a3ed2263c08501120dac25684c708f52c362f68612898f119423484c70f7d2b8e072809b219201da3a6c5f90acd18de3a68636846307cc1184a718af615d42bf8aa294cb0ee418e46a38b5e16a4536469b8cc23e82336c661195619b46574661966e2cb22dec56d0af615e4538457394d615cc53245bb83d60a9c11544cd81f2133229ac4690895117e0df84c887db148c01a43bb86a610241f843b38402)) (q (ReplayFast.packedGroup 6 0x2f5e0da833917a52f5613c871d0f6b1cfc3da4bd381ee10bc7e742578a2e179c31482570a5d2f3e02f8b8c979315342a28efe8c5b03dc3164bc580c6400a5e1c40907292efe7368e69091e37123e1c20d0f852ef61878eb8976b03bc03b483f893a20fa3e6c3850b3e1f32413cbb5104d2eee36b8370977308341284bb78292054c6e948278fda138c3ba88010666209a5dac49d0fd92bfe6fb8aff190520462478eba851f05240a38c5484af2d441068257051d1fb63f6833310210bde0f582f70b75134614f84d08e5b137439646818b3e1a02315c59d0c55105e07484168f3f180c3cf433d834e0cf25d9c2d90436095244fc89f0a212ec610e8b34975f013c03f4bad82520bb25d5c2b115652616046808b018a033c4c243018b2e0c025d4c21d14b3296429c4ba781f202b2007c0e9001d2e9608d8b048ab7156c2fe4ba383b6067a5d0c0cb0d492e7e0db8fbc969311445a4427784b609da582cb0318922c1460c4b9d8716109a5cdc37f08d612025cccef50c4a3be25c6c09117192e5e5cb8ed31a5e09cc7504b97972e09bc13a8d22972f343c1388e9c92370cac194891a92cb05dc4b24b95855a099a5c9c4f508090fce02283f2971b0d6401a4b8b96f635ec610814d1aa52dee5bd8c3502a637425bdc14702923142396c4350e59265e4cb8918951f139c2718a8e96bf03245af417382e606640dc812488e311c40bb8b7b166e10025bdc3f708960ffc0bb8f90937b2dec4de4b89865226725c2c4e314612e0e08585649703047c2fe499792da096c4cb4b7f876e0f3c63d4b7985e20bcc01a4adb856e08da503cb7915b526f6503833313792df677483411cf12dee19583291359045e08b81190bf92de60dd819896ef0bac17489a2930b07940cb496588e2112a4a9c953066625924c0c98508a226025bac4a314892dce22283e096df0b045b74b718bf611ea4ddc13d13752dbe1c08fa9090611ac2888509032a3e242114795804e1e525b6c357074d2dae28b858e96d3094c548824c96cf15c4556470589ce1c125b2c13d1be92a1e5ad83028e0b119c54346278e3a1c12249c4930c4d2d8e18a8346952715c454941c38c0a070a261c4e708ce130a5b0c4b30a212d7e06684f696bb18043c143ed8a420fb25abc59907021082596c523165928ce7ad869786fa1202249c69709251c8e5ab90c48cc71c8c51942fd8c02083c3ae866305ca0bf485781270bc614c6298848096b7085410f803496b32e1c22d457f8b46188a261c13d0afe130a549cb1115252d5e0b08198957b127c55e8f5496ab0c5c30b453186d614c2389c5a90a071c4c2814b538c0219a25a8c5170b212d3e18c83468ee7083c3b946b58d6a199a2bfc57f09251b2e03886ca9337119c26f899b21891ee630087b8963b2c742004b4d823e050a568cad10a012d2e2bf8f549693138c7db45d78cd21da42eb4b47844214ea2ebc4e30bad2d1623384df1f452d0e2f786149673033427a4b3788820ffa597c5a90ec92cb6119856689ab19c426a48558d0a009c1488854965737d464081491b3125ee22a845712f52c7622084f49637159c2b082350b8113061f584c091b7129446d4b1989c216cc1f58f46962f031406781e5065d2c2617486b695b706640ce80fb03c92b2e1ac83fe87130fac1c44ac584761852353c4db09c6126c3534ab989c61d92552c4b10c711d963b286268d0f049c3434a7b8ace158c539c4471f291cc62ce873094df16a442844c188ce139c41a84c094d3146c29d4a6789c61bb2527c12905f9291e2718f7493cf083c7c7499b8e1619947d1493f8eae16bc7b088508aff19943854579927e15e42bf8a66927f2a942be8a72925f0e2c2ce8536925317142ee48d5895e142235bc6030d6d1f1627187c48db7083c36d48b381fa02a244fc4990c1d226e2ff892f0eb9223e0798b1a910f11a443fc05f00b612023e2c7c51fb221fa2ebc5d70c4d21fe2d986268527095c149486781f602a2431c5ef0bf2158242dc48f199d1b6e17486030db521662c486e08b4b169417085dc90a3138c313484f85d2135a425c60d05f920b610685389047083c1748b091eb1202e10787f585d242ba3e7c36510451f2e26c86290f8b14642d9858e8f87293c27845d78b4a175a1b3c3670a491ef627187828f770d7c21f83fe8f73145c7c642db85b6177a3d7c4a314e91eae03f824e8f5312d423e47a78af215ec53a47a3871a24fa3cfc5ff0c0226523cbc02710a91e2e013882c8e7b180c565473187061f32394c4430b811bae28d86ea8e4b14542b68ada8e0b1cfc2e8429585aa0a52376c5af0c4d1bae30285608dd325bc19589548dcf16a42d98a6e8d3704f46fd466d8d3619b2367c0f70dbd1a9606d81e4840b235410290b68d431a8c539469f89661422344c1b701c11a1e10682fc8d0b009c3dc41ff83fe0bf2340c21d0a7d0a5610e82948cef115c28246438c02145c4cd45d5856a17022b7c0f1148d003e14e800e8acb06b439444d181ee2162263c0671571131621d873c842303c4108441780862cba20ac3bf16710e262d48388880715bc53443f381d61ba21ddc5990bbd0db61518688866b03d434342d181e61a12141c4330d0109ee21583ba81af010406b42798ada1fd2104c31313cd02ee0728676816706fc1f94057882a09e426384070c0602ec13d80570166) (ReplayFast.packedGroup 6 0x2112277c0d3019e0f9c25784ee852b034c068808f011a18142e282951d8a3aac7688e410642150c40b429581a2034c2e2829509ce21e214ac091011e0a5461085391d8e123c6f04539811a150c2c58e3f097a21f2152c59d15e10a5614a85450a863aa214acedf0a8e3ab2040c081052a146c1528c0f06190a963f08802852b02043bc829501a603442e286dd054a1f1a14ac08b0a72167c14a8c0f0496211a29cc24704960344062830d05ce165c29c88478bd6185440148419646304a3c7c78f1082301c1378c0a908309c41398c58903f1f0c29c47798ef2020236ec0d101a6171401582370dba327a3f0c0d301a21bac3f085970b811b762a386dc8fc3146c3028567158a2cd23bcc77906521de43edc32b0fb51de63bc88070ef20ccc3f047798116023c3bc830c90072104423880286db02545ff408181020db4401881f04963022423c3251055207e1b688a70c02022c047881f051a20ac106821b15ea1f5a40fc80310560c3419288408e9b17bc3a6436d8032031403f836d0962186a1b6c36d0032031403f84b1108e18ea3fdc13d1a8d1fde1378cc08ea732ec2958cc487df024404685ed08010db6048808d0ea617b41b6840118190db63a980c5003201fc34f8019018a01fc04885ed011a0fbc30287e901b20db23a9c613018a0064258807e86db0db43a9885d0ada21a23a9c0910ea6224445a8b1911011d4e2b68889113a0e2443a436d915e2234455887907122182040c081054a0db236ec0d101a61714068802b046e0244633808f0dba31ac2a188aa854b0a943fd8333103d0a9656480d1005608dc069808f0b8a0a9436e85470fee0ccc40b46dd98c2162c63542a581a200ac11b80911862319c610830f0fed02062a0836d0122022c040808f011a315c564888b0ea61b746028c29186e30c4151843906aa30cc03480eb0549222e1f38c0c8dbb1e442a0808b0052023c046848f1822311463983210546316c36e90571ff6222c4548c5d030606247c38c2298b70244651835508660e6c1db8ca898af315c40180950656210262bc80318130cac4208bff8ff20c323c7cc0918ae09d4636436d97fe0db43c74c0d81a6033c27b478f811a31040478c6f064220aa1b6c6050c2a0c5c3c78541011a31040478c6f003200ac63281f311261a3c82b8c0d18b6089c136836c981b023c63781f3011a31040458c0d04e60db23c7c0cf00520504617808f18de022c11f823b18ea0a3462d826f027a1e3a5ffcbff01a6034401585c5046e327e64f854518c92ffe0678029028230bc09e87f6908f034c06883e90b891f1e0478c6f0122325464f858b11721bac45545e1806600c417a453188ca1784298462b8716211c315446f806211bc2008bff07ed1096213842506d60f943e34b6b87ca2daa656c0ff1521178e2f190ae993307ac640c29b03ed31de205856e863f03dc18f4c7186261e6a634c3190ff1317e1eb8f9484af0aec12b436586ca132c8ba4117822e00d222fc40108be0fda607c21d0b3e14e25d5c44917552fce07785cf17e5300627e81d0974f01345d346ab8d560d640104aeb88ce2baa5d8c59f176128065008c01181d14fe2ce853e98a7045408c844a9403062c60747618a8e1d824dcca01066626e2057c43b015d3146072807698770ad41354c2798423b24797854d1e9130866108ec10a863b2a610c5470a8a3cc260ecc1d031206146804c1d99ea062c7174c139826331a60bcccd1ad2061c6bd4c159ac2061c6b94c139aea061c6b14c0f99fe06146794c01831238b25facd7d19a2061c6b54b0b8316062471a4b07914e1ec410787d681ab010c13a80d5082d039e0738479038a1442499cb0702b205346fa467f86fe168a33ec11702690b76086816c82d7081c13240e78cfe2fd416e8147161624cc5fe833f09f230cc0d3804101ce074433e8ffb20d2026c203840b1862110433984b7099e05ac6134b0b82a619fe0e28bf505ba1444256867f1616071428685110f322ff46074b0b97ea0b740e28511095a19fc2868799161519fe0e2850d0a22024c5d1833f09f219fc60f8c01182a04f44694c018f32306c21680e70236438460b81070346074433e86831ff616d40b6845b096e101c2058c1d0da31104339467f81ce13e401c81a703a21b4433f4b2fa23a0b0a52fc14d1aad250e18a861a913f0a9c32f42dd97ea0714286851109ba12b42578479113e0b746008c131842250c04b8a5f07162cba610c59f165f29ac53a8601165d304e2cd85991286025c52f4b2f965e29da600cbf5038a1444286879908f2061c0c58c010236303c585cc1b1616307a16ec18b05ba188a607c14d15ba0ee46a6489f838a227a5fcc01b17f130066b18d670772305a5ffc1bf02f12ff60e0903097f7350c0a68c16863f0a7c18f4bf5838a2fd4080834897f300c41c8435b806600c417a835a97ef021c14c826f1f9d2fd60e28bf097e70a641644bf180a601fc1ec8510921716c432c48f191e215ec4854bef81fe06e40f24bed81fe07925f5d0310286032400d807e97d310fc1af817c9507151454186950b6e16023b0c7610736003400986928e070ed43814be786b22cda275c4eb0a112f96215845c97c70c5c1108be196860c0a5efc44107f92f562d78bd48e8317443a0852c97bb0c643cd48d991b20ccc4734bdb81fe07825ecc4531e15))) (q (q (ReplayFast.packedGroup 6 0x1fac65a81670886332c664885d198203dc442c5cf0eed1fae2508ccd0d32216a250cccb110a1604668802d01fe01ac3f58cc7088e16e465f84a101c2059c0dd8cb5090e333a250c581197a33441588cc101ee173c3c681f30542331465d8753009609bc16284a104251fde438854111261a3c2948cc30426092c3fb45818b0222160f38ccd00a6334407f807f07aa332c3f58cc68b03334465e8cd3198a22242c08ccd078e1e34442458199a622246628cd1197a160444283c31995160666880ff15220f5c6658581198d222666885cb10c1221665d8753150517661d683c9074a0d5c66245b9888e03fc035808f056a03840b381bb196a333c2438ccd07ae3e4c00f8a7282130acc65f8087055e330415b8cd300ca0a5c06f80db01ee10c42e68afb21aa17647fd85b90b1618946648ccf09ee12dc2678cb702120c840b846cf8b9a1b3a440c14d196921f60a0811d170121e60a6849c90ef123c24e4875885e4442436c06b02020382434c1a7053a197a268c0870546410a05cc0b9018210b4215842f0862331c6648ccf19a602445f48bab09a2330234cc06b01fe079c0dd8507198a2fb44348cc719960d4421683af19a200b42c0844901c20a5c15a82b7197e1a6465e486987ae1bf458884b4908f151c668483381e201da2c0c7eb199a079c662835119a600242e48cc1048e16023f5c02d01fe20cc035842d00d2211c006801306aa332443484430fd6151c65e82b701c206840dd8ccf09f6018443047eb81fe01ac2168489090a32d466781b902361fac5d58cb7056e33040d68cbd01ee2b3a423c84710d3334c0048860908f03fc419842d108e0e6c2a38489090a32f465a8ccf056e06e422487ea908f00b407f883300d610b4370903f1fba1be4434885d1982211c42c4869a07e1be4419842d0892333c27d885910c3330442ec24b1985216607b85cf08c1211e27d8ccf0376038414b82b5056e32fc65e81f3108b151c0fb483780123342419c3b9076a0ebc6018ccd03ce3312162c26f058916062a18cc50ea60ec443b88590b010d9622083649063021c5a0482b899e29fa3c6c249198513166658541053616b45749195085a10c42178cc719a6333c2688cb9029a32d40e084c48b5b000c005878c89a315040dd844500e2157465e8cd1053600b42d680e1199603fc60183cf0ffe332426883aa8fff0224215919489a303fc222816909a20f8a2d6ccd10aba32f414d8541056a32fc04381f311261a4c34a85b50b5a332c358c42b075633222d6c1bb088a0eb427a84f91996173c21584631992101c3dd44d18f320d640dd844115d213145048c0307aa3e52262c1410ffe04742a9449d828232d2004c49d09a2150c1db829f0b9a03dc216806915ce00241cd86e1207e16242d68581098a1d5c2ed87630d610026006829f01ee10b403480090d630cb48214009802600242e6829f01ee1274162826d0a860edc324908d00ee07dc6018cbd047a32ec13783b3197d12761db85cd01ee10b435686b1207e16d443b862d08c20d3c1aa84e3080e332459b8cce815f330414f80f7077202bc65e849d102f08ec661449d998233442a183b90b9a10b407b8cbb007a01dc325864d0b1216d42c2849d08c1203e2168cca900f201c4db833313fd201e19583291349200e4dc832b0652269a3f0c91b123904e609c82548fb739e462481511b8d1f5e4da833313f91f1e3e3827304de33723e3ccd904e237623d8cb2718f11e263c48da9081a332a3c4c40f081233223bdc0f1115a1dda3bcc42d09fe0ed4230477788122f923a5c3290656268a38cc32b17111b76029807e8c7b0ee41d78c928a730b8412a44ef82621dfa22ac4ad0a210cbe25689ea852b12b423e402d852a1d2c7af802c852b18f4016c02d110a00b42778789052a0cbc2c68b16865f00b42778789065e00b414a882b0fae180c44b80cf018a024404781e50a721b7415d82d50f62096c26c822d04ee2c1c17082a5117a21b41f584551dc11b7601684ef0f1220ac3eb82eb0c06022c04786dd051a1dfc10681270e311b7606780c5052a0c340f24539805a22e2277c02d117200b414a88970396033c062818303c214e4045808f011a0fac43684ef1c521b74415825b0f62168456646dd830600a400c808d0fae04d40948d588a7302440468e3309df0594415408181a6033c048808d172500b604080d3005a05f404080d3005a122c7ca43ef84e609c46c042958102034c0168c571f2a070c0be41f58c023f6a040c0810b1a07d41f7880683eb02042c68ad68103020462b836d03ea0a5406780290282031400c808d026a077c03984ef0292054c6db44ef97f635621f7c3290fb507d60fa8295865e0db406980d1019e00a4015814109de184c30283ef046e171427b82950dba0ca44198539106d1b7606780d309ee203c40b853989ce2bca277c0cf018a12bc0f2431d877e0c720fac36d019e03140ef80d301a2033c06281f50fd60f9c36e84b109de02440a48153176e37346e584bd0a711b76039815716f507d600c8029026a07d436e8777019e022c014808d182e05440a08ae083eb006401481350122022c0468779108207d436e83bf0ef612c4418477b81a2022c01581c91972039401c874f0a82151c11b8d6c8ef3006401481350dba1dde3bd832b0eed1b760678029063205045814539877e) (ReplayFast.packedGroup 6 0x32dc1188cc7096e133c1418cc8824700a465b8123024200bc574855519960cf46018231198e222c05745558aaa334a19ec2310b72331a135c44902d10606017808704d5028625b8b5e805300a46608181197a19e465a830f014100a619e8cd30cf232d4011802904fa0ac4366833d19a619e465a8231198e112442d43218462331c0b8c679091e32d2050c171115600bc19080a104d709ac65f43218462203c663417191560cf46698181197a19e465a81ab0462331c15181070062037c15a8cbf061e0c8444e80a102e210cc25b917519910cf642e8679196a04f41188cc7087619e465a81ab054602140c08cbd0a9a1a420c0c02f03020cf44558cc1097f0abc11b433d83020cf433c8cb5035602141188cc7054612fc6698cc30486334460185430c6112fe0c0802f15b50cf61188cc7005e10ec56d8cd28303223c66840a18462331c33c8cb5010a06ac08382a3091233342478ccf00ca1b0405090d51ff61c3c19084bf03060cf419f81811971223e1188cc7101e21742a08679196a06ac0428231198e0a8c66182430c62300a250c4a1197908c633c8cb5027a19e465a8065054600c41188429088a10fc2238ccf1992332c66981b301120a8457d85b5090e333444783a7075a0f4c6628cd10b921dda447c231088a333c33c8cb5085206cc66582a1054610fc664808900ca2bec2da844719a6033400d839f00fe300c66883cf0b9245f2118c03104623e5221ec581087908ae5da8007045508c61d68679196a0a8c0188023036205f42a0888f180628240a68755197233146658cd1017200fc15082311172330465e85cf0aba2f142ee87fc917316b4348488f8b020f5c4478cb8846319e465a8065054600c445c82af055a32f465f81b1010e08c442e9042917319e465a8023005209f436648ad879e3342454c88b197908c684686d504612276337908d03e621d6187822a90db33242a08be890bb0a8466547ff8a8a334233cc27d2061155e2ab855f0bf9156e65c814d18050a8e14b802f04d60a8c65f4555846e15542ad44e5835221d2015c545055207dc34a85b509c90096017827d093a15040128233197900960d8802b004a09f433c8087011232fc66482ad087e1b3643680e118061a4e081888c8cf30aa421882a103d21a4a1cdc5410aba19e4663430b891232d42428bfd199d09f63668c0304fa0eb4185839b198d1b3613e8ccb0616331c06e83cd078a1ffa13ecccb04fa10bc66786cd10ba300a366cccb04fa10ac664830b198e1b34666889187ae0eaa366cccb04fa10bc66781c1196a06ec21ec14f19710e6e06e80c9112109f666582a104fa0e6c601830b198e037406486cd196a10f41eb88919f2a202600f807e887b10f466646cd912232f466582a10d9a06841538808911f053c66646cd8616331c06e8089010a332465b835f037a06fc65a8ccf090e3e541eb8ccc87370e6c65c86cd010a32dc0de88808d9b332c150827d112232f40d086cc8737332c150827d112232f40d0839b036e300c65b80850d9b0a9c8ca42a181e203d4454427d8a820c2c6638ccb0d9a300c2c08cb9113a0f541eb8cd1198a333427f888f0616331c5f48ccb112232f403381a101b633243c4835308b61be437a86d70cbe2f0c150829b197632fc13e8cc0913b0c2c66380dd07511b362a0830b198e068406e88ad113a0e9442683571992331404486cc915b22441538cbc913b150444e830b198e06841e98cc5007e2f14447c08911591b3601f8bc48617224465e88b9196a0a9c66581b9197203d43668c03077210b431b854d19a6332c45c8cb5037232e407a81bd196e02140d08891197a019c15381c1199e1b3460183b910ea171c18546cd917232d45f58ccb085a22e465a81bd196e02140d08891197a019c0dc8cb901ea0a9c821903f0382333c3668485199910f6447843d19a522e6665842d112232f403381a10912333445e8cb901ea123c66781bf196e0a9c1878085208640fc846814d180622e4366c3ad07b233443668cc49173224465e80c9152222e245ec1bb10b516ee18785ba917316ec65d48b58062050a457c20704d521760e081bb10b922b65f48cc8912306844488cb90b0206dc0dd8c03196e333c0428cc3047e08ec6688cc1197603bc14e803d1996229e1e788a6912322440d0814d196a330c0de81c1047e32dc6678cd1198202144568ccb00c60f3c2178060915b053465a81c1199e13f466548ab81e603bc454ccb90b02300a444c29f1111229e2178bc4911f333444e8c030342037406d85811972053c65a8cc3037a090c1258249196e32f46608cbb010a019c15381eb01e621a434986a90a820b442e385be887b06e465c8cc302b2300c0de8cb7010a070466781a1087a3344121824b049232f46608cbb0a8a223a44ecccd141205640dc8cb8912f10c466548918942300a446c14d1971222e11f8cc29113172c164485d910232e23ffcccd0eaa3312272c2a90852111421f8ccf199633241e780f10ffe139423047f781e22f123f5c44702f91d4e08181668d33111c2df45b9848220dc6604581873612861218cc28737334407f8cbd0b02128466681e70736331c1eb85b91f262a4465f801f006e32ec3a981f30fed0e6e2508ccd0d32333c0f38cc50b0232f4668802d01fe151c1d8835108720e6c370903f1fba1be44498cbf056a)) (q (ReplayFast.packedGroup 6 0xe33c8cb5001202f460180030d263302001c00901c602f460180630cf232d40d880032086423432f8645019a0034662800b197a0c3c348822b1996150403a82a10db2331a005c679196a06c405e8c0300c6002407180030cbe19140068cc5001600dc01e8cbb03f2002406580c7018a02f46018029046e150401a8b8d06ae3324663868d19a1002e33c8cb5036202f460180630012038c001865f0c8a00a413e8879197200944ee40038cf232d400480c70052021c044800b197e33240018cbb03f62f3c662800d0c8a3ff443a88171979003600480bd180600a413e810913ba00aa001c2bb017a0834127800900ba32e44ee80bd1806021c65f800d00060aec07183a319a2173c1e780770c8a192c7f986af07360b242ee832b0ff9017605e8c030cf22202012c0bd1806002407188ad00ed00260048679036232d2004cccb018202bc6638025001232f414d80bd180622ac02e8cc5007e0f145e285ad011221b202ec123197e023c06080af198e01c40128009197a0a6c05e8c031156018c13e835700ba410c0448cc9087e038415a8cd301a215042d683ad075503460048cbd0ffe063202ec0af198e01747ca805d015e331c21f8cc901120e9c2a080d08247332c06080af198e00940048cbd053602f460188ab00c6021c0f988311576410c2a0869d0c920424662835700ba21344388cc919a6162c18f832904c5017605e8c03199619240848cc5015e331c1e9805c821300fc1e2883281a303040128009197a0a6c455802904fa082c34840c1817a300c33c8a090182333c2178cca818302bc6638799198a332c05e8c03018202bc6638025001232f421583c5199206045f440af999600940048cbd053602f460188ab077210b442386368013009415d80bd1806002415b8cd3199603440578cc681a3034400482b719a6009466582b3197e0a5c45580bd180633441e78171046a32ec426812281a3002415b8cd3004a332c2e68431056632fc043829701a201bc45580bd180600a413e83ad02e232ec0fc8837198e33441008ccf045e15040a08cb503620422100c0bd1806018c01481b5114e197c01b86f5050505c60438063007a09bc0f680770c8a192c83886af04be42cc16282c3064e16ac32f412383f2009405e8c0300120acc65f82b719a60a5c06f80d100de00a4664858b02461d24662805f006a0d5c66383bf0a8608d45364009999601bc01282bb04fa334401680e104620804663800902e108c605e8c0319a20094455802904fa0b2c663855d088a10fc6698ccf199208cc0a082af04610b2e2a08429017a300c1e780250b9e22ac13e800919a611242218ccf19924034370903f0d5e1be442c833509f232e40f2833f17e60b2c65f826d07650b1614c82c4855f06cc65a42a9807e0f143bd4025804a3302150c3b9106500960128cd0805721e465c402591520094016827d0a8a151c6698cc705621b2a012c025017a300c0378cbd00e2331c42e82a7101e0c82012c2af19a602f4601827d065a009465e8569055200ac1fa8cbf10ba021c449908d054219e465a81b1061e225c45c42a1817a300c1e483d1198a33343cc8897098e333a012c32d055e334c016827d22d2009466382391976217419e4025885200a422283a1073e332c66782a1006e00947c842a1817a300c66583cf0b920a84419864b0c9a16242da858508c2182427c84fb096a3332196c32d11510cf605e8c03007a00a413e874f1992110443b8cce865b0abc66980bd180609f4154802b07ea32fc42e88931ffa19141968cc708760c82196c0bd1806176405e8c0300ee00fc33c8cc514120d5c1e983a480570aa405e8c03085221741908cc71996172401581f3197e433c0f58cba86430efc31b42af805a02f4601827d0562332c07082a1088e110c6638cc9201a1b847ee874f007a32ec11c8cbd1126433c65f4283806a0d5c1af8cc519920f0c3bb40bd90c202f4665420b861e127205ec4a1005209f424e829b115633442c08cb9034a02f4663842d076e1d8205ec20b0b0232e40d2829b00ce33442e788ab017a10f466683d70d6243ba05ec29b19a2022405e800b19920d7c21f8283199a0f2c42c86f9211a1b540fb428381122244664420b8b0232e413e84f909fa333c1418089010a33241058cb68507160465c81a50f1a160465c84ff199a13f466788ab19a232ec0f58283198e1e6422283d71f2a0a8e1b08480850710b42a38ace82e3334c2248171199d080666085cf1156111c21f8cd3199208dc0fc820119761b2465f4231879e018c044829f08521b3c5e28a19006e0d5c7c8422f91161114660817d06ae331401f835f199208bc66683cd0ef6173c668422f8f3222b46628be9007e3324668888b1982173c3bd418191561312091c27d00de192c357864500c600b40709169056e330466988ab0ebe0cb4444405d805209f40a08a08805300c41188cc7005232dc02e8429087210cc1178cce80bb217433c8cb5036208c46638679196a017465e830f0246060442382a300ba1a4465e41238642333c0148cb70062037c0918089045f332426791748247017465e8679196a01941519043211a048c66982b5097232fa091c231198e0a8c2a6822e80bb0c846678123056632fc15b8cd3010e0a8c1578cc1115619e465a806503622bec02e828301be09f427b42838052) (q (ReplayFast.packedGroup 6 0x5c139420b802e082a1f6c01707d900ae00b802a8ec3005c49e475b802e2afa3a7c01717551c5e00b8b788d0b005c5ad437b802e0dea2abc017156512a600b875a806b005c01a42ed802e3d6a162c20f05890b0e18982d504360b0a12bc63f04ae174a161c4bb04aa41bc1a6428b9e523c7c25e8e58818f005c54340af97fa046c29a4071973e067a037c1b7031e077a036c37d08f5009e0558195026a04647d440178aae005c18c802680d715b45ea4027802e186c38b80168047126431c40178046005c038806b0e9e0f7a011c0170aae1d8416a82e10fba0e141c0857e802f155c01187dd018e01b40ed8623004e005c03781310e4a0a2c184406f90aa009e2528796802f155c1898685004e1f8c17487970ec20b543ca87dd004601b431181db002e01ba036c0230f2e155c3b082d50fba005c3f6806d06260d0c31180270f2a1a143f184a905d201be41182ed1092049c2ce881b033d01b601387ed0f2e12a43f184b500de01b4397402385861d8400b80230ef604d441380af0f66129414840af804e12943ba80af095a1df2057c4a5015e1d3c34242c3802e008c3bd8135018e1d842ab82d5015201b43d687870fa604a4001809710d61e2c3cb82c31002228c3fd478b8fba2bb4311477b802e155c18980c70ec20b54054807100da01ac013889b0f5a1e1c4008797027a37bc6158cdf0072153404b864710d615241c08ded0ef30d441b747758aae01b403580e106862e2a3b0c76100e201ac3a783e08ec3209c3cb8761094a009c34287e3004e155c09e877506911d862ab806f00d60c4c129474182621d02183c761060d1dd62ab81c503b6056c3be47618bf611f23afca81095e2be23a0c9310bf612022abc5570e821d3e25688268e8301ac2ab807107c11cbe5de8df48e4b04c4390c4810e3f17ec1824717895e209a2abc557004e0cac3f1470f896a02e2384c48f1c3914b628a856d0a59155e3848557095a1e2a384c7ed09c61dd441f455780d6155a370c6010e4911be2378cab16763cda237ca6508de327236cc59d0f491a262f684b111c515e62bc8aa70f4e2aba046c08d0d111b5636a8d3701ee34aa36ac0e901d63b9a367c3d516d91b361ab83d5019a3e52365ce7b1a72061c72946c78856102c22d8b8701391b062cd85de8d6b12b424146b19eb6120234ecf110b9a3ba2092c5f70249118621885cd08c11a4e28881bb0a111a460e588e88d1b1a340d181ab1b811a365948db885170a2c0cf467988860ffa31ec0f70786221231bc0850d8d18c60f58844822f01ac027811687df0fbc001462d89123aca313c4a5093e298a2ffc5fb08d611b45ad89308bc717bc2fc85628bb3033406e81de8bab12b43db84830b7b11b409a45b98e5e2daa2d6cb0b1a12061467d455780e20f843c544e98aae13a2141c3510505155e19485ac85eb080c17a85568b5b0ccc46845ab875a01da2c5c32b06522542092c12507d916066be828f1ba912e625c8e6b0b963a3a25cc5cf0b9239c20e4c4b914a60724480457d854e21d22bbc0f50ef111be1db863c87f70fec2374573886218b2238c02f08e1156e2568b6e801f06b4007443388662c522aac5a113a1153601c8c508a7b110c2ea40ab832a02aa137c18f04dd06f60de8fd48a5f2bbc31145258af62a4a238c01b08e10a8e1ab82a28a07138c53041398272094a270c5ff0c06263a26ac29b1089131e074885f01311316097812b07d90e0e2ce8383084112e60e581cf11dd12863008504893b1fa42f68fb285f7137c17d87090e2a127c7ba444d85be07641a6443f83f630ea21ec605166a08ec56943e387c61b641f044398b322742201c95f066625aa061c1bb0185047e089811f08f90fd62578638879b181454043a5874a2ab42d98aae874b16a42d78aaa873f16a431387d0817b16bc05e42b385661f1c66d41e5820607921cdc5e10e550cf609e815a84f3212c13c432d89c62d72193ce611bba05346314321862e37d218fc315060617bc30b430b895e186a16dc12916110b2e216845c859301141b7890b01350b1630184d909e2179c32885e30a5d007611185251f4a007409a42c3870614fa159c0930f8e375c13a8de2855f1cac7ca429781961c5a141c08503da1354387427d886a24d2139c93d044a01d20bdc11502f509be08a81b702f502ae07d8055015509ae5a1830482b704a40ad86b50661098e39583a684bf13842814009801229c412f857d0aee2a8212fca711552149c5388b66846b24f429d42318b360b6a117c53b0bf20c1a115c38d0901088e018801f0269082e04884411561080626f8abc801b00346988d1104de349a0fcc911025226620f9cdf31b2e052463f41b183623d342e58eea836317242e68eec8303138c544417189c62a32091c1b717b5038659580e11a96055c61540e182a2052c60c40d184b60e5c76b40c19c4232cc0a48db4817b15b428a8740817324cc3ed40af85d22eb2047c381090501d62cf853c80bb088c0998306805728cc01a4029885e06d432f4025809e1c82006c00d1daa09cc751400d84ea09c474f400b81ea1c7a004c573080616f453b40038cf232d405e8c03111a000c004810319820a7c6698679196a002c663830b091e33341358cce8017000c14c8cbf053e334c14d844d1979000e00480c70006002c05c89dc801719e465a80bd0ab5) (ReplayFast.packedGroup 6 0x30e210cc22f026608d2096ce17078a3812011c02304560b7c07f834c81a327a446f89e5061627d202fc6150c3617bc23c830480470b0c02f830306120c342fa82f10266188c183802306fa105429c85a2818f0ccc51f40238046017c18185fb08f612bc2fa8623061204cc2fc82c304aa0b8429d86270c1d017e63882c301a2017c186821905860c34068805f025a085406383070b460d640108622825b11e4182830d0bea1c5c096867f0c45034616180d108f60c343e840d18586008c39080d1026612bc110823900120d1416b8623050e0a5a11cc2150e4204cc2c68307044211d4161823904a60b3c29083ab052e0cdc311423984720d12143c3ab063a226c2828a7481a30a1c85a40238586008c181830905e20c34099830701a2008c18185fb08f616e425a40d188f20d5c18f866d0c1d008e3cd832d01a2008c1bf82210012140c65786e716da1982313c72b052d0cb6068861906fe088410f82151136189c2c687db060e0d5c3368a6b14c624cc196462781a216343e8847a86ff128c313421984320dfc18340d1896a008e304833f01a2008a395c3ab06391b9e31380d91ea21a8637386a08a071f242818579894615e2281c6270a0613b47a743078e2e0c1a34ec2410e9919de75c81511bb903963fb8bc501ca34da2dfcf271e420f3c64745b9862a2f821ccc427073115e67938caf078a3d2a291c0cb01b60782290c5210ad21ca41b4446f8ace1cac7c882ae863b0c74237450594ee29ac2d184230b5216e43da42978b4622cc211422b952201fc0998308825b11e41be87fc818f1f4423d847d06fa04b411580c681a30a5c0688297162203640e486a3062a1f6c6fd8b631f32030c78983a90993123c78041c993960ccc50840d1862a186c0688b1101b20c545888b631f320ea430a85ef06060c146568479039103461618b11062a2d8c1a28f9902060b3c1d481e104ce06e406843738bf2148429183078f2e0c12068c0d1027a37946f78397060d03464d589ed01a224aa183d02f129d08264e3856d138907262d487a082e304f44f2416589ce05c2011c1c904120c4c0118307093e2a744f987db027a0592183c02309920c4c2df4165921e28fc1b98a9702ca36f418381d7068d13261898023121e27cc3ed813d095a2a740e584e30a09008e01183150f2212c426487db01b237d478885af20fd0c867808ebf0a8e3c52104c1c904121ebc24c894284130724190831314ea2abc104857913e61f6c3c6420984122f44311859d17b22a122dfc9f30fb62d92190c315052e0c8454d890d03961f6c4f884e3027a14166e380c31bed132618a87db16ca27c2190c31506421e4406c86a30fb61a6c4e44321862a1e4419044a18f5a1f72190c3150fb60a5c1a381c501863e641908bcd07522cc42478bc080bb288c23c805c864319dc4f1833314590c2e0e5845709410a5e18a830a839329740e48297093e294a14bc297039212640e189bb023e0c5c06c8a571bf50a5e5ba81c986420a5c0e481e309620c5c73c4297864212cc0e18a5b10761a7c5b082970bb2155c2df83170d390c8626484af1376047c19044c989922f8c52a44c9948a296c52984570c02294c0e48504860f1cec264422588ce1fa202ec751044a01745018b9b071e1c5a10bc6b50a3a085c18347fd84560c123fdc12f02561d823d4c1270f511fb612d85b316a11f8e34981de8a7f0a5c25442739c3640c412e8beb037236cc65781531d2505ce0a19031023a05ca03ac38b0a7d01763e0827300ea17e402e4361874e0d8423d422b8bf608aa230c0f708c11c0e07a87028d2f03d43f14471806211c217bc46b0d2d06a603382f681e703cc434400b8352002a3f4c603109d1c0e21687028fc706a4600452fa2ee14ba139c75104e51f7677b8eff075e3c2a3edc25d02860bcc18247d3987615a23a0c51d0f6d13be27787410f8e24c2342c7970d0a0c22115c2f10f2e08ac38b47b58b521ed23e8c3130bf611b423580c68a3b0e1c1bc879705da0a52275c313139d0dee2fc82f105e60dec5a3411f823e050a1ffd03103720d1a1b9c4ad0f920b04275851d06f20ffa00ac0150b620dca3e5c381084d060627381808993132418247c7870e0de438b47b3873a0f7202dc05b0069147622f8a14841300b428e82091f8210561bf82f10f2d0c7618e8415167e32223d6cb7f18fe0efc77d456387da158a287c5d90a1d19f606682e68a3f146c569835714f51476110851c81530334054451d805a14ec117851d0a3e1e5a00ec01d0cf9117e234845e8f57032459c479782661e5a0dfc4f5037e10020a6cdf3029a31fa360c2d90d811e9e1f289388f2b11a43ca47a587d61f2a3cbc12d00691e5630e888703f900a614e80288d3b1a74783460f9136183a281c4e70a0517fe09884ef0bfd183e4e68333142517fe2ff847c84d31c644d78719066627da103c20704d112964e684a50c1e273219ec1cb093e0cf23c6c13d1bf10ade06582b70f551e2e175877288131e2c3c6840b081234ca3c6cef1081e34d23c5cd371e061034779419d85323a9a038c07103390e463018f6e86b70d6c1c8478784a209343bec10100fd1dee2f082ae833f22840cf47759cfa32140a68df88eb7072c5ae46b185be1d6a00bc0170d61023600b808c824b005c09245ff802e17fa262c017098908d600b823484e7))))) (q (q (q (ReplayFast.packedGroup 6 0x25b2068c0d10546087a25dc89b0b0908e611c84bb077e0edc62744bb9d0a0f3c62644b98b92117225ac0ed01e2373a24dc89b13e911fe25b84ec877b12141de446f8bda2a040f1846d08d201c2119c019046508e611c8c5488433b0c2438dde882b131424043fb98fa320c25e8c3c87df07ec0048226862b0c5437640b18b4e02c21e5c20f07950f7e3bd8f9483ff180c0ff43cb8012258a1e3c4ad011d0e861df858285970ebc16540f781ee3f3436f826d080e2e9a1ccc86501521a942e1436d86da0aba1c3c6fd0a1e0ea21bfcb0d08fd0df66bc8c4f0292373a1bdc3a9074e0334404422384460e9a1b9c02f0036089a1b6c4450a190da625c8e8d1d2e1734737436389362d221aecf7512210d3627185010e1a1bb219bcac121890a8e00183ef04ea362a111c22305450cb609488c4863f25340e588c4825f04bc1c384808383046c0e082de862f180449f4315a0be14b216fc46905bd0c4e06d80dd0b890c367d485bd011d0c262cc838116490c1e1fc8422860b0e043b384ad0f6e1ad42888365200e108a181c65d06b90bfe28a820f063d0bd63448fb285df002417a42b785620ada0fec00903f905ae177816a85e703d4272402780aa009a178c1dd03990bb6306853285cf17843e742a181d61b1a14bc469140a1ce416f428d8bee1fec24041c1838214d2135c269072e200a0b2c1810b5e059212bc49f148d04962fc812484ab08d43b342518b4e2b5211acb7307c508ce062807e845f307460a800284572b745804221807a0a8210fc3ef1afd086e28a855084331d2c3eb421588921422036c4ad00d907d62cc87ca826743443e941178466093a068c2b302921e3a067c235045e3092004c11700120c5c006405d80ba0ccc19589f880bb267c19489b0801301741358131001102e64328168816315b412b40a9819603342e1408184aa12fc128406d8fc61442004c009015201b408b8215043e186c05c830501020bb405840b98bf60bfc23e40b18f2e0de423d40a980120c0c03681170bde2d545b887c7010300b446d89bc80db0024258805c8013002408b806c80130024257805d822e0032004c1170012031411583e71592034c06781e309e62bfc56b8ac71025002600485e50bea086c2fd85ef051a0bc425d811703c61e5c02e86170625017600484bb0bca0bc43cb85f5043617ec2f7828d176612ec02e84790bca045c179814304d2078c250835f08be13b41a64009822e0024036c61b001b226c4de400980120034182400980da085410f83070062002408b84790152426c05880810b3210841348a7f094102a603682ff042a087c183803105da0024054822b048e08f406685dd05ae214c1b982e708dd02a623c82ff0062088408b81e3028609a4250835f06c600842fe82e7065a1dd2036c303001b17bc30a84b48013003410682150442087c1768307006202a4115823d0192050405c806d01a2186c00440d191361864307837f0e5e034205cc0a90456003410a821f060e1d0c11e8221041a045c05c83050bc6005c1b5880704d20cb47c740099136183c0048f0b14f20a5a05cc743019a083423c80b905ce0ea418a8268817300c42b1821904d102a60068215043e0c1c054811703c622d405c40a9801a085410f811703c604cc5828117001a088410f826908f207d42f482e70c46168c250833701520ea2173c605096907d600682ff022e088410a821f04d20bb410681f50433201c401832d0a2a0c7a0fac37303e904ce45a8306801b045c44d81e306120c0c09985fb0bea17bc1788207001a0864115810101960c3445081170c320dfc5cb8b7d1281086612e80b8801b0c0c3e0830908f20b9c11582190bea17ec2f782071142032439d8117020217ec3d582df03c613a400681650d950b9e184847906060bc43e086850432045c134830904aa045c12e847909420b9c1d480df81be19f2173c2e708f2078c250835f0742117c27a834d95fe1dd40b2857b100d0cde211884d09410a3611588a10202032c146432d900615c4403431f8c023e3218ac803100e15c43ee43138062050c38742e781b60324173430d846e1e1a006c80704d21f842bd800c852f2abc3dc8aa881030fec0408034822f045c14b82150b1a008c28e87d10f6d0a5e08b802314fa17ec178836d0e81045e1898297022e086c0118305061a17ec3e384808617226c54742df963a112a14bc313068a045c2c68297042a0c4c10f8306852f045c123858d05fe008c3e8837905be18e414b83de85bf045c01184b10b1a1f441bc82ff048e0f7414bc39d17d20d8c30380210bf907d60e385fc822f31c418983450626163401183030f8e17ec23d802306260c0c2f786150b1a0a5c3ed83090f8e17d42fc82f1022e0c2c03e837b0bf600941b483e501b2226c1d282df03ea2a643e28aa286170e7434e42978626095418982cf052e0c0c17882f30b1a008c34287c70f650b7e34d89f2851b22bc14642d78c3a188401086ab0731022e04580910845031e06389f2858737cc1878eb6852f0c0c12882f1046d0a1e25e8ca484733a341dc8e88846b16040a98a5e825b15e411c83d1078e0f2c646405f825a30e2011c023046a0c5402f8724846b08d4143428f9c2622c461a42878bfe008a11cc5bf04720f0c1e28cae8473329c1e48f4a846b008c27584b480470c4c011422f851e) (ReplayFast.packedGroup 6 0xf6408083b51d5e39841a588ea80b7062c02d416981ae398400285f90bde03245c8814f10fa3772083c073020b163406bc0050bf217bc06680c9172203fc631887d02d219da062c0050bde17ec065826d04e205ac753409398c6052402dc4791b0d00ee02d8eb7080e0aa2002c03b18c6001475c867702ae361c06482b88077001475c805b076a3adc07180c901f203fc6898e6109fe00ec758840f0126060c0c581871b0e38f4290817b1d6a12dc215830304f5024e07c8d131d6e00ec758840f000a3ae407f8e6109fe040475783b501c60fcc32c85b506be118a01dc03b0d9a3aca01dc0f91a26020c07f8e6102023abc0028eb900b63adc07180931d620314203840b1d6a0d6436882a3096e38f40c381a3007605b4083810d21c2377201dc42d00d213fc33a8671007616d41ed867b0aee0afc0e840c59d6e03fc73080f91a26001475c80c90e061bdc83480d71b0e122415c8ddc814305ec71e409381fe398407c8d13076a3adc20780450e061be436b8778800b016c75b80e301263acc1298d13018a040407f8eaf1cc20014758840f008a3af42e782cb0dee098483480a10541001606280ff1cc2040475782531a263adc0498eb300b6038c0668005080e102c75a8359054638f423c81a31b0e0a3c2798ebe800b03141298d1301263acc02d80ff1cc23adc21683b501c603243d58b5f09f212dc22d86f71ff6098483482a10866035c0028eb51b0e133c29090e31c7a1a340b640c584a6344c75b80931d6610b402d80cd0196031463181051cc2155c75781bd080e016c1298d131d6e0aa62058eb5081e2f9c7584105838a0412150c0e30192035c04d84330aa1094e02d80f901f60412110c34101e60d2c41741059cc2143c6314093812608846894093819a016c75e87991d620ed475b80e3081e024c75781030202318c082827d1d7e094c5f48eb50eee171c7bc427d886212e2129ceb11d6e103c02d83b501c62e442a983651d6a10ac22d84f90f55041673086f720d21394282409380b61e647588eb7081e024c5c880cd1d7a0ed415d85cf04a60f5c6318105037a141c7c182a908623ad475f8be90996154a129c6fd055e07242ac85dc837b0ed475b80e31d7a15342e7889880b7016c75b8ebb09fa398407f810304a5016e75d805b1d66088468981bd1cc203fc13e82a11d6909f607f8c6300723adc21783b50ade3adc0668407081e2b2c75841bd810601a475b83b5037a0bcc2308c6302020d7c75741bd87823adc217846118c6040475782991d4e14e437b826120d210fc75a8355081609f41f8848f1c7a12dc0de8ddc887f3adc2798417087e3a62279c407081e3ac41ac867888c301cc0e280c90a010f0675f83c11d5e040c730810118c6032424784f31bb90f0604180691d6e10bc1da80e3053e118437a865f0c6e06ce0d9853286bf173c75e422181fa03e4129407d98c6088474c405b9d6e3aec217807d07823ad41af805b1a2603e407e8c631d5e0a7c29c8ebf0df219e4324841b0b01016e75d8eb7085e016c32c85b50a723abc08181010b1b39842dc8c6280b73aec03e83c11d6a0d7c062858d18c6040407f8eaf1cc20a7c14c8ebf1d4e19e42038a7f082e035c74c8d8718a607ec02d458d9d6e10bc2c68eaf020639842dcc4e502a6361a2c6c3b50a721be42c2c6490a99139603980c90b090f0675b842f01920f0437b9069053a3abc07e81030202344c730840b01ae13922c2c2b9064d16060848eb087830ed475b80e308b6102c68980fd07823aba03eceb71d7610bc1da807d1a2603e407e80fb1d5e0f0463180631d6e10bc07186f50c6e0c9c2bcc11b1c7914e61da83c11d6d01f675b8ebb085e0ed407180cd010601f46ee80650366197c37a845b081e3ac424387551d7101f675b8ebb085e0ed407180cd0196031403e8e6101fe1d4c6318eaf007201dc32685b50783216475e42a198c600e475b842f076a31da03ec0831d6e3aec21783b501960f0400580630002318c0808eaf00fa3ad4150826d04ea09c474c88391d4d01f60318c6300fa0eaa1e0c3b51d6e038c06686f508b6103c2058eb11d6a1d541d58eb907aa056463143b59d6e03341d685391d720f041da8eb10dca3aca2b1c0651bb915466c385211d6914e675b80cd0a723af41e187551d6114e675b8eb3076e3af2299ce3d02363772290c183030e38f408a8b208a3b20f4753450f864e054c8718d8689cb1394193450581ae361a281ce6118c6140619384f382a6139615c8d868993076404644bf81b23c52128c51904a1029e1c580a6892328ec19989ee8877137c26d87830c6607143914337893e0cda1fecf13099237ea18dc4a309210a8e2678bde851f0624020810b010a01a421d829f07b64354338906902da026c25b840707f9017e09e805e843f0eb41bd8b6d074e00c40a1828e80bf0eb410f837b16da0e9c018814300bd087e706814504ba2fac7448da702a6327209bc137097e0a8c10f800909e60bd4272831b0ada201a09bc501097e08fc12184b10bba04dc1f045018546087c279c00912f20cac4b144eb8b662ae225fc23f043e13ac00484bf063513ae00487810dd213942b889730656256a272c95d065625d2262c4c512fe15b44be44c58af615d44c844bf900615d4134431b92c20cac4bb42a38012182418d821f9136002418c89630666)) (q (ReplayFast.packedGroup 6 0x4540c98134804f146c29b87550879007e019801f044d00960008bc90641006e16880f30d5100660df84ec802b12dc8ba401384ea0a7c2e584c680170d4c58986468003000475b4005826a046423d4001802a002c0028e61172200640148c630036000400a80051cc200640ef8025016a02fc19f8b91001600a40098eb304da188c35e82891d5e2cbc03e401980263acc00280191cc100960138015001600147308b9103ae00a463180250037401c4338d87003605240a08ddc804b2e4400580150052318c078833f00263acc21680690d7a188c74c828505120092014c4cd1eca426a013c0131d6600147308001002a078400cc1b91bba06ec40840158016001473081951b0e005400c40259d5e2fdc75340158016001473081951b0e004c75980151bba052c75c80250a0e2042012c0131d66002c0028e61032a009400a8ddd0322281c4084025801601340028e61032a361c0c88e3d0216060c0098eb300d22e441a28623048e0b54167881b1d32107c02382671d620a0c753401380160014730802511420f5c0048eb9004e361c0a58012804b002c0028e61004a361c05590070b422e443114025800a398400ccc630292004e0a28ddc801700546ee800b1d62001473080191d7219dc0a58c631b0e004c83740198002002c75880151bba00a40494015800a0514730401387aa18b2005c00b07863af2005cd13081e01140098015001600640488eb506a60dba00cc2bb18c6018c207804501d600147308b8f007604242b786470c9213e483483f30176060c8c981a109a22ee47b4400b8026318c68985b1001500560098c631d5e344c2c2840f0ca61be405d84170ae609b41388e990a3a3afa009cd13081e011400a801900a2013c74c8d871d7a14ac0128eaf082e03543298013177500962078045000a398401d8039081e03ac0028e610ca61be41f9845b0306062427c81231c790056000807f1a26103c02280eb1d7a00541238e990a56009475f827d00721be2012c0051cc23af4016800100fe005401d8d13048e3a640128e3d0a5601cc2078045171e1d3c75d8039081e03ac32986f907e6116c0c4866909f6199c0af403b886210bc75f874f1d75009675e852b081e011401283f30ca600e636b8374804b001473081b700120dac0008038802b3af40048d13081e0dac07580051cc20004757824d0b9e005471e81b7004a117437b906907e600e60c185d503c10096216842b085e3acc75a882b1d7500562e7840f01d600147308001002a18f42b9846308ba3ad475f84f9085e3aec1058523056a060c0078ea6802b103c02280eb0df21bdc36b9069013a09b41388ea707de149c1ba40058002001463180391bba053c0a38eb91b0e0094014804f1d663ac475b8351075e002407a80411c7a005468981870075005601c8ddd028e361c0028c63009e00040a78eb900523ac475b80251d660d441d7800901ea010471e810d010a10b40d28065002a016c01c8ddd028e361c0028c63009e00040a78eb900523ac475b80251d660d441d7800901ea010471e810d010a3af40328b8f048e3a6402583950da6134c0f781f1091a3db200acebd0002101c05680151d7a3abc12685cf01ee0a040ce4015848e2adc74c8ea7009614ac0f6801480b7021475e8eaf0b9e0a7407b4041822a04d40c181931a2600ee20782c88073046c0028c6304ba361c0aa8eb917fa00040a1801b00fe0f5c75980691d6e10b407a8ebd075a00bc0148eb11c7a361c085818503463aec27e80fd1a26021403085651d5e3a9c156827f04c900a61ec80530f0e091c5b4400b8c9a1532002c073038a054c6c3825d064d000606480050002344c07c85028003016c75d80051cc23adc27e842f076a038c041803b08b61bdc37a86fb20d215ac014869701360004021803900163a6463182471d5e0af404f40298082361c0028e61005203240c181870141010675b805b1d76001473084fd085e0ed40718041031603f4758809916b2026a04cc0291d6e0334203840b0ce63ad2002c0991b0e03fc6318005029204146ee40998052016c75d826f1c7a06bc06480cb019a12a4689808301fe318c01c81031d5e3adc02d8ebb085e0ed414e80e48053016c00285fb096e112c002802903060484064817880533adc02d8ebb000a0ed407180d71a26020c07d8e6101fe040c6318eaf00c600e408081051bba04fc16e8e3d018a0264014864e827f16143374105823a04fa080c05b1d7606bc0d940fd881e2d641f940fb80b63aec75b81c5000a032407d869706823abc0808327023a050207dc05b1d763adc1da86830b6a0cd431285c70e863afa06bceb700b63aec21780e301f203f407d8c631d5e398403180d706820a7434b867b0c6e15e206bc0fb01f20c9a02dc10500b6035c7308005019203e46898169030e1cec71e416982023abc02d800501ae39842fc85ef01922e441a5834110fa3774083c13d11a1016e06b805b020a03e40cd405b820a060c02d8eb1000a035c73081a70bf217bc75b80e301922e4408080f91d5e344c022840f07e6031432a86570ad61abc1a0829d03a20b1c227887d0ac6075202dc0d71cc20ed475b80e3020e318c08080f91d5e344c0b48eb90f320f647598069085a016c0b584791b0e065c02080c501320884327416b81ae39840838c6301f2344c0b48eb900b6) (ReplayFast.packedGroup 6 0x18e425784ed001203ec27180d50212255a06ac0fb09c613b406a812911ae042609e831907fe37da06ac4e3154a016431c849900fa235c09e83310d661c0424b839701a901f603e825681f718e424c8009017a23dc4eb813d02b607145a740d5962223ea058c3ad0975016602c860f07ea09a202cc60f00b22c440588a4301f603542718601021207243b285a914890426300816f0bad03ee058800912de180c4d7805902de1f0c59a40b18656270c0e789c300120524271810916b9016602c89c70666283a02cc059016203ec4e440b180b21b040e4816f01622ea406a40b18c0202c207dc60f065631a452240598e3209a401180590c1e18e424c84af017a03ec02781c914ce0d343b7816d0c6a095c01c88c681f7183c13486390046016425780bd01aa2f7418b81c880b309a4307860302de2f7407d80d500b23ed42f5881e81f7072413481730f26180c07d85af0eba2d4c56f87650cd61cfc0da821b0ba60a9c09f41738c1e2f74301816f0c1e13c4328817301aa01647da87f50bd620b20b9c0fb05fd05be13481730392183c18c8b1102de272406c86a302f505be0bc85c70c1e05bc58886a082df183c18c85c70046183c0b781490f2203640bd416f82de008c293818712aa1fe40c2891f04121e2a0c3c33302dd0616588860e82df183c0b78b1102e606142ce80d501f6283a0c2c1730392183c58883190d4603643fc80230b46149c0a4817b87fe1a6a0b7c16f02f307240b9cbdd0c1d05be2e3860f06322c4435084be82db04b405e416b8e021afc1748225027a0c442a5849482d315d479d416786920d1c04a86b082bf1214384415d90ca059a0a4c05912a902fe12180be80b704840678239079e0edc02d8c1a80cf16745ce405780ae019a00dc0570035050602b81a8827f015c5e9413580ae197a096c97b1301048e004809389c213c43288092817700fc3a34097922216a4487404980ae0122044c0570175021e09381fe810b261c46680971231015e44d8057010e0214402408786520cac3ec408586661f7a041c19b0a6a06ec16f405780ae0fd409680850112274444180830c662382041c083114a013c45d88b70112021c39a89d2810722dc3b187370cb620a42c9812280af04fc09a80571106021404480090faa0e444d040578012015c0448f550e161994588818d154a022423384df01220c6c3f240578f7e18e404280870962210c4068593040a1b0c362820d05ca187c3148259024e015c315887b0ec621ca02bc0890106215c228841300ae0dac592413f826a225443787ef0c72126404284c2826b2744096c00900ad048e00487d4824308ac1be411d93d20ccc51a4119865a2462085c14517fa142a05acb4d016a17f2084c4a3093e270a083c2ed1015019e033889e820b19b45b6812c820304f41cb84a3043e382412e8da281fb41bc24040fb8ada15c40e440f988aa1d9c14a84ad042a11a40b740f78236066207ac1cb020d01460288bbf04e2398c733848f1b8503ce6e48c4b029235ca01dc1cb007503c624f8ad081cb0a640f689a8815702ac0c885d8800b001424140bf8a3602fa06bc4ad042d02ae0db80aa816b04740a140a783560b7203ac55f05dd016606a805903920c04134405981aa129403a8059137e029c05a405981aa01d42528603080e272407289c108e2016405ac91f139216a42e3899d04b609a4588831901b20d145ca8eda80eb129406b89c90b5201d44df85c70c0603944e089c90eca137405a89390a2614643dd853b138e1bac1c782b70e5103963d28389138e0f344e140d78c06234c3ae82e5041a293a02cc7e7181e08745d8859f0d021d844e389c900b20a4c12840758c061d7417286d90d0e01d206ac9c506662832062c83515d5030e28a85af0ed21dac3b6871d0cd618fc296854f075e1742058c0b109b102fe302851f0a7502f604d833312b102d63ab87650bb613743d3858e8093083c28b82eb04b642dc10286630d72012411686290c1609dc2c8859501d2062420682ab086e06b4828409b813602d205dc52d0e3a1cfc38d8f610b5e02f4376832b17ae174a05ac89b1461026e004896901360c6410c409b8176086404d80c3068d026e05d84ed134604f45fe833b067208641a381d3052e043c16f8445088202d46f98def1be2285404d81e70a82084461540bb8c36268c09e8b77093212c450580bb11ce1dc4094815b0d661aec05f81c50d7e190412e8479062205745938229078a0b0a05dc0bb143a139c0208df68177070429a89391bee0eac10c862507fa110c1a283470562132204dc9a3145604f440980bf0252239c0208345068e2ccc311809b0e9e37ec2d780bb145d026e5158df70c4a139c05d8dfb143a026c7bc40bf934604f46a58bfd0236366c29a84e7143902ee2cb859b145224dc516889b1462268c5bb832b0ee627f42b88aa5141502d60c78346815b02b44788904815b15c42ba89068157064429f40a192760acc04fc13d1359027644d84908137110c49c4099968a258a049c98f11fe1dc44f0404d809a24b2048cb4b168901f6561871480d3180c26d4061989a016e0a38c2e80a3341c681848f19ad013e2cb85df009e091412381c70645013e2cb8a58809b0f2c4f4404784ba2d34240404184ba2d340b9403b893e138c3894039925e0e2c152828c80671c7c14a402980aa))) (q (q (ReplayFast.packedGroup 6 0x51c73b41b39e1212f472841af812242ba0d6c127035701c423e41a983363c2a0d3c1bb0e650696038805e83470eb41b8411f875a047a085c3ad021501661d78058833b0edc02c419b877201620cbc3c500b1064e1e7805883230efc02c418d878601620c5c3b100b106261e48058830f115c02c418587a201620c0c4a300b105fe2bd805882f712dc27b4179896e3ef20bbc4b702fd0046225801082eb10140084173880200420b8c3f9002105be30e801082bb2e840ae40138086004a09fc547027d05b600280590af624bc08e416b818602be19980ae82bf057c0b6816b1c1d05b62a183bc82bf057c70784871e7905ae21084870a8a3cea082c10500b105a65d7848081230bac174809082cf1c1c575416588a201620b1c6a700b1056e0bb8010823b226c08e40a191360282042c89b0109052644d8b848233226c08c40979136025a026c89b009904fe44d83a0827b226c0fc413191360e92091c89b0f09047e44d85828217226c2c3410991362752078c89b130d035644d88f4818f226c46240c3913625b2057c89b12c502b644d894c814b226c4f240a39136286a04fc89b1275026644d8a408123226c4d6408f913623a2041c89b123101f644d88cc80f7226c063407792ca0042038c469002101ae06682d680cf10542fe405f87ee004202dc535002101561b18058808f3bd477884bd1c9d00fe02d80588077111c1ef4039987e12f46454019815a016200bc31d00b1001624e80048017086440184df15ed001644d8009007e00e400b859d00160e0423d808f000a17dc3f84017807e00e4398849100320044005801700761264023890313ca1dc4233816b0d65011e01f803900320044005804707ca0e0a01fc017001600640088b5707ca00fa023c0910402072c46f403f807e080403d807c80730064008800b002e00ec3cf8381007216842138a8f00be029424c830c807702f446682fb12d900e601d8039023204a436d88de807303540ff4017802e16841824017878e1f2c02a84ad00160024186400b8ab600e41c0800b090211b423284830932011c0c18019002213b418583090efe01c4051801700ce13bc0fd889b007e01ac4f48601087501ae09e83331336124c0788d551bd62094520843108b22e0a033c0190702002c241849911361e7c008843b007f026c19989e4801700e444d8381001604c400c830b0f3e13b409380470022019c59e862280170e04098801906161e7c2768127008e00441d6889b023a019c6fb8e03001609246ed852b1c3d002e0c18407186e380c01f8ae319ca065420e84b51c22002c03b4067813e05c43ae873d0cca026202fc75d0cd2199438a876900d6017c7ba870511bd017e4108a9c807726544f48a99067a242200cc43900ce00643988381140a0b04256849908d2155422f83e5113600ec300808300120bf402f40a18ed21c544288257012d020e18f87bd129900ee5548aa7153200ec484407d8d22026a03dc1cb0666237a033c89b137a019c0ba8381140a04c40148307031e059a033c2c1095a11a4200807d01050076199849a80330e0450284690012030c00c80390c0e0b040048381140a049c25680af08d20f9c30e81f50aaa1e54103800d0106108c0ba83f90d62226c24880a10666042200cc2c1095a0e043038009140a006430e8067003a01ec1ee406787020b04256860700ce0024502861d00aa00a400e82df0d023f12084c04d13ea27a413c896281ab2c2402640c38052100403ec41d13a101ae1ae8a9e80bf100c4ca89970c8500662348be91272111400c404190fe07f2008c0d5224e017c084807d0186010400880590216275c09e806b08a62f74546406b80d601f2085c0c309da0044084805900fa114427183191e11030e1fa807c802301f431c84af0021024e250805880d70c646f9401180fa017c467803916220c64226812300223d94085806b13be0ccc512406b8212016403e852501b2008c08f806b0126276c1998a208127030c376406b80be010454581810b4e01ac6fd820f01250046084805f0be61e8c27680d900fe0ddc0b2801082473ed42f48710823f047c4ab410b943e0ccc4ec410980fa0bd403e813f1f0201f409f84b30c7203540e181231366042c09e81490d261a7c0848234829303545268a510b5e15b406c8e22827f01f455284ed01aa01f402f8a491366138c24f813d0962010470c412381aa01f45528a4a823f0ccc4b3410982c618ea080c57500b103ee2538058812704f4491407d9136289c19989e080db114c02c405f9136024c02f805900fa048c259850916be01b202fc05f113603ec08081290e7a289a080c00900be263c25581091eb103ee02f88ff001212ac14888c880bf03ec08088fb0126047c1d6807d09460e1c1cb805f11f2013c0b488fc80bf03ec08088fb072e15c402f88d68203047c1f440fb81f601f408f83ad00120f34111832b13b6128c1cb8f3b0aea15c44ef804f13b103ee03e80fb0252047c04983cd149a04044d9411f895e01f207dc009094601f44ab813d095e047c07d804f07d226244c585711c3503ee004898d0012255c09e84a3075a184c13986050aea262a03ec009027e01f4195895680fb04fc07d814900fa275a0a4c32b027f024c4d988ed00120b6c4b8410989c21d6207dc8e5064a235a06ac32b21ed024e44d80090126) (ReplayFast.packedGroup 6 0x15464d4029822a00a40bc81710845015664a84bd1881011e39385b71ffa19340fb80b70b55006600683190ff20062011c7910019006600c8055001a011c31c84b100460fd45ee892b1296245c19e88c280ab003400c8639096201a45888b6d08f2011c01183f50b8e01541c5806d1df6012407081e717d606d202ac00d0c7201a402384b100460fd402a8947122a249c19e88c080ab0dac0bf80850f3a2524044892480330034588863900d211e402384b100460fd45ee8019071601240408087017a04b47858bc7020201544c140878c0604a446c818702c5020604086030252236402a88f2810302f40968bc702c500660068bdd0c7212c40118b1100d211e41b5804707ea12640248081003204a405e84c50109006600c88d9010b061c78540818102006448388dd020e232a040c129017a264c271875a80fb00bc1b9808080db01f40b2806d129501f64908913128a0cf445f4069801a2d3c0068fb50bda0c6458880470c7212c41fa8f99075203f40494047801a0c64023403980d201ec01c807d0312020e04b8c4280fb3c7425e8e568073064c0c6803880f701ec0c9818d192101ee65481891e4501a6047828b032e035a023c347001a01a430a85ed090218e425883f520de01f423f800d0962024c1d5818f008e03a2034c00d063201a2015c2f700560fb41018a7a80d3003431c84b10f22113436e8b6d00d20136070804d1dfd01a60708c7a809b064c77d4035831e078a019c61b001900761d581a4801b00340198069001202bc034804d006a020c078860309ce028c0c3801c80d3013401a84e70106002404c80c30136061c07d8ae4809b001401a800900f6139c0b586030eae059c0434035801201c4042803500f605ac0488069024e12041b58385023a198c026820f0666027a03ec071031e076402d80a502e500d6042807100fa049c240837906d60284004816b035a0f643bf8005013a1f3408e8091025e01ec008815b006a198c10682d5022d01f6004807c8143020c004816b0c060282052c0eb0415021600480a500e20024278816b0ca21ea404240a58c0605aa051c0fb1f6d021e08483330145020e0048301023a01ec28b879f010605ac10781af01221ae435985e709ae021c2984083801208c40418603015a169455c409d8012027403d8033014a08c407c879f01e613ac05640f381e603e618080a481e70024019809d00f61e7c3ab85db023a16cc3b287ed02910296098803300f60274079851909ce13740d283e50b1e18a43b681490666126c53780a481e700240b5860302621d92050c0a1013603c619980a4814319a405040eb81b63eb203ac48100ce04ac43180750bc503a623a818f012a017a073c19b02763652023c047032e0fea070c0e10322067463f40e183523212008c173166e004206bce5f1e9a12f47a240d5983e36ac0c28dae818f307c6d781911b4102ce6f98f0702a2053c63f906f1ced025e65084bd195102560d98f02810b024417c403380120fd4019807d82d601a604886b680c303ac0748d90809336740248d9316da36540ce8d96809306346cb4033809200cc170881c806700cc024c0690a1a0fd40348009024e01f40248061027a02142408071012a025c03684e71e1102560938085090217cc16983f5024e01f402480610012021424085f31eca046409e85f702da0474162816a810b0774034807d0dba075c1fa8127009201840048181027a021404a84e700b6017c08d81f300da025c4fd841b0832047403d817f0849025e04b80f0812b40c43f9408580e211cc2738f0e80d3049c03e804900c2060403481dd03ae0734241847d17961b742f685f710fa0382034c12700fa0fd40248061001204f404a84dd016602140b58069012f04a406a4085827a02143018129012e1d92042c0f1010a01b469b40b3824e0fd4024807d00c2025428880b309020dac004813d13f605ac08e817f13ce1bcc08c40b3816611cc50083650846102406a4095824e01f4024806111422ff458282f101c101865d181db11422e940cc404980920184286408f99620a1c623406197fa018203cc0791d0a3a340c88c4e80f301e40cd819d18a901e662681931d110186093807d00c212042f685f30bf60db403c8121011e03cc0cb80591899023e0a98147185a0164617407980fa049c03084810be617ec2f6836d0bee0fd4004824911422e8c09e853b00f204740a3817f1c0a385c02c8e0c80f314ec08e817f1d1a3a0c02c8e8880c3049c1fa807d00121bc40308bf1114201e43be8ba3027a023c3a18368811f051c0738ce319c206746734061824e01f43788121019e064c0ce806080fb12b42888049024e0a5403885f70be617b41fa832f023a1ad42568fa706d6002422a81d710fa04f407083d50a1213740bd83150892158404e4049824e01240118095000a0cbc14a80d70be615fa024c1db07ea04f40938049065e0a543cf807109ce1d942d4807a809306f41fa81db027a012403d406987ea01ec260806d02de01c45878481023a0dac0bf839e809304a430185a9024e01a43b2862f09ba139c0b780710902017c1b583e5156a035403684108067049c01981bd0252049c01983f5009201f2019c02308aa03e401983430bb901261fa8231018e048c027811d00f6012404741bd87ea05aa0dccd371dce09d475241b59be6)) (q (ReplayFast.packedGroup 6 0xc4017903101ba036c009802d046e170c0be802500d90006019801f0046028c024804b0752000423c906f012500060008033003e012c1d4804d0136039c02c8095013e079c0508b98813f1fcc3128c8680b300cc00f83a9002624a42f682e309020dac36e80e1013d01260118033003e02941bd800100923bfc0c680a6809300cc00f819d00b237e473e8ef7028e11e402440a7806637bc7778e7508f2051c6ca40a58066007c58284790f6200040c687748147001c01940a180b2063477f409f9dde1b7463d401980da057c57b400b8032002a04ec01904d5026e00c8ba08133006407a4027803202aa006c0270019025e006801908dd025600c8398812300644c2408f8032086202ec01900b9022600c8f7e80df0064037408785ea0032042c01909d101fe46a800c80e70064403406d8032200a031c0190fc10186540800c80af00645f6404b80322192023c01921810116245800c807b184c00640378c220032016c6050019007e258800c803700640f140138c2a0032003c4af0019000e6d7800d00263684001803d07aa0f5c1bf40038032004c6d08037183e000c0c480448007006460f80630026368401b802d1b22012c00183e30852111c4328db11af2172c00d4003801a012c0168d91183e004c6d080010c22001c1e98d9f0e92191432590710b12015c0018d890476011c2958d82800700b46c88c1f0e92191c83480131b422fa46d48009163e08a42a2824f1b621fac00f826d0e8a1af40014057802636840168d9100122c7c05885cb1b620e6c3f5404b805a364460f80131b4200042a0804307a6367c3a486450c963ff42c4811f016214ac2e58d831b6208ec6c48c81112607a461d8d8e80870fa400640138726010c00980c6808700b46c880010486092401e8d891b060a6c2a386310d2a16dc08f852b1b3e0f640258daa806f003401b803d096636ac0218da1009712242428d5117fa36b2021c00d006e00f40e18001048636241248d8303d636bc5f486cf1b52367c29583530096010c34785490a52068c10984070f1209b45d34043801a00dc01e81c30002090c6c482491b0607ac6d78ad91b621fac45a806c807b00041218d890492360c0f5802d1b220a6c6d788a10006018413a86e31b6200f464c84d50a822a546d0403d808609d4347908d0a521ab4109817f209500de0068c1f006e12cc6d780c70312367c1ab879914e636b43128db0806f003406a83e904a900b6006875f001a000411f8d89048a360c01e86451ffa00b40f5824b183e2c7c039903102862ff40d0802f1b5a015c1538037086a07dc3088007016a36a42a0836680e7000411f8d89048a360c01e86451ffa07ac036c57d1aa100f600c802d0002092c60f82451b0600f46d785ab0176031c022cd9f0dca03744329031024100b600c80011b5e00b411f8d89048a360c1258c1f01c603b46bc804503ca078c4328ba1011a35440dd81831ace36b42dd868f1ff6139c053401380260032023c0010476360c6d7811f0a8204dc1d1873d01ca363a003c04f008e36442938daf183e01cc6d080c7000e047c2a0854300d9001e07780010e4e16dc7fe864d0b56001c01e84d51b0608ec6c44073801a307c0278001008e36440778daf0c2201cc0c483ab1b3e36a45b6851f1762157411d83b31b62360c6c785cb0d9101ce02780471b22149c6d78c1f07a6367c3a4864b0b12047c08585410b9601b606c8db0806f36ac0a28036808f00346d78001008e181403680730496307c0c4851f1b3d01ce11f800080db011c000800d0c0a08fc1228bb115a629a404283d3073a3e12023c5271b5e00040368073183e08fc1228d891b0600f40f5807f010a3de46d88545008e047a042c01901bd01fe000823f1b1209146c181eb007a09b416682130d1616dc08f813f0a8a368434c8db080e7092c000406d8002092c0364065801a092405f404d803202e201ac0190069011600c810302b900de0ac81571af1003e00c858b12a500060008c7f006e003c1d5804c801f003401b800f000207cc05984af0032011473b8037001e00040f980b303c6219423a80e9031e069c0b9400f801e011601b800118fe05640a9814d1e0e365c23c8113012643841d5811b012a016a01bc00d000231fc01b81451be605442588f06806f000463f80731ced004e25883e0801f051473b4001801a003c258800d001e12bc0078001002606d46cb84791de62ebc06680c91e1613d40c58efb1f2a0eac01881a502f20252009c00d001e12c45f5400f800239dc783814f02aa02146f94001801a03fc0008f81028a2ebc6f98d97029612bc78340018032078c5f68bef037637cc7848001032a22846cb814b01123c1a000c01917da06ec7848bef1be603fc69b8001006e011403f8ef307b2121c7834001803234dc5f78df300ca2fb40dd8f0910ca03fc5d0808d1ca206840f18183010e000411e82411e163a9477386d503720444009829d001e131c3278f0d1db2171c09a83990aba14f43964087801a186c00c8bef1be62fb443280ff17420234728810d03763c240f38ef3010e3a94548808987ae123c77d4087861e05041a7835118be3bea039c07302a60534042c25d1b2d0076378801c81072db41b040818ebe0032036c0c71b5e307c5b681891b3d01a61178841031616b45fa4055811e01540ce808280ab) (q (ReplayFast.packedGroup 5 0x40438073008a01b4300800f1571000600284f9000211fc3d5807100061b740b44003800e00ac000800509f211fc0b7800b17fa1eac00b84790005002e004839b0ddd000e0388481003a1b7401f4001800e00ac00280010be617dc2fd847308ea2d34236807108d6137c00588a1005e000c53d8177010a098c034400b80f6033a001c007000211d40cf4001800e0014001800100f2005c0e58479010a03dc01f4001800e002c001800900562cb40028beb004e2284119802f000215a42b3874d002217c403381690e8604cc04286c10396014403140119142014c36e80cb019a01ac1ad83bb0b81000e003802b00120eac01083df01ba40c406680d300760694005800509be000c0b2805d002212040b480290071004623c86dd019e064c40c400380563a2c70a81cf028e0264001847900e9002e003802b0012002c5f483a700420e6a005c007000a0044240800b00f2027400a8c9702a6368200ac4fd002a054c64d400b800a009c00586dc8023001423c801b004e05a4005c02f0196033449485c100da138c57b4007800a13e401e85ed005a11f4041825d020a009c0178baf019603343d589290b860062002c08f0022023c0038005011e001c0118080800b0014005847a8023001c288400f8b66011a002c00508fa002e2f6803c800b0de4006800502fa1bfc03f804a800b0de423b8127070a0dac0068025004e00bc07f800900de0044002807f00ae0c4c0054005800a003426e81bb02f6112422085dd00621cf400740318062309c039805d07d61b8451e4031946e28e40628a1680230014008400180ca0002017c243000100ae01b8000804f092c0004025902a008e006906f0209006e1ee8016802b00540ce81931835005600a8c24801b003400d802d00c100560cd8da6801b00b40308043008a0054025800d021e008c0f38acb17f21d54239805f09ce00940db8178804b01540178f4d03223cd2011c04300960024016802505ae0f7c00b906f01fe025c0b44015808a010c02580150b32043c0118025084d008e02580150d561c4200ac0450086012c04d802d0b82043c011808b004a0b5c00a807100e9009601388a1004a005a00ac00905ae108c17380148047010c025810f013617040228145001a00b40e2847903ce1aac3aa8473071a02447b28afd16360104103802b0112049403b816109ce0cdc06080d10362252a006c043003e00b403080010012146c0278043005a012c006862107be2c6a009c1ab006a016a000c033003e004c011804f000200245f59031028601f406d82d9027100be02a819b03263cbc79f84bd1cb500961d58755007205d2009c0010286) (ReplayFast.packedGroup 1 0x20034036800f000a138c27c8009038a012c04d810f093e097c0b7801300b60694015801f011a0eac173852f013a02a47a04001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33130 : (runProg 6 (evenMask 217) (s33130,get4 s33130 0) p33130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h43 h46 h54 h61 h63 h64 h76 h84 h91 h93 h94 h104 h106 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u95 := (R u31 Z1553 31)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s33130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4362 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R Z5516 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u117 117),(R Z6712 u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7268,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z194,Z4640,Z194,Z194⟩,⟨Z1108,Z5744,Z1108,Z1108⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6844 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3472,(R Z7463 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z366 71),(R Z5038 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1328,(R Z6084 u104 104),Z1328,Z1328⟩,⟨(R (R Z2475 u46 46) u64 64),Z6938,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3716,(R Z7753 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R Z651 u93 93),Z5360,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u106 Z1749 106),Z6380,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2689 u20 20),Z7084,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4409 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z905 84),(R Z5561 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6744,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 Z3197 126),Z7291,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z272,Z4684,Z272,Z272⟩,⟨(R u7 Z1141 7),Z5854,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2250 43),(R Z6869 u104 104),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3530,Z7518,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z430 65),(R Z5211 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u31 Z1461 31),Z6160,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u121 Z2547 121),(R Z6977 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3780,(R Z7808 u104 104),Z3780,Z3780⟩⟩,⟨⟨Z705,(R (R Z5423 u91 91) u93 93),Z705,Z705⟩,⟨Z1803,Z6448,Z1803,Z1803⟩,⟨(R u126 Z2818 126),(R Z7153 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4464,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),(R Z5584 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2018 71),Z6772,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3337,Z7329,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z315 7),Z4931,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1197,Z5930,Z1197,Z1197⟩,⟨(R (R Z2316 u46 46) u61 61),Z6890,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3589,Z7612,Z3589,Z3589⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5245,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u31 Z1614 31),Z6232,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨Z2613,Z7026,Z2613,Z2613⟩,⟨Z3828,Z7831,Z3828,Z3828⟩⟩,⟨⟨(R u71 Z749 71),(R Z5446 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,(R Z6541 u28 28),Z1829,Z1829⟩,⟨(R (R Z2875 u117 117) u127 127),Z7189,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4284⟩⟩,⟨⟨⟨Z88,Z4536,Z88,Z88⟩,⟨Z1047,Z5680,Z1047,Z1047⟩,⟨Z2055,Z6806,Z2055,Z2055⟩,⟨Z3386,(R Z7413 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z333 71),(R Z4966 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1226 84),Z6020,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u63 Z2404 63),Z6910,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3649,(R Z7673 u104 104),Z3649,Z3649⟩⟩,⟨⟨Z599,(R Z5324 u91 91),Z599,Z599⟩,⟨(R u65 Z1700 65),Z6300,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2660 u116 116),Z7060,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3878⟩,⟨⟨(R Z806 u76 76),(R Z5486 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6632,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),Z7226,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4320 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4380 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5524 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z6719,Z1925,Z1925⟩,⟨Z3071,Z7274,Z3071,Z3071⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4652,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,Z5818,Z1118,Z1118⟩,⟨(R u43 Z2198 43),Z6856,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3491,(R Z7472 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z389 1),Z5045,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6104,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6944 u116 116),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3735,(R (R Z7760 u28 28) u104 104),Z3735,Z3735⟩⟩,⟨⟨Z657,Z5391,Z657,Z657⟩,⟨Z1754,Z6400,Z1754,Z1754⟩,⟨Z2731,(R Z7102 u104 104),Z2731,Z2731⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4415 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5566 u93 93),Z917,Z917⟩,⟨Z1977,Z6752,Z1977,Z1977⟩,⟨Z3317,Z7295,Z3317,Z3317⟩⟩,⟨⟨Z294,(R Z4695 u117 117),Z294,Z294⟩,⟨(R u7 Z1148 7),Z5860,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u12 Z2261 12),(R Z6875 u104 104),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3545,Z7571,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5218 u91 91) u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z6180,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2564,Z6981,Z2564,Z2564⟩,⟨Z3799,(R Z7815 u116 116),Z3799,Z3799⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1816 u107 107),Z6472,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u63 Z2827 63),(R Z7158 u104 104),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4490,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1010 84),Z5625,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2023 71),(R Z6783 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3353,Z7336,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z320 71),Z4944,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u20 20),Z5960,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2321 u61 61),Z6895,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3609,(R Z7621 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u12 Z548 12),Z5293,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z6248,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2626,Z7041,Z2626,Z2626⟩,⟨Z3854,(R Z7842 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5450 u91 91) u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1834,(R (R Z6552 u28 28) u104 104),Z1834,Z1834⟩,⟨Z2884,Z7194,Z2884,Z2884⟩,Z4295⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4544,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5695,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6816 u116 116),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3437,Z7437,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z337 7),(R Z4977 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),Z6032,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6917,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3670,(R Z7693 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z618,(R Z5333 u93 93),Z618,Z618⟩,⟨Z1706,Z6320,Z1706,Z1706⟩,⟨(R Z2664 u116 116),Z7064,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3882⟩,⟨⟨Z811,(R Z5497 u91 91),Z811,Z811⟩,⟨Z1876,Z6652,Z1876,Z1876⟩,⟨(R u121 Z2954 121),Z7234,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4328 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4394 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R Z5529 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6728,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3107,Z7280,Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4664,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5828 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R u43 Z2210 43) u59 59),Z6860,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3501,Z7483,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z405 1),Z5054,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1365 u28 28) u59 59),Z6120,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6957 u116 116),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3756,(R Z7765 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z680,Z5403,Z680,Z680⟩,⟨Z1761,(R Z6412 u28 28),Z1761,Z1761⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7123 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R Z5570 u93 93),Z943,Z943⟩,⟨(R u7 Z1987 7),Z6758,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3322,Z7300,Z3322,Z3322⟩⟩,⟨⟨Z298,Z4703,Z298,Z298⟩,⟨(R u71 Z1165 71),Z5874,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u106 Z2282 106),(R Z6881 u116 116),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3551,(R Z7589 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u106 Z485 106),(R Z5223 u93 93),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u31 Z1565 31),(R Z6193 u28 28),(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨(R Z2585 u54 54),(R Z6990 u116 116),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3805,Z7822,Z3805,Z3805⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5432 u91 91),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1821,Z6492,Z1821,Z1821⟩,⟨(R u63 Z2833 63),(R Z7166 u104 104),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4503,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5629,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2041,Z6789,Z2041,Z2041⟩,⟨Z3373,(R (R Z7357 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z325 71),(R Z4953 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1215 84),Z5976,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2339,(R Z6899 u116 116),Z2339,Z2339⟩,⟨Z3620,Z7631,Z3620,Z3620⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5313 u91 91) u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1663 1),Z6268,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u59 59),(R Z7048 u104 104),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3864,(R Z7851 u116 116),Z3864,Z3864⟩⟩,⟨⟨Z782,(R Z5459 u91 91),Z782,Z782⟩,⟨Z1838,(R (R Z6564 u28 28) u116 116),Z1838,Z1838⟩,⟨(R (R Z2899 u54 54) u64 64),Z7198,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4304⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4624,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,Z5700,Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z6823,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,Z7443,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z341 7),Z4997,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1270 121),Z6048,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6921,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3677,(R Z7742 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z625,Z5344,Z625,Z625⟩,⟨Z1735,Z6340,Z1735,Z1735⟩,⟨Z2669,(R Z7072 u28 28),Z2669,Z2669⟩,Z3966⟩,⟨⟨(R u1 Z821 1),(R (R Z5503 u91 91) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1893,Z6672,Z1893,Z1893⟩,⟨(R u121 Z2958 121),(R Z7251 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4344 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4405 u93 93) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z899,(R (R Z5538 u93 93) u117 117),Z899,Z899⟩,⟨Z1956,(R Z6738 u28 28),Z1956,Z1956⟩,⟨(R (R Z3121 u116 116) u122 122),Z7287,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z268,Z4675,Z268,Z268⟩,⟨(R u7 Z1132 7),Z5841,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,⟨Z3519,(R Z7491 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z422 65),Z5206,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1438 84),Z6140,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2518 57),(R Z6972 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,Z7800,Z3763,Z3763⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5415,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u43 Z1779 43),(R Z6432 u104 104),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u126 Z2812 126),(R Z7133 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4223⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4453 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),(R Z5578 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1995 7),(R Z6762 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3327,Z7309,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z306 7),(R Z4716 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1177 u95 95),Z5902,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2306,Z6886,Z2306,Z2306⟩,⟨Z3568,(R Z7593 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5231 u93 93) u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z6212,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6998 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3823,Z7827,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z736 71),(R Z5438 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1825,(R Z6516 u104 104),Z1825,Z1825⟩,⟨Z2848,Z7175,Z2848,Z2848⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4524,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,Z5644,Z1025,Z1025⟩,⟨Z2050,Z6795,Z2050,Z2050⟩,⟨Z3380,(R Z7375 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z329 71),(R Z4959 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1221 84),(R Z5992 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2346 u110 110),Z6903,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3641,(R (R Z7647 u28 28) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u12 Z564 12),(R Z5320 u91 91),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1692 65),Z6284,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z7053,Z2656,Z2656⟩,Z3874⟩,⟨⟨Z798,(R Z5482 u91 91),Z798,Z798⟩,⟨Z1859,(R Z6612 u104 104),Z1859,Z1859⟩,⟨(R (R Z2926 u116 116) u128 128),Z7204,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4315 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4632,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5736,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u106 Z2177 106),(R Z6840 u28 28),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3458,(R Z7449 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z361 71),Z5030,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6064 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2454,Z6926,Z2454,Z2454⟩,⟨Z3691,(R Z7747 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R Z646 u93 93),Z5350,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u106 Z1740 106),Z6356,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2677,(R Z7077 u104 104),Z2677,Z2677⟩,(R Z4068 u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5510 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,(R Z6688 u104 104),Z1899,Z1899⟩,⟨(R u121 Z2962 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4355 u91 91) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4364 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z5517 u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u117 117),Z6713,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7269,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4643,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,Z5745,Z1109,Z1109⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6845 u28 28),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3475,(R Z7466 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z368 71),Z5040,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6092,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6939,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3719,(R (R Z7754 u28 28) u104 104),Z3719,Z3719⟩⟩,⟨⟨Z652,Z5368,Z652,Z652⟩,⟨Z1750,(R Z6384 u104 104),Z1750,Z1750⟩,⟨(R Z2690 u20 20),(R Z7090 u104 104),(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4412 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R (R Z5562 u93 93) u117 117),Z907,Z907⟩,⟨(R (R Z1972 u104 104) u110 110),Z6745,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R Z7292 u116 116),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩⟩,⟨⟨Z291,Z4686,Z291,Z291⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5855,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6871,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3531,(R Z7520 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z431 65),(R Z5214 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6168,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z6978,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3783,(R Z7809 u104 104),Z3783,Z3783⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5424 u91 91) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1813 u107 107),Z6452,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2821 u117 117),Z7154,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4231⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4483,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),Z5591,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2019 71),(R Z6774 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3341,Z7332,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z317 7),Z4934,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),(R Z5934 u104 104),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6891 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3593,Z7614,Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5256,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1649,Z6236,Z1649,Z1649⟩,⟨Z2619,Z7037,Z2619,Z2619⟩,⟨Z3829,(R Z7834 u104 104),Z3829,Z3829⟩⟩,⟨⟨(R Z754 u95 95),(R Z5447 u91 91),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1830,(R Z6544 u28 28),Z1830,Z1830⟩,⟨(R Z2876 u127 127),Z7190,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4287⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4539 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z5691,Z1049,Z1049⟩,⟨Z2056,(R Z6808 u28 28),Z2056,Z2056⟩,⟨Z3388,Z7427,Z3388,Z3388⟩⟩,⟨⟨Z334,(R Z4968 u93 93),Z334,Z334⟩,⟨(R u84 Z1227 84),(R Z6024 u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z6912 u104 104),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3651,Z7675,Z3651,Z3651⟩⟩,⟨⟨Z606,(R Z5325 u91 91),Z606,Z606⟩,⟨(R u65 Z1701 65),Z6304,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2661 u116 116),Z7061,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3879⟩,⟨⟨(R Z807 u76 76),(R (R Z5490 u91 91) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6636 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2946 57),Z7227,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4390 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,(R Z5525 u93 93),Z859,Z859⟩,⟨Z1928,Z6720,Z1928,Z1928⟩,⟨(R (R Z3092 u59 59) u64 64),Z7275,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4655,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R Z5819 u117 117),Z1121,Z1121⟩,⟨(R u43 Z2202 43),Z6857,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3496,(R Z7480 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u1 Z392 1),Z5048,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u31 Z1352 31),Z6108,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6947,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3737,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3737,Z3737⟩⟩,⟨⟨Z663,Z5392,Z663,Z663⟩,⟨(R u106 Z1755 106),Z6404,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2735,Z7107,Z2735,Z2735⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4416 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R Z5567 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1981 7),(R Z6754 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3318,Z7296,Z3318,Z3318⟩⟩,⟨⟨Z295,(R Z4696 u117 117),Z295,Z295⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5864 u117 117),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u12 Z2262 12),(R (R Z6876 u104 104) u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3546,Z7575,Z3546,Z3546⟩⟩,⟨⟨(R u106 Z473 106),(R Z5219 u91 91),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z6184,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2576,(R Z6982 u28 28),Z2576,Z2576⟩,⟨Z3800,(R Z7818 u104 104),Z3800,Z3800⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5428 u91 91) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u107 107),(R Z6476 u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2828,(R Z7163 u104 104),Z2828,Z2828⟩,Z4243⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4491,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),Z5626,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2024 u104 104),Z6785,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3357,Z7337,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z321 71),Z4949,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1208 u20 20),Z5964,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2332,(R Z6896 u104 104),Z2332,Z2332⟩,⟨Z3610,Z7622,Z3610,Z3610⟩⟩,⟨⟨(R u12 Z550 12),Z5295,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1657 u95 95) u128 128),Z6252,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨Z2629,(R Z7043 u28 28),Z2629,Z2629⟩,⟨Z3859,(R (R Z7844 u104 104) u116 116),Z3859,Z3859⟩⟩,⟨⟨(R u12 Z771 12),(R Z5451 u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1835,(R Z6556 u28 28),Z1835,Z1835⟩,⟨Z2885,Z7195,Z2885,Z2885⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4546,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5696,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6817,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3441,(R Z7439 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z338 7),Z4979,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),Z6036,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2429,Z6918,Z2429,Z2429⟩,⟨Z3671,(R Z7724 u104 104),Z3671,Z3671⟩⟩,⟨⟨Z620,(R (R Z5336 u93 93) u117 117),Z620,Z620⟩,⟨Z1712,Z6324,Z1712,Z1712⟩,⟨Z2665,(R Z7066 u116 116),Z2665,Z2665⟩,Z3883⟩,⟨⟨(R u1 Z814 1),(R (R Z5499 u91 91) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z6656 u104 104),Z1879,Z1879⟩,⟨(R u121 Z2955 121),Z7235,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4340 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4396 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R Z5530 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1946 u46 46),(R Z6729 u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7283 u104 104),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z247,Z4666,Z247,Z247⟩,⟨(R Z1127 u94 94),Z5829,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R u43 Z2212 43) u59 59),(R Z6861 u116 116),(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3505,(R Z7484 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z415 65),Z5197,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1431 84),Z6124,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2507,(R Z6961 u28 28),Z2507,Z2507⟩,⟨Z3758,(R Z7767 u28 28),Z3758,Z3758⟩⟩,⟨⟨Z683,Z5405,Z683,Z683⟩,⟨Z1765,Z6420,Z1765,Z1765⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7129 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4205⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4440,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),(R (R Z5573 u93 93) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1990 7),(R Z6759 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3323,Z7301,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z302 7),(R Z4711 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),Z5878,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2285,Z6882,Z2285,Z2285⟩,⟨Z3563,(R Z7590 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u106 Z486 106),(R Z5224 u93 93),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z6196 u28 28),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2586 u54 54),(R Z6993 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3806,(R Z7823 u104 104),Z3806,Z3806⟩⟩,⟨⟨(R u7 Z723 7),(R Z5435 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,(R Z6496 u28 28),Z1822,Z1822⟩,⟨(R u63 Z2836 63),(R Z7168 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4504,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5634 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2042,Z6790,Z2042,Z2042⟩,⟨Z3375,(R Z7359 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z326 71),(R Z4954 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1217,Z5980,Z1217,Z1217⟩,⟨(R Z2342 u110 110),Z6900,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3632,Z7639,Z3632,Z3632⟩⟩,⟨⟨(R u12 Z557 12),(R Z5314 u91 91),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1666 1),Z6272,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z7049,Z2651,Z2651⟩,⟨Z3866,(R Z7852 u116 116),Z3866,Z3866⟩⟩,⟨⟨Z787,(R (R Z5460 u91 91) u117 117),Z787,Z787⟩,⟨Z1846,(R Z6568 u28 28),Z1846,Z1846⟩,⟨(R (R Z2900 u54 54) u64 64),Z7199,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4306⟩⟩,⟨⟨⟨Z141,Z4627,Z141,Z141⟩,⟨Z1082,(R Z5702 u117 117),Z1082,Z1082⟩,⟨(R u106 Z2164 106),Z6826,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3447,(R Z7445 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z342 7),Z5009,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z6052,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2451 u127 127),(R Z6922 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3679,(R (R Z7743 u28 28) u104 104),Z3679,Z3679⟩⟩,⟨⟨Z626,Z5346,Z626,Z626⟩,⟨(R Z1736 u42 42),(R Z6344 u116 116),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2671,Z7074,Z2671,Z2671⟩,Z4056⟩,⟨⟨(R u1 Z823 1),(R (R Z5504 u91 91) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z6676 u104 104),Z1894,Z1894⟩,⟨(R u121 Z2959 121),(R (R Z7252 u28 28) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4406 u93 93) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),(R Z5540 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1957,Z6741,Z1957,Z1957⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7288 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z269,(R Z4679 u117 117),Z269,Z269⟩,⟨(R u7 Z1135 7),(R Z5847 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2247 43),Z6866,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3521,Z7506,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5208 u91 91) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1443 u76 76) u91 91),Z6144,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u121 Z2535 121),Z6974,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3775,(R Z7801 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5418 u91 91) u93 93),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1788,Z6436,Z1788,Z1788⟩,⟨(R u126 Z2813 126),(R Z7134 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4456 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z998 84),(R Z5579 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1996 7),Z6767,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3328,Z7320,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z309 7),Z4723,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,Z5906,Z1182,Z1182⟩,⟨Z2308,Z6887,Z2308,Z2308⟩,⟨Z3569,(R Z7594 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R Z5233 u93 93),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z6216 u104 104),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7010,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3824,(R Z7828 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5439 u91 91) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1826,Z6524,Z1826,Z1826⟩,⟨(R (R Z2872 u117 117) u127 127),Z7176,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4267⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4531,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R Z5647 u117 117),Z1032,Z1032⟩,⟨Z2052,Z6799,Z2052,Z2052⟩,⟨Z3382,(R Z7381 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z330 71),(R Z4961 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,Z6004,Z1223,Z1223⟩,⟨Z2347,Z6905,Z2347,Z2347⟩,⟨Z3642,(R Z7651 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5321 u91 91),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z1694 65),(R Z6288 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,Z7054,Z2657,Z2657⟩,Z3875⟩,⟨⟨Z800,(R Z5483 u91 91),Z800,Z800⟩,⟨(R Z1866 u104 104),Z6616,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7212,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4316 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4635 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5738,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6841 u28 28),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3469,(R Z7450 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z362 71),Z5031,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1312 u28 28),Z6072,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2459,(R Z6930 u116 116),Z2459,Z2459⟩,⟨Z3692,(R (R Z7749 u28 28) u104 104),Z3692,Z3692⟩⟩,⟨⟨Z647,Z5352,Z647,Z647⟩,⟨Z1741,Z6360,Z1741,Z1741⟩,⟨Z2678,Z7078,Z2678,Z2678⟩,Z4072⟩,⟨⟨(R u65 Z843 65),(R Z5513 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,Z6692,Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z7256 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4356 u91 91) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4371 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z5518 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u117 117),Z6714,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3046 121),(R Z7270 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4644,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R Z5748 u117 117),Z1112,Z1112⟩,⟨(R u43 Z2194 43),(R (R Z6846 u28 28) u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3488,(R Z7469 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z386 u104 104),Z5042,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6096 u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6940,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3722,(R Z7758 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z653,Z5370,Z653,Z653⟩,⟨(R u106 Z1752 106),Z6392,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2691 u20 20),Z7095,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4113⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4413 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R Z5563 u93 93),Z908,Z908⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6746 u116 116),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u63 (R u31 Z3231 31) 63),Z7293,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z292,Z4687,Z292,Z292⟩,⟨(R u7 Z1145 7),(R Z5857 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6872 u116 116),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3533,(R (R Z7526 u28 28) u104 104),Z3533,Z3533⟩⟩,⟨⟨Z436,(R Z5215 u91 91),Z436,Z436⟩,⟨(R u31 Z1554 31),Z6172,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R Z2556 u117 117),Z6979,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3787,(R (R Z7810 u104 104) u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5425 u91 91) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1814,(R Z6456 u28 28),Z1814,Z1814⟩,⟨Z2825,Z7155,Z2825,Z2825⟩,Z4235⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4484,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1007 84),(R Z5594 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2021 71),Z6776,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3351,(R Z7333 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z318 71),Z4935,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u20 20),Z5942,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6893,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3594,Z7615,Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5261,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z6240,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2620,Z7038,Z2620,Z2620⟩,⟨Z3830,(R (R Z7835 u104 104) u116 116),Z3830,Z3830⟩⟩,⟨⟨Z758,(R Z5448 u91 91),Z758,Z758⟩,⟨Z1831,(R Z6548 u28 28),Z1831,Z1831⟩,⟨(R (R Z2877 u117 117) u127 127),Z7191,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4291⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4540 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),Z5693,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,Z6811,Z2083,Z2083⟩,⟨Z3390,Z7428,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z335 7),(R Z4971 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1228,Z6028,Z1228,Z1228⟩,⟨(R u63 Z2411 63),Z6914,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3661,(R Z7676 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z609,(R Z5327 u93 93),Z609,Z609⟩,⟨(R u65 Z1703 65),Z6308,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2662 u116 116),Z7062,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3880⟩,⟨⟨(R Z809 u76 76),(R Z5492 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1871,Z6644,Z1871,Z1871⟩,⟨(R u57 Z2947 57),(R Z7228 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4323 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4391 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R Z5526 u93 93),Z864,Z864⟩,⟨Z1931,Z6724,Z1931,Z1931⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z7276 u116 116),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4656,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),Z5820,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u43 Z2204 43),(R Z6858 u104 104),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3498,(R (R Z7481 u104 104) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z398 1),(R Z5051 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u31 Z1353 31),Z6112,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6953,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3738,(R (R Z7762 u28 28) u104 104),Z3738,Z3738⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5394,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u106 Z1756 106),Z6408,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2738,Z7112,Z2738,Z2738⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4422,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R (R Z5568 u93 93) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1984 7),Z6756,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3319,(R Z7297 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z296,Z4699,Z296,Z296⟩,⟨(R u71 Z1158 71),Z5866,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u106 Z2279 106),Z6878,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3547,Z7577,Z3547,Z3547⟩⟩,⟨⟨(R u106 Z476 106),(R Z5220 u91 91),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z6188,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R Z2581 u54 54),Z6986,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3801,Z7820,Z3801,Z3801⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z5429 u91 91) u93 93),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1818,Z6484,Z1818,Z1818⟩,⟨Z2829,(R Z7164 u104 104),Z2829,Z2829⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5627,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2031,Z6786,Z2031,Z2031⟩,⟨Z3359,(R Z7338 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z322 71),Z4950,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1209 84),Z5968,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2334,Z6897,Z2334,Z2334⟩,⟨Z3611,(R Z7624 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u12 Z551 12),Z5296,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6256 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2632,Z7046,Z2632,Z2632⟩,⟨Z3860,(R (R Z7846 u104 104) u116 116),Z3860,Z3860⟩⟩,⟨⟨Z774,(R Z5452 u91 91),Z774,Z774⟩,⟨Z1836,(R Z6557 u28 28),Z1836,Z1836⟩,⟨Z2888,Z7196,Z2888,Z2888⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4548,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z5698 u117 117),Z1076,Z1076⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6818,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3443,Z7441,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z339 7),Z4983,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),Z6040,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6919,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3674,(R Z7730 u116 116),Z3674,Z3674⟩⟩,⟨⟨Z621,(R Z5338 u93 93),Z621,Z621⟩,⟨Z1724,Z6328,Z1724,Z1724⟩,⟨Z2667,Z7069,Z2667,Z2667⟩,Z3884⟩,⟨⟨(R u1 Z817 1),(R Z5500 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,Z6664,Z1885,Z1885⟩,⟨(R u121 Z2956 121),(R Z7249 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4400 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),(R Z5534 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6731,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7284 u104 104),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z262,Z4667,Z262,Z262⟩,⟨(R Z1128 u94 94),(R Z5832 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R u43 Z2213 43) u59 59),Z6863,(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3506,(R Z7486 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z418 65),Z5202,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1433,Z6128,Z1433,Z1433⟩,⟨(R u57 Z2509 57),Z6965,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3759,(R (R Z7768 u28 28) u116 116),Z3759,Z3759⟩⟩,⟨⟨Z689,Z5406,Z689,Z689⟩,⟨Z1771,Z6424,Z1771,Z1771⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7130 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4451,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z950 84),(R Z5575 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1992 7),Z6760,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3325,(R Z7305 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z304 7),(R Z4712 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),Z5894,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6884,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3564,(R Z7591 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z487 u76 76),(R Z5227 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z6204,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2605,(R Z6995 u28 28),Z2605,Z2605⟩,⟨Z3808,(R Z7824 u104 104),Z3808,Z3808⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5436 u91 91),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1823,Z6508,Z1823,Z1823⟩,⟨Z2837,Z7171,Z2837,Z2837⟩,(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5639 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2044,(R Z6791 u116 116),Z2044,Z2044⟩,⟨Z3376,(R Z7361 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z327 71),(R Z4955 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1219 84),Z5984,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2344 u110 110),Z6901,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3633,(R Z7641 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u12 Z559 12),(R Z5315 u91 91),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u1 Z1672 1),(R Z6276 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,Z7050,Z2652,Z2652⟩,Z3868⟩,⟨⟨Z788,(R Z5462 u91 91),Z788,Z788⟩,⟨Z1848,Z6604,Z1848,Z1848⟩,⟨Z2908,(R Z7200 u116 116),Z2908,Z2908⟩,Z4307⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4628,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1088,(R Z5703 u117 117),Z1088,Z1088⟩,⟨(R u106 Z2166 106),Z6832,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3449,(R Z7446 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z343 7),Z5010,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1282 u91 91) u93 93),Z6056,(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6924,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3689,(R Z7745 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z629,Z5347,Z629,Z629⟩,⟨(R Z1738 u42 42),Z6348,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2672,Z7075,Z2672,Z2672⟩,Z4060⟩,⟨⟨(R u1 Z828 1),(R Z5506 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1895,(R Z6680 u104 104),Z1895,Z1895⟩,⟨(R u121 Z2960 121),(R Z7253 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4351 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4407 u93 93) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),(R Z5559 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1960,Z6742,Z1960,Z1960⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7289,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z270,(R Z4680 u117 117),Z270,Z270⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5848 u117 117),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u43 Z2248 43),(R Z6867 u116 116),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3524,Z7508,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z427 65),(R Z5209 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 Z1458 31),Z6148,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R u121 Z2541 121),Z6975,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3776,(R Z7803 u104 104),Z3776,Z3776⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5419 u91 91) u93 93),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1794,Z6440,Z1794,Z1794⟩,⟨(R u126 Z2815 126),(R (R Z7135 u28 28) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4225⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4457,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),(R (R Z5581 u93 93) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1997 7),(R Z6769 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3331,(R Z7322 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z310 7),Z4724,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1184,Z5910,Z1184,Z1184⟩,⟨Z2310,Z6888,Z2310,Z2310⟩,⟨Z3570,(R (R Z7595 u28 28) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5239,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R u31 Z1574 31),Z6224,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R Z2611 u122 122),Z7024,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3825,Z7829,Z3825,Z3825⟩⟩,⟨⟨(R u71 Z742 71),(R Z5441 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1827,(R Z6528 u116 116),Z1827,Z1827⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7178 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4271⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4532,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R Z5648 u117 117),Z1044,Z1044⟩,⟨Z2053,Z6803,Z2053,Z2053⟩,⟨Z3384,(R Z7383 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z331 71),(R Z4963 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1224,Z6008,Z1224,Z1224⟩,⟨Z2401,Z6906,Z2401,Z2401⟩,⟨Z3644,Z7661,Z3644,Z3644⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5322 u91 91),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u65 Z1695 65),Z6292,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z7056,Z2658,Z2658⟩,Z3876⟩,⟨⟨Z804,(R (R Z5484 u91 91) u117 117),Z804,Z804⟩,⟨(R (R Z1867 u104 104) u116 116),Z6620,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7217 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4318 u91 91)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4636 u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1103,Z5740,Z1103,Z1103⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6842 u28 28),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3470,(R (R Z7451 u28 28) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z363 71),Z5033,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6076,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2463,Z6934,Z2463,Z2463⟩,⟨Z3694,(R Z7751 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R Z649 u93 93),Z5357,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u106 Z1743 106),(R Z6364 u28 28),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2680,(R Z7080 u116 116),Z2680,Z2680⟩,Z4074⟩,⟨⟨(R u65 Z845 65),(R Z5514 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,(R Z6704 u116 116),Z1919,Z1919⟩,⟨(R (R u121 Z2964 121) u122 122),Z7265,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4359 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4372 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z5519 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,Z6717,Z1924,Z1924⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7273 u104 104),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4651,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z5750,Z1114,Z1114⟩,⟨(R u43 Z2196 43),(R Z6847 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3489,Z7471,Z3489,Z3489⟩⟩,⟨⟨Z387,Z5044,Z387,Z387⟩,⟨(R (R Z1339 u94 94) u122 122),Z6100,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2487,Z6943,Z2487,Z2487⟩,⟨Z3733,(R (R Z7759 u28 28) u104 104),Z3733,Z3733⟩⟩,⟨⟨Z654,Z5371,Z654,Z654⟩,⟨(R u106 Z1753 106),(R Z6396 u116 116),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2692 u20 20),(R Z7097 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4414 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z915,(R Z5564 u93 93),Z915,Z915⟩,⟨(R (R Z1976 u104 104) u110 110),Z6748,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7294,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z293,Z4688,Z293,Z293⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5858 u117 117),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u12 Z2260 12),(R Z6874 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3534,(R Z7568 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z440,(R Z5216 u91 91),Z440,Z440⟩,⟨(R u31 Z1556 31),Z6176,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2560,(R Z6980 u116 116),Z2560,Z2560⟩,⟨Z3793,(R Z7813 u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R (R Z5426 u91 91) u93 93),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R Z1815 u107 107),Z6468,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2826,(R Z7156 u116 116),Z2826,Z2826⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4486,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),Z5601,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2022 71),(R Z6777 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3352,Z7335,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z319 71),Z4940,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1206,Z5956,Z1206,Z1206⟩,⟨(R (R Z2320 u46 46) u61 61),Z6894,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3596,Z7617,Z3596,Z3596⟩⟩,⟨⟨(R u12 Z547 12),Z5292,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z6244,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2623,Z7039,Z2623,Z2623⟩,⟨Z3833,Z7841,Z3833,Z3833⟩⟩,⟨⟨(R u12 Z765 12),(R Z5449 u91 91),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1832,(R (R Z6549 u28 28) u104 104),Z1832,Z1832⟩,⟨Z2878,(R Z7192 u28 28),Z2878,Z2878⟩,Z4292⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4543,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5694 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6812,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3433,Z7431,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z336 7),(R Z4972 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1232,Z6029,Z1232,Z1232⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z6915 u116 116),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3663,(R (R Z7692 u28 28) u104 104),Z3663,Z3663⟩⟩,⟨⟨Z615,(R Z5332 u93 93),Z615,Z615⟩,⟨(R u65 Z1704 65),(R Z6312 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2663 u116 116),(R Z7063 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3881⟩,⟨⟨(R Z810 u76 76),(R (R Z5495 u91 91) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1874,(R Z6648 u116 116),Z1874,Z1874⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7232,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩,(R Z4324 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4392 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R Z5527 u93 93),Z882,Z882⟩,⟨Z1937,Z6725,Z1937,Z1937⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),Z7277,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u94 94),Z5821,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u43 Z2207 43),Z6859,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3500,(R Z7482 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z404 1),(R Z5052 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u31 Z1358 31),Z6116,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6955,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3739,(R Z7763 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z679,Z5395,Z679,Z679⟩,⟨(R u106 Z1758 106),(R Z6409 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7113 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4423,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z942 u20 20),(R Z5569 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1986 7),Z6757,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3321,Z7299,Z3321,Z3321⟩⟩,⟨⟨Z297,Z4700,Z297,Z297⟩,⟨(R u71 Z1161 71),(R Z5869 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2280 106),(R Z6879 u116 116),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3550,(R Z7578 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u106 Z484 106),(R Z5222 u93 93),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u31 Z1564 31),Z6192,(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2582 u54 54),Z6988,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3803,(R Z7821 u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z720 7),(R Z5431 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,(R Z6488 u116 116),Z1819,Z1819⟩,⟨(R u63 Z2830 63),(R (R Z7165 u104 104) u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4247⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4499 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5628 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2038,(R Z6788 u104 104),Z2038,Z2038⟩,⟨Z3372,(R Z7354 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4952 u91 91) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1213 84),Z5972,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2336,Z6898,Z2336,Z2336⟩,⟨Z3613,(R Z7630 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u12 Z553 12),Z5304,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1659,Z6264,Z1659,Z1659⟩,⟨(R Z2634 u59 59),Z7047,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3861,(R Z7849 u116 116),Z3861,Z3861⟩⟩,⟨⟨(R u12 Z777 12),(R Z5456 u91 91),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1837,(R Z6560 u28 28),Z1837,Z1837⟩,⟨Z2897,(R Z7197 u104 104),Z2897,Z2897⟩,Z4303⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4623,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z5699,Z1077,Z1077⟩,⟨(R u121 Z2126 121),Z6822,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,(R Z7442 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z340 7),(R Z4987 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1253 57),Z6044,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2449 u107 107),Z6920,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3675,(R Z7741 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z623,Z5340,Z623,Z623⟩,⟨(R Z1734 u42 42),(R Z6332 u104 104),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2668,Z7070,Z2668,Z2668⟩,Z3885⟩,⟨⟨(R u1 Z819 1),(R Z5501 u91 91),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1888,(R Z6668 u116 116),Z1888,Z1888⟩,⟨(R u121 Z2957 121),(R Z7250 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4404 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,(R Z5537 u93 93),Z895,Z895⟩,⟨(R (R Z1949 u46 46) u54 54),Z6732,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7285 u104 104) u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z267,Z4668,Z267,Z267⟩,⟨Z1129,(R Z5833 u117 117),Z1129,Z1129⟩,⟨(R (R u43 Z2214 43) u59 59),(R Z6864 u104 104),(R (R u43 Z2214 43) u59 59),(R (R u43 Z2214 43) u59 59)⟩,⟨Z3517,(R Z7488 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z421 65),Z5205,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1435 84),(R Z6132 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2512 57),Z6971,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3762,(R Z7798 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R Z700 u110 110),(R Z5413 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u43 Z1773 43),Z6428,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 Z2809 126),(R (R Z7132 u28 28) u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4207⟩⟩,⟨⟨⟨Z35,Z4452,Z35,Z35⟩,⟨(R Z969 u91 91),(R (R Z5577 u93 93) u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1993 7),Z6761,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3326,Z7308,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z305 7),(R Z4715 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),Z5898,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,⟨Z3566,(R (R Z7592 u28 28) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z493,(R Z5228 u93 93),Z493,Z493⟩,⟨(R u63 (R u31 Z1569 31) 63),Z6208,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z6996 u28 28) u104 104),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3809,(R (R Z7825 u104 104) u116 116),Z3809,Z3809⟩⟩,⟨⟨(R u71 Z733 71),(R Z5437 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1824,Z6512,Z1824,Z1824⟩,⟨(R u63 Z2839 63),Z7173,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4523,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5643 u117 117),Z1023,Z1023⟩,⟨Z2047,Z6794,Z2047,Z2047⟩,⟨Z3378,(R Z7372 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z328 71),(R Z4958 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1220 84),Z5988,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2345 u110 110),Z6902,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3635,(R Z7645 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u12 Z561 12),(R Z5319 u91 91),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1689 65),Z6281,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,(R Z7051 u116 116),Z2655,Z2655⟩,Z3873⟩,⟨⟨Z794,(R Z5481 u91 91),Z794,Z794⟩,⟨Z1853,Z6608,Z1853,Z1853⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7203,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,Z4308⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4631,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5705,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u106 Z2171 106),(R Z6837 u116 116),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3456,(R (R Z7448 u28 28) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z344 7),Z5029,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6060,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6925,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3690,(R (R Z7746 u28 28) u116 116),Z3690,Z3690⟩⟩,⟨⟨Z632,Z5349,Z632,Z632⟩,⟨Z1739,Z6352,Z1739,Z1739⟩,⟨Z2674,Z7076,Z2674,Z2674⟩,(R Z4064 u91 91)⟩,⟨⟨(R u1 Z830 1),(R Z5509 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1897,(R (R Z6684 u104 104) u116 116),Z1897,Z1897⟩,⟨(R u121 Z2961 121),(R Z7254 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4408 u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z904 84),(R Z5560 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1969,(R Z6743 u104 104),Z1969,Z1969⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7290 u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z271,Z4683,Z271,Z271⟩,⟨(R u7 Z1139 7),Z5850,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6868,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3527,(R Z7510 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z428 65),(R Z5210 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u31 Z1459 31),(R Z6152 u104 104),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u121 Z2542 121),Z6976,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3778,(R Z7806 u116 116),Z3778,Z3778⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5420 u91 91) u93 93),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1797,(R Z6444 u116 116),Z1797,Z1797⟩,⟨(R u126 Z2816 126),(R Z7147 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4462,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1001 84),(R (R Z5582 u93 93) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2016 71),Z6771,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3335,Z7325,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z314 7),Z4926,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1191,Z5926,Z1191,Z1191⟩,⟨Z2313,Z6889,Z2313,Z2313⟩,⟨Z3572,(R Z7596 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5243 u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1606,(R Z6228 u116 116),Z1606,Z1606⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7025 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3827,(R Z7830 u116 116),Z3827,Z3827⟩⟩,⟨⟨(R u71 Z746 71),(R Z5443 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1828,Z6532,Z1828,Z1828⟩,⟨(R Z2874 u117 117),Z7185,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4283⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4535,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,Z5661,Z1046,Z1046⟩,⟨Z2054,(R Z6804 u116 116),Z2054,Z2054⟩,⟨Z3385,(R (R Z7390 u104 104) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z332 71),(R Z4964 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1225 84),(R Z6012 u104 104),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 Z2402 43),(R Z6907 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3645,Z7672,Z3645,Z3645⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5323 u91 91) u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z1698 65),Z6296,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z7057,Z2659,Z2659⟩,Z3877⟩,⟨⟨(R Z805 u76 76),(R Z5485 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1868 u116 116),Z6628,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7220,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R Z4319 u91 91)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4639,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1105,Z5741,Z1105,Z1105⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R Z6843 u28 28) u104 104),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3471,Z7461,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z365 71),Z5034,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1322,Z6080,Z1322,Z1322⟩,⟨Z2472,(R Z6936 u28 28),Z2472,Z2472⟩,⟨Z3696,(R (R Z7752 u28 28) u116 116),Z3696,Z3696⟩⟩,⟨⟨(R Z650 u93 93),Z5358,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u106 Z1746 106),Z6376,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2683,Z7083,Z2683,Z2683⟩,Z4092⟩,⟨⟨(R u65 Z847 65),(R Z5515 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),Z6708,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7267 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4360 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33130 ok33130)
