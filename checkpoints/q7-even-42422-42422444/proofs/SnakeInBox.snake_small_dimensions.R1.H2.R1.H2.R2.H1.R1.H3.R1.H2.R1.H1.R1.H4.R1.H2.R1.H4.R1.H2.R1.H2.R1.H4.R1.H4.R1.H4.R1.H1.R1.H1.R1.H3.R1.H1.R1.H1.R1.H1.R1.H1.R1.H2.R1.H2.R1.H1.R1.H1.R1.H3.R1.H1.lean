import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s33390 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567328989228) (lf 7453340380972290916390) (lf 57349)) (node (lf 11611185315) (lf 136351522422836) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874309) (lf 137998105182220) (lf 57729796874309) (lf 57729796874309)) (node (lf 958547) (lf 999900281473581064) (lf 958547) (lf 958547))) (node (node (lf 106507) (lf 981896878281670732) (lf 12348883014) (lf 106507)) (node (lf 97318390292621) (lf 125356808634426) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 134700510019610) (lf 53331750395977) (lf 53331750395977)) (node (lf 3416479) (lf 738667311682322444) (lf 3416479) (lf 3416479))) (node (node (lf 11879456905) (lf 8855247889082935050268) (lf 130849266532432) (lf 11879456905)) (node (lf 12550840499) (lf 8855464088253328293964) (lf 12550840499) (lf 12550840499)) (node (lf 122610245001371) (lf 1130525564072607792) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408183) (lf 828755799856988180) (lf 3408183) (lf 3408183))) (node (node (lf 8043618172539944263818) (lf 123156845821996) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581121) (lf 16107044970) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 134704670769240) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457381) (lf 909809593470238742) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1138823) (lf 1116991671687872523) (lf 101166478835754) (lf 1138823)) (node (lf 1368103) (lf 1035940071326974006) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 1103486372243030036) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056419) (lf 972852292208869384) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017453136196747268) (lf 136348502523988) (lf 7969876249829001691198) (lf 81000834017453136196747268)) (node (lf 4228259887) (lf 123158187999296) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 1130525563267301412) (lf 14698569875) (lf 14698569875)) (node (lf 3162383) (lf 7453277316283856453644) (lf 3162383) (lf 3162383))) (node (node (lf 3556941843) (lf 85769021194268) (lf 3556941843) (lf 3556941843)) (node (lf 1098977826827436180) (lf 1080987063388209236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123160269275294) (lf 134705074077790) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506497) (lf 855765300040679444) (lf 3506497) (lf 3506497))) (node (node (lf 4228112411) (lf 1026919677798301748) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 1103472077786349576) (lf 5570617411) (lf 5570617411)) (node (lf 66527500738633) (lf 630578719320277000) (lf 66527500738633) (lf 66527500738633)) (node (lf 3285391) (lf 7453250302382673575962) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 9329000502) (lf 855785096081817648) (lf 1409392645)) (node (lf 11879620745) (lf 1080987063388209206) (lf 11879620745) (lf 11879620745)) (node (lf 981897982089117834) (lf 1130494776001740822) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147495) (lf 6051198665889813790732) (lf 8121147495) (lf 8121147495))) (node (node (lf 385035) (lf 1080989264223535204) (lf 8781623061066245931070) (lf 385035)) (node (lf 16040452263) (lf 1008916274136907848) (lf 16040452263) (lf 16040452263)) (node (lf 5973385289) (lf 1103500667102363686) (lf 5973385289) (lf 5973385289)) (node (lf 3375389) (lf 882782499758440460) (lf 3375389) (lf 3375389))) (node (node (lf 1237015) (lf 7527082324569524437036) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 16643981396) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504023779) (lf 134703328313412) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 6493992586751244533782) (lf 3490125) (lf 3490125))) (node (node (lf 15100797085) (lf 8265060178308352278580) (lf 15100797085) (lf 15100797085)) (node (lf 97926090784102505085681668) (lf 134699301863432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906480301) (lf 7453160220494521352200) (lf 15906480301) (lf 15906480301)) (node (lf 3187075) (lf 7969759141945038684196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 1116994971498381370) (lf 1071953475720249392) (lf 7231862348606289805445)) (node (lf 102815948431523) (lf 8486403096093294919738) (lf 102815948431523) (lf 102815948431523)) (node (lf 129756131000460) (lf 1130534358420930582) (lf 129756131000460) (lf 129756131000460)) (node (lf 1121531563521802424) (lf 6493929530858903093260) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695879) (lf 1117024658312331376) (lf 111056043720774) (lf 1695879)) (node (lf 12953460909) (lf 1117002666804592712) (lf 12953460909) (lf 12953460909)) (node (lf 8120967257) (lf 1130525563669954602) (lf 8120967257) (lf 8120967257)) (node (lf 3309867) (lf 6051225691885624573972) (lf 3309867) (lf 3309867))) (node (node (lf 50031738740763) (lf 105564659515436) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356211759) (lf 15033253984) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099004218327990436) (lf 138004682096710) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490135) (lf 909828289865531414) (lf 3490135) (lf 3490135))) (node (node (lf 11476967587) (lf 119858847760436) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878649892996) (lf 1130493675819008012) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1974385) (lf 6272640657369000624136) (lf 1974385) (lf 1974385)) (node (lf 981870490002604060) (lf 828755801064947750) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 548869) (lf 11543863340) (lf 882796791798988838) (lf 548869)) (node (lf 125906229436579) (lf 102261695397942) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259970569) (lf 1103464382010146836) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 7453340364479616499720) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 13691314252) (lf 118759604551760) (lf 1155211)) (node (lf 130303739125901) (lf 1080966172667363386) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553310987325458780586000) (lf 1103475378200330276) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3383707) (lf 6494019602851450667020) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 1026906483658768412) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 9150621000632472748108) (lf 12550824083) (lf 12550824083)) (node (lf 1126020317460381850) (lf 1130534360165761072) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440955) (lf 792714903646765076) (lf 3440955) (lf 3440955))) (node (node (lf 15944730714125) (lf 9150620983040286703660) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 138000118751274) (lf 175926223028272) (lf 175926223028272)) (node (lf 130857387704486) (lf 1130534363252768862) (lf 130857387704486) (lf 130857387704486)) (node (lf 3178857) (lf 8781650060673777647638) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1204363) (lf 12080021515) (lf 855777392386883626) (lf 1204363)) (node (lf 10847144912193109417990) (lf 119852807913526) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979607107) (lf 137998641971220) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 909801896888844296) (lf 1859763) (lf 1859763))) (node (node (lf 112710479093893) (lf 1035947767908483083) (lf 909831583300108350) (lf 112710479093893)) (node (lf 7449468971) (lf 126456722931776) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623764) (lf 1103478676869480486) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3293455) (lf 882806691430170636) (lf 3293455) (lf 3293455))) (node (node (lf 5704491029) (lf 981870487788011548) (lf 5704491029) (lf 5704491029)) (node (lf 34638307581975) (lf 125351439925332) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457315920) (lf 138004682702958) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227973) (lf 81369229738004) (lf 3227973) (lf 3227973))) (node (node (lf 6375858207) (lf 8412553066105004310580) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 1103475376321282056) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801067) (lf 5534689829625983565832) (lf 61030076801067) (lf 61030076801067)) (node (lf 3482023) (lf 999900282681540634) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 442379) (lf 101166881767472) (lf 4630683653)) (node (lf 101166882275492) (lf 1080989262411497526) (lf 101166882275492) (lf 101166882275492)) (node (lf 42336231399437) (lf 134702523662358) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 828743704692031500) (lf 7986798647) (lf 7986798647))) (node (node (lf 647215) (lf 15301959780) (lf 107757508804676) (lf 647215)) (node (lf 62126769446957) (lf 8265123239698251857992) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120967257) (lf 1103512761730449446) (lf 8120967257) (lf 8120967257)) (node (lf 3178789) (lf 909804097522712588) (lf 3178789) (lf 3178789))) (node (node (lf 86871553228934) (lf 9150395803058917769260) (lf 86871553228934) (lf 86871553228934)) (node (lf 1414164371814629418) (lf 8855473103149164445786) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007331) (lf 1130525565414785092) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 7969741119849947774998) (lf 3244369) (lf 3244369))) (node (node (lf 15101075613) (lf 112162266251316) (lf 15101075613) (lf 15101075613)) (node (lf 112713432342723) (lf 1103503963624030216) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129856897071) (lf 6272586614173472079880) (lf 62129856897071) (lf 62129856897071)) (node (lf 3416479) (lf 7969786163542802956324) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 105560230330379) (lf 972881985465417790) (lf 319495)) (node (lf 837764100167843978) (lf 8043699252721969889338) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6376005711) (lf 1130496975293464602) (lf 6376005711) (lf 6376005711)) (node (lf 3113076) (lf 675616915288408076) (lf 3113076) (lf 3113076))) (node (node (lf 7600842271574581133446) (lf 16643981319) (lf 122052099571782) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 136352864600136) (lf 132503030833297) (lf 132503030833297)) (node (lf 16644833497) (lf 134702523875376) (lf 16644833497) (lf 16644833497)) (node (lf 3178801) (lf 693635711844433940) (lf 3178801) (lf 3178801))) (node (node (lf 85232590957989897477251082) (lf 918828889097732140) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 8855473108646722584676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731273482279) (lf 134703731245130) (lf 57731273482279) (lf 57731273482279)) (node (lf 3473755) (lf 101165136936982) (lf 3473755) (lf 3473755))) (node (node (lf 12013854883) (lf 1026919678201331764) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1130496974353940492) (lf 1646665) (lf 1646665)) (node (lf 62129454063665) (lf 8191102041038283653128) (lf 62129454063665) (lf 62129454063665)) (node (lf 1116978478823964700) (lf 828759099599880230) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 548883) (lf 900818890849321012) (lf 8781559997477323096102) (lf 548883)) (node (lf 12148056197) (lf 12885426230) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745161) (lf 1103473178103300116) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056437) (lf 882780298453483528) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 123151745449995) (lf 999917876880851032) (lf 1155085)) (node (lf 792728653582860428) (lf 136351925076026) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461164236816) (lf 134702523777060) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3293449) (lf 765688907164893196) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 102265050841116) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703188) (lf 9150666036628746534988) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690034719) (lf 16443179078) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244351) (lf 101165002522644) (lf 3244351) (lf 3244351))) (node (node (lf 156132597465100) (lf 11543593004) (lf 156132597465100) (lf 156132597465100)) (node (lf 12953575609) (lf 138002266234954) (lf 12953575609) (lf 12953575609)) (node (lf 62129454243941) (lf 5460866824533992112136) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359083) (lf 6272640667264605274138) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597587) (lf 112159514787894) (lf 855777394668585002) (lf 1597587)) (node (lf 1035923583015338118) (lf 131948912214070) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 1103500665894404116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991349) (lf 999873890375827464) (lf 991349) (lf 991349))) (node (node (lf 7526974222789667537028) (lf 14630838362) (lf 104460584534078) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 9150666030031676768320) (lf 11879702699) (lf 11879702699)) (node (lf 6376071239) (lf 138001058676774) (lf 6376071239) (lf 6376071239)) (node (lf 3490073) (lf 972878683977744396) (lf 3490073) (lf 3490073))) (node (node (lf 99516339626131) (lf 125354795368476) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503578646) (lf 1080990361923141716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321433) (lf 138001460625470) (lf 15101321433) (lf 15101321433)) (node (lf 3227975) (lf 999880487445594132) (lf 3227975) (lf 3227975))) (node (node (lf 1826975) (lf 7527172400960118521908) (lf 1826975) (lf 1826975)) (node (lf 1613893) (lf 134702523547656) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 8191020976244990836744) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506547) (lf 882790196339834906) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074084997) (lf 102263910203450) (lf 855780693203468336) (lf 11074084997)) (node (lf 101166882259080) (lf 1080990361923141686) (lf 101166882259080) (lf 101166882259080)) (node (lf 1495237412451287052) (lf 134700241305622) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2039929) (lf 7453151215494289850380) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 15435874315) (lf 909834882237677636) (lf 1302673)) (node (lf 91882494649641645491191824) (lf 8486529204579442917448) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287332425) (lf 138001058709546) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162407) (lf 5682272796012252938260) (lf 3162407) (lf 3162407))) (node (node (lf 5972877333) (lf 981879282806997036) (lf 5972877333) (lf 5972877333)) (node (lf 105015911211163) (lf 1117012562409242714) (lf 105015911211163) (lf 105015911211163)) (node (lf 13134604255219359170628) (lf 16442327110) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391829) (lf 7453250300183650320406) (lf 3391829) (lf 3391829))) (node (node (lf 123158188507292) (lf 98963160727604) (lf 123158188507292) (lf 123158188507292)) (node (lf 112713432342661) (lf 1103512759717183496) (lf 112713432342661) (lf 112713432342661)) (node (lf 132507192058063) (lf 7453178234893030866952) (lf 132507192058063) (lf 132507192058063)) (node (lf 3539325) (lf 855774093852000292) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1368199) (lf 918844284475113544) (lf 107764488126532) (lf 1368199)) (node (lf 26941055131661) (lf 102261695610938) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1130507970409906202) (lf 7449731147) (lf 7449731147)) (node (lf 3162371) (lf 693631313126834188) (lf 3162371) (lf 3162371))) (node (node (lf 5435957261) (lf 6641602571436743295004) (lf 118754235842630) (lf 5435957261)) (node (lf 132504104607889) (lf 1117004865827668044) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 1103489672657010736) (lf 1794139) (lf 1794139)) (node (lf 3326257) (lf 738671708118220820) (lf 3326257) (lf 3326257))) (node (node (lf 120407194837147) (lf 1008900880974118956) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405487) (lf 15301689444) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029808365639) (lf 138003205521488) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375457) (lf 8191210135125922136086) (lf 3375457) (lf 3375457))) (node (node (lf 8338730055520019054755) (lf 8855473082258443518004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 138001058463756) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792259289136) (lf 765686708141637640) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 837764098019508268) (lf 909828290939273254) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 1138821) (lf 1026919680415924276) (lf 792726997603581994) (lf 1138821)) (node (lf 125906229502117) (lf 1035937872303685686) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490487432) (lf 1103478675661520916) (lf 13490487432) (lf 13490487432)) (node (lf 2056439) (lf 8191237149027105013768) (lf 2056439) (lf 2056439))) (node (node (lf 80999653353768227677749252) (lf 7114227723) (lf 1071978769453793374) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 112163071557696) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 745555) (lf 137999715713060) (lf 745555) (lf 745555)) (node (lf 3244301) (lf 765688909446594572) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 918820093004709916) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 119853881704532) (lf 99517816152213) (lf 99517816152213)) (node (lf 123160269373646) (lf 16443179088) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375425) (lf 1071957876316946452) (lf 3375425) (lf 3375425))) (node (node (lf 10537312397) (lf 918833285130797108) (lf 10537312397) (lf 10537312397)) (node (lf 1597507) (lf 1103463281693196296) (lf 1597507) (lf 1597507)) (node (lf 62129454243913) (lf 6272523563778688778248) (lf 62129454243913) (lf 62129454243913)) (node (lf 3506539) (lf 828755800259641370) (lf 3506539) (lf 3506539)))) (node (node (node (lf 872488965) (lf 119856096297014) (lf 1071950177185087530) (lf 872488965)) (node (lf 12416589991) (lf 1035947767908483126) (lf 12416589991) (lf 12416589991)) (node (lf 8043708269824413548682) (lf 1103512760522489876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 999873891047030792) (lf 2040053) (lf 2040053))) (node (node (lf 139275) (lf 15033491552) (lf 999903577189777470) (lf 139275)) (node (lf 11745452199) (lf 918844282260521032) (lf 11745452199) (lf 11745452199)) (node (lf 6375923735) (lf 137999849930790) (lf 6375923735) (lf 6375923735)) (node (lf 3244315) (lf 8191210129628363997196) (lf 3244315) (lf 3244315))) (node (node (lf 98966516703378) (lf 10469851164) (lf 98966516703378) (lf 98966516703378)) (node (lf 16711622837) (lf 136347495776340) (lf 16711622837) (lf 16711622837)) (node (lf 7181475939) (lf 138001460822078) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 6272586621870053474326) (lf 3244363) (lf 3244363))) (node (node (lf 12819095703) (lf 900818888634728500) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 134699301781512) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177933) (lf 828744803935240200) (lf 16175177933) (lf 16175177933)) (node (lf 3449251) (lf 828755800930730020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 1026922978950807610) (lf 972874282441506864) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 16107044918) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 1103500666028621846) (lf 130305886822541) (lf 130305886822541)) (node (lf 1693419988130267224) (lf 666609717644263436) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433739) (lf 136348770959466) (lf 107759119499332) (lf 1433739)) (node (lf 132503030849709) (lf 125357748158536) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973385289) (lf 138000118366250) (lf 5973385289) (lf 5973385289)) (node (lf 3326247) (lf 7010438369321756573716) (lf 3326247) (lf 3326247))) (node (node (lf 153937533632520) (lf 837764094328520748) (lf 153937533632520) (lf 153937533632520)) (node (lf 1126002723126591642) (lf 125359358771296) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 125909316706469) (lf 138003608223814) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539285) (lf 7969786155846221561878) (lf 3539285) (lf 3539285))) (node (node (lf 2617548835) (lf 8265123228703135580212) (lf 2617548835) (lf 2617548835)) (node (lf 918844288368394372) (lf 1103464381473275916) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080995317645164718) (lf 6272631650169745866760) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 810733704162213916) (lf 882795693897973796) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 13490004101) (lf 1026930672914726923) (lf 107764488405060) (lf 13490004101)) (node (lf 1351106279510458380) (lf 981886980462428218) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 137999044706330) (lf 14966972619) (lf 14966972619)) (node (lf 3252619) (lf 7010501415318493364236) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 94568469331996) (lf 1071967769371410506) (lf 9731940489)) (node (lf 3959857203) (lf 119860458373196) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 1130514568956166192) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473717) (lf 7010510426915794632724) (lf 3473717) (lf 3473717))) (node (node (lf 120409073901723) (lf 1116987273641623596) (lf 120409073901723) (lf 120409073901723)) (node (lf 105565935583390) (lf 1080990361923174502) (lf 105565935583390) (lf 105565935583390)) (node (lf 65428391780391) (lf 134706147213392) (lf 65428391780391) (lf 65428391780391)) (node (lf 3514795) (lf 882787995705966614) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 1116991671688314932) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745223) (lf 134699570216972) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507124990128) (lf 855785093397463048) (lf 132507124990128) (lf 132507124990128)) (node (lf 981879286095626284) (lf 101166210678822) (lf 981879286095626284) (lf 981879286095626284)))))) (node (node (node (node (node (lf 90117) (lf 1080958476085461003) (lf 8191210143922015158310) (lf 90117)) (node (lf 12148056227) (lf 918836583665713206) (lf 12148056227) (lf 12148056227)) (node (lf 44535120437257) (lf 1130525561656688652) (lf 44535120437257) (lf 44535120437257)) (node (lf 974931) (lf 101164197412872) (lf 974931) (lf 974931))) (node (node (lf 221195) (lf 112157300195339) (lf 130854232637510) (lf 221195)) (node (lf 130304007577771) (lf 1035930175990972474) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843418185) (lf 137999044902938) (lf 62127843418185) (lf 62127843418185)) (node (lf 3449251) (lf 828753600296828940) (lf 3449251) (lf 3449251))) (node (node (lf 1450129) (lf 9150395794262824747036) (lf 999917871512141912) (lf 1450129)) (node (lf 12148170915) (lf 9150611993433217990732) (lf 12148170915) (lf 12148170915)) (node (lf 1126021967331868874) (lf 134701986414640) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3424567) (lf 7010528441314304147476) (lf 3424567) (lf 3424567))) (node (node (lf 8043618171440365453450) (lf 1026915280154820652) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926223028272) (lf 16643981418) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941351) (lf 1103512765085892696) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506533) (lf 999881586957221910) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1204359) (lf 1116991672963498036) (lf 972878685991010346) (lf 1204359)) (node (lf 56628540203047) (lf 112157300195382) (lf 56628540203047) (lf 56628540203047)) (node (lf 50032947060803) (lf 1130507970007253012) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056403) (lf 999873890375745544) (lf 2056403) (lf 2056403))) (node (node (lf 112710479126669) (lf 136348770959444) (lf 8191237178713918963774) (lf 112710479126669)) (node (lf 7449485359) (lf 1026926275271098432) (lf 7449485359) (lf 7449485359)) (node (lf 119860928987282) (lf 134701181108260) (lf 119860928987282) (lf 119860928987282)) (node (lf 3211535) (lf 7969786150348663422988) (lf 3211535) (lf 3211535))) (node (node (lf 29139004465171) (lf 1080949679992766492) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098979476296204436) (lf 1117015860944044116) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610177917086) (lf 138003608961118) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522881) (lf 882786895523250196) (lf 3522881) (lf 3522881))) (node (node (lf 6375596059) (lf 98963160481844) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 1130493675550572552) (lf 6644359235) (lf 6644359235)) (node (lf 66528037642313) (lf 7453115184498247565320) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309935) (lf 765696604417376282) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483134469) (lf 136348502523958) (lf 101166881488944) (lf 2483134469)) (node (lf 12416491657) (lf 1117015860944044086) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 1130496975025029142) (lf 1679437) (lf 1679437)) (node (lf 991351) (lf 6124985642184786214924) (lf 991351) (lf 991351))) (node (node (lf 647179) (lf 1117018061242564708) (lf 999903577860980798) (lf 647179)) (node (lf 16040583343) (lf 109958277005384) (lf 16040583343) (lf 16040583343)) (node (lf 8120901717) (lf 1130525563401519142) (lf 8120901717) (lf 8120901717)) (node (lf 3440925) (lf 909804095509413900) (lf 3440925) (lf 3440925))) (node (node (lf 253975) (lf 810742496564248620) (lf 253975) (lf 253975)) (node (lf 34638576115739) (lf 9150593986731289870426) (lf 34638576115739) (lf 34638576115739)) (node (lf 15369789635) (lf 138001863196740) (lf 15369789635) (lf 15369789635)) (node (lf 3539277) (lf 828752501456273430) (lf 3539277) (lf 3539277))) (node (node (lf 15101075615) (lf 8412634130898297126964) (lf 15101075615) (lf 15101075615)) (node (lf 97926681079912863791333380) (lf 137997836746760) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080994217999302828) (lf 675614716265152520) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3219847) (lf 765702103586127908) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 12483354682) (lf 882809992917844030) (lf 1105927)) (node (lf 6862972516324592599178) (lf 9150485882748046737466) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 1130493676758532122) (lf 1695823) (lf 1695823)) (node (lf 136905573990584) (lf 828744804203675660) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1433759) (lf 16107044871) (lf 111057654333510) (lf 1433759)) (node (lf 11879686289) (lf 13422641224) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930377) (lf 134701583761450) (lf 136904298930377) (lf 136904298930377)) (node (lf 3457325) (lf 6272586620770541846548) (lf 3457325) (lf 3457325))) (node (node (lf 50031738707987) (lf 900814490588217388) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356211743) (lf 9150666047623862812768) (lf 35738356211743) (lf 35738356211743)) (node (lf 9003074083391570215076) (lf 134703731048522) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359067) (lf 101165136740374) (lf 3359067) (lf 3359067))) (node (node (lf 12013838499) (lf 9150593965840568942644) (lf 12013838499) (lf 12013838499)) (node (lf 6912811079) (lf 1103473177566429196) (lf 6912811079) (lf 6912811079)) (node (lf 62129856913489) (lf 828753600028393480) (lf 62129856913489) (lf 62129856913489)) (node (lf 85769020735499) (lf 7010528451209908797478) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 286731) (lf 98965375074356) (lf 882796793409601574) (lf 286731)) (node (lf 12148121765) (lf 12482723894) (lf 12148121765) (lf 12148121765)) (node (lf 57730333810761) (lf 1130485979774369812) (lf 57730333810761) (lf 57730333810761)) (node (lf 679987) (lf 855758701360300040) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 13690830859) (lf 122058139484240) (lf 1269899)) (node (lf 97318390243469) (lf 12483117114) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 1130496975964553252) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178761) (lf 828755799320117260) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 1080949679992520732) (lf 10134659219) (lf 10134659219)) (node (lf 837768498751226002) (lf 126457528238156) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9224371956382669815962) (lf 134702926594110) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473723) (lf 855785094202769428) (lf 3473723) (lf 3473723))) (node (node (lf 156132597514260) (lf 126455380754476) (lf 156132597514260) (lf 156132597514260)) (node (lf 175926223028272) (lf 16845832309) (lf 175926223028272) (lf 175926223028272)) (node (lf 135255434215590) (lf 130849736343656) (lf 135255434215590) (lf 135255434215590)) (node (lf 3211625) (lf 1071939182069088278) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1335435) (lf 12080734260) (lf 7453340383171314171946) (lf 1335435)) (node (lf 11745419427) (lf 123151745450038) (lf 11745419427) (lf 11745419427)) (node (lf 99739700883462732043010058) (lf 1130514567077117972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 8191264170624869285896) (lf 1728691) (lf 1728691))) (node (node (lf 112711552835717) (lf 119856096428122) (lf 104458973921342) (lf 112711552835717)) (node (lf 4228243495) (lf 1080969471202246720) (lf 4228243495) (lf 4228243495)) (node (lf 102762974708232082422267924) (lf 1130500274633703462) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3326223) (lf 101164465569804) (lf 3326223) (lf 3326223))) (node (node (lf 3556941829) (lf 1008892085552283676) (lf 3556941829) (lf 3556941829)) (node (lf 65425170161703) (lf 1080989262411497556) (lf 65425170161703) (lf 65425170161703)) (node (lf 193520556818520) (lf 1130511271360757822) (lf 193520556818520) (lf 193520556818520)) (node (lf 3342661) (lf 81370840350740) (lf 3342661) (lf 3342661))) (node (node (lf 1302683) (lf 837768493851426868) (lf 1302683) (lf 1302683)) (node (lf 14161633475) (lf 1130496974085505032) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 828743704423596040) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 855768596293861402) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630814725) (lf 1138742) (lf 1071957878195994672) (lf 4630814725)) (node (lf 96768164659336) (lf 1117018059967332406) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 138001058545686) (lf 44535388872717) (lf 44535388872717)) (node (lf 974903) (lf 7010429357724455305228) (lf 974903) (lf 974903))) (node (node (lf 81605370723245044590002182) (lf 126453166194790) (lf 972885277557702724) (lf 81605370723245044590002182)) (node (lf 62126769446929) (lf 119860189937736) (lf 62126769446929) (lf 62126769446929)) (node (lf 794713) (lf 1130534359494672422) (lf 794713) (lf 794713)) (node (lf 3195173) (lf 8781559983183671934988) (lf 3195173) (lf 3195173))) (node (node (lf 86871553228934) (lf 98967589650476) (lf 86871553228934) (lf 86871553228934)) (node (lf 1414164371814629402) (lf 9150621008329054142554) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1035953273856082082) (lf 134703328591940) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293521) (lf 8191102048734865047574) (lf 3293521) (lf 3293521))) (node (node (lf 15101075601) (lf 981883680853753908) (lf 15101075601) (lf 15101075601)) (node (lf 125907571876035) (lf 1130525561388253192) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076833839) (lf 7010456377123196321800) (lf 61030076833839) (lf 61030076833839)) (node (lf 3441021) (lf 792723701350400036) (lf 3441021) (lf 3441021)))) (node (node (node (lf 581639) (lf 1116998270033264704) (lf 999903583229689918) (lf 581639)) (node (lf 837765199679471754) (lf 9150503897146556252218) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449747535) (lf 1130500273828397082) (lf 7449747535) (lf 7449747535)) (node (lf 2056429) (lf 6051225687487578062860) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 16644104312) (lf 6979977286) (lf 1187857)) (node (lf 12953460881) (lf 981896874993287244) (lf 12953460881) (lf 12953460881)) (node (lf 16644776136) (lf 138001058758704) (lf 16644776136) (lf 16644776136)) (node (lf 3211569) (lf 6272631656766815633428) (lf 3211569) (lf 3211569))) (node (node (lf 85232590957989897410068490) (lf 9150503889449974857772) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 9150621013826612281444) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 61029942616135) (lf 138002266128458) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490139) (lf 1071957876451164182) (lf 3490139) (lf 3490139))) (node (node (lf 15235080355) (lf 8855464075059188760628) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 1103478675124649996) (lf 44535120453701) (lf 44535120453701)) (node (lf 1657386792662138960) (lf 8781397851398063046664) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 810742500255236140) (lf 855785095410728998) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 548899) (lf 918833289358835764) (lf 1071947978162110502) (lf 548899)) (node (lf 15369412773) (lf 109956800512054) (lf 15369412773) (lf 15369412773)) (node (lf 119310502109321) (lf 1130494775867523092) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007267) (lf 7453367386077380771848) (lf 2007267) (lf 2007267))) (node (node (lf 42333143965709) (lf 123154631229524) (lf 118759604682840) (lf 42333143965709)) (node (lf 1062946280693907620) (lf 109964048269376) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 138001058660388) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 7453250294686092181516) (lf 3326217) (lf 3326217))) (node (node (lf 10403111059) (lf 105563585773596) (lf 10403111059) (lf 10403111059)) (node (lf 11363716796102272647188) (lf 131955086458956) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6376087631) (lf 16845832262) (lf 6376087631) (lf 6376087631)) (node (lf 3277119) (lf 972878684514615316) (lf 3277119) (lf 3277119))) (node (node (lf 10537361557) (lf 9150666019036560490540) (lf 10537361557) (lf 10537361557)) (node (lf 12953575601) (lf 138003608412254) (lf 12953575601) (lf 12953575601)) (node (lf 66527500755045) (lf 5534653800828964536328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391851) (lf 828753601236353050) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597603) (lf 9060384822) (lf 8781505956480817807402) (lf 1597603)) (node (lf 11879637157) (lf 136347495596086) (lf 11879637157) (lf 11879637157)) (node (lf 113813212455107) (lf 1130525562193559572) (lf 113813212455107) (lf 113813212455107)) (node (lf 958565) (lf 74773770665992) (lf 958565) (lf 958565))) (node (node (lf 7527046280383705464964) (lf 14630871130) (lf 7969903271426765963326) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 131954281152576) (lf 11879702695) (lf 11879702695)) (node (lf 5973270551) (lf 1103486373450989606) (lf 5973270551) (lf 5973270551)) (node (lf 3522841) (lf 101164465848332) (lf 3522841) (lf 3522841))) (node (node (lf 99516339626117) (lf 1035913683316555804) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512780695877238806) (lf 1117019159478976596) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101313240) (lf 1130522266477199422) (lf 15101313240) (lf 15101313240)) (node (lf 3293511) (lf 81370840432660) (lf 3293511) (lf 3293511))) (node (node (lf 10671579287) (lf 900818887158333492) (lf 10671579287) (lf 10671579287)) (node (lf 55530505150531) (lf 138001058430984) (lf 55530505150531) (lf 55530505150531)) (node (lf 1630363545428901930) (lf 666607518621007880) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3252619) (lf 84669375315994) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 981886982677020730) (lf 8781505959779352690736) (lf 13221568645)) (node (lf 1400875) (lf 15435874358) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 137998776188950) (lf 130305886871749) (lf 130305886871749)) (node (lf 13872496543863466164312) (lf 666609716033650700) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433745) (lf 15436177510) (lf 909834883848290372) (lf 1433745)) (node (lf 11216124835161333678096) (lf 1026930673317609544) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769429) (lf 855777395541000234) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211559) (lf 6124994653782087483412) (lf 3211559) (lf 3211559))) (node (node (lf 5972877321) (lf 1008900880973873196) (lf 5972877321) (lf 5972877321)) (node (lf 1126004372998078634) (lf 14630600794) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13134604255219359170596) (lf 16844980294) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3424597) (lf 7969759134248457289750) (lf 3424597) (lf 3424597))) (node (node (lf 123158188507280) (lf 1080962874132299828) (lf 123158188507280) (lf 123158188507280)) (node (lf 125907571875973) (lf 1130534357481406472) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507192058031) (lf 693629114774667272) (lf 132507192058031) (lf 132507192058031)) (node (lf 3383707) (lf 855774096133701668) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 109960223162440) (lf 909834889216999492) (lf 1122313)) (node (lf 24741897609229) (lf 1116994970223018042) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1130511268944838682) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 774704903452196892) (lf 1071978764487606342) (lf 3288473609)) (node (lf 8855301943827497320592) (lf 13690896460) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232909905995) (lf 134701986136112) (lf 52232909905995) (lf 52232909905995)) (node (lf 3375413) (lf 8191093040436098662420) (lf 3375413) (lf 3375413))) (node (node (lf 102814874558611) (lf 1026915279752036396) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405471) (lf 9150666049822886068324) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029808365607) (lf 138003608223824) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408225) (lf 855766399552307222) (lf 3408225) (lf 3408225))) (node (node (lf 1351717) (lf 9150620987438333214772) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 1103486371706159116) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192107185) (lf 7453250292487068925960) (lf 132507192107185) (lf 132507192107185)) (node (lf 900814488306286603) (lf 101166210482214) (lf 900814488306286603) (lf 900814488306286603))))) (node (node (node (node (lf 1204357) (lf 98965375500340) (lf 7969786166841337839658) (lf 1204357)) (node (lf 125905692565637) (lf 109958276907062) (lf 125905692565637) (lf 125905692565637)) (node (lf 118760746287240) (lf 1130500273425743892) (lf 118760746287240) (lf 118760746287240)) (node (lf 2023651) (lf 882780300735184904) (lf 2023651) (lf 2023651))) (node (node (lf 81000833945388945089052676) (lf 9329000532) (lf 130854232637544) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1026926274868314176) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 1130514568150859812) (lf 6107586627) (lf 6107586627)) (node (lf 3260685) (lf 8781415867995595816972) (lf 3260685) (lf 3260685))) (node (node (lf 14161240211) (lf 9150503880653881835548) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 1117012562409111636) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008928926708908190) (lf 16845832272) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408193) (lf 7231979442191768993812) (lf 3408193) (lf 3408193))) (node (node (lf 86321998758028) (lf 98961684086836) (lf 86321998758028) (lf 86321998758028)) (node (lf 4765294659) (lf 1130484879457419272) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 6493884492663606050824) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539307) (lf 7010528444612839030810) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1409359877) (lf 123154631229494) (lf 909820588586516522) (lf 1409359877)) (node (lf 11879637129) (lf 1080983764853276726) (lf 11879637129) (lf 11879637129)) (node (lf 927853687049044106) (lf 1130534358286712852) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 1071931485487693832) (lf 2007269) (lf 2007269))) (node (node (lf 253969) (lf 15033524320) (lf 104460584615998) (lf 253969)) (node (lf 12819226795) (lf 9150503904843137646664) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856315781142) (lf 1130514568285077542) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3277083) (lf 855760901994168332) (lf 3277083) (lf 3277083))) (node (node (lf 98966046916740) (lf 9150666010240467468316) (lf 98966046916740) (lf 98966046916740)) (node (lf 16711688377) (lf 868436) (lf 16711688377) (lf 16711688377)) (node (lf 6778806339) (lf 1071961172771455038) (lf 6778806339) (lf 6778806339)) (node (lf 3342667) (lf 7010456384819777716246) (lf 3342667) (lf 3342667))) (node (node (lf 14966579351) (lf 9150485879449511854132) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 137997836664840) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177901) (lf 7010438362724686807048) (lf 16175177901) (lf 16175177901)) (node (lf 3473785) (lf 7010528450110397169700) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11074183301) (lf 102263910383674) (lf 8191327243009885143088) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 16643981366) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129756131049668) (lf 1130525562327777302) (lf 129756131049668) (lf 129756131049668)) (node (lf 136905775325369) (lf 8781316788803793485836) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695883) (lf 1106026) (lf 972885278631592004) (lf 1695883)) (node (lf 12953460911) (lf 8855473093253559795784) (lf 12953460911) (lf 12953460911)) (node (lf 8120901717) (lf 1130514568553513002) (lf 8120901717) (lf 8120901717)) (node (lf 3162411) (lf 675621312663830548) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 8043618180232095678508) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1035951066711900256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307497435301) (lf 16442523718) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359063) (lf 855785094336987158) (lf 3359063) (lf 3359063))) (node (node (lf 2885984291) (lf 8412697181293080428596) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 1130485979237498892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131957436039342) (lf 6493992579054663139336) (lf 131957436039342) (lf 131957436039342)) (node (lf 85771235541020) (lf 90166933372964) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 13490069641) (lf 1117002667811340360) (lf 12348686406) (lf 13490069641)) (node (lf 1351104630041640972) (lf 119859250413626) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 1130522264061280282) (lf 16040714443) (lf 16040714443)) (node (lf 3260675) (lf 738667309400621068) (lf 3260675) (lf 3260675))) (node (node (lf 1187981) (lf 7527082315773431414812) (lf 118754235842640) (lf 1187981)) (node (lf 3557187603) (lf 123158993305676) (lf 3557187603) (lf 3557187603)) (node (lf 1558297154224275530) (lf 134701986218032) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3506485) (lf 747678907372978196) (lf 3506485) (lf 3506485))) (node (node (lf 120409073868947) (lf 11543412780) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 9150666050922397696102) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808136231) (lf 138004682096720) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 882787997316579350) (lf 3375461) (lf 3375461))) (node (node (lf 10773132750418740527108) (lf 12080463924) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964745) (lf 137998105100300) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175186096) (lf 101164197134344) (lf 16175186096) (lf 16175186096)) (node (lf 1026915279751708683) (lf 1071957877524906022) (lf 1026915279751708683) (lf 1026915279751708683)))))) (node (node (node (node (node (lf 155653) (lf 1116987274916986924) (lf 855775195645329446) (lf 155653)) (node (lf 15369281699) (lf 981886979388424246) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745221) (lf 134699570495500) (lf 57730333745221) (lf 57730333745221)) (node (lf 974899) (lf 7231979435594699227144) (lf 974899) (lf 974899))) (node (node (lf 352267) (lf 1080976070084001868) (lf 111063023091786) (lf 352267)) (node (lf 95119232770189) (lf 8855473085556978401338) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 1130534358689366042) (lf 62128917192781) (lf 62128917192781)) (node (lf 3482023) (lf 7010510422517748121612) (lf 3482023) (lf 3482023))) (node (node (lf 1204243) (lf 98966515908636) (lf 8781650096957661364312) (lf 1204243)) (node (lf 12148170899) (lf 125358016593996) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967331868826) (lf 138000521297968) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3359035) (lf 765693305882492948) (lf 3359035) (lf 3359035))) (node (node (lf 8043618172539877081226) (lf 9150611975841031946284) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028272) (lf 136355548954736) (lf 175926223028272) (lf 175926223028272)) (node (lf 135255904018658) (lf 134705073422430) (lf 135255904018658) (lf 135255904018658)) (node (lf 3539301) (lf 972859989864153110) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335431) (lf 12080021511) (lf 101166479114282) (lf 1335431)) (node (lf 10846928735012479320070) (lf 1117004865827602486) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979623499) (lf 1103489670777962516) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 74773770584072) (lf 2056371) (lf 2056371))) (node (node (lf 112711552868493) (lf 1106004) (lf 882809987549134910) (lf 112711552868493)) (node (lf 3154468903) (lf 125357211287616) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 1130534359360454692) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244303) (lf 792710507210866700) (lf 3244303) (lf 3244303))) (node (node (lf 46732801122323) (lf 1116978477548601372) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307680295) (lf 15033172052) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843297) (lf 16443179112) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 7453367392674450538516) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 1080962874132054068) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 1103473177297993736) (lf 13624713411) (lf 13624713411)) (node (lf 13282196222757368004680) (lf 630578719991365640) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408241) (lf 101165405175834) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630618117) (lf 136348770959414) (lf 101166881570864) (lf 4630618117)) (node (lf 12416589961) (lf 15033172022) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921925) (lf 1103478675795738646) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447))) (node (node (lf 385055) (lf 15301927012) (lf 8781650082664010203198) (lf 385055)) (node (lf 8781505959783715651750) (lf 1117002666804412488) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 729173) (lf 134701315325990) (lf 729173) (lf 729173)) (node (lf 3490077) (lf 76971183226892) (lf 3490077) (lf 3490077))) (node (node (lf 450583) (lf 8412526040109193527340) (lf 450583) (lf 450583)) (node (lf 34638576050203) (lf 123159932829786) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 138001863278660) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 828753600967917590) (lf 3178833) (lf 3178833))) (node (node (lf 12953297041) (lf 918833287144243252) (lf 12953297041) (lf 12953297041)) (node (lf 97926681115941660810297348) (lf 1103500665089097736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 8191029983444245594120) (lf 1957999) (lf 1957999)) (node (lf 3375485) (lf 7010555471708161441828) (lf 3375485) (lf 3375485)))) (node (node (node (lf 73735) (lf 12483387450) (lf 104465953243198) (lf 73735)) (node (lf 783720904639398026) (lf 109963645616186) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 1130494776270176282) (lf 5436465227) (lf 5436465227)) (node (lf 2056411) (lf 7231799293808627335180) (lf 2056411) (lf 2056411))) (node (node (lf 1695903) (lf 16107233392) (lf 1071967769371164742) (lf 1695903)) (node (lf 16174686381) (lf 9150666034429723279432) (lf 16174686381) (lf 16174686381)) (node (lf 136354476007624) (lf 138000118644778) (lf 136354476007624) (lf 136354476007624)) (node (lf 3506477) (lf 6493947549655459119124) (lf 3506477) (lf 3506477))) (node (node (lf 85231410240267290920763402) (lf 9150485875051465343020) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 131956428636256) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099008066820014244) (lf 138002265931850) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391835) (lf 972878684648833046) (lf 3391835) (lf 3391835))) (node (node (lf 15235063971) (lf 123157382692916) (lf 15235063971) (lf 15235063971)) (node (lf 6912794691) (lf 1130494775330652172) (lf 6912794691) (lf 6912794691)) (node (lf 62129856913457) (lf 747672309632122888) (lf 62129856913457) (lf 62129856913457)) (node (lf 85771235967004) (lf 765703200816054310) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 548875) (lf 837768496066019380) (lf 909818389160575014) (lf 548875)) (node (lf 11611185285) (lf 900825483422728246) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852041) (lf 1130488178797658132) (lf 48933703852041) (lf 48933703852041)) (node (lf 13651122103079349665842) (lf 8191210127429340741640) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1400971) (lf 123151745449991) (lf 12348883024) (lf 1400971)) (node (lf 130304007577741) (lf 9150666026733141884986) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298487312) (lf 1103478676735262756) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3211529) (lf 7010528436916257636364) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 1116978477548355612) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 1117004865827848268) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 138001461477438) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 101165002440724) (lf 3506491) (lf 3506491))) (node (node (lf 156132597514252) (lf 1080958476085968940) (lf 156132597514252) (lf 156132597514252)) (node (lf 21475369008) (lf 138001460928574) (lf 21475369008) (lf 21475369008)) (node (lf 135255904018598) (lf 134706147213416) (lf 135255904018598) (lf 135255904018598)) (node (lf 3309929) (lf 6272631660065350516762) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597579) (lf 102263909990454) (lf 7969849217236121141290) (lf 1597579)) (node (lf 15503515811) (lf 125351037141046) (lf 15503515811) (lf 15503515811)) (node (lf 99740291179273090748661770) (lf 134700107169812) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224480056518695862450) (lf 909801898499457032) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552966797) (lf 1080983766665396314) (lf 972881979022819390) (lf 112711552966797)) (node (lf 7449468967) (lf 1116998268758081600) (lf 7449468967) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 101166210785318) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3408153) (lf 909828289194442764) (lf 3408153) (lf 3408153))) (node (node (lf 5704687637) (lf 123155772080156) (lf 5704687637) (lf 5704687637)) (node (lf 65425170161687) (lf 1117018059967332436) (lf 65425170161687) (lf 65425170161687)) (node (lf 193520556818512) (lf 138001460543550) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162439) (lf 909808493958610964) (lf 3162439) (lf 3162439))) (node (node (lf 1302679) (lf 102266661453876) (lf 1302679) (lf 1302679)) (node (lf 15235375299) (lf 1103478674856214536) (lf 15235375299) (lf 15235375299)) (node (lf 58830516477995) (lf 666607516339306504) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391859) (lf 8191210137324945391642) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9463472261) (lf 900822189115768890) (lf 855780690921766960) (lf 9463472261)) (node (lf 101166211170440) (lf 15301640246) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495239061920104516) (lf 1130507970141470742) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712130791) (lf 7231790286609372577804) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 1117019160754192486) (lf 999906875724578884) (lf 1187979)) (node (lf 11215908654132681342992) (lf 9150593976835685220424) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 729161) (lf 1103478677137915946) (lf 729161) (lf 729161)) (node (lf 3227941) (lf 8191327223218675843084) (lf 3227941) (lf 3227941))) (node (node (lf 10604437638) (lf 837764092583657516) (lf 10604437638) (lf 10604437638)) (node (lf 1414162721943142426) (lf 126458467762266) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1876069) (lf 1130534361507938372) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 6494019608349008805910) (lf 3342673) (lf 3342673))) (node (node (lf 105563720745104) (lf 1008905279020630068) (lf 105563720745104) (lf 105563720745104)) (node (lf 125907840311491) (lf 134699302060040) (lf 125907840311491) (lf 125907840311491)) (node (lf 13503521126143666798638) (lf 7231817306008113594376) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3473789) (lf 855785095276511268) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122439) (lf 12886007872) (lf 104465953521726) (lf 1122439)) (node (lf 1417261) (lf 112162668904506) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 134702523695130) (lf 5302214727) (lf 5302214727)) (node (lf 2007277) (lf 6125012663782550487052) (lf 2007277) (lf 2007277))) (node (node (lf 1140957193) (lf 16643981323) (lf 130849266335814) (lf 1140957193)) (node (lf 16174817457) (lf 1008918473160163404) (lf 16174817457) (lf 16174817457)) (node (lf 136354476007624) (lf 1103486374122078256) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244337) (lf 6493992585651732906004) (lf 3244337) (lf 3244337))) (node (node (lf 87421711769747) (lf 112161729380396) (lf 87421711769747) (lf 87421711769747)) (node (lf 11732417495893667069982) (lf 126459138850916) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029942616103) (lf 1130534361910591562) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539291) (lf 855766397270605846) (lf 3539291) (lf 3539291))) (node (node (lf 12013887651) (lf 9150611980239078457396) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 1130500272888872972) (lf 48933166964805) (lf 48933166964805)) (node (lf 1657386792662138928) (lf 6494019600652427411464) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 94567328563244) (lf 882806693175001126) (lf 94567328563244) (lf 94567328563244))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965106884660) (lf 828759099868315690) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 981894675969933366) (lf 15369281669) (lf 15369281669)) (node (lf 14497161412) (lf 1103475377126588436) (lf 14497161412) (lf 14497161412)) (node (lf 2007251) (lf 882780299124572168) (lf 2007251) (lf 2007251))) (node (node (lf 42333143932933) (lf 125351037141003) (lf 1071975470918910040) (lf 42333143932933)) (node (lf 1062946280693907596) (lf 918839882737614912) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 696403) (lf 1130507971080994852) (lf 696403) (lf 696403)) (node (lf 3178765) (lf 765688907835981836) (lf 3178765) (lf 3178765))) (node (node (lf 12013723795) (lf 9150485866255372320796) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461588500) (lf 136353133035596) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123710025195727) (lf 134703731900490) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309887) (lf 999900282278887444) (lf 3309887) (lf 3309887))) (node (node (lf 10537361549) (lf 136350985551916) (lf 10537361549) (lf 10537361549)) (node (lf 12953526449) (lf 1103458883646619656) (lf 12953526449) (lf 12953526449)) (node (lf 57731273498697) (lf 5682227753418909384712) (lf 57731273498697) (lf 57731273498697)) (node (lf 3441003) (lf 7010510430214329516058) (lf 3441003) (lf 3441003)))) (node (node (node (lf 7158066364012550996100) (lf 9328820278) (lf 7453367404769078444074) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 688182) (lf 12416508069) (lf 12416508069)) (node (lf 120410416455883) (lf 134700107366420) (lf 120410416455883) (lf 120410416455883)) (node (lf 958549) (lf 8191327221019652587528) (lf 958549) (lf 958549))) (node (node (lf 7527046286980976582794) (lf 123152416636939) (lf 909831585313407038) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 136352327729216) (lf 12819243183) (lf 12819243183)) (node (lf 6376022087) (lf 1130507971215212582) (lf 6376022087) (lf 6376022087)) (node (lf 3162395) (lf 855760899712466956) (lf 3162395) (lf 3162395))) (node (node (lf 810733704834072708) (lf 126454307012636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953526453) (lf 15435874388) (lf 12953526453) (lf 12953526453)) (node (lf 1859683) (lf 1130525565012131902) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 1071938082557263892) (lf 3342663) (lf 3342663))) (node (node (lf 12819095707) (lf 8265042163909842763828) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 1130507969201946632) (lf 55531042021443) (lf 55531042021443)) (node (lf 1630361895557480490) (lf 5682272789415183171592) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408249) (lf 828753601907441700) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10000375941) (lf 1008908580441292858) (lf 882802289357127728) (lf 10000375941)) (node (lf 58827831877675) (lf 868406) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713566560397) (lf 1130514567211335702) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583272) (lf 7969660049559096819724) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695889) (lf 131948912394251) (lf 972885277557784644) (lf 1695889)) (node (lf 11216124835161333661712) (lf 8855464086054305038408) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6510288981) (lf 1130507971483648042) (lf 6510288981) (lf 6510288981)) (node (lf 3227943) (lf 6272568606372032331796) (lf 3227943) (lf 3227943))) (node (node (lf 5972860937) (lf 11543167020) (lf 5972860937) (lf 5972860937)) (node (lf 1126004372998078618) (lf 131956025983066) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604253569890156580) (lf 134704670638150) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473749) (lf 8191120063133374562326) (lf 3473749) (lf 3473749))) (node (node (lf 123158188490896) (lf 1116991671688134708) (lf 123158188490896) (lf 123158188490896)) (node (lf 125907840311429) (lf 1103463281961631756) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957436235982) (lf 8191047997842755108872) (lf 131957436235982) (lf 131957436235982)) (node (lf 9060384779) (lf 8781505953182282924068) (lf 9060384779) (lf 9060384779)))) (node (node (node (lf 4899020805) (lf 109960491597896) (lf 107764488208452) (lf 4899020805)) (node (lf 26941055082509) (lf 12482936890) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 137999044624410) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 8781343810401557757964) (lf 3195139) (lf 3195139))) (node (node (lf 5435957257) (lf 8412490002516081475612) (lf 111057654382666) (lf 5435957257)) (node (lf 1466419) (lf 981896876067078220) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 138000521019440) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391797) (lf 6272640663966070390804) (lf 3391797) (lf 3391797))) (node (node (lf 120407060603027) (lf 94565114216492) (lf 120407060603027) (lf 120407060603027)) (node (lf 864796144299262110) (lf 131956697071716) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 56631493189671) (lf 16442523728) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440993) (lf 8781505945485701529622) (lf 3440993) (lf 3440993))) (node (node (lf 29140078338083) (lf 126455917625396) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729796874311) (lf 1130507969470382092) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175186156) (lf 8191120055436793167880) (lf 16175186156) (lf 16175186156)) (node (lf 94563637493771) (lf 972878685722574886) (lf 94563637493771) (lf 94563637493771))))) (node (node (node (node (lf 1335429) (lf 1080962875944468532) (lf 792726999885283370) (lf 1335429)) (node (lf 125906229436549) (lf 13422362678) (lf 125906229436549) (lf 125906229436549)) (node (lf 14497161352) (lf 134702523645972) (lf 14497161352) (lf 14497161352)) (node (lf 2023635) (lf 909801896486158344) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 131948912214027) (lf 882809985267433534) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 12885590080) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 134701180911652) (lf 6107586579) (lf 6107586579)) (node (lf 3293453) (lf 7010555458514021908492) (lf 3293453) (lf 3293453))) (node (node (lf 7748434236364146507923) (lf 112160655638556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319140) (lf 14630469716) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123160269373598) (lf 134704671424600) (lf 123160269373598) (lf 123160269373598)) (node (lf 3440961) (lf 855765297758978068) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 981883680853508148) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1130485978969063432) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642341) (lf 7010393326728413020168) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162479) (lf 7231889373497756303386) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2483101701) (lf 126452897726518) (lf 909820590197129258) (lf 2483101701)) (node (lf 12416508041) (lf 1117012562409111606) (lf 12416508041) (lf 12416508041)) (node (lf 981897982156300426) (lf 1130488178931875862) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007221) (lf 5534689831825006821388) (lf 2007221) (lf 2007221))) (node (node (lf 385041) (lf 125351439925259) (lf 1071961172301447230) (lf 385041)) (node (lf 16040452267) (lf 112163608428616) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 134701315129382) (lf 1777753) (lf 1777753)) (node (lf 3293467) (lf 7453367388276404027404) (lf 3293467) (lf 3293467))) (node (node (lf 810733704834072708) (lf 131951865233436) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136352328261812) (lf 1117024657037197396) (lf 136352328261812) (lf 136352328261812)) (node (lf 7181492323) (lf 1103512763341062206) (lf 7181492323) (lf 7181492323)) (node (lf 3375437) (lf 8191048005539336503318) (lf 3375437) (lf 3375437))) (node (node (lf 14966841503) (lf 109963242962996) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 1103492968507588616) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 7231799291609604079624) (lf 15906676941) (lf 15906676941)) (node (lf 3506553) (lf 765702101304426532) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221666949) (lf 1080966172666970123) (lf 972874283515314224) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 7379562422871689527354) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713499443340) (lf 134700241584150) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905708437720) (lf 6051207673089068548108) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1302663) (lf 868363) (lf 999906876395864132) (lf 1302663)) (node (lf 16174686383) (lf 9150620998433449492552) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769417) (lf 134701583564842) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195179) (lf 675621313334919188) (lf 3195179) (lf 3195179))) (node (node (lf 50029725442067) (lf 102266124582956) (lf 50029725442067) (lf 50029725442067)) (node (lf 1564735) (lf 126458870415456) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260036) (lf 16845176902) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408215) (lf 882806692101259286) (lf 3408215) (lf 3408215))) (node (node (lf 2886000675) (lf 981883681927544884) (lf 2886000675) (lf 2886000675)) (node (lf 1026930679425286276) (lf 1130488178260787212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080995317645164718) (lf 738665110377365512) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 837755301926486044) (lf 90166933454884) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 900799099506311300) (lf 1117002668079775816) (lf 118759604551750) (lf 900799099506311300)) (node (lf 1351106279510409228) (lf 123157785346106) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040845519) (lf 999883787524096026) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 7453223273088327909388) (lf 3318163) (lf 3318163))) (node (node (lf 11879456909) (lf 8412526031313100505116) (lf 1071975465952673872) (lf 11879456909)) (node (lf 3959873587) (lf 8486529206778466173004) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275482) (lf 138000521101360) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522869) (lf 8191102047635353419796) (lf 3522869) (lf 3522869))) (node (node (lf 6862900449933387776138) (lf 119858310889516) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105565935485086) (lf 131956831289446) (lf 105565935485086) (lf 105565935485086)) (node (lf 108203214782563847118798918) (lf 1103503968992739416) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391845) (lf 82468741365782) (lf 3391845) (lf 3391845))) (node (node (lf 10773348923200854310916) (lf 9150666023434607001652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 1130514566540247052) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175169712) (lf 101164197216264) (lf 16175169712) (lf 16175169712)) (node (lf 1035922481624170540) (lf 7231979452087373643814) (lf 1035922481624170540) (lf 1035922481624170540)))))) (node (node (node (node (node (lf 286725) (lf 11543085067) (lf 882796791127900198) (lf 286725)) (node (lf 125905692565667) (lf 1035930175722176566) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 1130534357749841932) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 855758700689211400) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 1117004867103031372) (lf 972888582535184458) (lf 614411)) (node (lf 130303739125925) (lf 126456320278586) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192777) (lf 1130494776941264932) (lf 62128917192777) (lf 62128917192777)) (node (lf 3514795) (lf 7453232280287582666764) (lf 3514795) (lf 3514795))) (node (node (lf 1812111379) (lf 85767544553500) (lf 1071975465952804952) (lf 1812111379)) (node (lf 12550824099) (lf 8855473095452583051340) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331803290) (lf 1103512762401538096) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3391803) (lf 7010555462912068419604) (lf 3391803) (lf 3391803))) (node (node (lf 1286173) (lf 125355869110316) (lf 1286173) (lf 1286173)) (node (lf 21475369022) (lf 137999045009434) (lf 21475369022) (lf 21475369022)) (node (lf 1108016365720846502) (lf 138003608305758) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424615) (lf 8781623039076013375510) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597575) (lf 12080701492) (lf 7231979454286396899370) (lf 1597575)) (node (lf 10847144907794593103878) (lf 13690830902) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 134700107087892) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 1071931485487415304) (lf 1859795) (lf 1859795))) (node (node (lf 95118293049477) (lf 1138772) (lf 8781532989073698357310) (lf 95118293049477)) (node (lf 4228243499) (lf 1035933474525855808) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623812) (lf 1130496976098770982) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260687) (lf 855785093665898508) (lf 3260687) (lf 3260687))) (node (node (lf 3557007381) (lf 10469670940) (lf 3557007381) (lf 3557007381)) (node (lf 34638307680279) (lf 1035953265466703956) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690018385) (lf 134706147819630) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178821) (lf 882786896194338836) (lf 3178821) (lf 3178821))) (node (node (lf 6375596055) (lf 12080037940) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1130494775062216712) (lf 14161584323) (lf 14161584323)) (node (lf 13282196226605860044872) (lf 8190984947447971807240) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3457393) (lf 972878684917268506) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483200005) (lf 1105974) (lf 972878686393663536) (lf 2483200005)) (node (lf 828759099600830600) (lf 1035953265466703926) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921869) (lf 1130500273559961622) (lf 44535388921869) (lf 44535388921869)) (node (lf 974951) (lf 6493920523659648335884) (lf 974951) (lf 974951))) (node (node (lf 647199) (lf 15301640203) (lf 1071961172301643838) (lf 647199)) (node (lf 1450033) (lf 13422461000) (lf 1450033) (lf 1450033)) (node (lf 6510288969) (lf 137999850209318) (lf 6510288969) (lf 6510288969)) (node (lf 3522845) (lf 909804095912099852) (lf 3522845) (lf 3522845))) (node (node (lf 3691241495) (lf 810742498040643628) (lf 3691241495) (lf 3691241495)) (node (lf 32439015923739) (lf 125358956118106) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007363) (lf 1130522266879852612) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 7010510428015306260502) (lf 3211601) (lf 3211601))) (node (node (lf 15100780689) (lf 9150503893848021368884) (lf 15100780689) (lf 15100780689)) (node (lf 97926681115943860034904068) (lf 1130522262853320712) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129856929895) (lf 675614717875765256) (lf 62129856929895) (lf 62129856929895)) (node (lf 3391869) (lf 792723699068698660) (lf 3391869) (lf 3391869)))) (node (node (node (lf 188423) (lf 1035933476740448320) (lf 104465953325118) (lf 188423)) (node (lf 837765199746654346) (lf 918836584202731578) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465223) (lf 765696606900404250) (lf 5436465223) (lf 5436465223)) (node (lf 2056379) (lf 7453160222693544607756) (lf 2056379) (lf 2056379))) (node (node (lf 1695919) (lf 16107266160) (lf 118753162035270) (lf 1695919)) (node (lf 132504104607917) (lf 131954818023496) (lf 132504104607917) (lf 132504104607917)) (node (lf 15034163400) (lf 1130534359763107882) (lf 15034163400) (lf 15034163400)) (node (lf 3522861) (lf 7453178241490100633620) (lf 3522861) (lf 3522861))) (node (node (lf 85232590831888008332066826) (lf 109962706092076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148511) (lf 136354475212896) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892455) (lf 1130525565817438282) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 999900282413105174) (lf 3440987) (lf 3440987))) (node (node (lf 11476983971) (lf 8486529193584326639668) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1103475376589717516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856716849) (lf 7453232278088559411208) (lf 62129856716849) (lf 62129856716849)) (node (lf 1116978477548142603) (lf 8781415882289246978086) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 286739) (lf 900818890580885556) (lf 909818391173873702) (lf 286739)) (node (lf 15369347237) (lf 1008911876090232886) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874249) (lf 1103472078591655956) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023669) (lf 855758702970912776) (lf 2023669) (lf 2023669))) (node (node (lf 1663115) (lf 123154362794068) (lf 130854232637520) (lf 1663115)) (node (lf 130303739076749) (lf 131953878499386) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461298454544) (lf 1130500274499485732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3227913) (lf 7231889365801174908940) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 10469425180) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703204) (lf 13691076684) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510338139) (lf 134703329247300) (lf 6510338139) (lf 6510338139)) (node (lf 3522875) (lf 909828289731313684) (lf 3522875) (lf 3522875))) (node (node (lf 1279038238836817932) (lf 1116987273641803820) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389105) (lf 16845283398) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846502) (lf 138004682096744) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342697) (lf 6493992588950267789338) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1335443) (lf 109960223064118) (lf 8191210146121038413866) (lf 1335443)) (node (lf 15503581351) (lf 7114227766) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385855918090) (lf 137998642053140) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007157) (lf 972852292208951304) (lf 2007157) (lf 2007157))) (node (node (lf 6346382602072256233604) (lf 1117012563684425818) (lf 999903577189695550) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 12885770304) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486509076) (lf 134702523793446) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3424537) (lf 101164465651724) (lf 3424537) (lf 3424537))) (node (node (lf 46732801187861) (lf 1026906484061798428) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 15301640276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 193520556769360) (lf 1130514569895690302) (lf 193520556769360) (lf 193520556769360)) (node (lf 3211591) (lf 972858889278717972) (lf 3211591) (lf 3211591))) (node (node (lf 1564831) (lf 105565196386356) (lf 1564831) (lf 1564831)) (node (lf 1017928978064244931) (lf 1130500272620437512) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1630363545429098570) (lf 666607517010395144) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424627) (lf 882790194729222170) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000343173) (lf 900822189384204346) (lf 7969849220534656024624) (lf 10000343173)) (node (lf 101166882275464) (lf 126450951569462) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495239061920104460) (lf 1130511268676403222) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16645021926) (lf 666609715362562060) (lf 16645021926) (lf 16645021926))) (node (node (lf 1187975) (lf 15436144742) (lf 107759119417412) (lf 1187975)) (node (lf 11216124826914795126800) (lf 123158724870216) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 991321) (lf 1130500274902138922) (lf 991321) (lf 991321)) (node (lf 3326245) (lf 1071933684510949388) (lf 3326245) (lf 3326245))) (node (node (lf 1543675913) (lf 900814488306368556) (lf 1543675913) (lf 1543675913)) (node (lf 105015911276715) (lf 1080983764853407834) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731139018789) (lf 138002265882694) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375445) (lf 828755799991205910) (lf 3375445) (lf 3375445))) (node (node (lf 123155906789520) (lf 1026919677798547508) (lf 123155906789520) (lf 123155906789520)) (node (lf 125907840344261) (lf 137997836943368) (lf 125907840344261) (lf 125907840344261)) (node (lf 13503521126143398363182) (lf 693629114103578632) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3506557) (lf 101166076461092) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1237127) (lf 12886040640) (lf 1071961177267748926) (lf 1237127)) (node (lf 26941055131685) (lf 1026922976333430842) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 138001058578458) (lf 6375989323) (lf 6375989323)) (node (lf 16779215084) (lf 6272586616372495335436) (lf 16779215084) (lf 16779215084))) (node (node (lf 3288473613) (lf 16644137080) (lf 999917870841004102) (lf 3288473613)) (node (lf 16174686353) (lf 112157300260940) (lf 16174686353) (lf 16174686353)) (node (lf 136354476007624) (lf 1130507971886301232) (lf 136354476007624) (lf 136354476007624)) (node (lf 3309873) (lf 738671707447132180) (lf 3309873) (lf 3309873))) (node (node (lf 102815008792731) (lf 981879282807242796) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 1117018059967381604) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 57731273252903) (lf 134704670638160) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 7969849206241004863510) (lf 3318163) (lf 3318163))) (node (node (lf 15235113123) (lf 125356405981236) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 134702523580428) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657386792661942320) (lf 7231889363602151653384) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 837764092583575563) (lf 101166210400294) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 1106053) (lf 98965375320116) (lf 7010555475006696325162) (lf 1106053)) (node (lf 99517413499013) (lf 1026930672914726966) (lf 99517413499013) (lf 99517413499013)) (node (lf 118760746287240) (lf 1130496974890811412) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007219) (lf 7969876220142187741192) (lf 2007219) (lf 2007219))) (node (node (lf 42334217805837) (lf 126452897726548) (lf 122058139566174) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 9150503900445091135552) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 134701180829732) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 7969759128750899150860) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 8412634117704157593628) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 1008926169741606996) (lf 101716973740197) (lf 101716973740197)) (node (lf 123710025195679) (lf 138002266783818) (lf 123710025195679) (lf 123710025195679)) (node (lf 3350935) (lf 101165002719252) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 900818886352879668) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624272048) (lf 1130480481410842632) (lf 106115624272048) (lf 106115624272048)) (node (lf 66528037642343) (lf 6051162634893771505672) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457387) (lf 6494019610548032061466) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1089541) (lf 119855827861558) (lf 882798990822244394) (lf 1089541)) (node (lf 11208532105) (lf 1026940568519524406) (lf 11208532105) (lf 11208532105)) (node (lf 120410282221763) (lf 137998642249748) (lf 120410282221763) (lf 120410282221763)) (node (lf 958517) (lf 972852293282758664) (lf 958517) (lf 958517))) (node (node (lf 7527046286980775231620) (lf 1117015861950873696) (lf 972881979022901310) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 8043699260418551283784) (lf 16040468655) (lf 16040468655)) (node (lf 7986733127) (lf 134701315047462) (lf 7986733127) (lf 7986733127)) (node (lf 3195163) (lf 7969849200743446724620) (lf 3195163) (lf 3195163))) (node (node (lf 85771907383428) (lf 1116978477548781596) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184565) (lf 131948912394324) (lf 136902151184565) (lf 136902151184565)) (node (lf 6913040483) (lf 134702925938750) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 1071938082557460500) (lf 3195211) (lf 3195211))) (node (node (lf 14966579355) (lf 8412616116499787612212) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 1103489669972656136) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177957) (lf 6272568599774962565128) (lf 16175177957) (lf 16175177957)) (node (lf 3424633) (lf 7010510435711887654948) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074117765) (lf 1026922976333217803) (lf 882802290967740464) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1117024657037197366) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 137998776270870) (lf 130305886871693) (lf 130305886871693)) (node (lf 1693419988264583256) (lf 8191020978444014092300) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302667) (lf 131950724382826) (lf 999906875724660804) (lf 1302667)) (node (lf 11879702701) (lf 9150611991234194735176) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865737) (lf 1130511270018580522) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309863) (lf 828744804740546580) (lf 3309863) (lf 3309863))) (node (node (lf 153937533648916) (lf 7527109346167288709164) (lf 153937533648916) (lf 153937533648916)) (node (lf 1126004372998013082) (lf 136354072559706) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13134604255219358924836) (lf 134705073340486) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3490133) (lf 828759098526138390) (lf 3490133) (lf 3490133))) (node (node (lf 1335331) (lf 12080283700) (lf 1335331) (lf 1335331)) (node (lf 1026932878649893058) (lf 1130484879725854732) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131957436235950) (lf 693629116385280008) (lf 131957436235950) (lf 131957436235950)) (node (lf 136348770959367) (lf 882795692287361060) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 9740205138888510980100) (lf 1008916276754251848) (lf 972885284000301124) (lf 9740205138888510980100)) (node (lf 1351106279510458404) (lf 8486484160886587736122) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 1130514567479771162) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 6272631652368769122316) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 774704904928591900) (lf 8191327257303536304202) (lf 5436219409)) (node (lf 3691421747) (lf 9150566957436944203852) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 1103492971191943216) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 828753600833699860) (lf 3424565) (lf 3424565))) (node (node (lf 120409073885339) (lf 1080958476085788716) (lf 120409073885339) (lf 120409073885339)) (node (lf 105565935583406) (lf 136354743648356) (lf 105565935583406) (lf 105565935583406)) (node (lf 65428391780423) (lf 16845176912) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490145) (lf 7453367393773962166294) (lf 3490145) (lf 3490145))) (node (node (lf 29140078338053) (lf 1080962874132480052) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453641) (lf 1130511268005314572) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507124990128) (lf 792708305905909768) (lf 132507124990128) (lf 132507124990128)) (node (lf 94567328809004) (lf 999900283486847014) (lf 94567328809004) (lf 94567328809004))))) (node (node (node (node (lf 1597573) (lf 1116991672695062580) (lf 855785095679164458) (lf 1597573)) (node (lf 8412526040113556504708) (lf 112155823800374) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 138001058529300) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 74772159971336) (lf 2023603) (lf 2023603))) (node (node (lf 81000834017453136398098442) (lf 131950724382804) (lf 882809985938522174) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 119859653066816) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 137999715794980) (lf 14698569923) (lf 14698569923)) (node (lf 3326221) (lf 792710504929165324) (lf 3326221) (lf 3326221))) (node (node (lf 1220629) (lf 1026906483659014172) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 123152416637012) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1008928926708908190) (lf 138003206307928) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473729) (lf 855765298430066708) (lf 3473729) (lf 3473729))) (node (node (lf 2080595991) (lf 1008905279020384308) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1130488177992351752) (lf 5033746499) (lf 5033746499)) (node (lf 62129454227529) (lf 7231754255613330292744) (lf 62129454227529) (lf 62129454227529)) (node (lf 3244399) (lf 765696603746287642) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630585349) (lf 126453166161974) (lf 8191327239711350259754) (lf 4630585349)) (node (lf 12416589989) (lf 14630469686) (lf 12416589989) (lf 12416589989)) (node (lf 981896882577490058) (lf 1130493676490096662) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023543) (lf 5682263784414951669772) (lf 2023543) (lf 2023543))) (node (node (lf 647185) (lf 1080989262411497483) (lf 972881980096708670) (lf 647185)) (node (lf 12819226791) (lf 981894675970031688) (lf 12819226791) (lf 12819226791)) (node (lf 6510288981) (lf 137999850012710) (lf 6510288981) (lf 6510288981)) (node (lf 3326235) (lf 882782498147827724) (lf 3326235) (lf 3326235))) (node (node (lf 98966516703364) (lf 136349911810076) (lf 98966516703364) (lf 98966516703364)) (node (lf 1531963) (lf 16107044948) (lf 1531963) (lf 1531963)) (node (lf 7181459523) (lf 1130534361105285182) (lf 7181459523) (lf 7181459523)) (node (lf 3457357) (lf 6272631657866327261206) (lf 3457357) (lf 3457357))) (node (node (lf 12953313437) (lf 918833285667848244) (lf 12953313437) (lf 12953313437)) (node (lf 55531042021381) (lf 1130514566271811592) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676909) (lf 675614715594063880) (lf 15906676909) (lf 15906676909)) (node (lf 3539321) (lf 7453250307880231714852) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13221798021) (lf 1080966174479351866) (lf 8781623053369664536624) (lf 13221798021)) (node (lf 102816082665643) (lf 864793390150582330) (lf 102816082665643) (lf 102816082665643)) (node (lf 129756131049612) (lf 137998776467478) (lf 129756131049612) (lf 129756131049612)) (node (lf 136905708437688) (lf 6272568601973985820684) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1433735) (lf 1138794) (lf 1071964470836527172) (lf 1433735)) (node (lf 132504104607919) (lf 126457259802696) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510288969) (lf 138000118448170) (lf 6510288969) (lf 6510288969)) (node (lf 3244331) (lf 675621314945531924) (lf 3244331) (lf 3244331))) (node (node (lf 50031738724379) (lf 864785693569187884) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 1080987063388291168) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260004) (lf 134706147213382) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424599) (lf 101165136658454) (lf 3424599) (lf 3424599))) (node (node (lf 11208532131) (lf 9150566944242804670516) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878448541828) (lf 1103472078054785036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407076245678) (lf 8191093033839028895752) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235786780) (lf 1071946878650482724) (lf 85771235786780) (lf 85771235786780)))) (node (node (node (lf 1138699) (lf 13422878792) (lf 122058139484230) (lf 1138699)) (node (lf 97318390292645) (lf 9150611983537613340730) (lf 97318390292645) (lf 97318390292645)) (node (lf 130856783569098) (lf 1130525562596212762) (lf 130856783569098) (lf 130856783569098)) (node (lf 3350935) (lf 7969732107153134878732) (lf 3350935) (lf 3350935))) (node (node (lf 1187977) (lf 810733701947621404) (lf 122052770775120) (lf 1187977)) (node (lf 3691405331) (lf 1026932872340865100) (lf 3691405331) (lf 3691405331)) (node (lf 1558295504352788506) (lf 1103503966308384816) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359031) (lf 6494019607249497178132) (lf 3359031) (lf 3359031))) (node (node (lf 8043492070650799079562) (lf 9150593961442522431532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015844126878) (lf 136354877866086) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563847118798886) (lf 1130525566756962392) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424613) (lf 82470351978518) (lf 3424613) (lf 3424613))) (node (node (lf 10773348927598900822020) (lf 131953475846196) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933703852101) (lf 134699570298892) (lf 48933703852101) (lf 48933703852101)) (node (lf 958563) (lf 972878683709308936) (lf 958563) (lf 958563)) (node (lf 94565113888779) (lf 855775193363628070) (lf 94565113888779) (lf 94565113888779)))))))
set_option maxRecDepth 524288 in
private def p33390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49de1c082d2a4eb1ecc36a525f9886497c60b527381e603bc5cb527184ea09c4645468f8f661a3a936c5ab1975487e33284b90a46330a339d26d23fa46d490d9227197211d4620806724a60a8c3338377035e470c1c080e70576487c653808501961a8465f86730bce1ba4169526f81ee032a936d1b5243647f433586210c3217dc935c5871aba48445be52698fa61c12933c0e506fd49960a28a4ea4c73364930c4b919c1497e0a78baaa4bb09bc5f0525b809e454a90fc665033e069c6328cc3243e474a92cccbb0af6353a92bc7c30d2d46ae8d582ce9abb15ec2b68d5ca4ab31942bd8c74a4a703dc65f51258c1a19a489287aaa38f18348e3877aa4a345342a9524f8b8e2d4a926c057015d492e042806903ba48a412c86d324931f0c36e520da41a1b52923c06924514916065809b24871a843e08694a4830164059523f81de09d4167523d81120134057523b8cce2a1a91cc04d009e066a396c0390cfa01dc113868b002619cc39683e6a40f11c423a8d4e8cff1cd4065867f0d5519f636886d70ce619f43458733240d2d2635280ca950b47fc15186670cca48046348cd919be2eac23a85e716922a140b0867981961a8435286730cf21a2c3989207a40e01da91bc0cb07ce1a9491ac7b30e6148ce1428266a4631b5c3b78732a45f01a40358cb896f3021415186670cca48bc23585e716f22d245428255059e1ba433986a10da2032c914816118c948be3328cbf1aa648a423a86d70cfa1ccc1f3839f23ca3592916c2272457075c13551b3a366348a914c1dd044d489e0dc922580de0532911c199039947d633391f4a44300bc135521f8392147a90ec56d1a09486e3338377072233aa90cc47519e9485e0748029029548562d5839f09ee10c28d7c08b235d484e3328522a423179c2f28d76a41703dc235920a85a30b44065520f81320b3434b87c30dd548363d986a4a417032c2f382d18d520b44904c67d0ddd481e00483e6a40b0a8c8d6806700d6314a901c5ab18a94806041808518d147fe07b80f3178547f615f91c2a3f706bc1bf51f9811206648d346bb8f421aea8fbc66703ce09aa8e7c667239d47d615d837ea3e70afc1bf51c9a3921b428f8d1a91af547be0ca91d2a3db1f0436851eb8f861ada8f4c1e104d5479e221866508aa35846a68d7b07d647846c491e588f2148a8f1c7c10e594786233806b0346477e06586a10ce61d142878488a3bb032c8edc6b723b31f0c35151d7835e475633382b507260dea8e9c6670cca47460458180a39f0e3c1bb51cd8cce06bc1c8837aa39706d48cf51c98f821a2a8e3c7d30f55471625c8d60a38706bc8df51c181ce148a8dfc66706fd45260479148a37b19f436b51bb8a7216bc344c6890f211e4e3e48792a3731b5c065867d0d5146de3338376a35f199c33291aea36b34a48d9c66707220dda8d8c1dd044946be0898184a35b0b348d5c0cb0dd21f0435051a981ee0b3437486730d42032c2338d60a34f015405751a588e635828d1c0d306fd1e9e2f686858d0a1e9a8d0c2131601467e333866506f3022c0c2437786f2038c1bb5185a30a1c128cec1e903d618b28cdc6390676197a32bc4a90eae195c343c6870f79466603d84188317057c0c5512d8f6a1a0634087c72259465e3da86f58f921bd28cac2c70709464e31a84950951461e07385208a5b19a429691870f8d1a2634487c58f8a19a28c8d1810ee5463e31c865ea31b1a2438c518b870e0cc48c4c7190dff1f4c37f47538c6a1a0e3a986830f971f2c33451878f921dca8c2c7d30de5452e18886f78cd2452c37b5183870e1c6c8c0c6810f8e19a28bfc6310cad45f60a283308f5f1ebc30646c38d8645ee3dc8752a2f30564358c6870d6145de3a787638fa61d8a8bac6390cb945ce3a7875b8fa61d6a8b8c66706aa0d5c1838264a2df1ee437b42df85e20b7c074454b805e00c42a5516d83de0af4132516b8c96132c0a284baa2d31884309866ea2cf0aec1315165857209928b1c3c1002a1c9c3e08670a2c318d42608495094d457e00d803107b1078e0f181e106b12c461aa8359011a078415d8264960318f419a831c95fb2bf458085910b3a2c22580cb110b262c1a57ecb031602165c57e515da2ba38bc1fa8e20a2bb455471983f91c3d00060038001053e089c167915b8da245663e086e886b3199c1ac515781aa03940e7515588160fcc712515380da03fc03e515186020c728a7c0db01c200d28a6c6690efe452e3dc87ca83cb078c0f2862ca29311e42205147863604d28a2c5f50bfa0adc8a1c47d01d14506232848c83ab03fc036841300f907460ea80d103a1198e2718662a27f18e4331513d8cce2a2a89dc10305e544e639691378f821d1289ac2b70bb944ce5df84f71795147631e82130ac9146628e80e50a3144c633483850f8e1f2438d4209843a082401a51118f961a0c37b87c70d021ed4888512f8c8a138432b512d8c6219a2895c6150cdd44a621284fb224f19a43b191258fa61f12891c1e704c51df63e4877ca24309dc88fc6690dc61ea43e646238c46185488ec5c10cdd446e21284fea23318c432184cf0cad445e26484c31641445631886450cad444e31891118cae181418745f1859217c2887c2fd06be0d22801d0c5215e15ec801510d83ce0ae4118510b8a1e126427d5109859209da329c6310ca5) (ReplayFast.packedGroup 6 0x47c633391f1257209b4133515b81ca038c2ef85db0ace17848ad822895570aac0d5819d01c6035c555836d8daa1ecc388836ca387038c973834523d2470c1ca8a10a38733449548c92a36f46dc07181b11002486a8add15b05a546de07191c28a2706c4071851324360e048db88008f9315b469c47ad8f921eb4306521ba38634d2289d2e50356038c06b866b0cce0ca49628513109206c490d814f1866282c1a2815f19c2243c13582670332078414c521b8652199c50580830556038c06b80650cce0d140af8ce104d6099c14081d704da300c11280ed0072026490d86d6a5db07741a292eb84da095a424c1b118fd144e19492c505564bac0d5819d01c6035c03288490a264bb406586a50f661b5455552ed835603d463c52eba58a4b9c0af890f03824ba62878a44a5cf199c50552e58362330c25c8cb8a5c7199433392c506be29ea970c665153d451e02d9146a5bf1a3c37652dd8a4a146296dc5670bbd4b6667392a919494b5e2ef8d08a59f021496752d5854e0a7467752d3855e339a968c4b919314b3e25c8cd8a59b329411a8d28a597039407180dd01ae0194332844118a600cc1cc83a50462313c2b392c987e20f9a963c477234948369068228a58b199451f52c381960db435387a10e254b061408bdaa57f11cc62952bd99de0ca462351d9802a032c8ec86748dc31dbc37051e98cce323c667808d23d14ae695c8c84a553078495452bb80de06ec0a552b9868a339a95bc44119f11ca63d98728a56b042c93e47358e2e1cd2140c0890cce0a041335243a486032a959c6a30195476e1a280cb23b6059289bc0cb091e44dc35052b1856e17d2957cccf068a33ba956c08d22b14aae8c6838c84130f2c10452a98cce023413f8268a54f188430c858aa54b1a3c34c529f868a095a948c4990a1e13f2926c08504ad492e158826aa2b3199c8ac47078f921c1a34fc74d0e2e1a7a915c6e124371dbc34e520b811203f4145924ca31b1edc38e515983ce0ae41354c23824e04b44904aa38caa1f1e33487b50f921f1a32bc631092e136c32b46878d0e1d5a3b2c7c90ec91ede3dc87b692bf1aa406548dd98e246bc62647518f921d42270c2f906210606270895f1546060446e4aa788fa34d4400c4b91a591b6e3359286830320045538cef0cca199c0d58185030247bc017810d030e2fd4611808101de010404c86970d2a1f0c3e086eb0db64564135829b057a0b3c69f85e71a6145665fa808119de335414e825903ba076c65a8c95046a343289eccef0cca199c1c081ab030a06048f7802f021a061c5fa8c23010203bc02080990d2e1f0c37582cd05360a741358cd4954f19ac4c68991154e0e5c19a81ab23de0a6489e89fb14aa0be494f48dd954631c446e898d8702263489e48dd89c22a8c638899112be31ac150866b154e0e5c46e8c69240246341498c65048607745cf825901e6322e36d9159059923764af8aa318e2322c63582a109c20ae415e8c65190a01a489e88dd14aa0d9c9058c78954f199c55351f78bce2a22645caa318e2257c27091f718ca486c64551f7900247dc8c6c66b13220a4c11a8c6e991713844af88011546322c1cb833b23192006335808d01120a54400521b835a30f41948a54a31b29544af8c6b154631c415084e10cd6199c194899111b62e0c61e8149005e09ac63482932496083c641859316e1322e89e8aa3131a31c2555c0690cce46c4112922b18d12a9e4c68a5e95474a548e1495f89c2475c89e895f2436263652a835f155d257e64582c7171a34e489886210c2208fc335855f131a08e430c895f15460b9455585910b162a9a382c385231a1c124c6c2e106760bb44c689830b3a263a645cc8b24370b844c84c8b955e44f4686835f14a91386270913c981b0be4187c637061d13862708c0d243609b494b8cd5235e3134686929104de09cc6778bf5048a322c5da52a39a5e11c469f52978116199c95152919a1a022c1368667192a090c11f8bb519de4a445fa827119aa07841345291a35e3134645d291252d3036270866718e24a548fd44e184da199c6068a5505fa0d7c46f88db155e1384634826904ce00bc0f380e318ca0ca40a48c3c89c3237c13686250cce138458089fb19164a8e1348267005e038c8cf4c8b8c22188433592a319154a862f38b80981b2954950826d06be2abc9528c6f047e0cd463589fb04e22f749468c0d025a2cea952c6110c4a18843358c63160227ec951c1f90abe2dc2950c34114aa0d7c55784e1254206ac129839523de49745f68273191d4a860d591ef17e209cc64944e18cca022c30886250c32199c0f9929f0356197c0c28181170604340e48631063e2d8427089faa53f07cc04586650cce0cec19a8b8313f606ac3188181061e072437e8b610e4a1efc89744e189c244468888668a53b06ac8f7529b83564a660c2810d252f053c61151af836646ba948c08b0cca199c08681970305486e94a8667036a4a4490d837aa52b0b0c949c2b50ce5486e0da866724360b6c1bf5291836a199c1638673251f0b0c1bf528d81f647e2945c14f23de2f5a944cc690b5631da899d133173d4a1e2fe85daa50b188430c92838b16177a940c39f002949fe07c923ca34f034406b91a6a4fb01bc0dc8148a4f7175c2ef85e108c60b4293cc39101fe0732938c7c10db54976938925d17d1)) (q (ReplayFast.packedGroup 6 0x6e497a8cd51a7e0aa406586a30f861cdc8e292151a5d47160d5836d255a48048f8819d00ca2fdc39a8d3f19aa0aa406580e501ae199422092cb074a34aa6b8c1af240a47125fbd1f10e6a0cb40d5836d255a48040ce806525a6032c35187c30d6e1b7497c81ad0362469c5fb8d7102ca4b5c00781070212095c605826d04664a3461f827317b535c60d881ad06da4ab46b851a78cca199c53d8d71868a4b5a5fbc18703560db4956920123e20674032873525a6032c97c81b1035a1a8c3e186dd0d6e0cb40af92d717ee35c411991a725d609b412b92d103b630fa975c0e501a2035c332866b015e02d400f80590882116a8d3d2ff09722f6a6b8c09103124bfc25c8c0a97ef06741b681ab255a480419691f10e6a4b4c03280cb25f206b40d892d726061a8c3e186dd01ca035c332866b046635c498392eb26124b4413691a717ee4c1422f52d183560db4956920104ae076c9688ca09ae3038c1b6832d0e6a4ab411980d10cd6024414b8d71038617d41794d7180724c4c1f483fb07ee139c6b8531383560db4956920123e20674032873525a64c46065930f8d421f043458076a5f31cd40d580e501ae199497c844125960e94639530d888610f2985c44309114bae6218bdb187e469c0ed92eaa613039406880d70cca10f40588bfd09ee300a983c36d255a1cd496991f1035648040ce805d00aa4c0c5fb5305874a110225bc4b722494c0e03292cca603019401b8076a5ff316c6198c03021206240b252fd8972318297dc4b918a94be61b692ad03564bde0c09289190910c62d58430a5af498462152d3854e4b4a966c0cb25971a843e0868b00ca486601f83f100ed47c639a847508e606c46c447358e6a11cc23381b11ae51cd607280e30bb617842ef856706da06ac9569201033a035c032866524321cd46728d77054e0fdc06592cb0d4a122c3d984430e6210f41f3839f1ad51cd690c80e501c6177c2b381ab06da4ab406b80650cca0ff439a91f107ce12e41cc839f088206b462a51f1a402067439887b30d4a032c15381ad0972310a39ac06501ae03940ce836d255a06ac90080e30bbe159c90c83fd2596176c2f081b119c235cc153848f01961494355873500ca19941f3839f0a3247c2965c6650e921d343d987170e621aac1f380cb07320e7c15392b78882336a90cd1c5035e06b4902c4b9189947160d881af1a692e2e3478748865b0db41968b8b23fa33ba5c5c32d01ca038c3358b8b24324a1c6844b8b865a2e2c67a51a58b562a2a214c2a7068a0044009816b085209725c5c1ab06da4ab4900832d199e0a9c0ce806501961a943d9873101ca035c3328d0507fa2e2c1f38399073e4ada5c5c0e501c6159c2b592d6865b0394071866b250e0cb2400cd870972317a33cc3fd06d7019433c432d86da47f4400832d06da4ab48fe92e7234a2e2c0d5836d255a48048fe92e7033a019406586a70f421c4c0d6832d06d647146218345187947160d5836d255a48048fe92e7033a019406586a70f421c4c196836b0d421f0437481ad234a19ac8e28cd1046a0a4c166925d029e4a3460b51c583560db49569201033a0d140c08255240946960d5836d255a48040ce806519ce06c46c491a501961a843e086e9259a09bc166432d865a06b40d8884998c247146c4432d83560db48fe92ad25ce20044c692f90b5616a45c5832d109206b461e84b918e947c607280d700ca19946b384411ab20e641d291f0971711dc97b432d868a199c3328a7b03560db49569201033a019406586a50d4e1ecc3d087310e260dbc5c581ad065a1264193432d86da4b2c62a4327865a0c9c8924b8b81ca035c30886650c4219ac333863317162e445408235087a11041e68562a5f306b40d8926318854bde23a81b11ab120060d88d35035a20046265207a40e35842368d6ca5eb34d40dd8c4ca5e71a8406552f1800e01da977c66b0bf94b9e96a82a119a90db60d6836ca5cb480463492c983ba456a962c47318e94b0e1fb848ea58311cc69652bf85ca099a90dd21b055a0abc65a521b99960aac69f51f1a592352225ac4b7096a44928e1c66519b613dc5a651b98af648a28dbc57b25912aae3328667068a29ec1b78a8b09ee13d42d48cbb17220cae1958513864a44921b6c1b106da06ac0ce80e300ca30f46208c5b0106144c95f8aab188646dc63082ad2372456c07980ed2582311a8dcc57b18a546de1b681ab187a06c462d80d701ca199c0718aab1886310413392bf0a26020c0ce80650bbe176c2b38c4f22b60a7c1728c46a2b746e41134aab86da06c462d92bf1882144c0d58c3d0106067407280e300ca0a945558c610bbe159c11386d70ede1aa40658c4f81ea315a555c36d18820a940d88c5b257e06ac61e86651556315427b85ab16a52aae28981ab187a020c0ce80e501ae0194332844118a600c400f8399074a15ec627803f07e20f9c39787310f861ecc33a86a5002a032c08380ed18162f6c0cc81368a27038c06b866703ae07741358c4286db4b9428991b722b60ca455582ab033a01948e181d906da08928add2e50a2646dc1948aab05560194079915b23e206c46c480830556199c90d8ce1068a282a90dc19d01ca038c06b86650cce09ac133803304da11048d684711acd47c603282ab065203cc8ad8aab010606ac0ce80e301ae4b9c8f884772585) (ReplayFast.packedGroup 6 0x68c04180650cd6199c06586a10f821a5438984b704ce09ac1368033087e110c89c815f15162a1c2e38a8f0bf20a046a491e78072027289cc44304da019406586a10f821a5430c86210b1e19ac04f8d49050202b42fc8935927a24e42e389349a9330045f28bfb07ee1e862bd836a896f058c963808303460d7490d806501961a943d987310c3218842c784f50cce33645c48ca70af62a1c1a18cdf07474c7c1d184b68e27023c041832d0cca199c673826704d609b401981e1087e329422191e7007a027460346db8ad635aa353c6671516188430c8a8f0b8e0dbe2c28a868657058c27b84f5258e068c04180651aca03d4195829b01961a9c3d087131a92336c1b792951a5d0dbe27b8d651ada19ac33383450db60acc1b746db89ee1b6c6b64d49a58e020c0d18d6501ea019414d80cb0d521dbc3d180d91ada2e443358667057645641588d2f197617e467c85e7151e173c1a18aab8af215cc892432b89ee359407a81631ada13d496381a301060cb403286671556352466d82a901961a8c35387c30f421b74389832b00e24adc6b28d6d0cd6199c1a2886501d2040c1b7c5f919f2179c547432b865a199c95b8cbb03ba0aa45c881a301060d1412e836f0b520caa6a4c0650cce02348ac826b1976075c156925922b52aae0b1847e8db7068c1548aaa82c7199436d8163011e11ec21e84411ab2110c1cc83a51a9200fc1f891391ae54c1634786dea273020c03280f508ce44e414d82c31a6a0684988513988ce03d42ed85df0bc2159c2459139263d4b36079846d0cf1058e36d8d6709f22e4c0b1808300ca35cc07a8465259a0a6c16082c3057a330c69a8ce103ba068406586a30d4a1f0c3d986dd0daa09748d885ad06554b3636d8d73065a199c966931b19c24c840d09304a6431b6c6b3832d0cce4c84982531d88ca01941cf931ca643177c2b3846501ea020c03282a701961a8c35287c30f661adc36e87310852356498fc065263b0fdc1f3531b8bb60cb43358667011a099c135802501d20ba42fe52cd8db6359c6b992cd25e234d298ac38f1a454bc619691bea59b1b6c6ac83f7073e035406d846501ea058c041806503424a0467082a701961a8435186a50f821f0c3d987450dba1cc41f385670bae17842458443084a1114223825b1a92300c920c26d24814a06032866722b209ac66181e105564be465051e181e603b45f64d4581e611cc2b786788db71b6c161829b01ce036427b86651a8a34b46978d31087a110c9814d458db60b0415b829b01ce036427a84f70346058c04180650cca4784940843d0882110c1d292f10ace17542f0931519fa354c6a280f308e64b3298ac1a30106019407a84692606032c6a186a108061f04989c74509154bc60d1808325e233f46a98d4501e611cc97fc3f106d54bc60d1808300ca03d42349303259232e2940c0651722359465d80f508d20774065915b0d461a943e187b30dba1b5412e82250a7a0caa8f0c6db057a037c0d192808db70cb4332866b25e2478404786daa3c34bc42ed91e109ee34bc8eb92eea5e3478427b832d0cce11ec95b51e1865a199433591e1011e11ec36dc43d0882009c36d51e1a3c20a9c98a84f70346058c0418065242a359408480f508d2032c35086a30f821f0c34587450d6e1b740b2931b1aca03d406d80d51a9e0fdc978931304ad478627b81a3010619948f092ff011e11ec0138440a62b01bc0b1832d0cca19ac97f82a7262a023c23d843d08821b6e07483a50db6118298ac4f70346020c0328d6501ea11a406586a10f821d1498a931b8bb617846a7931988d203d41fb93178a1e123a98ac08309ee359407a81a300ca11a406586a30f861b7435b86a10f821a2c037832d01b603546a783f725e2095c9898165020a052a978c06525e14c4e0c3866b04da4c4c05780b500b2116a989c66b0cce117c5fe809714d94bfe27b81a3010647849849281a5fe33628f0cd6508d24bf46a7416382c2058c8f0931305864a0469a5313865a199c940930586fe34d295bc37f1a5d478695b80830cca4c14047847b087a110c989829b058634c48f08d2ca62719ac982808f0cca11ec21e8441074a1184013832d01d21b6e07e86daa60b4adc27b832d0cce4a3c69752b789ee19943338345260a0094010802701be038413592b6a503020c333834519c202348ac82bd261209ac6618d6703ae07841558ca1007a35cc03280f508ca032c35187c30cea4a046ac530f81fa17f2982c4f7068a4c1466c8d4f2613199c04682bd04d600cc332847b08814c1e2b3915aa60b0d140b092ff88e613dc041832d0cca19ac97e808f08f610f4220844300660e9423092ff01f64c0c07482bd19bd4bf6032866719b635940469159057a03d497e53038106478607a83f723c14bfe333829b054203a413580fd199d4bf613583f7197607841558c9b25f3032c01e930e989f4ab466f432d989e0cb407a8d52a5eb4bf46c44c4f836206b419680f5189e4bae25c8d72a3e319943338735868a29ea1b6c6ab01950cb639a832d23e20db2968c3452597199c8d2521598b613dc62a51f18472344a8e2c4651af535c63d9867697ef4b4c90a473583560db49569201033a019439a91f117ee321463492f90552032a5fbd1c517ee35c290accd5055234fa8e2cbf723e21cd40d5836d255a48040ce80650282))) (q (q (ReplayFast.packedGroup 6 0xd0e041806501960cb4332839f0686470404686a30f8619d435087c10d92020c032866704ce09ac136801d005e075c0f08c87007a00540fd8107061a04ec6094343811a019419686650cce15ec29180e704d6075c8ad415d811a020c03280cb0cce0ac4954828104ce09ac13681d702ba353c35187c30cea1a843e086950106019464c8bfb007a0d0a0aec08300ca032c35187c30cea1a843e0869517c200f42b98cbb17ca0e7c0ae457380ca15ca5f0c6a30f8619d435087c10d2a020c0328c9b17c20e7c01c815d82ba02626a4c2af0106068403280cb0d4a1ecc3988cdb194e33642bd931d19bd34fe0b1832b240e339c046915906ba486c0d0808300ca032c35087c10d1635845c9cb9307ee35ea5c9c08d065a0194332866700ee00e401e8523180e32940739232951f1a943d986d519ce02348ac8ccb06ba486c19680650cce4b6415881d904d60894012802f06522a0e0a48c608e270a841558caa8af319ac15e928686df01943338cb919b2023415e922c86571994196832a86d71994195c47d0a45058e0b1832b06d60dbc8d98d348ae715ec8ad436f868a0dba1d1c66b0cce179c2fc8a8e86df2e246c4436b82c60cac6c4836f1ab211d4047808319c2456466182ad0af615cc1d18d3503420daa2b9c32b19c203cc38982b11a010dae2b9836b1ab115ce6ac83f71ae50dbe195836f01ea35ca289c58f09eb15ec541428185620a021b7c32b1ace0dbc69a8163065619cc1968667056a4c541bd43a3865a47d21b7c163065636241b792ad25a233821b7c1630656362423880830342019415780cb0d461f0c36e8cc306de33842d5834503ba09721b7c32b1986058c6c484710106068403282af019613e41b78d01074617946c344238c9644921d1c08d055e032c35287b30daa2e4c33391ab04da09a40eb915b044a15e42b9851286df023435187c30cea1a843e086950656020c032866705620a04133826b180609b40eb80390687479c04c842302bb057400a432b82c60cac1a183a306de13d407a91fd1a6113d61a1816306560e8c1b78cd705524b1c0d1808300ca032c35086a50d521f043d9876f0e8a1cc43d184f523fa33bc6968d310b9b179c6a485cc89eb058c963808303460d0c19583a306de335c154806501961a943d987310d421f043a284f51a7e199c54592ff1a930fdc49a85c7262d24d61fb808f0cca352227ac08303460aa427a8347126a34fe69891cf1a3524d697f806501961a843e0874507ee24d42bb8571262e1a9e2e391250c6a2cea1b7c1a301060d141b782b326420dbc15982a7258e01940658d3f0d421a943e087b30e8a1cc48db436f8d4e03d46bd836f01ea354c2b58d7686df188430c866706dd1a9e15386a6a36f46dc33586670bf233f49088a8ea36f199c5458665011e4b1c33585f9151e171c2f38cf507ee352698f83990a1e4c2c21f4d3f8cd6199c6848d7b0bf22a3c2f48d8e8d4f4b1c03280cb0d521dbc3d1866b0cce34fc54586a70b8e17d454746a78b9e17843534d3fa58e019406586a10f821a2c0388d611af60fdc49a85670462077c652803d00ed24d61fb836a87470d0c0b183a3126a34fc07980f51a620ad467e4d3f82c60cac1a183a3126a023c33280e708820e941cc829b258e068c041806501961a943d987312526058c66b80651a5a32d48db8d2a926b094c1ae8345058a1864310858f0cce24d45438a8b0b8e0b7454743a39a920e8c5c6c0f301ea34c48eb8cfc87470d0c0b18d4907462e3496380830346335c154806501961a943d986d5237219cc65a4b8d8ce634b21d1c163258e0d0c6a48cd70c3218842c7866726060e8c54392ff0af6475c65a43a38106068c1548065019613d41a383a31719344e696837b071e344a1d1c3a325fd2e361968667196a34fc1bd43a38d4a1ecc398832d0cce15ec1d1837f17194c0e196866706fe34c297fd1d71a5935260b18343068a352449a51f3874a03f42304d498cce2a2c30c86210b1e2a1c2e38a8f0cd617d249acccb0c3218842c78d610cce2a1c25bc56f1b1d0d0e1968667068612dc95691f319a912de0b1834319ae0cac04792c70346020c33284b7126a039c14d82bb056211046968cb519de0e942bd80f325fe34aa49ac4b702c60d0c66b832b065a199c389893524360a8c156837b195634fe1c78cb0926b1994047866704d600cc21f844304ce09b430c86210b1e4b1c0d1808300ca032c35087c10d2a479c6a48455050224d266bd1b51a7d12de1a18cd525e2058c6738ca7055a3364195808f0cca039c21e8443096d0d0e195808f02c64b1c0d1808300ca19941a180e7053611041d29303255a0acc66c8cd7199e00fc1f880f326214c0e195808f0cca0d0c073844100660a6c3339303056209a498d932181e603d467e531b82c61864332832b0c42163c0478441074a10f496381a30106019406586a10f821a2c49a8d4ca433143c53e49358cd6199c23085f9015a24d40af8a8b150e171c5474d4d80ca358490c8d4ca6070cac04786650686039c21e84430536336425bd30319bd0d0e0b18713096e4ab466c84f5255a339c1a18b898cd617d43534343a55a337c96380830346019496980cb0d4a1ecc3988ce717120d0c1d191398ad63392389c0f301da03d466f8cfd0502300225bc16306ba486c30c8665065618842c7808f258e) (ReplayFast.packedGroup 6 0x19943338429068a05ac53b8105021215ec54144298106068403280cb0f422a3a1f2c3e5085234b26a3c4691ab110a621483e502ba0cb41958d129a87040c0744d138cca188430c86671ac2163c5a68a7b16a622c42e3834516aa33641588b8c97cb019406586a10f821a2c03b800722b52e36333808d04ce0ba617480e896f3040c0e7442987ca10a46964a85886210ac66a844705022fd2214c3e502ba019421480e701b6057433286210c32199c6b0858f14f62d4c5a683450b8e336495f8b548853068423180e701b6020c333847b1a9e32e415580cb0d421a8c3e087c30d2a1adc36e87370ae210ac00484290d4f3364140826717f609b404e45718556035406d8083088611142238d4317f60a0402c8cd925da02ca1f2c15d0cca188430c85710656163c1f28cb51002335a1f2c5710656486c233815d01060cb403286650342032c08183e5011e1104013803101d20ac40a591a687cb1a943d987310d461f0c39b86190c42163c233815d01060f9498f86a724b215ec2158a6d8862111c42dcca705022f92353c6a50f661cc4233815d0c3218842c783e5263e12dc66543e58cca0f945a6457182ba199431086190ae234d465a81a30d4e335c2c788018af62d32353c46702ba020c032847b1a5e0e7c353931d0ade34e2353c72f0e621f0c3d987370d4a10ac0658447054a15de5fa828119a915c61fb8467065a15dc90d85710106068407380db02ba199c8d392f5250209ac25c81d70ae631022bbc1a101ce038406d846701060cb403286670aee032c15382ab1986329c25c826b188200bc0a5457788f6119c19686a30d4a1f0c3d986b70e62004498f825b0ae303840a6425b900215bc66184b9188100460d0815d010600441cf816b068a4bf20aec25b171a057227cc2c325e1058e161928682bb058c332832d02ba148a1bdc665068f023c220415d84b6058c23e815d1a5a19cc19680e70cce096c689815d84b6058c23e815d1a6219cc19680e70cce096c0ae8d3106f60e3c68d415d84b6058c23e8cd708f219ac0ae83470bf213e48fe8d2f19de16ac95044f982c611f433583470bf2096c66b815d05520fdc23c84630106056c03286210c32199c2c785710b5613e40658161151515c6196806519f249645bc44f98d4a1ecc39886a10f821d141fb8665263a15ec65585190bce216a1a3c25b02c611e41a38d2f239e345a1a3c34704b6058c23e8cd7259605721a3c16308f2039c12d832d0cce4adc231808304b6058c23e8cd702ba0aa4032816101961a943d987310d421f043a2834707ee199427c931d0ae215dc28c85250d4e123a0aec25b02ba4ab48fe8cd482bb058c23e866b02ba17e41fb825b19ae11e423180e701b6056c31086190cce163c289826704da0d0c0b0923b0af60e8c655434394c2020c032834319f2179c8d54a6185460ab4655451380ca01cc6678ca70af62a120aec25b02ba4ab46a3415d84b6058c23e8cd708f2188430c858f02ba29842898a6d0502351e8eb8cd494db096c8eb8bf48a2719ac048844708be144a530d2592475144e3338a6c82bb096c0b1846301ce020c196866702c2057c289841702ba0a0466a837b071e33420aec25b02c611f466b847908c62fa40ae8be48a27096c0b1847d19ae11e42318cdb19760576156815c882f00e4223809b0d2e1f0c3a38b8e84b7096c07a8d5302c6096c07680f5180202240798cfd23820d14075832d00e6199431086190cce46dc28f91f50656144c6bd858f087a32fc22a85310af6351c20b8a60a3eb01c415980e8a36f058c23c91b68a270cac6b28d7b0b56144a8e0cc010502337a8dccce70502301a8dbc25b01ea03b407981631932359467e8c0105024b4466f4d4987fa35da289c6210c32199c2898cbe9a8f0fec1f88d4684b719940b1832d23ca058c196866504b6118c291432b8c4218646a4425b8656096c8db92d11a9d46de12d816323670cb433286db0a45456603293068db711f46b0425b86560a9c12d92d11aca0fdc04181a100ca032c35287b30e621a843e0868b22721b6c98f513980ca002403b485b8a4a123a12ed2592591096e0b1866b10b6097412d8d6d08fa34fe160928684bb0cac15380830342019406586a50f661b5412e8cbb245215bc6b5485b86560a9c04181a100ca032c35087c10e8a058c196866522720acc12d8d6d08fa176c28f85e11aca1494961425b86560a9c04181a100ca032c35187c30dba1a843e087450d160d140b1832d0cca199c69f83f7171e110c21284472602216c12d852304da035423e80b3180d44e60b186210c3209746b6847d1a930adc941425d86560a9c04181a100ca032c35187c30dba1a843e08745068a058c69f832d0cca2e3c212825d0a46077423e8cca9a7f0cb43328523193311f46bd4b8f8cca0fdc96e84888657058c5c7832a97c3119c66f4b8f8cca0cb48f2432b82c60cac9038d3f055e0684041806501961a943d98731171e4ab466d8be119b1321e196921297c34ab466f913926392e3e69f81631a922f846a781630342020c65c84f9055e0194065832d0cca4704046866704ce09ac13681d703c21a943d986d50d421f0436482af00ca2e3c64c803d03f6089c1128aab85ee2aaa5f0c08d055e020c0d0806501961a943d986d5065a199c1a18cbb24b2089c11481d7065209ac62a80df0299)) (q (ReplayFast.packedGroup 6 0x44698816307ca057433588ad1002332a456c0110852020c032816324360dbc1f2815d0cca19ac66f85f91af622b49278512915b023406586a10f821ba4333915b03ae4b8c134826d0599058e00881631aa510a60d08d3082c7058c1f292d50022020c0328cbf1a6207740d0842922b5058e1b780110cce32fc66f8d310556023415e82670342058a400c5f70cca2d4c310861916aa171c39bc58716990dbe00883e519f90046008846708d646cc6a34343868a0ca4502401180220d0a0b1c26d010601940ae92e3235900461f2866b02c617e4008815d1a7e35821a1c3e5002233d20b1c32d0cce4a3c008815d0cca199c0b192ad1509058e0088163065a19941a18a6d002234b41f2866b0bfa020c032801102c60a8406586a30f861adc1a1815d0baa0dbc1a2816b001e456465c436f8022058c1a185db057a2d3c2078ce486870574041806501ce11f45418cb91a5a0aac06586a10d4a1f043d986e90daa0d0c2b385d70bc24b8c169434399720194914836e82c70f9467a401187ca057433286210c3219ac00885f902c647f48da858f1a7e2004655416386860cb43328a6d0022058c9568bf702ba0f9433585f91a9a0d0c1fb808300ca199406586a10d461f043e187450e6e2a3c66b8cd50bce10c4456848b261a34ba547c01102c64ab45fb808300ca032c35187c30d6e1a843e0868b02ba0f9433585f91a9a0fdc5c98345151d2e4e3328bf482c70f94008834302ba19ac2fc832d0cca148c0b18d3f25ea01bc5c94d3f8bce144a5c9c32d029a4bd20b1c6190c42163c3328cab10023422008c34307ca19ac0b183e5068615cc196866514da00422b9c66b1a7d00461a183f707ca020c196806500224b5406586a10d461a943e087c30f661a2c35b86d5151e0d1465a8be52362159c2ef80df028a0534626401187ca15cc0088713053e32d2008c57306860fdc041806501962d3c98482bd25b600425a7c08300ca032c35287b30daa1a8c3e186b70d421f04374868b02ba329c66a8be500ee159c00280070baa05ac11285e106be0b4a2b9c3e519de333c98482bd234d0d0e1f2815d0cca19ac1a192ad0ae647f42fc8d4d172606845418cd719aa11e42f38d2f0b562d3a5c9c15d07ca0d0c956857323fa19ac2fc8d4d17ee0fdc04180650cca032c35086a30f821f0c34586b71a922a3c1a28b9319ad2a3e0ae808300ca2a3a6a6c6650cce4abc53d4d498cd617e43328ccf17eb339c5c9c5e716a915ce073832d0cce11f48db80e7065a199c1bf857294c3340425c8c468ae711ec07383e501060194335857325aa44e22b9c47b06864ab407383e5010601943358cd5199e0a8489c434387ca05743358bf50bf20d0c0d08cd70a26179c6a48cee8a2719945aa434387ca2fd433983e517ea144c1a183f704a60f94289815d0ae647c465a45738106019406586a30f861adc35087c10d1605740ad8be500ee15ec0028cd7257205aa289d21b14c246d21a1c66b07ca039c06d866702b60fdc5fa851304ce09ac0f0829904da00cc041806501961a843e0868b0e8a15cc6a6847f06862e4a6a6c3f70cca10fc22184550916179c6a645138c3218842c7866b0bf2144c6734573995647a468481d90ae52fd6073832d0cce11f45fa91b786fe2a0a5fac0e7065a199c1bf8bf49a930cb407391be97eb11ec07380db07ee0f9404180650cce2fd46a4826b03c2469c65a8cef192a0a7c97c51a787ca020c032866b0e2644e606580110ace34ae2fe85d697eb11ec06a80e701b60fdc1f2808300ca4b5406586a100221f042b387450bae17842458a77088634bc6778447088a46ac5fa92411a55352606a80e707ca020c0328ccf19aa329c15080cb17ca1a842b387c10bae1a2c37485e100ee0b3c01c803b04da2fa48fc8c169a2711f46b94a6d8a462a0a440c44711010f961f282b3065a199c1bf8a6c88630e7c2184b8f8cca199c53d4a8f82d6001403b4a859a5a1cd466c4a838342068c69a4a6d94da0f949568cd11a1a29de0ae91f094db08e41f240118d4a1ecc39886a30f861adc98e931f002234ba3d0d20d01951b6e15291b087cb0f9419691d487cb0f94698815d065a199436d84630a46118c3d092c71b1211d468947a188c60caa36dc3e5197e068404180650db60cac90d80cb02ba0cb433286210c32163c68988010f411b6e0d083e502ba020c03286650cce036c07386db2436032c35087c10d2a1b2453d834519be4704954826b04ce00e464f801d005e075c13681fb01320c340938187026a30ba3d0c15d0cca199c39a8a8e8db706841f2808300ca11ec6b28cbf1aa60e7c15580cb0d4a1ecc39884291a920f9a214c56f1aed0f961f2842908c6321a214c429196a0f9419686650a460574041847d08f234b466b8d2f0af60e7c98e8a850d4f1cbc2b8c7c30e6d10a6214846308ce11ac1958d6088530f9419686650852148a217c08f087910a60d083e502ba020c032847d08f2486c06586a10d461f043e187450e6e10a465c8cbb19960e7c5368b8e8853020c0d0806501961a8c3e187370dba1a843e0869508f2039c06d815d0cce10a41fb86db1a9e15c4217842b0b56002435344298106068403280cb0d461f0c39b86dd0d421f04345861908fa18842c7847901c205742148d4f0ae244e421544298106068403280cb0d461f0c35b815d065a) (q (ReplayFast.packedGroup 6 0x44632808705420f9463f8d451905057612d832d0cca199c06d815d235e06140868a8f04b6199c07380db0cca0cb40ae8185005e09ac21e810d235e004423e83e50682159c1b7443da5aa4b9c667436f94da35dc66f8d6519fa021496643418cd634aa0aec01108fa0f945fa846301aa039c06d832d00ca31ac63b8c7918ea0a84043836f02ba0fdc0658443088a111c2b386a118e62f742eb87c100b202cc2f0874504da123c93d85250702074a12dc011065a1994333825b18e22374045929884b7096c19686650cd60d0445692ad056612dc617808f087a11048f991f4915b0d04008832d0cca199c4568c87011e110463a80310309321e456825b06820cb440084b705621994333808b065a061408691af126a11fc62dc6650cce022c1968185021a46bc00881810b562f8249ac6650cce022c1968185021a46bc54248ad86820cb433285230c32096c310858f24360d04008832d00ca19941f288ad011e11040188399074a467c6398c8524aa0fc423a83e711a21cc43d986a517ea032a456c25b068200440c0832d126a22b48d784b7056213e461d85ab189f4bec6b34c3ba35e4bd249ac25b00220f9490d834103020cb433286671876022c8d78185096e043415884f9126a2a1425c9202987703d49038011190a319463b857b02b912de3328667096d30be00892f6915b004463c434186822fdc4568d5297ef039c06d801103020cb43328667193211e463c8d65030a16ac017826b19bd22b61a0801118f222b46b945a984d62fda27cc6190c42163c39685a886830d0427c4a8f951e314a5fbc01103022f8454285ab08fd2f86039925e9003004463a43418c32096c1a0842901c2199433380db065a0614017862101ce161411844298cce039c06d8665065a0614017826b021a46bc0088181085211e440081a518c231545c4c5ab188520069698011030229b439688010af62a166308a77829e30ea536c0f508c6057423fcc55029e30aa214d1af0c3218842c7866701ce036c332832d030a00bc13592d3021a00c48e9818707ee03d42318011030201941f2847f087e110c49a842925ae021406586a10f821a543a2848b171e095404f8a6d0b8e47bc6034a6d8cca2d3249acc5b029e30ca214d2d307ee03d403284290e5a02148ef472d99ce15ec65344298c3218842c792d301ea01942d48085085116a66538c43096b0ca45294341802206045c38c850e5a4ab463492890b5211e463f8b89068212d2396c011190a0abc1fb80f508c6060433286210c32163c632857b0e5a4a2423c888116991cb6008806505021cb45ee488180223214632857b0c3218842c782af01ea118c03283e508fe31fc468842981961a8435287c10f661d14398893484b7004419686650cce0adc54282b700220cb4332866704b629dc12d8429002222045f082b714da176a5f0c25b06552206332866b011602240478bdd08be220463b4a6d865a0bbc8fa425b802213e412d8a6c89f3036c5f0425b802211f423d84f904b64ab4008847d07ca118c07080db17ea0adc19686650cce2fdc8d78185005e08c42b3815d054e4b5a5fbc25b255a004423e83e508c6035406d8bf5056e31a4153836f02ba110c22284470ace31cc5ee85d700b20b94059425b802211f423d84f9002211f41f2846301b60adc19686650cce2fdc8d78185005e09ac12d82a718530aac653425b97ea096c0ae4bf7802211f41f2846317ea3194155815d154f15bc6414429856e004419686650cce10a4542cc71011606140118d4300222a9c46e442997ea0adc008832d0cca199c542842914ef31e425bc08b030a008c6a1442997ea2a14008832d085212dc63a808b14ed12de5fa8a85065510a615b8bf5150a176c2f084b7054e021400880650cca119c1fb8c8707ca032c21486a10f821d1498c848b18fe359c221808b08792fd6008832d01da03d460091ef18f12a16008847d07ca11ec23180db096e0a9c15b8be1150a29b25f0c011065a19943338b9398ea46bc5a7c18518a60434547c14f18512a16008842909f331dc6b391af25f512de15b8011065a13e49568c69011612dc53bc10323e912de0088c69235e310c045847d19c212e425b4735a3c61a2a27cc32b150a0adc00880db08f611f439a84b709f20f941558a76950b03b407a91c094ef118c15b8011085229b663c8d13115b46bc25c8c56896f004419686650cce31d425b8cd88e6b004419686650cce319425b8ca689f3004419686650cce31dc66d84b7a4420612214c011030210941b743e5834a06a462d91af18fd0dbe04383f700ca057406585670d42175c3e085e12625057603280870cfe4c72008c01101e603d467e91d702b9058e66584b71ac105760ae801101e603b407a86650cce33f46988735238100461f280110ce613e4008c16308c60cb433280112582148c69a401194ee00420b4d2e325c100460b48163002235ec23a8d5282d3058c1f2816917c233620b4c4630af1058e1f281630ce613e40b1c0111a6229dc0b4836f07ca058c956815d0cca19ac67385f719ca17945aa4169802210a4041806506de0f940b192ad25ce032c35187c30dba1adc6278d3100220f940ae80830cca199c1a2885302d605a40078107030e095c136827104de30bc6008c9f0ae6016c06a80ae82c700440b18a771a6120069368cca82c7) (ReplayFast.packedGroup 6 0x1cb46658cb91986331c27b856b14711cb6332872d14723574424472d89ee36246ae8a528b9b481c91780110b9a2efa352c66702c6023415886a504d505763338163011a0ac4135872d08fa057463f8c750d4a12e461e415d82c61cb423e8667011a0ac4135815d1a6a34b435292048e5b199c04682b104d600945c685da82bb058c04682b10cce09ac0ae86a50e5a13e627c8c548e5b057491780830502199c04682b104d6075c133826d25521cb4084880109ee22061708168900335cc6ac8ca118061cc61cf8043088e03c404e80151ae21a62396c66b08be199490a8c5717b61b462238af88d4b00bc01281488b9b00445d38bc317462e5c1558043088e03c42d6d243013913d627b92150652330a0b1c01102c60d0e3528bb482c718641a186210b1e16b497b92250cce0d140b18cbb18aa35b492c8329140d058e2d6834325ee48941a281630c3218842c7866709ea332c2d5898d19620e5452f44f58cce0ca46298c6109e613d20b1c6190c42163c3338a09140e16ac0b145ad8686489466a8ca718860ca4310861919b2163c3968a52868748941a18c3d02ba31d425c8c7e868748942d6815d06861734352c2451a1917360ae83450d4a48542e684f88d4b19943338169140a0e540a28c4a8b9b19ac333921509ee330c6ac8329141210942598a031afe117c22d804d03a913e627c8d4e868700443328667174e2e745da9133068516b6621815d24c516a616d80e8896f0b74074448d868a199c8d28d8909ee47c223fc58b0bad1106310861919b2163c39691c2885310a415382a5196910a66148cd4882f2e7c1228c6e868313dc0b4432d84ae003c0ee816b197613dc6614325a54e175a12ec47d0ae5096e073837e82bb11f4195401180224a54333832d06fe0046008815d11ba31c4332866701164a6a0aec25b00220cb4332815d04ba01c4956843d082e0c94332808f00220cb4032866b0cce0d046b08cf518ea33640798185010a00c4220843f08c611e422180cb1aa617e46ac86a10bce34fc3e087450a1e12321a0c665011e0cb4032866708fe10a40c284b700620434220843f08c611e42218a61150a0d04065808518864b3c67043418d421f043a2834107ee15e62f3848a8853004419680650cca31ac61e9201190a03cc23a80cb0d421a9435487c10f661dbc3a287310f4610a425c852318fd11fe008832d00ca46bc6359201190a03cc23a80cb0d421a9435487c10f661dbc3a287310f4610a41bd8031029510a60088c8508ea31ac079866b08f231e42fc8c7f0b9a34fa20bc47b0ae50976332815d00220cb412e8325a3ca0f9212ec66502ba023c008832d0cce2e4c12d815d0e260974332808f065a199c19291af030a00c4220842908f20d069758c56864b1c4c12e801100ca32146358c6524aa11d407992e5064a0dec1d28c7307e22f9433e800b044d0c960088c8508ea495463286650c3218842c78479064a31e444088a884bb0044196806508f64c241bd8031074a467c6398c6b18ea3194634803f07e203cc03b868b0f821b44553922882bb057412e92ad185e1994333808b065a061408691af08fe057412e92ad185e1994333808b065a061408691af0022060495684f314ee16ac0a78c1684bb097440091af06820694629434184ba2004332866701160cb40c2810d235e11fc0ae921b04b609744008417068211c48e24341a52e1994333808b065a061408684b7235e2a142bc8341010e019406586a50f661b5435087c10dd21a54136801103020b3c8d685c725c6456c1148425000e0764194809d187e0a145ed4579988e053c60d44178cca199c045832d030a04348d78c5b150909760ae825b04ba4ab461784b7185e1994333808b065a061408691af240e15e423f8665065a148c0438011030246bc27986650cce022c1968185021a474c0c38bf7082e4a2a2bccc2f235e00440c08c4f09e649842d592f489e72e24630436f99f2333c2d58d0884bb057412d801109e609741f28a6d08522fda12ec25b02ba13cc332866701160cb40c2810d005e46bc2bc852302ba096c279808b235e1994333832d030a00bc0868579115a057412d921b09e646bc2d484b7240e0974530929704da0dba2d4c087189d13e625c8d6686df1864310858f00ca30ec8d6857b24760d7c3d0425d89e6022c8d784b70cca199c1968185005e04342bc920700ca0dbc27c8935010a09722bcc66701ce16a2279c6190c42163c008866b190a31ac632857b0bf231e42f38b7c864b023400880650cce039c13581d722b6089c1f2867d07ee2fda0aec25b02ba15cc19243419882053c609432584b605741a08325011646bc19686650cce2d3a192c71300220cb43328c7718ca148c008857918d207740c085ad010e31ac0798b8700ca199433383e518fe4b148ad80cb22b21a942ea87b30bc21b548d591b104aa19241928a7b09e644921a0c15d04b615cc0ae8341235e29b412d84b70cca199c045832d030a043494282bd06de11fa536c011065a199429183e4896f0cb48f791e086df0e7c23680870e260cb48d7806501961a8c35287c30f6619d436a836f096e22b690f8c40896f1994333808b065a06140868105235e01940ee80150076302c19491b086df1994333808b065a061408691af17c10d060ae825b002231dc2b9825b002231ac19686650a46))))) (q (q (q (ReplayFast.packedGroup 6 0x17e425a448d81964ab40088bab047a3342196c0cb04760cb21b5c1ad01d10d0601983de865b004411c8bb282c32ed411e8d0c82bb0fd491b40cb8cd605740658c6b02c231e41a08c850bf2179c6428c650c4218642c38731190505860658c6500d231dc043815d18e21c4c1f28c7f02c2321463b808718d600445cf81810cd617e463c8d3f01ee12342f384250d422c4c3e0845f08b61d1402681d52282149c63d416198fe4b1463883e518ca01a43898c6b00222e7c3358c7901ee123435087c10e8a0584637824318c617f464181d90bd2456c2bb856701c6175a0b0cc7107ca31ac0348c7f091a1a843e086e901ee0e0416985e91905032e0ae866b0106032c6978cb519de0cb466b92a31a6217e407b816106d634320b0ccd7196a188430c858f1a5a34fc2bd816124750dae0088bb5048632540ec829f00d21f248ad432d865a0d060d8836a865b32d40418a831a6a11bc6868cef00222ed41218c9503b20a7c034866b1a6203dc8ad8567065a0af4695432d99de03dc64a8cd504de46ac2f48d3882c70af42ef40cb8106057400881a10e26058c1a081b1065a2efc65d8cf91ada3594034846b01ee179c06586a10f821ba43a285130aef03fc03681cd03a648e429285768a2749dc67c432d82ba058c1a081b1065a173428984710cd617e438981a1010600443528ba724a632fc03680ff0bce07340e992390a4a01f41f4848f0e9a1c5c35588e306551a960ae8163068219ac2fc832d0362173428986210c3249aa2e6c7130342020c6848ccb1af601a423280f701961a843e0874501ee00445e980ff00da07340e98d8f247214942f4857780fa0fa4247432d8cd617e438981a10106188430c8381072e0cb42898587242215dc9298cbf05a61bbc3b786a9245e0caa2bbcd5d16f9144e33585f90c4218646558cfd0b0e200468244b58022199c5d58bc3068a16ac8fb432d870219940d8801117a634246658d7b01fe090c23280f7194a173425a8c0704da09bc91e8ce703920cb428f434182c605741a08d6d19f232ec31086190cd61ada1a0c6a502c605741a085770a26330c31086190cd617dc2c386d08a27188430c866b0a250d061a08d888d4b058c0ae86210c3219ac3528cbb19f235b435bc5f70b0e1adc6b546a582ba0e5c0b186210c3219ac35286dd1986144e2fb85870a251b7635285770c42186433585f70b0e144c368cd870d6f179439845138cca13dc2898b530b8e2d32352c0110c22199431086190cd62f4c6658d89048613dc2fb85870abe363c35b832918c206b435246b7947228ec2c88a368d4b00445e9806d0299173665280ef04ea12d22bbcd0109ee342465586650c42186490e873689eb09bc4ad44b5999601a48d6447f8a9e2da2196c069011a199c0738c9904ce09b48d4428180d2089a0b1c15d02c60af412bc6210c3219ac2fe847e82c7058c07280e30bb60574977416382ba058c66d834504ae0a041a28cbb00d233e438981a10106359c19687c30d463594246c0f708d2032a196c011177e03fc04186b70dba0cb4136923d251a061c2468c2a84af336c67c866b0cce0a545fe827112b9058e0ae816304ae0a0623e828084af329c1a284b51985058e0ae816306d6095a195c46524dd0a0631086190cd617f42c585d484af01a438981a105020cac1a281dd096a35cc2328256896b13dc5c7425781fe020c68080f701961a8c3e186b70dba095c136923d251a061c619848d820e0592195c04d011203fc03687130342020c3358ccf19c2337c07b846f09ee032c24686a104861f0403e82930e8a0fa40598ce5088617a424542818cca19ac333829508be0a041a284b5065633f46b9827109ee256a25ac66b052a19943338bed180613dc4ad925d048612361cb816886571994333844712ae29a413884f71a010a063328be919c2337c27b86d082c71c4c0d0808300222e9c5e18bab175e01a407b8465068a077406586a30f861adc36e825704da09c41378b971746022402b928d01f62e6c0578107030e05920aec66702ba035c071819d02c631c463b8c65010e01a4155832b25ee3214954828104ce11c46318bdd04da010c24685ad01e231e2246c44718f10cae072832a888319ac2fa8d7b180e363c20bc44715f9058e0b180110685058e30c815d01ca0cac310858f02c632ec6b69259035a105a0b1c15d036211040ae80e50656038c06b8667091a058c27a8266888306b40ae4417896a31520b1c44119c105760ae8011082d05760b182530b9a15dc9548c95008632d4034815d254634bc041921b0cce0234158826b03ae34b41cf86a5189a04240cf80150cea1f0c35180cb01e234c2400c5e30e6315b45be472d900229542e38a588b9b05740b182810cca188430c866b0b1e1a94396850d08be17345c88cbb18aa35b492c83291472293c510849922511736335828108be023495482b10cce099c136826b010606842e686190c42163c91781d704a61cc4424885b048a32c242dc66b08be0ca462b8bdb18a6111c2bd8b0a90930a0412988011102216c4248cbe900319944008a38910315ec6a98bfb1093111c5134801949e10945104731810631846bd91b925b2358408487308e5b1864352815d0c42163c3968cbb18aa35b492c84b48e5b199c0b1808d0562099c0ae86a509eb1cb427a88808e5b1864310858f0cca) (ReplayFast.packedGroup 6 0x3b22440c56f0f52491a42dc39b07cd2126161837c8fa700bc08a831f043d1f461e785bd0f9f45a42ae47cda3021c02289c271053a02143d180070a251f2698280768f870ea41d3862c8f83068c3b547b9865e1bfe37f86f2851f0a3c33746df83f61b3436f47b381de010c13a87a28f631d0438847af87d213b221ec05508791eae11487a9a4620f9a289c29d0a251e8e040920e8f4301a48ad479d80d21e823cbc087259919f6035867c8f23021494f4431810e10c23c7c6671621095e07382568f1b119c98f47878102479a3c0c40d22a9198e31c866280ef019403b45558c6615520b2c08302c908960348224813b020404e4259810a09620b3c08302cd05ae041816a87cf01ac1f3409981020262216c087085908a603482288857021c215409b8102026a04fc081013d1dfe242844c862718dc18943118c6e0c4218ac637062912ae31a84aa895f18d425744ad8c6a12b2254c6350951195631886548cb318c432c44a78c6a129a2abc6330aad154631985508aa718cc2a947798f721eba3bbc7b90f0d1d7e3dc875e8e071ee438146af8f721aba3b7c7b90efd19de3d986768d9b1ecc366476b8f824bca338c7c10ce11c963e0879c8e471c94391470f8e4a1c3a37ec7250df91b9e39286e68d8f1c9436346b38e4a1aca3b0c7790eed1d5e3bc876a8e9b1de43b047458ef21d5a3a0c7790e811b163bc86c48e7f1ea43cb473b8f521cfa39bc7a90f0119ee3e9867a8e631f4c3c847178e2e1e3a396c7170e991cae38b872a8e2b1dbc3d147138ede1e3233ac7c30ce91b2e3e186ca8cd31f4433447118f9e19a2377c7cd0cd118363d8860c8cf71eac30640158cf6005233bc677002919d633a80148ce319c400a46e3868a068415383688db701a436d44e18c6e138236ec1af24f11b5e046916c8dab02348b246d1811a459a21cc08f087102de04480b681670224059455f8c76157a190c63d064110ee047843a887f023c21f423180e208c2135c08d04d5098e046826284cb02341324267811a099a35bc08d224509a6046826886ab199c1aa45058cca1412283c6650a0d142633285088a071994281407d80da01f2058c089016102be04480ae816b022405a414b80de052a2aec63b0ab9159631d85648ac318ec2b045638c76158a18fc63d063d0c8e31e8322863b18f418e46618c7219821adc66706b50d5e333835686a7199c1a9417f811605fa0bec08b02f9060e04581828a17199428544f3811a13ca1f2c1a107c91ad632691748d5718f48a841d580a60752354c07122191a960088bd28d4700445e546a180222f1a34ec01117851a5e0088bba8cbf00445d7465d80222e9a2e6c011173916b60088b9e8aef00445da451f80222f3a21ec1990879144e645825889f316f433744f58216052225ac7a90dc5110633785bd066a087a21ec0fb011202c488e80ae829301bc0a444298b820a4a0a6c06f035a05321d1d12722150dbe0d88531039d0cb629881d0865706c429143258a6209760d88520844f455c29041858ede1c520c0c6d50f661c420b4c7170e75032e3e086b48143028468b80cb01423432065c0cb0356474c0c991ef010e056c8d780a103020c941cb832b02d2109c2128185255a10f46258067034a089c11b925d1926307c5f8804701de16b2113c325014233aa0c2c0cb02b646bc0508181064a0e5c0d591ef0cd6097422f832c81430c9406591af002202845df8d2f19f2315411e82430e26019c65d8c9b0652076411286d70ede1a740d591ef23a62ff40c38161810203bc13a8043013102860ad8181235e022c30886650c4a19ac333808706de01b411e824302c206ac8f780ff23a6061414c81870326006c94b832100fa10a411380a124ba0e8c1c081c9227a021c33281a5088246b4231846f084e147c661832912a1110607b80ef18010e8e308861903a60cf4271865c814310a4335829902c2021c3328cab18362fb46478ccf257a011c13981d9044a254436b84250ede1a74050422782c231046238c5f187e2f6c605925d03b203bc02080990d321a5c3d987c30d9a1b5437581fd044e1644167436f80222ed4195c0870356474c0c9818723de46bc0088baf173a49cc5cb8b9b0542019c0d2804106de026434b87c30d460cac5e1436f802209b4138929717550c960088325047208ec5d9434380620f7a192c0cb00220d0c04586650cce06ac0c2802f09e6040c8f7815b030246bc1d1825d064a12d4335845f06dd0c9630891af02b606040d591ef07461864246865f0c420904335855f04ba0b6c1768325254e345c335845f0e5a11021d1c395048a0e8a279c667249512d6332866701160614011815b030246bc33582b701d2117c23e84f9065b0cb40b4425d84ba312a246c01117650e8e0b480110cd62e9c5df8b9d0652109422f8a2686df345c0b484f3084a289c1948ca70b56332a196c425144d09761948cb082c3019c0348c40819700440658161173e08f46374161819600440b080cb255a19ac196848d068a12d411e82370526345c27a85fd04ba0dbc69483a31a350dbe3338d0506de342467e85e3151113d61a286650cce33ac69184f712b609bc64944b5891a0d1419680cb255a004425a851309ea08d45d944f580222ebc332866b0cce2e8c14984f4829306b40a445138022097489944b580222ebc5df866b17a6)) (q (ReplayFast.packedGroup 6 0xcd4405c019011200a404587e18276066a220d197225d0dbe19a833b01263b646a38029003204d41ca839106de11043f088171dc11f860148019026a02241a288171c9609c478347d984aa2102220c391072a00a400c813504da0224046802b0fb2202c0938c151c8a3bfc04b82751062110477547d98052006409a8089011a022c3ec8e89102e391413a8d891e063bac19482351de91f667378f391f2e3e6c19482751f2208d47c6436f8112023404587db0fb20bf41b78ee5069a39bc7cb870904ea45bc606436f899e051477280cd011e02340458f531ea20dbc2838f5509ee1f82772c2550fc93b86044808b1c7e09c41398ee5047e3b82363c6c70cd13a26044808d1d12062477f4e9d84e609bc74e4e799cf209c47e24ee7811e022422f4ee384aa237a76cc0d901ae023c1bf80a0983718c426987110f961d1460d4ed58f8e44ba768c4d51cd7125c2544d8f823e066a6c4cd8907223b6240bcd8f0252049c40b4d8f8fb204b43ef4d899daa0d147684d7f8c9645f2451c495098a12a2049c861012635fc3f4815f115e2114047808b0a0e142428684931146361e3258145098a04a425d9173095135fe42282fd0112022c19a88230c6e066c08f914a98cf12a43ebc31106cf1bf43ac409381261fa41b38365100a0e54044808d01161f5c46c82551cde09d47cb47d7811202340458e6b1f1a09c47c74367866a0224014808b19aa066a1b2c089011a0e54148409381260d940c3808900520064046808b066a04d441181271c7e3b841398ee286cb061c044802900320234045823f066a04d441181271c7e3b941388ee28127211417e88051afe0d941b380928843126488d4093900a02240468c67100a061c3eb8381011e022403f802900320234045823f04160a5409a88230b82049c46c88871c7e3b9c7728093084246b26bfc089011a0d2c384916f05c20a440f98c0d066a208a633c2e105212886046808b069a319c5104d7b8b760a526bbc255069a16c46b9c73f0e151e9e3d386ee9ae31bbc39b85509adb212c1af886e9ad700e45d9c46d1765359e34485b09acb14e42ce85529ac31c1c3804d5da24e13f26acc63d0cdd354e3de91149a9f0be48a546ff8dfe0cc26a6c64505fa0d7c8c54d4986be460a6a3c02901ae052a6a2c4d319cd34fe34286ee9a731a0c25346538c62194a69ac059016534c631b91809a5f09543e29269069134b60f681ef0c5934ae2878c8e9a5314c42904d2380d207643384d1b855606a45a44d1783b207ea689c1af01d13436229866e9a13040c682c1b101d1098e158827f03c2098a680c3950722413267ec05100f92b6e2d0859d15b52b562cb859b0b262b5267cc49709f933d629c855499df111c2228e4c99d718c4673c7c72229305e60b911499cb45ec3ca4cdf81f6394a66cc26f2499335e01c8447013533461388cd099ab016c09d4cd1813248ac926442d8b5610b2667c19f02120592665d2a50131331e04682bb01d1330e33a868c997f076c139924c9977029414a4259853a076c1378258997311d42b583e6836706cc089814a996b06d41a882bb06e932ae1a886d0994f0a34652c0fd01651c768b7871c994311f489a4c9f8a6e154a64dc495097e12a264cc5370cf5325619c831e99270cec89f413f84160c7209cc13f003604e2647c7650ee614aa645c2bb06f91b1e363818e990f18d4641c683095131fe2a8876f0f2931ee31a868322c131e634184ae98e716dc2fe43e18c6e1bba1ebc3d7003e0f82638c6210cdd31be02c845518d70e941ec4c6385ee318637e830e98bf18a42b14c5b8f62114262bc30106b1301e0408085180d315610c83208b671f1439885b298a70bb42fb4c4f84260c8a626d17b094d312e3778c478e7e16d2620c205006930fe2618c29095130f68bd87089877185c3374c338ee614a2617c1770a0930ae2a2803498531d143de917e98371edc254860322fd113e2a2854300690ba63d8844e85b30b641744c17a31a0e1a609c1c7038203a2605c7b72231301e164827898071b9c13d4c0189862f4a5fdc21306391b0693486c097ef18ec3374bf58d8e19a25f8c7c505f249a41a646538f8e194a5f6c2f906992f9615e8be183c209925e5c08701022f2a5eec087010a2f0a5edc4c90c6218fc5e9c7c722fd2f3e1708396979712142274bc78f6e45fa5e1c5390b692efe24b84fe977710bc1a383a508c12ed65dd819f17692eee5dd8f3b034e3eb25ddc1a5034206a479e4bb5834606847b84bb3873e0ff45d7c3e70e6a01da5d5c03f01e6102403b4ba79d9615ec7614ba3809a02c25cfc0d501a6176a5cec10d0356064c0be4b8f82062e3c9114b9b8c1e19ba5cbc1af03a52e4e01e8076972317cc1794b8f872a4a340cc8055051629a25c6c2b505e52e2604282a723b52e1e8e48280969f1f0c1ec4b11a28a14ca57ec61b231d2a9e37b8312951f4a9404d436b80de0daa544c0e303992a162dc866e94f70d140d0816494ef0dcc0744a6d837a293a534c137027e043c18e4a618502004c1f34a5f88fa2632527c2c3228528ee225809a947315bc7644a3787ba16f422f4a21a4d21f12504c03307b5281e31c866e940b1dac989498d858617724adc02f043d255e09882030069254637b830e926b14c48ba48e3867e05920f2c1e5043d23763478076915b19ec37948a98a9e) (ReplayFast.packedGroup 6 0x147a891ce352245147e036851f1c6a386a28fc06d0a3e01b45e6866ea2733d5400887af116e44360368e329b4b38a42248da4916f0fa40368027002e0fd41f78e150d3a22da3d7c0111eaa0fa40368027002e1a5c70f87af080222dc70847af802201b471240118f5e00441f884030a6243a2881c3fd211943362079080802300443d74fa9881e433a71ac027002e0f742de83d8916f0f741ec85bd2245004600883e9004e005c45b83dd07b218ec27c48b7916e0fdc29890cc916f14c486b47af9f521ebc45b83fd220522de07080dd0a4238d2447ce212196102487847af8f5e225c45b83e9111e135c886507fa0fe103420790f0a0ff439c20890ea9eab01b47aa904d9b5a3ca42078f2a9eab3d541fb904c9eab01b47aa8dae8f5f149426387af20fe0fa444b84ed227144f61f78e14a27301b471751338a82157a891c023002e356409d507fa2463ea488184c720fd440e1fd8f8f220544be875912787e24362891c3e9112e10441fe910d89da41fe07080dd0a4243ba826c3fd1e6516362c6861b0b111ebe826840f081a1ebc1f4889709da43c2826c4c70f5e01b47d48e209f8b170405684609f5b076479e4fa987d2225c27247af912e01b41fa83f707e61ebc71b46a78d4e10aa7c1c0e1004e3e0a7cdc7b50dea0c3a77ec0dd1df93e0e2dc843a9ecf01b46fd83f51c053d560368db307ea36b25d7c013000e2eba44bc0dd112e3bf606781d29c030bdc44d4de98b6e157244bc06d1dfa10641d8833b1c0212f48c7863f0c9a3e3c83f8de91f0620f444b8495028a3d5277ecf6706763bf40368f8f20fe0fdc1fa8e389ecf20bc0a2806f06763e3c7b34e0181ba033c7a58e009f3312542534f9780da10727c8d2df059d21de26584cd10ed3e3e07080dd0a4138d6037806d1c6a37142598e229f0715bc84b4e0181c203740378e011f06054c2908f669f07038406e85212121380607080dd00da14847004f4b8676074a77ec0dd01c214840378f83028a211a6f4c0dd019e01c4037806d0046005c6f48f4b029e3fdc77e813b066e074a7b8c6f506213d5e0f982c704951d6e3ad916a86cf0d9c2704f55897645cc2534c5f8b7e086462f831c9ea701c43b8c5410b151d6e3ad87709ea312547a7917322d53d3e0968c9a9e7b0a7c3d0467d8cfa0a0279dd189070d3ce6156828091bb122446e87489e0f013407c807c9e07039406a81d299a3035406985de8dc30e9421c400f868a09c43708165000a003c66846e18d7a1aec370869b0f22001c04c4f0189ee05aa668c29d19a13bd607d8195015d3b961d6862c9dc701741ef4ee188f60eb421d4e898e7e1da2734ce69024e04b448f4e6991fa04a44e74e6580de485a6c4c6670cdd361e1dd8d7b8a721542633c6030c0a319a6b2c1af198d31fe2a0855c98d7157c2ae805f18d51ec629c8c7f0b5d1dfe3d8877e9a63171c29e85ae9a531704056829498fb0f2c1e980348687006c1a145538a72154c630cc610f09305660a8364989b022404685bf04320a5a60ac089011a0b84600c20b052128de105832294433d5c7f483292081229e8128eb304e241221b2c36510c91f963a7875b09751f7e28787da86cb0d943ef8809012607246a388a70fca095404681451e9d229e04988a702be3b8c046808b1f31235e0478089005a006451b845c914f22cc047808b0a0e1424453850d0926361a460c1291145226e324853d2249221613a8e8a903b024c06c80d705da0dfc1cb47df903a14343ef883b811e022c2834839907239a42228e649073111c2248f78903b0d940498d4701b6036406b837f0a42207241ac64d231d2076046808b1f5241ac1a281451ea91f7e459850f11751f6e0a28f668a370ec46264365811e022c1b2883b0a3620e441a87db0a1a141a3edc635097e1f668c8852a8a37146c3ed883b0112022c41a86350336047c3bec6831935146e0af883b09e2036c06b808b0a364a44287875718fa1c421b2c365108a024c3ec81c90fb6057c3be87ec8fb3024c06d80d7011e022c41c85070a121874694866086cb0d94425477d811a022c3ec8f9886cb0d943be8093110a1f7c40e825505fa02240148019011a28847458189026e3c0240ec81d11351f7e40e87de913f1834449c745094d22160e4889309b633ac41d485f8b6e19ba42cc425221521563188bd290a30bb42fe477d8fee1df441a482d8992445240cc7c50ec64a423fbc4d30fd718c437cd1810f6a190c8bf436fa2fe34c43da43658fda20743fb40938676024c1b783650df21fb419a87eb05fa19143fb84db025a206240ec6450c62300240dc5b91dcd206618886fd0f7e45fa3bec6311da91be617088410112023414a82910b8216fc0f9877d1182235c4428539066a207460686f90e6e15541de889e8efb07cc19a91190f6a1df437a8c0d1036359440c480d8aa61fc639b86f886cb0dbc19d80930112023441687f10c8a210442f83650f6a19542ce82e110b21f76107829086cb0dbc3f8833b012620b41b287dd0dea2032420c089011a0b9c6bd480d866a203417b81270621110617b831086cb18c40e4836510aa07cc37d811f0636203417b844106251bee044808b03350dbe19d809306de20b419a880d05ee21043ee812706221bec3a288a310a1210640682f70c62022404581c910aa44bc3da86f51063363c188436f86de))) (q (q (ReplayFast.packedGroup 6 0x1fd630384fe8e7b0f8439e8883088602d40418087010a1fd40ca8fa08feb110c059801d0daa099415884430166013402b824a8fc705dc283473d910619b43358087010202142df85bb051e0a2445f8fbf17ba1e643a084510a9e40f2385c82905d216241f088830886020c04287f501aa03e4217843b0066007c1d287e30dca02dc3f7870b1052220c22180b70b6e087c39e47f587c2220c2218083010a1ffc69a80b50166007400f804d00ae10fc21d80e704ca1fbc39e870b9006170c42e885705f21c2c1a647ef82ee1d0e282862b06b11cf64418083010a16dc39e8743032a3e323a1c4190e8621e41db88948e8707e43fa473d8106021c040808508a23e7439e874302ee49a437387fb0fdd1ffe3f183e19106021c040808507c11fee041808517d91b9606980d504ca00cc21d458985d220a44418087010202142c483e191aa0f842db88bd03f209ec37287411131162641482e90c6e0204042888b116a16243ff81f30cd2300c3fd47ff810e02140408e930b6e18dc44187ff08863efc5d580fd194e40f481d8d35009a40d46f984030a9e106443c4bab810a021c31b85fb0b8a16ca2c4c82905d2222c31b87ff0daa16245c3c0d304ca078417780ff04951626414863705d21ffc36a88b5111616dc00580c1010e02045e581430b123a846e481e1043e0994764805100be0af46d18ebd1d962eac2b68b868b13020404386d5028617cc1588ec91d9609942b681ef0b1223426e4c081010e020c73981b700fe092c03685fb180f11f415e80e897971b54441844301660074026805704ca0ac412548b590520ba431b88830ffe110c05c800d0006030c04180870102021423c843b085e00cc00f83a5075a140445a8e6f1f3a3e7c05980f91f4637241f580770d16478c1f3853d189522d604180810daa09a413280d305760af405983551cea39c4736861f113b15ec2c788d0911718dc44187ff088621a640185c30dde215e0438081010a12d439d873f04f611442da81f3076214d42b047ff8b7e16ec8aa88be8ff7220c04380810fc6200c2db87fb17ba1e643a091688fc7220c04380810b7e16ec45f8bdd0f321d0422883bd11390f8646a85bb0ffd0ba641483e105d2020c43488830c6e02045e588b50392215c3f1486985d2220c31b8087010221a444586ef0e76226622883bd113121a643482e9110618dc043808122ba301c8b286ef0e7645a622887f5877a1fd2434c2e910d1215e5fa818c87c31cec1f047ef8102021442b87ef03f209ea8b3d15b0d0e44628b2c88b0ffd45661de8c5aa23f190c329488b8b7e22f2174c88305d21a245ee88070b7e231a344c6370d110ba631b8087010a16cc0438081010a447c13c85e705d1220e44185bd1115220e463863722ca45642e08882a2cb021404081f904f6457637386370cd1456631b9158a2b704b44515159a2aa1ffa441c88322ab1a245ee51438c9a466a8a0c6290b1544f618083548bb311ec15e85d88cfb2ebc33e5137877a33d22d1c59f0b32168c5b5510d87ee21da83fcadf0b8e2b8a584cb0922b909fe1ac827f0f1d1e065848e330f0238da584d14320fd2b7659983bd16112b562c8859f0b3a2b72568cad715aa2b42527c06d01f2293a7d4c1d9055608925d1c0f917453df62a480349ef7134c3294f6786b20dfa36ac1e70da93d5602584010a9e0f0a089c11324f9175e0ef82308bab175407385d69e970a8407b85e9226d3ce602c80ae9d0f020c084819f23b12c8e26284cb099e2c8a68bc57b1e71147e34c86cd03f900460088d1707e20fdc1fe851f21b138860ca80b09a2f147c76f4d01892e129a28fcf6707d2147a3b0c505068d147e7aa851f1c6a19ba390d1910a5d050e04080871d0d018e3b08720802300440a180628f6709d414f87b31a020e0434c86cd1a2e0c3419e4d0184ea02620a1c14f00de050a5c8c2c9071921de7d48403081243aa0a1cf7d081e3dfa031c06d1c3e018c3c08e2080c701b470f887700de36fc6fd8bb90d2e0fa40138017028a050c2988e230cde018c2e085bf07b63b7a031c46900e201b46f280df019e3d2c031829f05560ab46fb8d011722389a031d10d00e201b46f280df00c600945a492750db63dea886c0df00da00940428f7b84ca37c27a5c0df019e01b400b80f101ee36846fb80b30b720e54179487780da37ec03683e901ba033c43b8e211e9613b276fc06d1dbe384470f84011c493b7e0368edf1b8e386a76fc3ef07d64432008cf7b1dbe01b40088e111c4a01b4881c4011c3d371e1fa913c8b9b01bc03684b90b9900460088edf1ef612e4037806d1b7a0fbc6e34f7ba20610242018f7b21d5448e13a809ca2073dec76f8fa99f524322826c5b718fd1eee3dd86589ef70ff41f880111dbe01bc25c8f7a9dbf3d9c1f480270046005c76f8e3507ba04ec18d855f0c42448a76fc06d209a004403784b91b520ff476f504d80da4134036869707d2448a866c255221d3d9e03690cd1ece440c6fe4f67a19a0fdc7b350cd80da37ec866907a9eab038406f802706f6473405040119eaa45040089142a2a307743d05145854a32fa8a1c3fb07fa0fdc87d5141802241fc7aa5139854a491a7aac01100da4574712806d22ba38dc036915d07e638ca45bc5bb0cdd1ebe1ba8e068a3f009c00b863b07b900467aa80110f5e22dc1f4913907d6) (ReplayFast.packedGroup 6 0x24a631b8928966f12543bc4a798c5e199c53c8b87166e2fdc5944b37966e18dc2ce91810f6a19543228a2e970f199c5fb8b868caf04b426d8656970f18bc53c8b810c6e2dc42ce91810f6a136c32c470d804e1c321d1c63707452a2e955917e8caf319c32b49db8c460d344ed85f494f3199c51dca07170528e617282988f33125c056841f0f2a1e648bd8757177e056c0cd811f095a0ec47e249db88f60d1c1d28fc492af00c400f813a8c5f199c5fb862e8e1b03841a3462f84a6107c4ab86351cf10d36311862f04a6107c1a6870d1472276c31b88d11d8617fc0af8a80947318dc129841f13b624a64688b468e1b18bc1a689291272094c20f8a8b02be2fb43868757177e28e2494c6230c5e0d3453c8929163204bc3fac6371a9d18063a287828bff1fd42ff86010b6a3a2427f47f58f8a312c3b187f4869b188c317834d13b707bc13580e7068e26ae1d68a3a93530ac45c341ef83de31da1a6c253083e255c31a87c50ec626ac468834d1352276c0af88fc935726ac4ee88ff02be2efa764c26b00660d1a317cec70c5d235637a875111a93b1e3338bf698cb143c3ec4a3b874a1572317ce950c46094c20f8c650c5e18dc5e586371d8618dc51d462f918e18ba632c9fb18ca2cea761c8d112613af623d85da9d43178c3904e9d8a823a3a341c68309592e261708b889d372d4c59d8a550a1e3d4274ac6391b113a4e273913e9d1f19342c24b0988f60b942fd478196121e02745c497177e45dc2534e7d96ae2dfc57483e30a1e43ba632cb53092e319273cc62f13f530fe24a8c3e9cef11ec2fc4e758576304a739c017027539c607181d29cdf2fb48c28c0c9cdb44ac2824dc98b8e2cd26e3c7790f2a16d268dc1e10ac518be46889ee8c4718bc311850498cb24e40978c64993f18d4388874522b532162718532987f04bc61f4c1b825e306a63bc1e10abd31d6282861518d3199433746f989861be2632cb83187f190c61f4bf18c6e04bc6414bab8eb21bf42204a4f879e106251dc12f0cd2312c37e8609062118be3178a3b0cca107c129815b0cde18ec31b8a4f11a218dc5f88a80949f18dc5f88a8a947718bc21a84370cca094c047841f0cde293c130817b1475293e31d86371756236a463c6310c6a2752317c41f04a619943378a4f0c7618bc0ad88c6949f10d421b808f02f609844138a3b947600d40528a4e989f0f54230434d8cd21bbc387873f0699203e008880e98071bdc18a4bdd841e15925e5c8d1165d2eae46888c4974f0eec67a4b89841e0a62439c01110e52e1e15e85f695b7079c15c826a827b043409e4a7185ca17f2527c46100be0b8c14c4a3b84be05e40744a398c6e2fc45384957939e274446ec63311a12356254860b0621234629c8c4a8d8f18d409786c6918f1f14934873113f60d362da86090a720d344d448bfa3021ed488a89a6917b134426989ba916b125444d48a98b1219ba44ec0f511b9003e150800e913308444ab489583422e223e9c10b0fa51e8e07787a291173a7473c488380d2346a289c0ef0a2521a60448a4e90bb010c891484987fa371a403c1a31e011ffe2c98ada8fe703c451d47918b7217f23c3c2a70f2110c623684308e17164464f46b7837a2122351c335189d1a2607687868b9b020c0438c7718ea021463492ad18ca4c2464286210c3222720c1c6650cce060c01891d101ca0d1c0da80a08b13037403686970cca03842e685230d45115e180835287c30ae435b42e98cce3b62143c4570512050a0b8c5bb0b72050c0b880d5016a02cc3f7801f087d05c62dd85b9028610bc21d87ef003e02da0a1c6e5100602ca05cc2e91052220c221863707c21c2c0b880b910d2020404280871d26220c2df8287117e39f45ee87990e8222a422840b98e1602040438171010a3a4c41485bb0b6e02e4073826503c239f446381f9100d02e63858171017202043858085010e05c474985bb0daa2e1a05cc081010e3b1c05c8ec28187099415e82b10bf502e60408085010e3a4c2dd86d50286021c04080b91b4601b40618ba70b1a2342061c0830102021c73980851d2601fc15e80c1835603a205cc0b901860304043808107ee28e433e417190520ba41f08883088618dc3ff886910520ba43ff870b1106110c04080850b6e05c406a86e5087600cc00f83a5043e3a3c7488e771d2a0fac8cc87f282e320a417485890ffe1c2c441844301020214344885d02e211ec7488081010a3a6c74a888b017200340018081010a0fdc03b868b23c632e474c41718e16021404080831052220c221858905d21ffc344885d1cde3e0c1f0807f085e05c407482dd1755217604180810daa215c073847b04ca099c01981ef087e05dc2828e6d1cea39c430e889c90af10bc21d8033075630bc13446898d1220a438582e90102021444184431d2a217400f8857087521763858081010a3a5441482e90ffe220c221885d10af11ec7488857111736647458879848a17ea42bc0b900060fdc42b807690bb020404285b7087600cc01883a5043e3a3c73b8e99026a153c7348e448fe721e40fc87f290af02e406186930e5a123c29291569007007400f87fb84ca039c21d468990520ba43ff86d507c21fec15e86888ff71b54441844304ca00cc21d847b0d13021c042858d11a21a2429e85b48e7b15ec33e470b90520ba438580fb0e79)) (q (ReplayFast.packedGroup 6 0x5fc2614743828a2552362cb0516da2b641f183b71e451956132835284f302540c782790ca91a0e07d80ae84f330fc13c46058c6a18122d9c60f0c261612261cc77085d09e631a841f0b6609e21c6c61f0c52161213cc09513de063e4d58c77068d025604a82790b7216dc2dd88d109860e34577892112ea025c59481f90c6e1bbc38884b50d8a09ec129874302b6308c0c7438d898609e42dd85b911a2025434185b7123e16ec47981f90c6e1f2c8b7838c91ef12e472b48f585ee18dc4a846838986025413c86370b7216dc20f8b2f0d0607e457980970dde46ec25a88f48d0716ec4bd44c3812a275a0c8c2531785025613c85b90b6e16ec20f88d1012a064449788ff11ee130c48c41918b7216dc2dd86350322251c0978c5b025e25a20c8c63515fe27a44c18097025e064204ac41f0d06245c3fd809492571f5c257409584f216dc2dd85b911a224ac04a86350f9645bc48482f71cd20c42495c917012a1a0c04b812f0c6a064638886c50321245e341809504f216ec2dc88d1125616dc2dc8315122d24ae04a868304f216e42db812f197523e66a7878291e318d473c468384f216ec2dc88d1012a16ec478892b11f20ef409786350d0524ae2dc85bb12d923c62db85bb130d025613c841f11e20252483c2ed0bf523c648387fb11e1241e2dc89c891e316dc4f7409584f216ec2dc88d104f216ec20f833f0b6e16e44788945012a2502468c1430fdd180e17b86490cf50e36511890684f3180c13c8929124d09e61c68603011e29c413c8c67125610dc4398c2b030e17f490588d108c130ae2b2855f07aa30aa2d7c6370cd21c8c37e830f0c120bd462585af04a617141a985fb06ba46521c6c41f0c060e325f6c2ed072d0e364eb8b3b165e18dc33491bb0e46171462985fb153a0b1c1c64baba56217f2051cc67086a05dc3f785050c4e18ac3c783550ac60aec1ea80a304c924ae1e7892b0aba15940bb8b878c521e3a527cbab193528ee31a8b868c073b1c301492b879e118493f8a4e91a30f5462048038c6a34e2301c6030cce28ec301865597da195218ac1f90c6a19a437e812d062919563338a0716ed180e32a8279086a29c440188d1125614cc49484bd0c05351617687909257319c6a2892a93b7276c88a492b9256134c30148d19006195413c8a71086a107c6b288d10fde094c46e4d6598ce24c46a2c1770fde141431583550576099400e80a3804a028c6b248038caa199c48281771cd91f8631a89a71a8a2792051c0a30fc119565388ec3025e18d432a87cb22de200c097844112a9195609786350f9645bc2208a4c8c0b1f2c8b787b722f60c54188860b0c0a12b42a786549d8727ec5f689ee97ef0af41a94bed8c6a2a9e20f85b28d6705143ac86b302ad12de17784b6926f09cc5e1491d89c645d236fc64117ed09e676187ef04f2249c36f8a7104f224744ba8aef012e274459481f90c6e19a43738aa704f9247636f827914e22472499c057016d247620f89330c6e2472499c9cf0c6616ca48ec6690dce2bcc4bd8b2f012e07e48dd88f584fa171416385fa84f33b0c3f78a7104f2241447a891911ee130c36f892e898707e41de84c3126e18d438887cb0e8a1dbc2aa86070a6e129c49984bd0d69130e31a87110f961d143b785550c0e130c25348f58dbe29c476187ef04f223d420f891d0ff624c247ac635083e16cc47a4ad383f2288e17b830e91a3130c30147fb877a18d438887cb11a21d043b7845104e644da13cc6df14e209e43fd812f0c6a107c4b48a23012e2fb438887410e8a11441d883b715a6105425e919297db18d48ac4a2394462bfa1d5c3ab1dc925a631a896917da260a62dc1f918051fee20f86df128d09e636f82788d8f163411985fa84f309e453887fb025e32ec04b86c702b6316a65dc6350cd21bf465d47fb883e1fea764c4c3095132ee582880383f20c523fdc6350b66261a13cc2790dbf26ac65d45b3a37617142fa40958c6a0254468427994e20cfc20f827913de272404ac3bd0c6a1c443e591bb0e821dbc1548451226e025c04a81db0dbe32fa13cc63511a216cc33489c3128a1714373809704f20b1c2fc41438ff6200c0a181770fc1318e6318668954f0b1c2fe4a2392d2288c0fc82f7154d3b0e5388c77087600cc4d4c9a904c9251e31a894698b714141d58cba8ff700bc01887fa928f251c4f489c5077a025c62d47f18fe20c4a744c2c7052539e638886f706221d1430584ac8c0718d4334871123022f4c37e87450f6a180c32c9113094e153c4984d4f8e8a12ba65dc43b18ef11ec2fa4c67894205ec2824bf78b2619525f6c3bd0d0712543414bcb8c6e2e1e24a8c82925305dc63a417f869a05fc0d581af06ad05fe1a6817f06b2185c6c4417f925205fc0188b09068d24a6047834d086a1d0c0bc82e7125129e629c925093b70bdc7cd49299b12185c1a98929019e0732494c2d912520b0c2fd42e785ce17f2494c2d9197603a22c7c64d0b1d21ee072837c906311ec2fd46238f2a1dbc6bd45b5802221ea1a6c623069a02b42da87650f320de40cd8cd502760a6400e82b104d51e66017803104d6039c1a3476581c60394764462f8eca30ca2dac34d0c46094c20f86670c5e276c53c85b517ee18dc5e545b58cce2fdc53c862f015a094c20f89290f3218dc2da86090bfe1f2c0ad916f1061) (q (ReplayFast.packedGroup 6 0x16dc5538a43060e0c2463e41f592d207d41e28b1b168612fc1e28b51163628f424a82f70c6e1f2c8b7880311360ec44a38b4a889b08b42c543c58c6e1c443ab8b8316ce216458a41f583ea0f144688b1c878b18dc37c8b1683eb25a4226916703e90e8e2db913283ef102c00e88ff023e3e820fac1f5078a07dc21283a288a316dc2b241f783ee28ba1e2c1f5143e07de264836e83eb18dc1f481870a9a0cfc448888d12e22c7c57684250e221f2c3a0875722de28ac17b864506220c3c0fb81f509ba181c24d849d189619c41398727078a114226ed1290ef2446c0d1853f020e40d2226c96909ba22f439d87c7138e26ec4ea89df13f2125c212844c8f8f13744b4873b117a231c3e389a319ce26724d1c8c71332268c67389969347125c1db844d1a0210943a28d531345270624b83b70902113468084250ea22774619499999ce26623e3c4dd117a231c3e3911513351cee45e89c1136a267c4f189cd1852276226ec96909b911361db8481094e113439d87549f070edc8b049478a82251a614c3b70c8a30a226ec4dd1f0640ec5ab8b1505522ba281dc4d306de28fc269836f04f2289c1db8a1c9f073e0c26e4c29985234027c1cf8316cd40d60b280158d76005226ecb25168213741b78a349f7f12a40ad811f081600747d04fa39dea1e3c205801d00660f642b04fa1833603ec0594f9f977e2c542128b829f3b125c88d418f831e09947cdc01d00660f627c6c05304953e0e5678b451ea2135c13c4f53842a15927a8cafb076e2b3a791c55d1d8f15142a18c52989f0f3462741e39dea16f42ae855f079a078c6294c4f9ea63b1c2af40a98b7a02a46274f01964a137626e8ac6830306041b44ef58c5215142054d6586aa0d5c77283071ac932ee09d8cba917b22f44dd89e309a2275245ecef5117a13744d94ef5936a135c4e64ef381ae26aa777c49510053b96045802118ed07be0f78d659aca314a76cc20518553b2e045802b08153b1e1028c529d873d946ff814f1e251c36386845a9d2b150c2ae4aa7881607bc1ac45298a1e2a9c29484250eea1d7c74a462fa522143c3174e959346277473cc49922d539d629e85c70b61277628789dc9cdb11e42904e698b16161411785da9b1f143c4f048bf8c6222fa6b2c0df04c9353e5009119225a280269cc40b033600740e280b29a3701b420c4cbb981606bc1aa4c7786aa0d5c0468c2298c7022c046835698b7033406b81d298a7308c01a8c4182e6102a61fc2f711fd308e18383090069302e0cd80fb03a52e1e2428b869787143c8944947928e288a5c3c425154d2c2e164838496130ac413246d786a61b5c316485f8c76217a57fc3a508752bbe11a918e954f143c317910a94e316dc5034a438aba2e1c2b249e98b6e3b1a4d5c0e3037a45c24c1d10b16a90e261ae8388896b0bdc31b87cb0dde45bc25a831304f602446c7497596e20ef4587436f8c8a0dba4b4c63b0b7a36224a3c1f30ac117be16485ee928b0d7489841438a821582051c7ef028616f405149418ece1d7c8b5443f874a10fa49bc75f0ecd24be2de855c924307e4631491f8b76362248cc5df0bf5245e43c841c91ff18dc8a548f3948607e447a46538b26194a449c07d04a1102e1ac835505760992202c5b91b110fe6205840507f24322092c0e502491f862a282050abd1ede3208b0a8dbf1514103855e8d8b2ddc2d7c63118161f2a092c0d50399025609280951675130e2db89aa831f130c1324095831e35140c78095085e11ec483418f812a063c09285af1539195e1be83528b5f025409286570d8a16bc31b85b9154d16be20f842f08f616ba362c125165d16be31b87c50e6217d42d785bb03f225ea32bc12513ad182e6bd84fb91261e0a1a6c5b90be9063e2db818e862b16e450341718c6a4602092c095024a16ec2db85b9087e00c400f86df069a321409d817113f610fc1d6842f08f63a3c1d284fb062a04b436244fb930e25b44c58967077a0f8c0968f2282e3025409286df09f616e421f801f006204ec2dd80330b6e087c0b8841f0a6612f43f08657092e182c47944fb883e16e42dd85b70a6612f43db434d812a0d3427d460b825a182a1a6c095024a16ec2dc86df02e216dc29984bd083e1edc29984bd0fc218d432b849711e607e4888834c91e705fc4b647e18c6a2d1c24b87110e8a1d5c2548bbf023e04bc0ad819b12611ede4e489ef129627841de8497094e1d5439b873b0e7e44dc49b84508dbf025409285b9085e11ec07280d5120e074a35eca271c022c2a32bc97d0ff62be2092ce95024918161de83bb1571049604a812509f72d4c4fd86571705130e2a28d1a82ff0ef440141259d2a05fc092809518ee1c3404783471776007c07d8d891dea02bc30b83591cea0d52092c095031e0492154c3b709a209e624b8802824b05fc13c8095083e130c3f08635024a2ddc4ca81f90f9645bc5118a5a824b125c31a85e1067e23cc8dd88dd0c0a1f2c3e282a9024a1edc3b184fb177e11dc0d181650d7a1c5436f85ce91e72d64468c4d30c860dba3f0c635168a2d5c5a3897d09a607e488844c38fc228021a6cb77132a1fec58a417f812a05fc584842e82ff05fc1a682e51a5109e604a818f04f2130c46889fa8c1718d40fc87cb1dde3bcc8b7917b0626182c25884a891a304bc31a8b7118b62642261c095030e) (ReplayFast.packedGroup 6 0x1b5a0f1c4950fc9028e051842103c5063e28388570dca03940e940a383c605dc0518ef3031e22fc31585299cda14220c7c0a3031e05dc779852101b6039c23c91710a120e4430e918e88430c040bb878f227a1aac1c8913d0602231a1e2c6850e3d082626c89b483ef18c437c41f5822e05220f1c969078a078c32881f503ee108445c820888430f140f1865103ea0c043188b2516ca10848d08aa0884326045b082c90f8a1d8c264815b128a44f21e2c96903c619440fa81f7078a108446d820888432cec587842117010f160f1865103ea0c040fb83c50b6e0824553815b11622224452842509a63e74745876707622f1c8268641119d0f160f183c516aa2c7457c842189a612143188720878b078c32881f50602087476583c515e6229459f84251d8e18c4386877e878b134c1808631078a10846738a268843134c5c343c5892e2c4c3e287110ec61d147df8f9c83c70f145b08969078a2e0c5a981f703c6108446d820913f510860f1873b138a27444fb848509aa14a21e2c3c516ae078c39d89e0878b0f145b381e30e7627921e2c969078a10840fa8301234110861e281e30ed2363c4eb84971392269c21284208ed3199c1808337231e0c7418f913f0c9a1e3c08f84bd02b629c494887670ed245ec39f8e6b12e10f164b481f70f8e07d44778ab511d626545a086350f8a19a43b187231f3e056c89e83c506ba2c2c5c247c783c61f1c39d89d68f8f078c31a84970e7627246c791288e770c0439d420986023b2c10e8ec70b6e0f146f482090abd1e9e23c842e8e770ce45fd420982e60822386c3b10c5f084c2b041f792d207da263c78f06390aa616487a683ef07dc57d81f715e607dc57c81f7157a134431a8c6483ef07dc59282a915920edc63d42a9892e2b3c1db84c1100507de22181e303ee0c047d1815b0e1a0aa45638481098e18ba154c44303c607dc1808fa302b61c3431a82a90f8a1d8c7ce470d963a1c34565421d82660874190470d876e134477741f793ca27844de89d709a227020f1c30d03c625a40fb817701461c342058d39003a00bc09d470d82ee18ac184850908f21af621d801f0bdf04ec7d044219282442a0fbc30d084207dc74d42a985522b8a0fbc30d03ee078c21086370f8a1f2c3b1917b0bde1af477a919b0676324c30f878f08160d642b081e70826093235ec15b22b64a4458e45ef92d217bc18681f70cce29c40ad8637061a07dc0f189690d7a1f14398870d228625c2386c6370f8a1d8c3e58f9d22f63e0c56546bd861a07dc0f18969161e25a48a18af315f218dc24b86bc8be305dc44645ef8c6e19a437e8ef51f460bd447f830f023e07cc2b0852d9f420c1e02c819a83df1264287916a83c7063c0f7817701463bd42868ef3112e078c45f862b0612142423c843b003e0e943e38fa083df108439d89bb03de26641838a3f093a2c72183c6370e221d5c8c0871b060e216454c8b9112d90c1e31b87110eae2c4c212898283df26ec39d84210c6e07bc8c087c50f4a1cc44b883070c6e460438d84970a5a2df44c58b91155114b631b87c50e6217bc17b852c8bdf1f14398889b0a5b29644a38a26860f2be45aa8b4d12fa2a7c24285c70bdd07be4dd873b084216f4054852d011605bc18383cf1d2a15740f786291d8e0d4c06f837c860f02a4296808b0e1a0ec42f883cd02e605bc2de83070c52308c2af883703e623d2183c5bd015207bc1a9837d01be0c1a2f8c63723021e942f8849704f2134450e8e0115bd17c659a8a9d12f62cfc2f88ac68e1b02a42de870d1e4526ee0c7866714e1268e2a0899d846a162a4cdc61f231d1cee21086370e76460438d8aaf13222e445c04999831e19342a085bd015215747738c4e8a5b16f452181e3079a14b22f8c5990be11cee31b87110e761d5c0ad929116a525c65798b1d166a2cfc4a3c4251a6123461aa88c7835e22fe1ac8c8b06a917c616485f10bda121c83f48bd8b8e22ee16485ec916b00740178cba87a70f4c2b04891825a28ea24ec2f70939223631584a10816007465d47c799aa1582210c637031e10845928b61148a0bdc8cd864d116a2d72210c4210c6e2a844c091810e761d0638d8b9116c91cee77a86370b6e2a9c2af82f503e62542338c5c716b914b606e80df06fa35920f1c5bd14860f5477381e2893b04b447f442182ee056c31b849d0e221d5c5b08c9f0841132657d8f9d1689108658b842115d912760c786670b7a281a183ced918a5063e4b481f5031e07dc4638307138e27544f1849d13f90c1e0fa8969031e07dc46383070a5a134c264836f133114b676a899a89bb0354290430783ee273446386f883ef25a40fa818f03ee2d9c31b8b41170a127458a41f783ea028c2868969031e07dc31b830709a61f621b7c4850e410c1e31b8af3060e12142964307a22e13720fbc1f502ee25a459286371dea1f2c8b78a45117222ec17b836f03ee0c3c26b8307061207cc5678c7d0ac1127624284bf0e41063e0bb85b7093a028c0c7862b0a12130c29fc4790875063e1ac83550576063a26ec36f1461127677a85b71bd22a9c1e983cb0c560c1c184914f08761422051c1770146141a0fac1f5118e12744ef86f9139512760fa849d13aa25a44e389e3118e125c5e189f88993339c4d2449d83ea231c24e89d709a622fa24ec6f91399126e0968ed0878b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e43b4815b0c6625ec54e871109321d5c27f827d115b07cc0fc89d710af0ce418e43bf814607241df483781aa148a1dfc82d16a614e441688370c66215c1df87ca90af125431987110e8a12a408f8c9513c11f8e76580a302ee102c0e3802501d210d428a87e2906f2c74416c0a302ee20a60e088be8be318cc2f847fb87762aea2ffcb1912de28a45758abf03f20bdc1dc85fe898f0ef4263417f967205fc58644c787762ada1c4c38906a90d862c885c710ad028e0518361098d1fc60fc87f119e91fde31987d88f5b0bd431988368cef192c28784990f5a19da3aec5471ef911362a4844c8df305dc1aa40a38df2133c05146f98efa028a2ffcc6119e917c60fc82f70be11446101821100690ed63ae878e86c3028c0c7c7f7031d09de1be82c3057e16320c7c63123021ed44168a348147063c0518b77031e0d844bf827711e6278a1b0c18f132a09dc1b0818f05ea18cc41b8a0086c3248413b818f06c205dc1ac825314020ed452d449b94022b4c52d43618c661f2c8bd8a0109362d5a13bc18f04ee2d9a13dc5b908c109de0c7892104ee09ec1b04427877a23e489b436186022e0c5ab8b010f1e07cc18088b5162a0d8419a831e86c3056c0cb89450eaa1d3c39b876319ea1be45df427b860222b213bc18f132a063c4908a5b170620a44a0913d08ae056c12983010c66061c47488ed156a2d5c38887fb0bfe19a437787450eae109c373873719f2144446e8361128a0c840f9827b04ee33d407780452489251608f8ed091bb18cc46e49418c660d7446ed183156920a61808ecb02ee44f41ac88bf06ba094c4d58507083e18cc46e88289243063c5a048ad82ee1e3c580488d8d3e12223ddc7370f7521660cb845c90af18cc8c087c514f21e9439885ed04de1dd2414d1831559188e3118774904b125429c86330b1d1f7e325889e8fb70bbc2fd477d8c8618cc5e94779828a3e123afc7d715ed132632584c88e1b170c33744c9828a1322306c64b05ee183227dc1c501d1132642b84fc896b13ec89b418f896a063c263c0a316b112d625a818f16c112d625a8539031e1c342648301066e131c3aec193063d1c363198b450e1a260238fc751114513260c784c9096a2d1438f89808e8300bc620471f8a7218cc386ca450e1a2792264c18f096a0c0438f86330e221d5c264815b0ebd13262648b248e3f063c4c0818f0cce0c54550863323021d02386c1f905ee12642f8c64b115a288a2c7c6850f9512d60bb85390c66063c31c80a30be2131c6c484b5111a170c24986270c560714765835506b2102c1b9837104a61b5401280e9086a1f8c23e858f0ce21dd452289e50d0a1e522f8c70d061a17c444646718ce22d92386c1770a7218cc0c7871f0e1a17c442c899f185e192c0a28495098a0bd428687ad0eba12ea38fc71f1399075e17b812d0621063e05181d70fbe063c5a389ef149a12642878637230219de3ae916a896b05dc446862b0816199c18a85ee876b07e425a41d783ae063c31987cb22f60ed47a78b3a876b18cc8c0875d0f9614e41da83bf22f6126c33b468585ee192c3bc46779cf228d21dac6330f9645ec1da43bf947e2c7417b864b166d0ed62878f4f1639063e0c78177111a187431583550722463a0ebc6330efa269c0eb89e1093246043ae868483af192c4fd85391052209431984f102ee2234249862b06b2102c4eb825303ae12fc40188dd0f8a44941de83b5077e1cc417f87750cee11c439c842a8efb18cc0c78301066e131c18f8177023e1f6c3be8b1c8fbf063c0518337098e24840bb8519168e1f7c52649218366052401783090815206602d895a8fb714640c78301066e131c18f815b0366047c28792910ece45ec64d87db14691be61d8841f08b9063e051818f0df220645a38b0516e2109447ac50f1241206640c88f4926f0eec57948f591ea063c319897d13c207e433486fd144628fa47ac81911e91fee21287fa9243132c647910a903318cc287881891eb0c04319818f0e22132c3588339147e0c7c0a2811f02ad22d626a8190913707cc18e476d8672198213ec41f059218cc33486e704fa0244377873719ea0ec422e471da3021c6c5c846f98df2056c3338315031e028c38e8aa516ea261c5a392910eda1c8c5c8481989961f6238ec6f90c66056c3338315031e226c40c871c913725f42658d2b252120668c087c50e361d8c5c8929116a91c7640c8a9e8df3028c45a86f90602316c44d811f0e3a0d748b888db81a639c2463cf07049522d637c830118b6226c08f82f5031e23fc26588b49137226c60548b58c66363c3ec489b81c606bc8b846f98f1e1be442c47758a7216c238ec9ef154a293417b871c831f1dd4446862b031d22360bb8c2f0a123bcc736418f82ee0d640c78ef3117d1dd638685f102ee142461784351de614823afc8c72279154e17b81f90aa507be3ba875f03dd1c761c3871d0621222637a86ac8e1b0c040bb870c90b322d42054857926e12ea41bc1f912a11f9650d8963124226e239fc3bb04f112be08f84ae832310941de8d011d161d540ad873f03220d623ebc3bd1ddd1f1e0a28a2c8eff143c29547698cce102c1ac802f0066128c696473b857a099238fc3010e1b1e3c37cc3390d5517be00e802f0bdd131e1808337098d1b9609687d68daf015409d4685934e363c8b544218cce) (ReplayFast.packedGroup 6 0xa9433e48dd98e6457c2db89e90c760bbc69a8545042a15641028241047e13441ec8c6b061612343e1864f0ace13947589093210e41f46ff908901e235aa2a2c2ed05ba16dc31d91330abe1884314861b0a8a2d3c1188053067a09323efc01110fd1d068bf87b50ea21d044ed87de91a3174c13548b583560de2458c05d02751d7e3af8ab482e700d40b98c76915b0bd418f47578eae0282445c08b011a0d62442c5b70abd215e80a88851f7120de44590171d1a09d47dd47e3811e1f8a418c1bd06a9130e2618831068d20b6416901b1d4609cc7e4482d905a09bc13a8e96905b39fc1388fc090530d7c4d344b582ea12d2412c2b104cd1fee73885de8fe701143f947f183c209a23f2c301063d1f8e1d280348fbf28fc6808a348f5b0aec1354785806600bc3328379239603943bec37b01411da606888368ecf0b0c2ef416d82da06b408e473f8e7e26523afca9106be296a3acc5030a0a10ec0ba914e8c13146430447579cee10ba3a6c9bd13b628723a0c9d71a02278239fcb8304aa2a42388c3f5081e37ea37ec55f0c52150c2a283210dcf04c401a46bd86060c1401a4685858208c2305c1b11815134e45c850f1161134626884d31e01182673e8b668c0b2a447378a0089af02b422f44d195d22d042688b6689a7135c2698ace89932b9c2408b12821f043c088862c896b1284282437186e229da1dac3b50639115e26284cd158d0c4e1df8312884713143024389898a2cf2189c17f097a028c18985b9080a14cc30b81c1071222fc0ca845f177610cc8a443138626133c0bf431388ae0c4c211817f098a25ea211c45702fe131425e8423096a2cec4168b1d13ae133426444b59676028c48e8c850c3e070425a882d032a148c073847906fa11741a983b104a6275c0fc8cf50f0a1b9c59f91091539136626c8ae88bff13142ff4605899a2b0a2ffc4cd1589115e0bf84bd0602028c0e084ff117e0c840bb845701ce17c6291853288af0df45f084568bdf13144bc45538b2616744f8451b82ee142228ac0a309ff07040c988be89fb3d9484884b920f9131e06980d106f9091e0f98246896b20a405144a7849e33f4124449b8b2a2dea193c2b506f905fe3be817e83230ef43fd417f82fe064418083138c661f2c8b7849b1329064618980a30c3e064448e82f5064e131c25a84a70c0a1b9468044b58322028c18984c7064e187c48e830109fa12d2263cb3b0a72028c30f891d064e17fc24c897b0be228d2211c61f22e90c4e1808191062627143eb89d086270644193830105ea14e418984b5092e18cc4e489a7077a1f7a193c301061218ac0518177185e142428a86bc86270c044eb41918626028c30f891d16760c0424a81908627028c0e4861701461014180861f05ea0c4c19384c7123a108c27ec7ad09fd131e4f084fd098e25f227fc4970a7218cc13c87cb07761a144a74423892e14e4319873f0846265a263c825142a0eec09687f08627185c05184050602187c263897b0a722c744eb831322ea138c264859f09fd132629c84c9142513fe51884c9893217c2263c0a3064f187c3158935185d0c4e4eb8553146909f64c981f913f90646319880307761f920bfc27d0626131c0bf827d062606440bb8326898f09f41898b40864f1e3c2058b010bdd06465a0832702ff1d7c24c8b15032205fa193c17711a10c4e05181c911a205dc19384c709922cec4ba899113f634040fc87550eb21cdc37e85550c1204b418944c995ea1f5c58c44c7864e23440b780a30e8213240a583d71676181452a81450a35129e58c84c71ddd0c9e4688177064e12d424c853911a2056c05184a7032225b44e485f1144d12d657c897d163a27841de849503f212d2264c3390cc50c9e3a088d102de052c0bb832711a2056c0518499094e0644513849902b613240a2850d190a0f5c55e819307760c8418f860b1ef2090c2078dbc894f25ec57988ad22361d9c3b78cf507620ee456384e308290c9e57c8b1d077a125425387550e6e1d3489b427d864e0efc13e8b82871316e4051817707120094205427d8146199c4ca88eb1682125413e85b91ab228040fc83890e2216e43338d59080a065427f47118b72117c04a8479177513fe5008b410e821e3c205801d027604b4607438982ee24a41aa8359038e145428b8cc684fb265455a8633170a0b243b48b570e2246043a287570e3612a408f838902b613fc13e81f303f20c845004769814605dc1aa8359057607043f1474d83e6215a28dc3391eb913f65aa897d153e0b242718c850362071c29180e708fa0bcc82f85c7169a12ee326891c864f028c0e48326877f07240514327877e0c9c0518b3b09761cfc57143278cce028c18a83bf116a1da4490863f064d12ee24b84f1190a14340d888bf0a46056c0ca847909fa117428d8766864f125c29c86331566237452c8711190a46043a6850d0e3612ec19383869243199c0518315077e1da445a891d11bb1cfc5734769916a125c0518667062a1d0447987690c9a175446e89671316138c64285c70362052c3a18f8691bb18cc1b0871d15511da645a84f10c72028c3b4815b123a125c4798967092e23cc31988dd190a14346ae48f38776167c30548dd892e18cc54987110e8a1d5c25484ff023e09f40f981f9064226f245ac667062a2cfc45a864d12f60d8459a48b589e2)) (q (ReplayFast.packedGroup 6 0x2f3c1b24093811a022c1ab80928f5f02340458c568f0f36646ec82751bd9130e55b87870fda1ebc26188af81b6035c29147af81b2035c046808b0c563d9c0458dcf011a37c4703835b0f5d1fb60458dcf011e22ba3d7c34510c11e1e326918f0c9a450c19c87ed0ace022c6e7808d1be2036406b8019005637942c581dd227218a436992491586377410f826d06b21e1c3d74ac3811a37c40ee808b1b9e02246d080d901ae09cc8a28787067e1eba3f6c0d70052052c6df808d1be2022411c82351bee0a446ee826f028a1fb255bcac3156d2b262dc845e936b00b400c881b07be1062457c507136a22ba561c0db01b200ac2ef8231157f389c2b68de4956f035c014814b1b7e051441f4ab38b7a30aa0bec031093e14240be8502955f082c1494aad877a35ea553cbcd13ce35d2538ca7113a92a7e31c863d13fa04b459e4a9981fe33f253cc63909d529de33685fc93cf0fdc6ad45538aa6279c2cb89ea94e30ef44e34a5581ea03cc67d4a43a3ea161a51fd1c70aa128f60ec8a39853e0a02393d1e30e4d28be22a83de945714dc6b849258c722c8a481c63b0c721bca38cc925025a240a379cb2d167a164459943838de61c645118f57070528a631d8a290b2e16745934a298c762cac2c98b308beb0bbc2fa418185560ca40c0822894373fe47b4832920d9285619a8bec94270cec5e7438586be443c1c282531d112826319914c93f3007450440b780aa02da4fbc20f0b7e157a177c47d05dd20c60db883093e318ec33784590b7e34d207cc04d01f127a63be83a5014111be2df846e8a7711f44dd43b384ea004c00486d324ae1b2c3d481fd0a760ecc6b849e3a0ca15bc7f549df898a2cca39ec4750e792776076807693b70af41354705a21e0d7c38249d9877215424e8c9cb201e438c2bd90f89397272c806856b2021272e2b7856d21c92716461880503f2208a28fc04304ea147c3d449c180721e8a4ddc2c30bb526e608481668dc311e428086e0936b388c27b8e1c935709c414e82cc933f4b7c1664999866e44fa4cbc56f0cf926461cf846d07cd0d2e17e834a82fb06dc0be41bb837648924c5c03300620c2c3e145138b56144a4c3c085053a09bc8d64983853a0b4a4bfc97f0ade3f442a7909c92ff3edc2a78ffc92fb03fc0d681d292eb013c09d497181fe074a4b7c12d1ee125a60798f9100ed259e16085d68683017c1a0821e92c71194245495b80be087a4a8c3390426266c18e45ef899e17ba4a7c1af117303fc0e748a9a2860cec452c6a90491225e3328d5890ff017c3f148278af615b4840475986aa185c1ab808d1b1217048b8457981ee15e2361c065262119ee2f9866e8b1303dc167848b0e5a1bc2123c2c7048d15d67fa832920d114d6079807689a71ca41e1445383e60932012c82708a6009445c807100de18dc423864b05ee05144528495025a3d3c76d8ed30e9e19ec29a85750b16233a229c0231ce5088e111857e85f311d40ec86c2804b22e45ed8024804f0be41a5402591d618742c480dd019e009c00b8025112e3e3c269887f039e140c5038d1b08a61d6243fc60f00da21fc4548e351dbe21dc8868849224d251e038806f1eea3d1c2bd8f6c90870514421492980e201b4176824e912712e47fb486985ea19ea42eccc300ed0cbe17e835f065d1f3e2df8bdc8f6706f443447a981de217236fc5bf0dbd1e1633387848dcb03b43d946c38af61ea468b460984e23a9a302c63518f115668ad82f90dc915160948c8289fb01748af813688df083c89943d5892e04a425486c303150bbe15b8d0885bb038c07285da82eb18ec2db8175042625020bac5b70a8a05d4056820f147105d63ef85b70a8a05d440d85fd05de13ac494417590a23bf42778545128e21441ea85b70fc20b742ae86270a8609a42378b23098600d40ba833d06ee41dc849902320fa41a41f78fa7068a2992261c08b011e1422237c5b70a8a0b74826856503e613bc42884611e0e2c8c19e9077212637fc204860885bb151442883d50b6e1f8423785410ab20cf426180d305ba224a261c33d04621f3c177824888df16dc3f0894708de09a42a285b70fc20f5442883cd129e12840ba850918de04140c384ef067a0ddc26890891f4e408c758907d20d2119c04181a114f60a9c078806b23b911be26889470b6e1f8413486050abe15141ea8851079a253c08284ef030e13f42b38519067a0ddc7d39023212241a453d86b924ea44e47fa8233046e130c8238dff210e0194079846e89fb16dc3f0854507aa21441e6894f09de18ec4a8851910a213bc19e84fc92a3045c08a89508c0b13444a385b70fc215141ea8851079a253c08d81190762056c2db855f03e613bc31d833d0c0a347c31f862c92a30cf43278d1f0c59253e62d80348e9b2d842878b528e830b742e985fa88df11bc44a46098e9a1822302c7410c090f562db83d51ea521462db8850928f151431d8404928b035c06c837d1dc915162db863b0a8a083c4a0cc710abd03e607c80b2801f03bc007493581da35aa3e7c33d00fa09322ffc4cf0bfd15162db85450f9d248606b85208c0b1cfc30245458b6e15142fe48dd8b0618b22a2c2ef11ba27a42db8545042a15641208233047e0f64635802d004e248425e892983822c42490cd35104a13ac849907d20463ac46ff90871fea11b41fe856f01da) (ReplayFast.packedGroup 6 0xfac1f88e2e90cf24c45978a8107aa2d1a432c5bb05ca2aba42ecaa9150e0d7c5294853949a2a941af8a80909f25844aa835f12b9212e2eb8250908b2114139826f1cc1211672e82711e8121066778f26907f20fc79684491ca520fe22584451ca107ae01981eb110a0f7a415c39b1971208e56e8b6a902336346ad857b1989202602f83de8ffb016431d83a5145d1fe6222896286230c4414b47e98fd215b42b78d5e8fd333242b58cb68d3f1a7c24547dd954e0fd42078bb8836b0d640da83528e0b04b409489048dff28d453a835f15391a9e080868180a601f22afc3f707d6386a29dc40121cd130e00e803307b912a61768250892f125476442c985921c121c1c497025212a2188c01900560c42010c3830f6a446401043838d0200821bac7af06c90c46172821e82bb0ef430240d784e609c4776407f8c6646ea010c0210f5e2194010809306220574039807f10d60e0c43340938f5e305203fc31101b200ac11880210f5e351c0ae807301ae0e041ba8093070621141af84c300fe15bc0a28f6c898700840ae80730426230c2c8859511c226d443e438381b2035c3d78375005608c406d808f011a022c19c824d1ada082c353918f0a76148c2ef89d10986400c27b855f0ff1024e06c80d700421ebc1c08375062200ac118815d00e6233441f833906be0934049820b0ffa09544654311804223bc09ac3391069024e044808d1d1a00e4076808f011a40ac5d99028804305741c18823108a035c0148019029600843f48135024e21040498391028a3b5a010c15d07061bfc19e886b108a035c014814b06220082301c14f1e150086010802d0032022c63b886106be05147ad43119046211417b835d0df6047c30183108dff061c0ae8383108a035c014814b00e60364044808d00560e0404983910726093c11885670dfe40848218eab053a09c44e046ff82ba023c04481451ec224d473146a79f5615bc7ca46038c96051437f43838d4e00b400c89450fba45d4326853b10ca21bc1c1835f10950e0e06c802b046201cc425882b11be22cc4698637070614f424c86028fbb00b400c80d7019a074c4a284e311ae0f6439c884f1022156443a473987fa21da353c0d901ae0234045919b0d4e024a03fc065011e022403f808d01163f8c7ca8e8520023d1c7ff8fb703b603b401c810907fa0e7c42e455f90a6095445544c3898615b42b58fe4898740e42b78fe682bb057426187dd11dd130e0ae84c30e720224046808b0abe16fc5c489f7048a18a430d83591241157e120824501b2033440482f30b6e157c314861b11ce24868c780d901ae0dd40158231108a21ac43088cd06be278a473c0d901ae0234045837d06b52026046808b06ca0d644cd88ee8987036406b808d0116130c4048f670c3e466c477480981b2035c1be47878f0e20246cb826f1b35202613882731bb5130e261815c8e73234c06c80db0bbe00ac1188739157d1f7606d80d91d3a1c242db85da8e7315bc39c47098a8219342c58aef2265130e3ee88e710961c2426188088e130d7c46f8089011a09548878e8d202e1c2413a916f1f76288c109882a91cf318c43247dd8fba21ba3f6c23d0b151f76044808d18c61f741b244c3811202343ee409381261fb20aec15d098623ba464c61f2281130e26180db01b2232419c918f0c3e19342ef85fb04820c72464c4c30032033403e80db01b2035c464918f0cc619342ef890712e1232601488c912ea1bea464c33b1083033406b81cc8a77023c045861d0a11130e29d864d098514ee8cd80d7019a006403e891d12e1130e46988e70b2223220aec15d0986036406b88410e7215bc46688cb0a76318c8cd837c8a77036406b837f0a7522be06c80db0bbd1ce606c80db0bbe03640158231011e379c04687391bd615ac46548418c3e036406b808d01163d9c46f853b9a8e0364015823101b602342ef853b0e7215bc46947399bc216ac6f5453b81b200ac118808f1c1237046f389cb065220fa0aec0d901ae0234045815d0a761a9e30f8f668a77057406c80d7011a022c29d86a70b0914ee29d80db01b2176a353c6291ecd14ee35388af0a76057426180d901ae0064015827706fe21043d79143138a087c25c8dde8d4f057406c80d7011e023404585090c563d9a29dc15d0ace130c0478089005a006404587391a8e364c6e088af09e2142430e86270b0a1a9c6de83dd136a14ea353c39f08da0fbc22486a707cd1ce66a385670986023c0168019011636d46e28dc109ee11cc1cf892108561ce491a83e707d20fbc1ee8dbc9243023c6e080891b2600b400c844308920f7c6de415d8ace130c047808900fe023404588ef1a8e2b0c4908bb51596364c6db8dc51b820a9c239839f1b8601ac078815c9243351c56180db01ae2b3c4908521011a023c6f980891b3200b400c84bb07ba2adc6f74921811e0224016801901160d146ca8dd1124212ec1ee8dcd156f11744248ab6959f22bc06d80d70a42023c0168019011a022c25d83dd0a1218ac424835b109d2b2e41a8d471586159c0448029011a022c25c8da71baa37d41a282a715961cbc92491eb197e333c6ef81870312451c6d84acb811e38ac1cf846d07ce0fd47184ac3958636ec25c8e0c9587023c70480891b3a00b400c892109760f744248e0508ba2ade22488709243036c49047ed98c6))) (q (q (ReplayFast.packedGroup 6 0x390c44191391c9639141318351069e09fa0c2c29f08ce0fd42b788850e9248d493a8a6082f7119c1f5885a822f396c23e81851cad04168f691e31a2e004c65c40c98062393c0828e3f0192118c239846d065a395a064c2a71c9e0a9471e84b31caa05ec72186851cae008c01480c9034a392c43e853102d6364472d81171ca61ba47238d0907263c0a08bc0e70649032615c817b1c86045c7258e4f119a05ec72181051c7e0a9471e8067019200bc38a87a11c8a07641a88cab196a3904131826d070246b472341179c9e0a9471e817b1c860ca4159833f1cb6045c46680c902f61e74721433f82f6390c72780c90af61e7415cc6851cae041471f8031010e394423c82b885671a1472b81051c7e00c407382b3010e0cb672882b98a020d1a159c17b1c860a9471e806701922d2493a82b31cb60af436d8e448567393c064857b045105ee3428e5702f60ae472282c11cb6021406482b31c8e25141528e3d00ce0afc72581a506da05a419680e712c6148a196c1051c7e393c2788501086239420bdc1051c7e046c08c802f17ae2f541968e5302f6364472788c3031d0cb64698e5a82f71e7c727416b88fa0c9208bc1051c7e00c40178085010e3914728847b04d605ec1a341059c9e0a9471e88f71c9e21bc08b8e4b00520da472383450046258c4a286b901d20a9471e819f0106019c0648105256647ac1bf833f02d613c43b4411786d2391c1968e43054a38f4194811686d30da472d80230052258c15b8d430d730da472d82a51c7a393c23e88f68d0b393c0c2c2a5097238f208bc345128a00bc34286e3030a045c722468590de393a1a2c94506d2396c1968e43054a38f40cf8e4f0192041401880e705860af47258e4506520d1435c86e302d611b427883471ca10da615382a51c7a05147278475054a38f40cf80c901060cb4721857b0f390cb6017832d06d225147238679856608c21b4c32d06d20a9471e819f0106393c06486851cb6392411e8e591b2215ac33c4685865a00bc34243699c9e00bc23a86851cb50cb64738e58830b393c1528e3d0106067c08280c90966395425c8e5700ce257c0c292b323d60da419681648dc7393c1528e3d0106067c08280c90966395425c8e5700ce257c0c292b323d629ec371832d830e0e0419648e79c9e21bc1538567054a38f40cf80831c9e0324724823d0cf23642112c535000e089246ec40f1cb1201e4618e428d731ae493a81dd073f0ca411242a7926a394a152c96324490a6e1aa826a822f0cfc13540c9854a032472d82a312610326152829b005e08c408b8e4f08f639441cf847d1cae394c15280c9020a00c400d802300522f5c5ea85671cb20fd41f3872f23d60a9c19f8c23100e1c9408d8e3e854f0a6c017896304d63914153837f1c95045e152829b004600a4017896301d2045c1358e451242239a08bc0290536008c1528031003600bc5eb8bd51846045c469c2310e4b160446e411792c6045c2508e3d1c9e12e42918e56854b0a6c0118029005e258c72182ad053e0a9472d8e471c8a1c9413282d90bb51c9672182ab1c960a6c4b1837f055a396c23d8e511c9e0e7c23e8e571ca60a9472282ab1c960324082833f06a238fc40386b9246a1c9446949c18ace1e3472749b5896638f425881bb1cad24d607a893492c7393c4b181ad1c79258e0d888f692bb0ca47d449559a5a09aa4a2c0f3126922ae15188aa926b21f46c849319c8e230e11c8e489157179416946c381ea1b0a440c10306d51e7e11d879f1c8d21f643e823d1c9121f6727887d1caa220472b81d51c9a230c7218e59004203fc2b783ef073611cc1f38733246a46f43a491391c8a0af44988e3d06d611ec7298e511156391c07b87f98bd21fe2498c87d1caa220447b487d9cb2394c43e8e4e9187396472988c31c9d248649080ff1b2124867278e5901d600f41fe80770d22040c9048e47053a09bc16785e91ca523be8e48076871f0e3c35b48e79c9208d472048e1810a0a9c5a448df88ce393a440c06d01fe07540d88e4d1c9e394c1cd846707d6396401088c308fa03a414d82bd058239144408e4291a70f9c466c56f1cb1232e01e88b381ea01da43ec02101fe1c94036846700d621f40068013073e3944461847b119615bc72182c101d206740d881af1cae392c2938f4b1165232e07f806d08ce12cc2588e3d1cae06b40d98e6505de29b471f82c11c8e392c0d08e4301ee3cf243ec87d1187396c2e788b290fb03fc392846710fa0f9c2b784b30962390c71e8e57058206b423e8e6490fb008407f872500da119c3999235237a1d2446188ab1c8e21f444248c3a46a1d24392846708fa395c29388851167391c455c2451c91221607b85e9091d21f62938e57036203a414d82bd0582391472181dd10ef15bc140479f8b9e3962392c3f707e60fac6c88e5503aa393238ac08522a11ba607b82ad07ee1cf22e7c56b07ea0a8c2f384670dd20f9c39987150b9d1ba62f382a30ad6119c374879f0b9d1ba600980090bce0a8c07b86e9059e09b42b583f50d1e49d403b82811b22390c11b8e4104de1b5472246e98ad60a8c2f384670dd21c942e7418f9c8e0a8c07b83f70e7a390c0c78875846a39220c7ce471cb215ac1fb85e708ce03dc720803d00ee1a4434987130e5a169c0c7848e90df119c729486b90d6385c1fb90d490d7) (ReplayFast.packedGroup 6 0x198c0e9495f8b7635624a2c35d00e201bc50d45eb8b8e17aa183c05d060d157e2af912f1c6521d617d90c685770aec43a455fa21a157c7124935879e24ba498d0c7216a16ac8184921a12e420425c8f689227178c2f4905e8183022c06045638ac6273c1db89c287b30f741ec87278b7a44ca29dc3ef0a750f0e86d90f107d643ea0bdc44b008a0fac1cd817b0e4e0f0a488cec521c21124864490f8c6618d459649038b7617f247bc6650c5a1286250849f006920e652b8ab106be2a3233ec8390cfa399c2258f8091cf170423048df88d6179c24748dd82060e4c17948d3836214ca466d11716c612fc59e46038c0637e2338c67116bd232e23d843a8ff303dc20087f89187023460347c181061f0243bc1d910ed1cf6076873c90fb21f4488489f898a133c51940d781ae000a44bd0fd0bca4162447cb7f170a16445bb46df89663fba23cc989132616444c2444f89d210521bdc5bf089e1b7c63e41b7836e11e48cf803106f5222630f86290b0d157622f8f3908b5137e2ca853713b1082626f82091399137e26f84d51365113e227855c8e0b1c14493812713ad113e227821b0ac90836100820d006900561cd801490fb21f4489488387d201da1b3c3671cd51c6638c8129024e2752414c829135921f61af890e90eb187c30b86250c562552437c6290c3e18943158d2d15b6276c2c3439f85560e7a2afc3f50abd05f621b817c8af303bc4d5431388d615e20d0c54d062505fe2a6817e801f0684007486b881e232a42dc5c1112d212e2dc845a908b28a4481483d80722772216c199085920ae31a889e900f019c74343b586020ed23e9c01b0fa51ffe425824e8f5703ec710457b853e21da1edc059074a11541ed440d855a15ea203c3ef10550fee203886b07f60fcc1f68e14880f223c206840707fe387a206d0c9081a38423d0c35f0f2d1e7e3b380a28ca71904329479d8c9a268c89942278362089a295c4d50a551e5e17e8d7e8ed311f42ed44af876212ba3b3c5c11b11151624a86350a890cfe102833e8e670f8c86746758d7e1aa41a943b387ae0f7402c845e85f72dfc5c285c71705048e0ec806904ea010c04086d30766495c365867502c207ec17d812311fd15ee23a857b0f5517d62fa85fc8e2b132c26284cd15811ba602e83dc812302444228e5e8dc7040c0e94333828a0cca1c7c145071d1b6e02e915f02751b0e0bb840a8d8305147b746bf857e08c20c5c15f06be062c360834a8d7719143188aa2868b01ac1a246b99f6a3f341948f428d37160c392919d06151a1620983d688e3167c2ce8ae8806f11c401b467f9c2a111c709467d90723dda2e7c05d12ae0f72048c091108a3cfc13a8f4c8b47007401781368b43034c544459b805e00cc7cd8ab307b9158e4db852393620ef44d944d78636335224dc4bb24b510fe1af8a92802b020c0ed801514f510c615586c280af016c02b819a869316c46b9834882c7058c3b383528353113c10c81a8885b03ec058c055016110ae4cd831e87a70c140a4438f824e055c444844086db18f48c783170c59003600685a306da16842cd8b6886db168c5b9854d0b46126a1b4c03304d10d1641584750cfd0cfe2278560842f04cc10b42e78b760b9a196c54107a50c962e08298842f085c00542b3856604a409689008567248c09389d2854f023c23c8d0480eb01d47528e8104de3a62152cf631e22053c6fe41559d860a9476b81551b710a960a981511b5509fe182813118a908962e385990bd506a62df8562831f06f4290416b8b82135a0b4c46903521daa08bc2c31a25041622a843e819311a4078844709ee059c35f86bb02d21a6c2158009013501d603a901d04e63f2a03ac27504e23f0a01bc39d0859003656887ff15aa2b92001c003020a040c72382a31cb60a9471e8e4f136a12e472a816b1cad000e082800311be337a005c3010641000e00181051c920e442634003820a000c0818e4680070414075887d1b2201941528e3d1c9606940018b4924ea1dac345800b1c860ca41128e5300ea045a005c2a51c7a392c0d2887d1b22019408280eb00061dac345800d1c9a002c01b803d1c82077c08280d3019e21f46c880c90462159c3f18e511c9e1e5c72c400b854a38f472581a510fa3644032810501d6000c3b5868b031e337a001ce4b054a38f408280cf01920214043800b1c8a39440018e4103c221fc726800d0d1647b41cf88751c850036082887d1b2200fc66f4003858e21f40f9824b020a337c43e8d91010a3914006800301d61aa472c840f00ee1a2c8f189c0831f21f46c88117820a03ac46e8076820b0414727403f807e100c45941059ca6041408b8e43053e21f46c8894507ee119c466867c822f0414163887d1b22045c1608e5b1ca6063c72741179ca601c408289631cb200840748e4f0b9e045a082c1051c8d098e1fb88b2820b396440381050ade393a082c87d1b22098c03780711c7a0a9c7218e4f07fa09fc41e83291c96392411f8e41007a01dc34581050566396a15cc03d11dd09fe724826304fe01c42c68e4f00de38f4159c38f11ed09fe43e8d9100e2390c72782a71c960aac437827e84c7201c1318e5b10fa364415682a71c9e11d413fc3fd0cf9098e010887d1b22258c15b8e5301d224d4231847b08fa393c7288e57263a021c3999235237a2ecc01e8e410466)) (q (ReplayFast.packedGroup 6 0x17546e48f6a91f304a447c493d94de09544b94915922a2b9a47cc3bb11f2361a48ac93d167e23043aa8737066e25448c7861f063a07cc5d38b74921f24542a28ac491bf09544bc425b8a1e2d520dec0e724cd063e0de825b031d23768418ffb0ade426a25fc4bf1651226e25f8b3a8d0f0bec34347259936143c58c471180ba1ba4303c031026d12be38889c08433317c10c836393620c8a198c6350dde1cdc1dd85510c0e200a14bc08d01120a5a188c5bb011a02241888294828f0d8c0a3833084ff0bd444d420d80660b9410685bb0e49085e8a4809482d73f1433f816a835309fc10b800b095e06a2343c5d52129194646981cc8a3b16dc28e45cb829a3e1210ec5b7043a1a1a111cc4d04fe0dea0b6c53d0b96088a08ac149244a04540b644718ca211c2437c0f711bd18c630b886e8b3700ac2cd41eb83be07aa2a1c2b511b90f362a183cc869f18c448742bb869e0aea279c66b053213cc14b46e580721b924cbc3fd132d166e00e859a83d700740f540c9834603224e5c40f13cd271626789de81f703ec4f84181834a06020d4cc4d0351270683c908107d642324dbc3350a82084c31786a31363017453444db89ea0524182831e865b136c1708335027e082c31e832d136126ae0da89aa8caf06d432b49b5855a018c16b826a9367276c2c649b184a221bc5d18c008beb16e440d85f48ae7455c0e780ff0ae6093a489c3bb0772299a412c82504911fb63f68418912f244c44b49ab84ee0d4a0f8c22d03e10cb62e0832c93472cec53a8a9d219a25ea4c4c62906060c14218862e85170a2c652432d866a18f410582e109b604fc437829283e309840f84215842a0cb22c9ca490b2629424b1cf5b02a637e22a5c54b0c9e043a4a3c59310b9251661d835292531aa4149417982f224a4283862b106124a60bc850891ef14f46bb48eb94de28b45948973219a2a6a472c2ed0baf094412785d7057e0e5a467c5d10715231e46782110406231a467c31d064604cc32248c780e2191418f48c597da06bc3a0837e91870f2420c46098c12407a175c30305d51efe17e87be917716ec432820b05ca1aa446382989093174407447398e7221248818e108e231c446fe83fd20f522862878b468e4f084c393489981aa0bca1e6c3cd125d21fe087813690e710c42b0486d99aa22c42b0453f8a7e0252431c667067d21363338324909712dc12546018c02155226ec0d109b915ce2b985fa908f3b8c20c472584c20a4a2b9c57314ee1c92421c5b90766212a2fac5f50a6520ce02f8f8c905f0b94481481f84aa408a40ac30116020cd4108878f0fca203e086813689b70c0419a813e81c305dc18084db01c206f445f47df8fbe2ba23f7ca150fc706bc8d181ce8fbf28742678cea8d772ba4238ca1d0d762b642388ae6887f1f7c50687df087e29723efca6506be28723eacd2d04d11efe12a8dc68f6b132c1c742e385ae0b8c074475da2761ffa3a9c0f5176511262248753088e11147544753a0e6112c7564017802e3694222844b1b4511267579085089241d23a8c8b503351cf66b087968e3f0d7c37ecf3b0f2d16a612685a904911a9e12686a7049116a6080807c85d7168c19040fd85d616a205ac0fd0169004600888c28183004406046f9802223da250c01109410836008820c86f700441bd45f5802217d225bc011096d06a600881a8854f0044153459b8022166a373c0110eb91af6008887e822f004408b44fb802213ea2d4c0110b510bbe00882ee82e700440b9468780221bf233fc0110fc50dc600883708c8b004435e4511802214422dac01118ed10c60088c7c878b004466342d980220b621c5c01118250e0e00888988697004453642df80220b7a074c01101d100d60088034867f22dc0bf419195ca2aec0c8833f159906863b381a0869314e412a8348867f121486a43258c7a2a120afc15f070630f41a5430f8c7a4472156c5c1015a0a5a123d0dd21a613dc7d84191958a064456b40e1842e03820fbcb91078a22ea095c011067d038600887ef185e098425040df8356064c0e640cf833204e2038c01102661b9a037c02f04c222d200bc67f1b3d0046008812b067604ac00887df002e258c6494017908e05140958011106a038406f88cf1252254400b88e50bba23141c98591128a251a036c2ad0e7900961cd82f8802f0044038806d066a093a008c017019e00942da8339101e21cc008849d105d009600b806f004a0ce4095c0cf11d501be067806f09c623aa067c06f097a33ac423406f9f2e1f7a031c0ad0649008e031838a802f033c037806d0046005c187812b0276055477e853103ee207c0968ed71e1a12e478a412b861e091c1f4886d00e201bc0368023002e191440a813b0faa0a9488c87b50f7e1bd43918387106611040a2836302563d7c6dc8f4508ce10c2322c0cf114115d62ba8f6489b70c0437c44978ea6228a187c0cf061e228424b811f108613140ab871f0d590c3e24b811f061e133c322917f0f7a1ac40a28156861f125c08f80cf0c8620cc44f830f22fd125e3f2884710da033c47581451a9a218a187c687092d091e06785b510da004443984db105e004488a8247182e1ed4407835f0ea221343f2811f092d091e322917f0f6a1bd4038806d05ee0c3c1238a8a92c7138c01240dd8a6e125432383bb147d033e06e80cf0fbe) (q (ReplayFast.packedGroup 6 0x14c4257918f0c3a141455e842f0891137e2248abc86bf214c42e82c3141214dc2a884df0776244c50f835f1529136e3af843d85f641ba0c5c4490316246a219cb23112e2e121eac06d03a1062e5358a2515ee062c54b437f8c9a13b219ac0e711310cb621f9068858721742ca885285771f4c0a4417da0ca0fd4833415f81c6034417940af83664ad41aa4093887a096a036c33501262fb40d782ed00da17ec1618903039220541bf4093866a01b40e5832d0c7a0aec3518a3706460c7c3f280930422189430f86450392463c057870d079205f422e8433082a0f5425e835d0fd62d5c52d815f16810f560e5839705b6070c0744383889229ac48d8af107aa2bda15dc06d03920aec105881500da0cd415d838304820e5c0d7837f252a084c1968663042204dc31e854b00da0cd415d838304820e5c0e58093037a045c11b858c8943047c0884383865a1074036832d097a0cd4331811f08320ec42d783758c0a2d020afc93f02be2a4215dc06d065a18f458086290c3e18940e4887f00f225cc20c832c80db0cd415d820b00da1f941ba84a105da2fb41c187ee89430cd4036831f0c3e463c15d87e509b614440de8513131a13a459184a1112e16bc5c24529874a1052289c1bd0c52187c7344511866a01b426d832d063e187c8c782bb04161f94109820309d2144c27484a104d217542948511058914a62ea8b2309d208c42ba889714a229243298a568a272324288c237083912861208154884f187c8c784e88757261447b8a7e82232e0c58a8b41084e2dda036c2bb04160cd41ba806d05da2fb408880a3070707140de81170bf506fe2d789d882230cd40368bed035e0bb415d831904220cb431e87ef0222199c30e862710fd04460e7890d0ae601ec3ff406d8576082c30380a30576082c1ba82030c0e084403681bf09422e74294406d866a136c30382bb04160dd41018071030e0e0c0888319023e084c19683e9070218f428c867119262c8c327851106d20e5c35f81bd131a19cc1d5819900da196482d90f71d9a4414289903e8cb3276421e865922f21ef2288cc93164614642884671866a136c30382bb04160dd410180710706044408f821303e60cb425e84e9231e1ce41cb861d0c3618fc20981bd075e263420f86710d421f8c3fb850b0e161dec3c187310e8a34c439246a196b218cc53e8b61164a29144c084950a721efa338c51904b61a843ec8a410ce205147c447e391ea2d1a350c6330c6a2caa343c5c716d90e0e15d86070416028c15d80930c0e0e0c343849f037e064c294c5290a091a1e19a883505762c8c274820b0a3216bc3f889d90e7e40fa303c2bb042204dc08681110632082c19a878f0fc5144612d90908223024c15d811107060cb41208213041618f42888c9316461a84113c2270cdd144619a82bb022213a48c7861901260e0c1208213041618f4337832d044f230c2e1411185760904196841d044e0aec1058815022110f621e850b0b222282285c50f169910f65ae859116b1044619a82bb012610f4274832d106a12f4288810d0222082c10987d30482047c8ab841907621d8428589210c0e219c2c886051669181e12d8b750c661f643028b20887b0aec108860685770cd4355831d06060aec1768a150492231435f42bb8d0e0cd4191831d087a26c403182ba93b32d9c2878b5693630cd44d8443d866a1a1c18e861f231e2c8c27483350d5609241f0863d06460c74312861f231e16bc21e882d132926c635587e28d0f0cd418e89b10c3e27348c784e9164616bc34349d18baa441c88f82fa911f16bc44749b1865a0cd418e861f231e13a420e499999fa01f4027832292ab25541484871811e022422488708c07180c7ad493b8cca19ac05089e9127524e61eb8938908313dc71647578cca1d5a1f8c84113b20fc420190aa9083427c70283f7213906461eb8190907f20fc4208f24895300c41ee4471953212a2196c471066a0cb454c832288e3496c196c32d0392139c4cc89d0832326c42388190936326c44ee8401080638da4eece2f081243ea4ecce0707d6382a4e8c5af0f022ba215dc397085a0aec14849cd847623224e0c61d075d01b64e089cd02a63d7c731806d1ed52736758907d00da42524e0cff502a63d124dbc9b70ada15bc84149b79fde15ac7fd49398abe1f7a196c939065a0cd4254d25b06450cb649c832d066a12a24d8d0db21aa103c70b497380ba21fa49cca99066a082c1968a1505da205412782bf23f5108e59c83b716190cb619684231676151449c493b88c210ba196c5af06592456018801f026d243e5348322921b034c07181ce921300ec01c80028e73093c35f83968abf1ce42af47e38fc60e5a47cc1d9024628e244bc897220e41742f390fa903f41fc57347c78972420a12dc25b16c90cde31483ae865b0cb425e89990bfd0cb619b890f066a0cb419b84eb0d0e26dc26d8f650f8e167c0a28a4a8f8f1f1c0a28a328f8f051448688f914950cb619b84eb066a1a1c59e893b02523c4c2d1832d102a264c5468269103d0cde19b84db122a1f1c41a85d520fe3dac84d8337106a25440a28a190b22285a3e3c7c7122923ce0a28a528f8f0cdc26d914312a2463c30f831d063e084409b80310dd21f1c4b98495028a23cc2a2890892e73da47ae83ef1ebd1f1e2ea89730f8e167c6e4909a92e7) (ReplayFast.packedGroup 6 0x12fc4988687217a17a482944aba29a155467a853711362d6a1afd0bf21823dbc1af90ad0ad64992250c6ff098a12aa21cc03100660cb401683af086209a418a840d05fa0ec40368377097a1a1412681f308720f544cd831f023e18142ba443990a61bfc42e84ab0c6614dc2aa84950c8e047c3bd8869063d0bf60188033005a10c403685af06ee1d7c17d82fd041609342098438881b00c4019832d005a0ebc21883a90b5e0c54747838d063a0c7c59181f309410ebe1618315070610341d785210ed90ebe1618337063a01b409f83150706084c206831f023e07cc25e86510a522bf41d7452986ee00cc13483d5092619a43778c870e1e1cdc59a88eb0e162cfa1c1c54713821612196c06d06ee0b0c05085af062a14a419689510ebe0bec1c1432d87ae0cb2300c0d30ffd14a631e838d17f604fc386432d85860c5419b831d04260cb420684e70cc2148630e861b075d0cb62a38e8f0659103603685af05f61d7c0198377066e04fc13483c38e7e40ca19bc62b066d0e0e277843885870f0c16185290a420e0a17cc601081a153c84e82f91ff91806853854f1fa9172686390b11fa60be48024383874a0c541d683c31d1e0b0c20c89510b8600c40a481550c7a12f46348382881b3edc7e886b908190b0e18a83ad07863a3c4a883a500da107c1bb85c906da214c37f885d05860eec39945c9887e0ddc40f8ac715b201fc85383bd15710f0e1d283ad00da16bc18a83770ebe0f0c317841b05f6223c863441b874a16341c6831d09d208dc20d44399646430217ec75f069e10e417e43838a3201b41bb818701f21d4408f86510706024c85790b92146431475c856b0bc6112c58343838a32431c85890bb214a3aec8618f7300d611d404080f10fe60fb412d81a70d2a17243b5436d87060db484e840121550e0e85883832175155e75d90bb089642921e1c62f065b13941e1432598b6231a18ac06d06ee0cb418a80a1064a155a2efd0ad216e0fd485f4349967229cc1a489788aeb19a43878652862b0cb42ab8575062a18648c7457582aa01b4196808f118e16bc1d2875f0aae113c2dc837709de2c8c6998d588aaf01b45cf82dd03a50cb6036832d231e19346688f030ff512ae42986ff10ba125429b8601095514ee463914f01b2177a26fc03d0ea5109e08f865087f7034c06a85dc87870f5c29d432d865a04fc105830307860b9443288d111490f0e036815509d20cb409f862b0c3e2c8c51b862904160ddc21380a10c7a27dc33c841d07860924160819912a90f0e31589cd1942140c26f432d80da13a421383c301f20cb410182410b5e09a43af8b2307c30ddc350904f1d6e09c4816432d878601b42748377084e0cb41d880f906460f8408f823b0b5e053459185750ce10cb6036815509d20fec20a832c882f15bc41143c380da055427483fb083a0cb65918175065a0f5c1e143fb80da13a42138679083a01e407c807b082a0ec435183e103e6084c11b83df07522c8c03683770dd20fec85990b7217e105c75b43fb87f6155a374c06d06ee23242c5814d063e18fc2ba811f10aa19c21f0c06d16461a8412483e110591a8e15b82f28d430ddc42790b3216e3adc223896c8cf301b42748b23065a1e045cf89988aaf214c3af87bb0aad19c63028a328a43266c09f4427884e055404788c70066276c432813f0c3e3b8423d8e690ba9109e0aa808f118e01b4213831d063e084c08f8671227e07cc59185208ce300cc1348377097a194432cc3d50f8a49a451d8653934628d21eac63307a9194651d86fe8a7710541e187de8a4316bc088450b803e00cc04786f9085d109e213850b02aa023c29488c68a17055404788c7084e0e94036871507860cb61bb832c87ff20c429043f9967e372459d43ed8a162d721e1c3c307f20fb486c83f3219d0f0e1e1853b21aa0fd486543ed87fe0fb48754645801a21d2303c5af0ebe0bf22b9c5af0e7d10e62d786330f961dbc5c18b41111e2ab458a44238f6e2b743248a2487ab18d4669893d16510936128867904990c3e2d78b7e85fb29fc5258b6f05fa0c3a1b1d0a1205a108c1b1893d076e0eec581436387720eec5784347900a0954430430f94fe34bc4c2418b868e25e20aac30f02aa0f54331857304160d8c51b890f00aa239c03c8915023e04fc315806d06ee16bc3af84f50a2204942988b9d0a0a10e40c5457382aa15cc109815507aa15cc0368377057616bc3af86070a2201ec32846078b5e144e25e85128ae70d8c487854b80f210622a2d04120da3fac833818520c9144e5a08545127d10f62ea843c8a23258c83444dfa126024c8484451a06241441388eba87f7214c4a3875e87a70b944328adb04910556238815487070fac852436d87ea0fbc84f415582aa0c3e18087e50d56084409f8137021a1e3a10cc0e302be1ffa0aac30f063e08641e98154861f08640368377061e2544109836308a2050c2d785d50ebe0bec2ff90c0861f245410c86e9227e0c3a1afd0b3205a16ac8604347967234bc539430f8fbe0fec10cc06d07aa12f41b6813f041628dc10c862b0c4a29a41b1801f00aa04942988b9d061e14141a385af070604d426f837706be0fc21b6c51106460c7c31586250c3e18a41b684ea8a2313ac4a8871100da168409a812506ee4a3449d863d0a222a143ae451180da0f54092928d173a))))) (q (q (q (ReplayFast.packedGroup 6 0x29fc12a8984812713bc59190be806f1d7c322402d8c7a055406c802d123e0ed2016c06d0c7a03642d78377005a00dc5428619231e1d7c2bb82410f2100de0168213041600dc0aa80d905761fc4108806d06ee16bc04986630ebe037409a8111063e1bec7d08305118e056c45a8603046e09042fd85c5026214cc28083e1113e17bc3048a2082630ddc3af860305ea0d3c2098337083e04c4831882302660eac5b741338ebe0d2425283bd0a6e2c34535896b144a108c3df41319e363be478e84171e41044606c8093005a084406e80370cc6193c109815500da18f42d7875f040607cc1bb811f02620c6409982410bfa17ec335853b0f86105425e8110826715dc20c87c307bd037603680370b5e024c331875f005a084c10582bb06ee037418f88c9046e180a06ec1550c7a00dc06c806d06ee00b4105809303321d042d786630ebe1fc406e82410aee19ec36340dd85fa17ec01088ce812701b4016821304161fc4049918f0c3e0c7c89f847107ae12f406e855f15b1037608f83d70abe2af40ae8ac681270ddc2d7875f01b900b6036837702aa00dc31e80d90b5e0c8c18e862b0c4a187c18188b7150a217c8c787d50ebe0374016824d012604cc0c985090a0a0e942988414826716bc1bb875f01ba0d3c17a86070316125409f409382aa00dc06c806d0c7a16bc1bb8323063a1894542885f0c3e463c3af802d060604c409988c70a76024a09fc3e909ea0bd408f813f07620e9420984ad0a661d3c195847d06be271444f8649193104fe19b8399085e039c23d823105f21722016c7410c3e463c09981990382071c01688c707be00842ab8886805b00b4424838c81bb0f5c3ef84eb0bfe0d8a06cc0d906021f940aa806d09fe00da06cc0d9006e01b41bb85af0baa037433184da81bb055409f88c70df6047c015801905d2033403685af06ee03644cc817d12a2281c1ee80dd04320ebc1f888708433235c2e1417d8ebe0ddc21e413f80da16bc01b813f0cc61d7c1bb80d9087904fe01b863d04b6254409f849f18d205f451b831f0b86187c21b86610a62140a0bec0d904b625440368377023e03742ea906d20de05f440f40dd90a6217421f8595044e09fc06e413f84b610ac01b825b12a201b406c8155023e11c4179813f063a07cc113913f043200c41bc814906ee17540c3906d033214c4835906f103e0db41d2828b081e0ff485542f39336096a145ce091b76372c7058d9d0212032206ec6ff10a6217421f863501b9096e06c85d500da16bc1bb84da844f1bfc429843f0776128209ac28b016603e430040d9806e055403680d9060213fc3f240db81ce26ec5fb40d980da04d40aa80d900da036c09f831d05e600dc09a8bfb0b5e1d7c12d83770a4a18f411382370a890bf62288994844f15dc11342f3846616345cf86a284b70ddc3ef85ff09d6177a06dc13502aa01b412d80d9918e036c06c85af0bb6024a12dc2f3064604d4464823704b50bce0168303026a01b41c688c9058216bc4ed8b9f1d7a1d7c19b82fd13121c9c23785ff09d60bcc69a83e085fb0e3446482c11d7a0cdc1d881550ed200dc09a8b9f06060c6417e8999082614ca17ec06d0b5e2e7c08f82510d460ebc49c841d097a0dd2161c5af14b5096e03685af0ebe0c140a483770c0500de0aa8037060204fc051417581ce21ea01bc15500da00dc19240938042023c046837711b21d7c4984037806e024c10583d2812700dc04982c300da05d412d913f231e12f430f831f023e0ddc01982690cb10b0e1e5851c84b701b41bb8315012600dc019826902ea096c2d787db07aa2ddc16183b1074a0f2469a82fd16fe14dc37787370aa215542b590a920523ad42d58273131d0bf61bb83c2858701b418a8037012616bc5bb837702ea00cc134825b07d20e6416188c30bf6090411d85c912fe2dfa161c37707aa2ddc5488b410f8a49a416183bd0ae6409a161ca97144a25ac8668b0c84b700c41c6858d063a08dc0a484e90a2105d603685af0ebe44fc8c784bd0c3e109c18f4093806e024c09f88650c6222ea049c06d02aa00dc74981750fbe0c542d7875f06ee024c1d883a904b60d3c5bb8b7f0a6e16546b8425b806216341c68585063a0dfc11b81490a21024e019826900da16bc1bb851d1d261f7c3af8b7716461394850902d0776106a01bc31500da0b0c19683cd006e0ec41e4825b0872024c40f83310b3e16545be425b90ba214c1c18595087d024e2068b74806f01b418a82c302aa00cc1d783cd06ee0da417e83d5065a024c3e2876308860fe428c825b215e430c851902f080e15ac3978571169a2d7401b910a84b7096c1f685c70e99024e1e68377218e0fe4049851921890fe621b849f0a120cdc1fc443986ee41ba17ec2c3079a0cb4036885d10a61bfc29b86330c8e131424a8a3b05fa44921fcc859063d0cc640f83f90e2a0cc220dcb3911be29ca206c68716e10ebe10589b48707214c3198a2b10b90cb616183150a8e0cb41e483831d1e106a196c31500da16bc1bb81350fbe1d7c2c6838d063a08cc26684ed209e430485f85e517090bf608f88ac858700cc18a832d075e103417e82c3027e082c30f824d08261db2161c32d062a0ebc20682fd006200cc016843107620b0c036837704d210e43b6861f063a0c7c0f98149023e12841ea835f083a09042558b7516b2) (ReplayFast.packedGroup 6 0xcec0058a0085971c5c164c5af0b4d0aee2d787130b4d0a2e2f1848a84ff16bc52b426389e2146210dc5410c9a2672103d153003a19d425340cd8032033201ac21b040e00d212dc4730425094e0518266844f002c19e422581461fc2111c1e10016087a10ec3770141086631b8c02842703cc14f899684230ff42d2420d81ee46ac502826d088603e2105c28f00ad080e78183fb1ce217720dac1b5033507de00d84a883e31fc441241e5805e006c10f41b9868e23620dac1ab0dc502d693f80b5126609420d9c273203106a631a8637139d065e33f845e81af000c06b82751dfd06461dd89be831727f42c889f282fb1e441eb855e82df1254323882a82db048c49b402b805600d2044c08d01120a520aec8b108c1051e30c8b9a805700ac106412b803a04aa09ac00b0d3504ce00581e482630fbc1a2412b805604aa091c3bd07722b1a080c2df06e20e5a070c47b0715037631d894081b70b8433940d982020a6204bc09712f1015e02b8fa0819b033403e40b781b22dba049c03d04c501b606b8eea806f12dc3c8402d9492165c523400b80da00b40058037067204c201bc06d00160ddc01b802d016e16ec04940b78b5e01b4005802d06722a4452d873d01b9024e6ac857700ab09142fe400b801600dc333895e80170c043d7803700aa002c109821c801700dc02a80a30c7a002c1808667005a0ce4362833f097a024c0b180b188fa14ca049c03700aa18f4333802d06721b1419f84bd122e17fa02ac00b00da0154180816301ce057410882ea80ab00b401b8879016e00dc00583010f5e01b4175867502ba024c425400b8cce00dc31e88b7001600dc3d780a30162174c467400b806e20bc02a8037060201b409a80b10ba6174432b8be1001502de11f85fa8017002c18087af05d6102c049880f096e062a02ac0370cce18f407080b704160b942dd829900163c1c02a824b0b06160443f40b780da0c0401b80e10ba6195c2e885af005a036c19c8be104ca002c1d18033109a10ec05b89f9026619f458a40e1806e18f448f80b1860201b409a858c8127038c13281b4806f00b419c85af170a01b401683390b5e024c3af8377006e084c05885d505f634ec10185bf01c102c60498037005a0ce4036846f0405024e04980b1006e084c1118190816300dc04981230b5e084c0168339028e0bec5bf8b8316822ba426c816d132a02c41298e7519ca06a20b6c5990b5e2d0431a82a8828f00dc1098301005a0ce40368727028611bc7cd80a308160574361816f09d617c2049c14700da16bc0168339170605b45bf853d006e084c17d800b06022d0417586350cea359c04982530161051e091802d067216bc5c18a5b006e084c005811f028e2ba417d8b7f0b3214f432481f7132a02c412985b10f2a1e6c3c986af0eee1c8c3d2857f0afa0e1c112832907e6055a0b6c0370426002c180806d08de04d40494147806e084c005872709fa050a091c06d005a16bc19c8ab4806f00b419c85af170a00dc03685af005a0ce417d812306ee1d7c2ea86c5061e164486341238b5e00b419c8b8500da00b419c8037024602c4129826d0b5e0bec186888f17062dfc4768b7711d22ad452d853d0eea188c32487950f261dbc38187770f4a1c2c0b6857d0afe17ac2f6804b0736119c0ec82cb03f61b24691876b05fe051a058c20b00160c04036865706b2034c16b84290522065c05841238b5e2e1436286330b5e223c5c18b7f132a2ad469f88bc81c32a4455a8a5b230219a438d870f0709036e0d988bf03720d5201bc06d005a0ce42d780370ebe2a4455a86fd14b501c656d89b2806f036c105806d0b5e00dc01683390f5e0c04005811f024605f407080711356094c5bb81f116822e0c58a8b57114614e42128c470ea907c605683c911cd05f6016806d0b5e0ce401b851302fa163411e841c824715240f840db80da00b419c8203005a048c18b823500da084406d858c84232f8432b42038b5e26545488b85156a296c39f82c8831701e4125412380da16bc016833903161b14319875f0245062e0c5819180da0c0428a800a831701b401b8301026a002c049c5a30816203c03c824b1612024c1a94135845e1b5432b41238246296a00bc83f002e053c33e4123a3021c043cb8a90815f133c1c44093898e2e3201bc02d067201b409a800d0b5e175401b82fb0602024c0058f370486082c3c781911c75024e0368135005a0ce401b8301015e13fc04940af805a0ce409a800d00da16bc2ea803705f60c046c5818b1c763c1c1228243047a3b3c830800b1fbe404c057804f03b2048c7c5807d073e131c322418b80da04d40168339006e0c042d78ae905f61754006818b21be1c440058f3704161e3c0c8c1b3029e3e2a0c5c5af05f617542019100826b00b409a8243047a062c46483208317013c03e8b9f0b1905f616e8b9f0399057607381750ca90556116824a827f02440a78786826b00b419c86bb09d61e02099c14514b5024e0168339012613b400684d113a1024e016833900da024c1228243047a04cc190888905ba25c2099c04f00fa13bc2d78b9f0865024e016833900da04cc1bb87df0b5e2ddc3af8b850b3e024a099c02d06722c8c277819100da18f43cf81d0826316bc3af41118826093206ec5af132a16bc5c18a91156a433452d40378baa16bc1bb803681b3)) (q (ReplayFast.packedGroup 6 0x29421a808d18ea00ac28b8036805700ac05285b918ea26a421a81ed07fd02962dc86650cde16e422f86150a3600ac2dc930f0ab900ae2dc802b015605e4172810b05320a4c05280110bf1042e05585b90cca19bc42f885b0056042c142845e82170b9430b83110b720a541a980a5069617da055c02b0b7219942808435015619bc30b82e510620d541ac83c5014a0452055c02b086a023c184883105b21e42015c10b18ce20ec281849f159202ac01541158b720a5414c827b04c21af2085c00b0129041e27a81f5022903c6513848514b1037e0f1915a81930adc33d85da806700cc00f821e818b154c0c540bb81e6096401e87c8812719040f4405b801e209c46e405181a60adc521404f86a21eb2026c8b701f1011e22c83d6808304e409b805b0d55005623e80e88027042c02782fc801f3fcc00a800f195e32c4009804d1bc6014417980150026073402080bb018a0e046588caf001e01347f7826d0cde0a3c1468fe9133e024a020c041002a003c6578cb1038601346f1804700a34a343418ef70036053c0a58f44808f32c4657800f002a01346f180f507023fbc233806b051e19bc7da8289051a011a026cba3223a49fa020cfef05e600540e781ad1e8a06c44494015801e066477b80150081011e7f489871fc1005600781991dee3fbc0a68f4502a23fd400a8531112500567f7800f033200540a68f45032a182c4494015801e3c1c1f4804d03323bdc0ca8f93020e061c7f7806b195e32c4028866f0726090417082db194e3fac7da875908b2011c1338fed002a3f82028cff907023fbc233806b1fd203dc2f480511ff626dc45582cb0de101460ca819904923fa407b8ef71f26041c0c38caf19620e5c10587b308863fdc0d181e08083378c0a7814d1e89003e007801383623fdc7f7814d09723d12007c14d1e8a01040078fed002605347a280671d0603c41798caf19620c046f1814f1dee01740288feb027a073437180df030e14c47c9866f1fee042423480c9112a3fc47f083a505620a0c2da8266827b0bcc0078fed029a3d141808de3029e3bdc09e81c905fd04f6009814d1e8a32bc179800f1fda0c046f1814f1dee01447f581a500ce3a0c0788cb1039e061c0c9866f1f26042409e8ff708d222547f082b10506094a09ec0f101020bcc7f78467112a3f841588011054e3fec7f882af2486335a028c2b507260df2009c24f00263d140078fed03aa010636f8ff48027003c7f6824f05e6129c7f48ff90bd207547fa8013008244fc63988cc8083198c63980ae802706b40078fed049e0bcc7f784671fd23fe42f4824900a6004c74180f10082073c0e68525070222143a5920913060b547f0826d04450106741800f1fda3fe427a8ef7008206b47f784671fd217a400981870032110c1a1814a803303c434f809a80270bcc1f484a6801f003c2008ff8801f3a0c22580450762003c0098051027a023c7f8845d073a0f0400580290032204c09d812d1ded04f61638de300ca112c02280f1195a07fc01f889d0d1a1a4c347852524ae1cb43f986890916061c13685e116f2150c0ce8feb11c2114c8904051801e378c741872b05f1004e0078de31fd23a0c175844b0d321d2434487a9062609b41388fb5055a3fea007ce83089601140078019003601447da8ff90a9e04f47f487a90a3e1a6400984d2827b3fbc0bd89b705de3fdc25c81491e89003e741844b01e23fe40078ffb05161d2491a84071fdd003e7fc8021001e07fc74182411f6a04f47c98073089632b41778ff703121ca47aa839b1fdd062622580f10d321d243f984890312460429386ad02b107fe23584691ff60bbc7fb413d9ff2008417981ab027a118c23582e3096e03f43518ffa827b06ac7fc854f08960114078813d05ea1fcc292869916f21b3439481931eaa0f1c77b8013025a07fa09ec1ab00160bcc0c381cf0a4a122409e87491dee1ca409483c6801f3fe40058e83089601140788fe9049217a40078f930606122c3a392570fe602740c3826d04e23f84111813d18e60acc77b430388ce3fba007c5e90042112c07882f306061fe4189849109163fc47fd852508c611a408b8ff71fd60a9c48682bd030e003c7f043038e8e495c3f98187031204e477b41e181063fe47f482490bd2083424582a1053a1d1c7f58fe123d6078414288e30da10c0620980530b52090425342ff801604e217ec00b02750be6349883c85eb112c44687f2851711ac14542f381fe040c12740939bc6024c7da42eb8d1e20f2156cbe51fc105ae61b8c350cdd05768a185d48153450c1738a130baa036a037c00b139d00d601a80330062007c0b540358016083c01a802f015a18ec27984f8806b02b42df845f01523b9c1758435006a453c0ae82ad00de066a175c5bf0c7631a45dd42e98cce1d948cf42d78c6a19a2115d0990f8e3daa0f5c5af0e3107a63248a5a823b189c314811c827f07ac09f800b05d104fe09f800b05ae008411a822103d227d44d789a713ae26b432486350f9a0cba0f4c6a903d219d4314830910e507a611581e90cad0ba64fa89ff0b2227ba16fc4c513ad07ae16b82390f2208f42fd82c1046207ac20c41a98c6606a216bc23905ae002c63989f500160b742ca89ee85bb002c4de42d7801627fc4fa85991379062e0c589ec827f16bc16b40d7827e01b606b806c85af) (ReplayFast.packedGroup 6 0x18f42f3814b054618ec4b4853503f21a4c5b98b2b0e5a190c7bd886e817701440b28a55045a026404b85670c7618f46ba8d5b0b662a9c08484670b8a0ec44ad8baf194600f429a868b0d1a478c36589911ad21ff436a8ce300ea02ec3d881fc82cb025c5e64109954e10640fa40f58532328c3fe803d0a6a35a439a931c8133025c0288d02812f025c0288109046a33a204bc09700a204245d68cfb081e159c646886b05761a4204bc05102122eb467d840f03ea03d42b386390cda33cc20c841d08ce12f40b28235175e3234435803d0d161a345d991e324ae1b2c67b878d0ffa0e845f582990daa02d40fe81fb013a02642ce8bf1012d05960288ce90213159c08481650bca17a46bc8d5107fa07d420c805114aa06fc01e8b9317661a346b1925708f61ff45ff87a908862bfa0b2c1090ace067c1f48165046a0b240288a550ace1e2438b91e30d2601dc5c98009037e1e3464b41658ace04240cf83e91a3205943c4871723c61a4c68888b300121e320dfcc9d046a34620cfc1f507fa103c6a84109978204240fa83f5177104262b385af07d22f042f480510c7618e4336863d0b4e2dcc3c491e3176208d45d0810904fa0a645dc87fd13222ef20b2c56702a70fa416441099742153c5db40b580a202d45f58bdf04de2f9a07ec051049503a63f4881081a315bc5bf40a5984e15bc6084051814a01441228d1880a3029402881f51782032e6a883fd1ae9029602881f50fba0914688824500a207d41fa8d2480a3029402880211a490296028808d0cda185c44580210c7208fc671829701490146309860f0206034469281bf0b5e014406585671a22162c2d98233047611ec6488bb11a32137c68a40cb8206034431c81bf1a4a16bc028846307d22dfc074800f046608ec6488bb101960bb40e98d190a4a21ac07a8b8b0419032e31d86390cda18f406281b9108a07a45c7804109ea04e45f78c6d1892061c0cf8109107a054c34580cb02ca0d9c0a840e98ade3442028c6130c1e03f425b80e900a2082a0dfc615036206ac690850503da07040df40d18c720342106c6390c7618f424785e1018a327c42241bf8c7206fa0f6c6390cda18f409c81ec8417185c31c82b505620adc1a982078ebe0bec69e41f585ba287424e8ac683e323ec09489be83df288c6068a0283cf3c0c1b541af835e0c9a0e7c33b0055072e11e81368103020410641c38102458a098c081026105a60408168837b02047d641b7810228120cec0810ed5064604082d0831b02048d641838a460ee40c8417b83f220345114161993e2c92080c7cf0145039e58e800b193e278206ac12d11a902e605c847708d243b205cd0e908d643ca05bc27104ea3ef205ac0b504e609d466640b5991209c4646409389ae0c6c40c408587d223ba041c08301260b8404288a9052102161708085106a0b9c11b85d500b62df4058c0b1209617a484740b18bc617948224093a31e187c30c8083179e0b8404940858106463c30f8619192620d41c081d520f22f3c17080931d6601140424093835e18e47838663129e19bc14781950512092415f8f66810b41241368eb3010a1afc0f382370521021607f800f094e0a7c33187a3030e253a041c83505c2175a040c5af0102021405a80b08103020431b809281032fd404287e7010602040c64085810a23b2043c12d1649021605c80b1010e020404286670cca173406a8be9016e2ff206ac5cd0f0a199433380ad01aa013c13580a101ce10ba06ac5cd235e021c0428c4319b64b3c0db8ce08173020404280b10b9a4a5c94e8be88163002c05840b78f3205ea05ac1830b9902c605c8a068127002c4104033985a30642f38c3880570bb405b8bed06e6024c42882e70bfa17ec05185b9039e22e405a8cd1049e09448a1822d12b600cc2578419005611240fa4093816e024c0e582ed106a463c33188e50c3e081a049c0b7039607245f6837306ba0bb417387910bf602d409c81eb03de3c5c78881010b5e174423d80b116fe23947878f0d03aa024c677856f144a06744e340b785da17ec05b82ed0ba647ec1cb40b791ca02dc17685fb072e22bc03d81bc816f03541878a991e0e0b9c0f880d505da0e0463981610b5e070c42b80b70b2a298c12a8ae082c341247599025114e15e437592571f9e16bc4c287a902c225244b28443030e049c1dc8f1709fa41e206ac835103a0bb406a8907072e06f60de811683e31b540f841ff8cce08720fac5af1575036678380d900f907be09c8021102e3c5a0f6c1eb03d3307460f866e802b06c400a41158f6a04520f1c4e10882253206ac0d301aa0bc448c41e1801627fa0edc29115b6092a0e1c9650b2a26120dcc00b018a04b40dc402d805a16740a28592805b051401641b98b5e1bca020c10d173a064c02041ad825a23c20d1c29d03b633620cec2f70f7211020c5c5fd0cc6138c122841c83131d14306402b805614fa0bdc66505d105e61d383dc82a3067c4dc412b805e04aa0a5c5af13f904f603d841c826f19343b84115893a2c92085c949025a25e2072c1ef0efd00ae015821681bb138c64940ab8b6e17f4055823f0482123442f40d1872a089a055c5b701b902962d781b8806f039406880e3036203043b0402b814a00ac33285b91ab20254280866f0c2e0d62015c5b9014a00ac33285010cde18f404a402b8b72))) (q (q (ReplayFast.packedGroup 6 0xec00c85b3000218e411e80e916fe190c8bf87bd0d62019462e84b91b0900ee00c80511a4e31246908d191a4a343c67482a3034e03dc0984019800200641218053000200ec028866d0bfa104c00c804b0b5e18ec309860f0c7218f43f681b91a06328c024810b0212176413a845b01f23012024c053000200ec028866d0bfa012c31d86390032184c209860f0fda06e411e8cc51ab6352c1cd80490b5e35d4651863d0e320fa41498fc50bb202742228d688077012c03b805500a616bc00080510c7618e4336863d0e322c8c26289d5165a01ec651803b03f20704065810a80ef360402ac04b0032014431d86130c1e18e433685fd00aa162c0dc4055847a0002025c5af0032000403b823d009633046c086130c1e18e46aa858b01a1012e03b801900fa18f40008975021a014c009823d00a2104c02a8d4b1a06328c6ba8cc518ba32046ad804b01ee0a7c0ec839b08ce201a02ac613003201dc307800100a6104c3f6866d00aa18f431d8639018a2114032809381aa1ab203ec001003208f402985af0c26183c31c866d02d630c420987ed014a2dfa03bc4bd00a6000402886390cda18f403e829900ee04e403d8b230bde070405a80110a6501de336805100fa0a6431c80770bdd01f6336863d01ea000400c823d0b5e184c30786390c7a162c5bf80cf014901de0288c0f183209d400140538b5e006400080510c7219b431e80ff0486496c03e8f07003a014c14c807702161cec05a40778cda014414c863b0c7205ac6078c19184a000c2a782751309019600081d5000201cc028863b0c26183c31c866d0bfa1fb40dc8158807f12e46be403b9b0a36042588d5a803318e400c84e9124a347200ccd19003207d469283f51a210066692805119d2346400c8525000218ec31c85e90076104c6888d0f030a003c11b8c910a9e16bc5b9403b80a233a468c85e90042006400086110c7219b4469853301fe00441a583971a1625142d788388003000400cc05114ed000600c8001017600fc04b86390c7a00ec65e8065185a04e403b8187033232743728bfe80cb019401d863b0c7206e46ba40658076006400080bb0c72159c04c8077185a01942748b231add01de0288a550c7618f409c8093030e0664136809f17fd00ee04b86130c1e162c01d40658c7218f411381c903d500ee01f809b0bce17a400c80510002295405d8097049619b431e8cc51b1a0194345883d00ee301401d80f5819e05aa032c29f00ca03d46c2846902d21f040ce8d371902069c0898c5c81eb47b433681b114be11f469b80f502d600ec03b8691241206c414f863b0c7218f411381eb07020714166801104da338c0f281dd25760e7c62e40f580a218ec31c866d0c7a04e4049819910160a5415e84fb044d026e028800114aa02ec01f80970c72006404d8381072209fc090826d01fa32cc15082d30dda1a3c41e8077007603d207ec63b0c7a0a7c16986ed0d1e49d45c9883d00ee001c01d80fd181e30840f2832902923022090c05114aa0b54376868f24ea20f403b8007007603d407e8c210652053460440fd8c7a04e427a819917b20e7c5f940f58c7a2f8c0678c10813f00e4665883c813718e4113801980a2025c1274001813618e400080af1789000605d8bc100022edc04d809f173218f409c80191792011631c853109d100660c3846903322e5422580450031027e07a809b807e026c5e0409d83b201a431d86390c7a02744e185af14e102760968121038500065e0803f0002026e2f48bcc800300fc04d805f01fa2e540a78097174a0a7c5e080f7017618ec16786eb0de2495c396809f04020004221844706861af45de400180a219b407e80bb178200fc07b809b172a017c0a78097174a0a7c16786eb24ae1bc4396809f052a162404e831308ca00045e88bbd0ace176204fc6390c7a052c31d834112ee264c221809f183612420a7c63b04da09c41118ba881fb2f3407e8bc10ffa2ef401f8097174a0a7c07b80bb0bd20b3c3769235177215bc4c840fd813618ec31e826d03ca2f0401f863d19aa2e645e685e901eb16bc54f40cb80220a4a05dc0bb17822ee41fa8bcc8177272c065409b812e03f201fc05119f62eb404b8ca914aa00fc34692570d160194028809b1832053c622922719da0aac0b481bb19fd026e028863b0c7a255c09c818701762fac01c87f3013633c42218ee2817718f4067403f80a218ec31e803f19e202ec5c9883d00ee32345f5803b183233a40498957027202b477140bb80a20fdc6794099812e01445e08cbd19f6327452a82b91479025e04b8051013233ec0df80bb04de1aa466e40bb80a2025c04c8d7501ea08d4336892902c9026604b80bb01321aa413680b50212067c31d863903724a34607419f80a216bc31c863b0c7a03140fc8b730bd2178c68382c1046200bc028863b0c7218f40dc86d7183104260288d03194609bc6714099812e1aa405d8051012e19b41498165154e014404b866d01760a4c0b281090131059631d86390b5e11e2084c0511a06328c0b285d51b1903d605d805104a102ee11a81df012e014430b863912ce1afc33a87390b5e081a04cc099046a2ec204cc097179a16bc31c863b00a22eb45e085e916e618f43368ba1125209f204bc097179a014405d8099012e159c3368d751ab62a9c0848d25046a03d20b2c03d0c72) (ReplayFast.packedGroup 6 0xd42de898118fe2d74019802b16ca2a8431b82a90b8e2d82071cb2513ca18dc3e5917b01763e6206ecb2513ca2d6400c81ac81a3279449680d10195036601589ae819728d400589d705ee1c1447f4063814e138c09e404183a200ae053833b014e018c64984bd1122010449380a7001601040b6802b164a032c09c81d300c618dc64984bd024e3c5c8ab890d0bba3a8478c40cb814e00ac0208063192612f40658a31071e248a065c0a701b22964065806302da0452065c0a701b20104031812d02da24b4527890a810704bc13180f506aa18ac07b4041814e020c1df80a7008203740ae405b803224aa020c0410442018c31b805b230228d438082f70095016e031855900c606cc5054041814e463c31f861d106a07240e280dd001e067c0dc818301c60a9c0c7805b01ee010459a8063070204b4065855903023c2a0dcc0a7029a20d406e80630a1a016c529822b028a06cc7b18f690bc62cc20cfc0a7106a072406e826303064864031850f033d060e84b908b10024262095c59b0255037606c80a680c7002c06e806313910376005818301ba02ac4f740dd801627fc05381c30c6a002c0df80dd13ca324c25e836e8307002c4eb80a7192612f43eb41298306158a031c0a7192606e46a281e1001604a4031894b00161f444f7800b13f60d84053800b228627d2031c063010104a609481bf03ba0f3c0e741dd8016273c47e80b91341074e8a180a6839f029c8cd861b125d04a66a28128836f02e44d34129801604a44e9890101722692094c1c3036e002c48280a7106a002c09c81291e2e05342c888f31dad070e00589d6837f029c64981b982da139a02ec05d07b106de19d80a6810f021c4f2419d81da220a05ec7890e2e47b43498281017a220a0c8c835014d05ae7ec8fdd02b23f6a03bc62700ed02c60b5819d016206dc08b81911ba506de86884f71f5d02c609a8131016106760ce8135026238620cece31022e435a0b5c16b048e05240ce41a7836e05a60b481a7210106de0b48dfa8367029c0a282f7192612f4096815792de1ab40ab403f825a00fa0d7c6ff10fa213c094806c834f04d483d4193832607420d0c4cb098a2c920bcd13f014d03a6074809a825f0a9c071c0e3230d03460978178814f034405382c2833f1564592416982d204cc0a78dfc82d305a470140e781ea039a053c49d014d06767d990ff09ee43d2087cdaf1e5e043c79941979b5e3ccc0998f28832338a427b8e30831b01a4401418981ea0d520c2c0f501f905e605d8a3a82db002c0bc8d4f02f205b461f82c282fb3b6c6d4814b1db905e60e480dd0676002c0b6813902ef3c5c786814f1e2105b60e4800b0e0905ae71c88411bad0556102815482d3052c84640a987d202a20b2c3e907cd05661f581f4829f0fd40fa414b87ee07d20a4c40303e904d620781f482670ff40fa4131880207d2090c3ef03e9045e20481f48227121c0fa410f882207d2086c3e303e9042e2cf81f4821313c4251410589e20de2073c50501cd03f628380e681ef142407340f582ee039a074c66501cd037e46d81e681b70e4c0d740d98016073a015c00b005503560be81f48197131406f40c58ade0312052c3ad014902de06580b71d2209bc74f40b7816e06ca068c00b1a9d033e1b28c5a81973ef473d82711f8d032624081f4818b16bc10840a98b5e1692053c5af168102862ca81f4811312d4073406b8a06039a034c3b703e9018e035866b05c20a4c9568299014e072403180d901520924332839101420414227406380d619ac1708293255a0a64053806304da197c246865d00d20a7c332838107221eac05085ad085e1e9c8ff8a83018901ae335806b048208dc0448243072e071406d8257022d01ae2468381072215dc05082e10d2e01ac332826d0cbe0a848ff80c9085e1e9c34e846308f60f940c885e70d4903263328667015a34a43cc84d70ea10316231818c817713040fa40b98252230426286b2816b27fc52c849d167d027e419824b02f2027a058cdcd09ee384a02fc3d700be07dc2e08196809b157c0fa400180020132057c00101910296000850a813f0004099409d8002218a04dc001116d02660008a84812f000409a40938002262a040c001223901f6000810e80ef0004210406780021012032c0011b1101560008d0c80a700043374051800218b2025c64b06650126000879e808b05b40fa403b892a18d40c4915a806716640fa402d80020682012c48303e900661dd81f4802700043b3400d801627ba000c001003216cc028866d0bee003431c80af138a03a411e80b11a49003600c80510cda17dc0168019000218ec309860f0c7200340128d8100263474618823d0b0e06e2012c0010066090c0124033803200042d9863b0c7219b469281b9002607a2012c00108260fa400c8033004a3632019c019000216cc20980510c7618e40dc823d002603a40198c0f08fe3092012c0011ab6352c651823d004a3312006c63909d60064000863b0c26183c31c8d81001a161c11e8d1c805b0064028866d0bee00ec62c80191b0618ec31c8d811aaa16cc016403b808a00ea016c02d0ad62dfa01fc09302b100ee01d803f14f20064028800107d2104c6a08d5b19e6357c6288d571aa202e42f282a300ce069c07b81b7089602045fc403f9aaa00ee01d803f18b100ee0008a790826)) (q (ReplayFast.packedGroup 6 0x28c21d830b00a2097408480fd018e065400b806080fb002c02b80ed02763e840d58165014601f420c401783e6002c00b89c90dee07ba03ec00b01260f7a02ec0f10e41015e00280ed0a82002c2378057028224d410a8041033219ac097805d10da3e8403e81ab02c901f600280df02aa10c420c405d80fa04647d04057815615040768057024a39a202bc005000e03b402b81970cd6038c06f814d08de150425e81c1038e01fc042858b032608bc36a814300ba02fc06e83b101f60252042c0050b7a038c06f846f0016007c4ab80b31f4203d40428143014e0ec436a809581ae1264401897a810b064c002407f800a04ac23782690016038c06f814d0cd616f4053804d046a1b6c07d852d02b601ee06b8169010a0e1c38d87230dea1c1c03d82d7128501ee01381e3025a256202bc541015603b40a98e688077279401d849d00fd00ee4f28635007626045b28b910e361bd40eb403b94821c744a9403582262c92010c0b101f900160a680050c3602a2002c00b000a05e40f984bd0042047c10c8a3b13ad008601080ab02360014107803b006a24bc0c885d500820404062822500ae01ec0cf81ab030e1ffa03dc07b048208dc1628153018100d601080050ab600d2002c0210322034400287e10aca093404a86a6800b0344010811b015616f400240d1804202ac08d817901a216fc054861b0ac2104c128815f030d0346010819102f21f840888564812b08c40698680808705844f24035828e02a2002c03501a20012010c0430042046c005811513ca27bc4d389d70e3e05140ae81b7135a3da4286850f120a16440c2809513fd045608a8c9f1469045600581a90236008402182f7022a12744938b25165e1c7c29b80a914ea19dc30f80830311010e0c8803d80162cd4529849d13e900ee08d84e702f1008602181910016008406c803d0a6e00ec07540f1816a12144e480f1093a2bca0aec4950eb614aa08dc00b02f2046c09c81130e0a05da08dc15d02f207540bc8113038e001408d81590262420208dc07302f2044c08d814f20f105760bc8113034d046e83886811bf5020e0ae80828233046c08c8050835b20a406c412b840a04aa0d1c0ed089905b60b3801902d900ae01581ae833f00ac46d419d805606d209bc02b03fd029e09b80a68317062c05341998f3a029a0cbc709014d064e10d80a6831f00ac101418780561b8a0afc02b02bd05d60158174824b00ac09241838936029a0c0c02b0b4105b6015885282d300ac427416780561bfa0b2c02b12e1057601584c682a700ac7814151923a029a0a0c4bb014d04ce0158276825f00ac62d412780561ada089c4e3014d043e8ba80a681e7196c05340ed8c9a029a075c02b153903160158376817f00ac1be40bd80560732054d18f014d0216015896080ff00ac50740438056284201ec02b154900860158aa880073ccc0018f28800f1ad4053400380423c240018007032d000e0108f09000a08f412180031df63bc414f856f10ee1b6438b80a90a9e3c9c2098f2f096612c476e81bb1e61000e002823d1df6090c77881d900423c2414f8f331e0e000c01e857b1e5100f602182750da649d436586ed03fa042c91f4021800a0914010841d021d008605380050042091427181968043053400282391df608fc77880210d1647b40ec8edd073e3c7c08180828043008400282451b5e08fc778803d1106065a010c02b000a3ccc01082391df608fc77880eb017e1b8c0e88f0311b6020c0608edd0362061c78f8ee91e620ca44ae86d323d64ba40a84007805602f479984191e5236bc16380f3000e3bec125829f04b615bc1098f3108ea11b40dd8f351e5a3b7435b83a51e3e202419484550452242404240079e663ca400380f3000a08d4778803d11061a2c93880ed018a159c1168153176617947968f35074a01fc78289db0daa004c465407f80fe0962062c005046a031477840ed800a08d47788f330152159c062c13f0d521fd40d18f04817b02ac05e8f090a9a3ccc6d78f29032e001c05485670ad60312003c0f3000a1e2438b91ed0d26220c003803d0af63bc411a8efa818b175479a40bd817a037c00240bd8a9a3ccc00280ed022636bc11c823f1df63bc401e81d9018a047489a8f350ada02f4054411d80560cd2062c00504723bec11f8ef103b200f413681fd0d9e1c5c0628f288227091400240ed800a09140cb40e38396029a06fc0a7047204da06ec0f506ad031e0158192817f00ac08180de810700ac5cb4039a15642ec0908133213e0754705400f89ba020a004c45900a5001606e8dfd02d200ac053907b211a00142b5908f0ade003c16085670cc601040108f03040602ac48c803911023d8a002c0a70056198c06e804120f6106484680211bfa038c2a683cf01521e2438b91e30d2600140b28009033a220c75780eb1a6a0dec4fb80df085a065408e4005814e423433180dd0082038c2a680a90e2e1a4c3c591eb08320f3c0c3907b1bfa031c05f847308da220c8459085000a098c37081671f49038e01c814d1ec500e60c380dd001637f40a082a50332255c4238eaf088603b401c8a8f0339037605380ff01ba198c340907520f6048484640dd805625f47b189710362422c25c907a81a3044c2644035806a02ac5ac8b250032002c0714035801603444f28b65164a037407183b11ea2) (q (ReplayFast.packedGroup 6 0x4c2628005002612f40878619027a00340d08145105e006c0c585f50a66234c4bd85f3029a1074008800900020242009c00d0006004c002800f0006003417b80cb002e35fc38086f515a60076417897a802f02740b3400f801a0054001800f165e004e09682f7028a055a007c4c5165d003651a8c9f0007007400280ab00062794104801f13ae0034007802d1392032429781710ee5003e00289a7015603640d48d491359000e00280ab003a115c00b80cb000604a4009800f03e1004e30280ca8007005c09c8005003a1e4400987050005005e00280ab003a008440d85b9069a17d43c880671756005c00981ad018a15dc01d809301c20eca010c01d08ae00140558021013a01bc00789c280430014055801d02520f5c0d680c50092429200fc0cb134e02e4482401d802a0364002801d13ca00344eb89a705be06dc38f80e5120a26b4074817e803b0014031814102260544417801b031617d430f8533024e11f42f988d3083a00440b1800901f206b441b894a802b02ac002400f892a02ec0c640058016001400e8021000a04b451a814505ee1c1459f80eb0c6e047c3d08d7f009629d41ae800f0a4a0194083801f093200941a98023028200d459a8015004e2aac7c54027893218dc2b4858e80470084002812d146a051459f8457004603b400b8b350066172a011c0210e0a00140968a3501d61e8453a82f71afe0d7459f800f020e008a012c1070c3e008e0a88a35028a001c0118b34803f062406e80f50c56066c14380f6801f021c0d0800e800b007c010800503420d7438281ad134e2794007c0e5001d00164d3801f06ba008438281ad020e0b7c4ff8145000e27d401181510226187c7c28353000a00547a4856d1f0d008e08680331efd007e16f89a70046007c4ff8007004a05d406d898d022605343bc8113029a05147ac85e51f0d0096011801f0226269c0a686c0803f269c0a6800713ca0684041818f13fe0364012801f028a3dca012c14d028a3dd2011c9a7029a001c4ff89f5006605140868f7e804300840058022801f0624315800f01cd007e2f285e3003d008e24b89d6804330fc51a84c51795007e011852e8037044c00d841c8033006429b80bb02dd007631b87cc802b023400383fb057a063c00a8532800b04fc002401b90f2001200bc0f30009004e12280048013090c0024003800600240a781351b59002600d8db2800f001c0048181008203b40a88057002e0f5c46b81f703aa04940d1814d003a0354734801300b21b9a009c3d70016004c02f895a803b001407680090082015c0a8801707ae04940c08239020616342c580bd0bb6189c2a380371085004e005801d0026076a00ec13904ca1c14036874302f9006e0a58f2a802f001407680090082054409281a3001604e402b81a90302159c013804d047a091412186dd01fe163446480c10bb60a6c1ad882f0056011a004c00500ae001c0768567002e0544004802f1f8a010c0c1823d22a6007c2c586270036232c2c6401b800a3c1c0cd9153003a09141218291009e006c11e882f1f8a14c4010800b035207040a6806b020a097c1c58463008e00940b5804500623b0447c9056804b009401c813102422442023c0470093012409881212155012684f814f2139011e8028ebb1fa623e48284045807201a40918b2e807301145824025808e2c1433e81a50092009482a8ebf201200e47eb404980162cac4f5849d1491011e005810b0169010e076801702a20024026403b8076010c09881491c1d010e7058117217500ee84f8e05026a429201cc0ef037900be0028017005e0314004800701da054402b81a3009a01c47838245048600ec0b6803902b204c4858403b818a00ec021814f007240dc7eb905504de05a2021c0c500ea05a4852403b818a02dc0b4909c8063401c804814f201500be0028009002e07040768151009a04cc11e858d0b16232403b40218116023c06680208013005c076815100ae002426183d7010202b402f84f2801303b400b805702a20f5c018802f001100c601880ed002e054402b81f70986001c0ea81c1233e00ec36a82650562027a01dc00501da005c02b815107ae07dc0e0919f0132001c02a81d5029a14c401d8239023a02bc2c6403b83ee002c1eb84c312b6173c1d884bd02b6002c01d818500f500ee0828279005a2cba018c0ed002e015c0a8800b0b9e00c4023819a8063014c0cd802f87b604da00bc01709ce001a013cf070099005e00b8027010600bc2dd809b05ca1d5a017c007002e009c02b84bd00a200a60058042804f009c0404017802e00a401380988053001c005804902a6097402b81a9097a03b401d87d90052033c73486e707a2152a014c50f0111009e0028153033e03b431091cd0efa162c11e88c2802f00140a9819f01da005c3128137239a02943be4017802e00c400d8029005e002c02b80070352054c25e808304ba05cc0448c65004d005e0058057000e06a40a984bd002e189c2a380a3087609740138c6500d5009e005803513ca156453e4017800e05340058057035212f4076805300fa007400f8079002e0ec440488b100b20c1c2c2858b033a056c2e180c30146025c249800b0f8a200c06b926902ce25640138942802f01f403c805701da005a01dc00b007600d2028c00b0352017200bc01f003a053400581a902a6) (ReplayFast.packedGroup 2 0x28003000205040144001800200f2001c00b0012000c00384d5007d00260398009097a107400240098016004a003c00b000e0022000c00b000100160058015000e0014004c00116690016001800116da002452940018006003417b800f0002028400c8537000a05ec00e4009825a02ec17b805a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33390 : (runProg 6 (evenMask 217) (s33390,get4 s33390 0) p33390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h63 h64 h76 h80 h84 h91 h94 h99 h104 h106 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33390 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4240 u117 117),Z7599,(R u1 Z3 1)⟩,⟨(R u84 Z891 84),(R (R Z5417 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1830,(R Z6084 u104 104),Z1830,Z1830⟩,⟨(R u57 Z2936 57),(R Z6845 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4524,(R (R (R Z7752 u28 28) u99 99) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z5576 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2041,(R Z6286 u116 116),Z2041,Z2041⟩,⟨Z3331,(R Z6957 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z366 71),Z4949,(R (R Z7848 u104 104) u116 116),(R u71 Z366 71)⟩,⟨(R u121 Z1268 121),Z5740,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2336,Z6524,Z2336,Z2336⟩,⟨Z3574,(R Z7108 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z649,(R (R Z5297 u63 63) u127 127),Z649,Z649⟩,⟨Z1606,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨Z2652,(R Z6694 u116 116),Z2652,Z2652⟩,⟨Z3780,(R Z7278 u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4307,(R (R Z7645 u28 28) u99 99),(R u65 Z24 65)⟩,⟨Z917,(R Z5459 u91 91),Z917,Z917⟩,⟨Z1874,Z6134,Z1874,Z1874⟩,⟨(R u121 Z2958 121),(R Z6865 u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z272,(R Z4582 u106 106),Z7772,Z272⟩,⟨(R u7 Z1137 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z6392,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3382,Z6986,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z5017 u106 106) u117 117),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1339 u94 94),(R Z5771 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6558 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3618,(R Z7143 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z719 7),(R Z5321 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),Z5974,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2680,(R Z6724 u99 99),Z2680,Z2680⟩,⟨Z3823,Z7337,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4356 u91 91) u117 117),(R Z7688 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),(R Z5491 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1923 u117 117),Z6184,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3020 57),Z6887,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4684,Z7793,(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R Z5665 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2244 43),Z6434,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3451,(R Z7014 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z493,Z5197,Z493,Z493⟩,⟨Z1458,(R (R (R Z5788 u63 63) u106 106) u127 127),Z1458,Z1458⟩,⟨(R u121 Z2535 121),(R Z6602 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,Z7204,Z3677,Z3677⟩⟩,⟨⟨(R u80 Z788 80),Z5366,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1734,(R Z6010 u104 104),Z1734,Z1734⟩,⟨(R u126 Z2818 126),Z6758,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3866,Z7508,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z87,Z4416,(R Z7732 u116 116),Z87⟩,⟨Z1054,Z5527,Z1054,Z1054⟩,⟨(R (R Z1976 u104 104) u110 110),Z6232,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z3120 u128 128),Z6906,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4724,(R (R Z7818 u99 99) u104 104),(R u71 Z329 71)⟩,⟨(R u84 Z1219 84),(R Z5703 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u12 Z2261 12),Z6484,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3524,Z7054,Z3524,Z3524⟩⟩,⟨⟨Z615,(R (R Z5246 u63 63) u127 127),Z615,Z615⟩,⟨Z1558,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1558,Z1558⟩,⟨(R Z2610 u116 116),(R Z6652 u99 99),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3722,(R Z7251 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5396 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1764 u106 106),Z6048,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2878,Z6806,Z2878,Z2878⟩,⟨Z4092,(R Z7568 u28 28),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4252 u63 63) u127 127),(R Z7607 u104 104),(R u1 Z7 1)⟩,⟨Z899,(R (R Z5427 u91 91) u117 117),Z899,Z899⟩,⟨Z1834,Z6102,Z1834,Z1834⟩,⟨(R u57 Z2946 57),Z6850,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4550 u63 63) u127 127),(R (R Z7759 u28 28) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R Z5581 u117 117),Z1112,Z1112⟩,⟨Z2052,Z6354,Z2052,Z2052⟩,⟨Z3341,Z6971,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R Z4960 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5745,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2346 u110 110),Z6532,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3593,(R Z7123 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z657,Z5305,Z657,Z657⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5906,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6708,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3793,Z7291,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4311 u63 63) u127 127),(R Z7653 u99 99),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),(R (R Z5465 u91 91) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1888,(R Z6144 u99 99),Z1888,Z1888⟩,⟨(R u121 Z2962 121),(R Z6869 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z291,Z4631,(R Z7776 u99 99),Z291⟩,⟨(R u7 Z1145 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u46 46),Z6406,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3388,(R Z6993 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z453 12),(R Z5032 u117 117),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1358,(R (R Z5775 u106 106) u117 117),Z1358,Z1358⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6568 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3635,(R (R Z7153 u99 99) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z725 7),Z5334,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5982,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2732,Z6731,Z2732,Z2732⟩,⟨Z3830,(R Z7359 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4367 u63 63) u91 91) u127 127),(R (R Z7695 u28 28) u116 116),(R u1 Z44 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5496 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1931,(R Z6194 u28 28),Z1931,Z1931⟩,⟨(R u57 Z3033 57),(R Z6891 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4692 u63 63) u127 127),(R (R Z7798 u99 99) u104 104),(R u7 Z316 7)⟩,⟨Z1197,Z5680,Z1197,Z1197⟩,⟨(R u43 Z2248 43),Z6446,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3488,(R Z7025 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5206,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5829,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z6620,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,Z7223,Z3691,Z3691⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5372 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1739,Z6018,Z1739,Z1739⟩,⟨Z2832,Z6767,Z2832,Z2832⟩,⟨Z3875,Z7518,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4455 u117 117),(R Z7737 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u117 117),Z5534,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1986 7),Z6248,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6912 u104 104),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4729 u63 63) u127 127),(R (R Z7824 u99 99) u104 104),(R u71 Z333 71)⟩,⟨Z1224,(R (R Z5707 u63 63) u127 127),Z1224,Z1224⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6494 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3545,(R Z7063 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z623,(R Z5264 u117 117),Z623,Z623⟩,⟨Z1574,Z5854,Z1574,Z1574⟩,⟨Z2617,(R Z6666 u116 116),Z2617,Z2617⟩,⟨Z3738,(R (R Z7255 u28 28) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z851 65),(R Z5404 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z6056,Z1818,Z1818⟩,⟨Z2897,Z6815,Z2897,Z2897⟩,⟨Z4116,(R Z7578 u28 28),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4268,Z7622,(R u1 Z16 1)⟩,⟨(R u84 Z904 84),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1838,Z6118,Z1838,Z1838⟩,⟨(R u121 Z2950 121),(R Z6856 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z247,(R Z4563 u106 106),(R Z7763 u28 28),Z247⟩,⟨(R Z1123 u94 94),(R (R Z5586 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2056,(R Z6362 u28 28),Z2056,Z2056⟩,⟨Z3357,(R Z6975 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4978 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5750,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2405,(R (R Z6542 u28 28) u99 99),Z2405,Z2405⟩,⟨Z3609,(R (R Z7132 u28 28) u104 104),Z3609,Z3609⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u80 Z1638 80),Z5930,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2667,Z6713,Z2667,Z2667⟩,⟨Z3801,Z7320,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4328 u91 91),(R Z7658 u116 116),(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R (R Z5470 u91 91) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1897,Z6154,Z1897,Z1897⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6875 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z295,(R (R Z4646 u63 63) u127 127),(R (R Z7780 u99 99) u116 116),Z295⟩,⟨(R u71 Z1158 71),Z5650,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2194 43),(R Z6412 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3437,(R Z6997 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z472,(R (R Z5046 u63 63) u127 127),Z472,Z472⟩,⟨(R Z1364 u28 28),(R Z5780 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u80 Z2487 80),(R Z6584 u104 104),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3645,(R Z7164 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5352,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1712,(R Z5990 u28 28),Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),Z6745,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3840,(R Z7375 u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4384 u106 106),(R Z7703 u116 116),(R u65 Z64 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5500 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6206 u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4707 u63 63) u127 127),(R Z7803 u104 104),(R u71 Z320 71)⟩,⟨Z1206,Z5693,Z1206,Z1206⟩,⟨Z2253,(R Z6456 u28 28),Z2253,Z2253⟩,⟨Z3498,Z7037,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z550 12),(R Z5214 u91 91),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1487,(R Z5833 u117 117),Z1487,Z1487⟩,⟨(R Z2581 u54 54),(R (R Z6634 u99 99) u104 104),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3708,Z7232,Z3708,Z3708⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z5378 u106 106) u117 117),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1751,Z6026,Z1751,Z1751⟩,⟨Z2857,Z6773,Z2857,Z2857⟩,⟨Z3879,(R Z7532 u99 99),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4472,(R (R Z7741 u28 28) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R (R Z5547 u106 106) u117 117),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z6260,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3317,(R Z6925 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z338 7),Z4921,(R (R Z7828 u99 99) u116 116),(R u7 Z338 7)⟩,⟨Z1228,(R Z5715 u106 106),Z1228,Z1228⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨Z3551,(R Z7090 u104 104),Z3551,Z3551⟩⟩,⟨⟨Z629,(R Z5270 u106 106),Z629,Z629⟩,⟨Z1581,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1581,Z1581⟩,⟨Z2625,(R Z6676 u104 104),Z2625,Z2625⟩,⟨Z3758,Z7262,Z3758,Z3758⟩⟩,⟨⟨Z859,Z5409,Z859,Z859⟩,⟨Z1822,(R Z6064 u28 28),Z1822,Z1822⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6822 u99 99),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨Z4200,(R Z7591 u28 28),Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4292,(R Z7636 u99 99),(R u65 Z20 65)⟩,⟨Z908,(R Z5449 u91 91),Z908,Z908⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6126,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2954 121),Z6860,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z268,(R (R Z4575 u106 106) u117 117),(R Z7767 u28 28),Z268⟩,⟨(R Z1128 u94 94),(R (R Z5607 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6376 u99 99),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3375,(R Z6980 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R Z5008 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R (R Z5764 u106 106) u117 117),Z1322,Z1322⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6550 u28 28) u104 104),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3614,(R Z7136 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u80 Z689 80),(R Z5316 u91 91),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1659,Z5958,Z1659,Z1659⟩,⟨Z2672,Z6719,Z2672,Z2672⟩,⟨Z3808,(R Z7333 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4340 u91 91),(R Z7672 u99 99),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),(R Z5483 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1919,Z6166,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6881 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4670 u63 63) u127 127),(R Z7788 u104 104),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5659 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2207 43),(R Z6424 u99 99),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3445,Z7006,Z3445,Z3445⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R u84 Z1435 84),(R (R Z5784 u106 106) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2512 57),(R Z6596 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,Z7176,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z748 71),(R Z5359 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,(R Z6002 u99 99),Z1724,Z1724⟩,⟨(R u126 Z2812 126),(R Z6754 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3861,(R Z7502 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4400,(R Z7723 u104 104),(R u65 Z68 65)⟩,⟨Z1046,(R (R (R Z5507 u63 63) u91 91) u127 127),Z1046,Z1046⟩,⟨Z1969,Z6218,Z1969,Z1969⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6899 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4716 u117 117),(R (R Z7810 u104 104) u116 116),(R u71 Z325 71)⟩,⟨Z1212,(R (R Z5697 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u12 Z2257 12),(R Z6468 u99 99),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3506,Z7044,Z3506,Z3506⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z5225 u106 106),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R Z1498 u94 94),(R (R Z5842 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2596,(R Z6644 u99 99),Z2596,Z2596⟩,⟨Z3715,Z7244,Z3715,Z3715⟩⟩,⟨⟨(R u1 Z814 1),Z5390,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u106 106),Z6034,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2874 u117 117),Z6794,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4060,(R Z7544 u116 116),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4491,(R (R Z7746 u28 28) u116 116),(R u84 Z183 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5562 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z6276 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3322,Z6950,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4936 u63 63) u127 127),(R Z7842 u116 116),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R (R Z5731 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,Z6512,Z2313,Z2313⟩,⟨Z3568,Z7098,Z3568,Z3568⟩⟩,⟨⟨Z641,(R Z5275 u106 106),Z641,Z641⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5863 u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2631,(R Z6686 u104 104),Z2631,Z2631⟩,⟨Z3763,(R Z7267 u104 104),Z3763,Z3763⟩⟩,⟨⟨Z882,(R Z5413 u117 117),Z882,Z882⟩,⟨Z1826,(R Z6074 u99 99),Z1826,Z1826⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6839 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,⟨Z4224,(R (R Z7595 u28 28) u116 116),Z4224,Z4224⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4243,Z7602,(R u1 Z4 1)⟩,⟨(R u84 Z892 84),(R Z5420 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1831,Z6092,Z1831,Z1831⟩,⟨(R u57 Z2940 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4539 u117 117),(R (R Z7753 u28 28) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,(R Z5577 u117 117),Z1106,Z1106⟩,⟨Z2042,(R Z6288 u116 116),Z2042,Z2042⟩,⟨Z3333,(R Z6961 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4950,(R Z7849 u116 116),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1270 121),Z5741,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2342 u110 110),(R Z6526 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3575,Z7109,Z3575,Z3575⟩⟩,⟨⟨Z650,(R Z5299 u117 117),Z650,Z650⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2657,Z6698,Z2657,Z2657⟩,⟨Z3782,(R Z7284 u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4308,(R Z7648 u28 28),(R u65 Z25 65)⟩,⟨Z935,(R (R Z5460 u91 91) u117 117),Z935,Z935⟩,⟨Z1876,Z6136,Z1876,Z1876⟩,⟨(R u121 Z2959 121),(R Z6866 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z288,(R Z4584 u106 106),Z7773,Z288⟩,⟨(R u7 Z1139 7),(R Z5639 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6394 u116 116),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3384,Z6988,Z3384,Z3384⟩⟩,⟨⟨Z446,(R Z5018 u106 106),Z446,Z446⟩,⟨(R Z1340 u94 94),(R Z5772 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6560 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3619,(R Z7145 u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5323 u91 91) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),Z5976,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2683,Z6725,Z2683,Z2683⟩,⟨Z3824,(R Z7338 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4362 u91 91),(R (R Z7690 u28 28) u99 99),(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),(R Z5492 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,Z6188,Z1924,Z1924⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6888,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4688,(R Z7794 u116 116),(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),(R (R Z5668 u106 106) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2245 43),Z6440,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3454,(R Z7016 u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R Z5198 u106 106),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1459,Z5821,Z1459,Z1459⟩,⟨(R u121 Z2541 121),(R Z6604 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3679,(R Z7205 u28 28),Z3679,Z3679⟩⟩,⟨⟨(R u80 Z794 80),Z5367,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1735,(R Z6012 u104 104),Z1735,Z1735⟩,⟨(R Z2821 u117 117),(R Z6759 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3868,(R Z7510 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4418 u63 63) u127 127),(R Z7733 u28 28),Z88⟩,⟨Z1070,Z5530,Z1070,Z1070⟩,⟨Z1977,Z6240,Z1977,Z1977⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6907 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4725 u63 63) u127 127),(R (R Z7821 u99 99) u116 116),(R u71 Z330 71)⟩,⟨(R u84 Z1220 84),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2285,(R Z6486 u116 116),Z2285,Z2285⟩,⟨Z3531,Z7056,Z3531,Z3531⟩⟩,⟨⟨Z618,(R Z5254 u117 117),Z618,Z618⟩,⟨Z1559,Z5850,Z1559,Z1559⟩,⟨Z2611,(R Z6654 u104 104),Z2611,Z2611⟩,⟨Z3733,(R (R Z7252 u28 28) u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z845 65),Z5401,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u43 Z1773 43),Z6050,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2884,(R Z6808 u28 28),Z2884,Z2884⟩,⟨(R Z4107 u117 117),Z7569,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4256 u91 91),(R Z7610 u116 116),(R u1 Z13 1)⟩,⟨(R u84 Z901 84),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1835,Z6104,Z1835,Z1835⟩,⟨(R u57 Z2947 57),(R Z6851 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4551 u63 63) u127 127),(R (R Z7760 u28 28) u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1114,Z1114⟩,⟨Z2053,Z6356,Z2053,Z2053⟩,⟨Z3351,(R Z6972 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R Z4963 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u91 91),(R (R Z5746 u63 63) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2347,(R Z6534 u28 28),Z2347,Z2347⟩,⟨Z3594,(R Z7128 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5306 u63 63) u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5914 u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6709 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3794,(R Z7292 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4312 u63 63) u127 127),Z7654,(R u65 Z29 65)⟩,⟨(R u84 Z944 84),(R (R Z5466 u91 91) u106 106),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1893,Z6148,Z1893,Z1893⟩,⟨(R u121 Z2963 121),Z6871,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z292,(R Z4636 u117 117),(R (R Z7777 u99 99) u104 104),Z292⟩,⟨(R u7 Z1146 7),(R Z5647 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2160,Z6408,Z2160,Z2160⟩,⟨Z3390,(R (R Z6994 u28 28) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z454 12),(R Z5038 u117 117),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1359,(R Z5776 u106 106),Z1359,Z1359⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6572,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3641,(R (R Z7156 u99 99) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5336 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1703 65),Z5984,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,(R Z6738 u28 28),Z2735,Z2735⟩,⟨Z3833,(R Z7363 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4368 u63 63) u91 91) u127 127),(R Z7696 u28 28),(R u1 Z45 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5497 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1937,(R Z6196 u28 28),Z1937,Z1937⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6892,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4696 u117 117),(R Z7799 u99 99),(R u7 Z317 7)⟩,⟨Z1202,(R (R Z5686 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6448,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3489,Z7026,Z3489,Z3489⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5207 u63 63) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5830,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),(R Z6622 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3694,Z7224,Z3694,Z3694⟩⟩,⟨⟨(R u80 Z804 80),(R Z5374 u106 106),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1741,Z6020,Z1741,Z1741⟩,⟨Z2838,Z6770,Z2838,Z2838⟩,⟨Z3876,(R Z7520 u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4464,(R Z7738 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u117 117),Z5540,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1987 7),Z6252,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3197 126),Z6918,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z334,(R (R Z4730 u63 63) u127 127),(R (R (R Z7825 u99 99) u104 104) u116 116),Z334⟩,⟨(R u84 Z1225 84),(R Z5709 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6496 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3546,Z7083,Z3546,Z3546⟩⟩,⟨⟨Z625,Z5266,Z625,Z625⟩,⟨(R Z1577 u63 63),Z5855,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2619,(R Z6668 u116 116),Z2619,Z2619⟩,⟨Z3739,(R Z7256 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z853 65),Z5405,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,Z6058,Z1819,Z1819⟩,⟨(R (R Z2899 u54 54) u64 64),Z6817,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z4192,(R Z7588 u28 28),Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4272,(R Z7632 u116 116),(R u1 Z17 1)⟩,⟨(R u84 Z905 84),(R (R Z5444 u91 91) u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1859,Z6120,Z1859,Z1859⟩,⟨(R u121 Z2951 121),Z6857,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z262,(R Z4564 u106 106),(R (R Z7764 u28 28) u116 116),Z262⟩,⟨(R Z1124 u94 94),(R (R Z5597 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,(R Z6364 u28 28),Z2083,Z2083⟩,⟨Z3359,Z6976,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4990 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1312 u28 28),(R (R Z5751 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u43 Z2412 43),(R (R Z6544 u28 28) u99 99),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3610,(R Z7133 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u80 Z679 80),Z5310,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1640 80),Z5942,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2668,Z6714,Z2668,Z2668⟩,⟨Z3803,(R Z7322 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4330 u91 91) u106 106),Z7659,(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R (R Z5471 u91 91) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1898,Z6160,Z1898,Z1898⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6876 u104 104) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z296,(R (R Z4648 u63 63) u127 127),Z7783,Z296⟩,⟨(R u71 Z1161 71),(R (R Z5651 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2198 43),Z6414,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3439,(R (R Z6999 u28 28) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z483,(R Z5047 u117 117),Z483,Z483⟩,⟨(R Z1365 u28 28),(R Z5781 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6588,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3649,(R (R Z7165 u104 104) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z742 71),(R Z5353 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1718,(R Z5992 u28 28),Z1718,Z1718⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6746 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3854,(R (R Z7390 u104 104) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4392,Z7704,(R u65 Z65 65)⟩,⟨Z1023,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1023,Z1023⟩,⟨Z1956,(R Z6208 u99 99),Z1956,Z1956⟩,⟨(R Z3092 u64 64),(R Z6896 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4708 u63 63) u127 127),(R Z7806 u116 116),(R u71 Z321 71)⟩,⟨(R Z1207 u20 20),(R Z5694 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2254,Z6457,Z2254,Z2254⟩,⟨Z3500,Z7040,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z555 12),(R Z5215 u91 91),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1495 u94 94),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2582 u54 54),(R (R Z6636 u99 99) u104 104),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3710,Z7234,Z3710,Z3710⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5379 u106 106),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1754,Z6028,Z1754,Z1754⟩,⟨Z2858,(R Z6774 u104 104),Z2858,Z2858⟩,⟨Z3881,(R Z7537 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z141,(R Z4474 u106 106),(R Z7742 u28 28),Z141⟩,⟨Z1082,(R Z5549 u106 106),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6264,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),(R Z4927 u106 106),(R Z7831 u99 99),(R u7 Z340 7)⟩,⟨Z1232,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1232,Z1232⟩,⟨Z2306,(R Z6506 u99 99),Z2306,Z2306⟩,⟨Z3563,Z7092,Z3563,Z3563⟩⟩,⟨⟨Z631,(R Z5271 u106 106),Z631,Z631⟩,⟨Z1582,Z5860,Z1582,Z1582⟩,⟨Z2626,(R Z6680 u104 104),Z2626,Z2626⟩,⟨Z3759,(R Z7263 u116 116),Z3759,Z3759⟩⟩,⟨⟨Z864,Z5410,Z864,Z864⟩,⟨Z1823,Z6066,Z1823,Z1823⟩,⟨Z2908,Z6823,Z2908,Z2908⟩,⟨Z4207,(R (R Z7592 u28 28) u104 104),Z4207,Z4207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4300 u117 117),Z7639,(R u65 Z21 65)⟩,⟨Z909,(R (R Z5450 u91 91) u117 117),Z909,Z909⟩,⟨(R (R Z1868 u99 99) u116 116),Z6128,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u121 Z2955 121),(R Z6861 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z269,(R (R Z4576 u106 106) u117 117),(R (R Z7768 u28 28) u116 116),Z269⟩,⟨Z1129,(R Z5611 u106 106),Z1129,Z1129⟩,⟨(R u57 Z2100 57),Z6380,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3376,Z6981,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z431 65),Z5010,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,(R Z5766 u106 106),Z1328,Z1328⟩,⟨(R Z2449 u107 107),(R (R Z6552 u28 28) u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3615,Z7137,Z3615,Z3615⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5317 u91 91) u106 106),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z5960,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,Z6720,Z2674,Z2674⟩,⟨Z3809,Z7334,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4344 u91 91),(R Z7673 u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z1002 84),(R Z5485 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1920 u117 117),Z6168,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6883 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4672 u63 63) u127 127),(R (R Z7789 u104 104) u116 116),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5661,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2212 43),Z6428,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3446,(R Z7007 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z5054,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R u84 Z1438 84),(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2515 57),Z6597,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3670,Z7179,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z749 71),Z5361,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R Z6004 u99 99),Z1726,Z1726⟩,⟨(R u126 Z2813 126),Z6755,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3862,Z7503,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4408 u117 117),Z7727,(R u65 Z69 65)⟩,⟨Z1047,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1047,Z1047⟩,⟨(R (R Z1971 u104 104) u110 110),Z6224,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3107,Z6900,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7813 u116 116),(R u71 Z326 71)⟩,⟨(R u84 Z1213 84),Z5699,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u12 Z2258 12),Z6472,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3517,(R Z7046 u99 99),Z3517,Z3517⟩⟩,⟨⟨Z599,Z5227,Z599,Z599⟩,⟨Z1499,(R Z5843 u117 117),Z1499,Z1499⟩,⟨Z2605,(R (R Z6646 u99 99) u116 116),Z2605,Z2605⟩,⟨Z3716,(R Z7248 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z817 1),Z5391,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,Z6036,Z1761,Z1761⟩,⟨(R (R Z2875 u117 117) u127 127),Z6795,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4064 u91 91),(R (R Z7550 u99 99) u116 116),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4506,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u84 Z186 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5565 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6280,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3323,(R Z6952 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4941,(R (R Z7844 u104 104) u116 116),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1245 57),(R (R Z5737 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6514 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3569,(R Z7102 u104 104),Z3569,Z3569⟩⟩,⟨⟨Z644,(R (R (R Z5276 u63 63) u106 106) u127 127),Z644,Z644⟩,⟨(R Z1603 u127 127),Z5866,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2632,(R Z6688 u104 104),Z2632,Z2632⟩,⟨Z3775,(R Z7270 u116 116),Z3775,Z3775⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5414 u63 63) u117 117) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1827,(R Z6076 u99 99),Z1827,Z1827⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z6841 u28 28) u99 99),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨Z4231,(R Z7596 u28 28),Z4231,Z4231⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4248,(R Z7603 u116 116),(R u1 Z5 1)⟩,⟨(R u84 Z894 84),(R Z5423 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1832,(R Z6094 u116 116),Z1832,Z1832⟩,⟨(R u57 Z2941 57),Z6848,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4544,(R (R Z7754 u28 28) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5578,Z1108,Z1108⟩,⟨Z2044,Z6292,Z2044,Z2044⟩,⟨Z3335,Z6962,Z3335,Z3335⟩⟩,⟨⟨Z387,(R (R Z4951 u63 63) u127 127),Z7850,Z387⟩,⟨(R u121 Z1271 121),(R (R Z5742 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2344 u110 110),(R Z6528 u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3589,(R Z7113 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z651,Z5301,Z651,Z651⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5872 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6702 u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3783,(R Z7288 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4309 u63 63) u127 127),(R (R Z7650 u28 28) u116 116),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),(R Z5462 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1879,Z6138,Z1879,Z1879⟩,⟨(R u121 Z2960 121),(R (R Z6867 u99 99) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z289,(R (R (R Z4586 u63 63) u106 106) u127 127),(R Z7774 u116 116),Z289⟩,⟨(R u7 Z1141 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z6400,Z2145,Z2145⟩,⟨Z3385,(R Z6990 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z450,(R Z5019 u106 106),Z450,Z450⟩,⟨Z1352,(R (R (R Z5773 u63 63) u106 106) u127 127),Z1352,Z1352⟩,⟨Z2454,(R (R Z6562 u28 28) u116 116),Z2454,Z2454⟩,⟨Z3620,Z7146,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z722 7),(R Z5324 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5978,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2690 u20 20),(R Z6726 u104 104),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3827,(R (R Z7357 u28 28) u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4364 u91 91),(R (R Z7692 u28 28) u104 104),(R u1 Z42 1)⟩,⟨(R u84 Z1013 84),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1925,Z6190,Z1925,Z1925⟩,⟨(R u57 Z3022 57),Z6889,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4690 u63 63) u127 127),Z7795,(R u7 Z314 7)⟩,⟨Z1177,(R Z5670 u106 106),Z1177,Z1177⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6442 u116 116),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3456,(R (R Z7017 u99 99) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5202,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1461,(R (R Z5822 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u121 Z2542 121),(R Z6612 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,(R Z7217 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u80 Z798 80),(R Z5369 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1736,Z6014,Z1736,Z1736⟩,⟨Z2825,Z6761,Z2825,Z2825⟩,⟨Z3873,Z7513,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4420 u63 63) u127 127),(R (R Z7734 u28 28) u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5531 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),Z6244,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6909,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4726 u63 63) u127 127),(R Z7822 u99 99),(R u71 Z331 71)⟩,⟨(R u84 Z1221 84),Z5705,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6488 u116 116),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3533,Z7057,Z3533,Z3533⟩⟩,⟨⟨Z620,Z5256,Z620,Z620⟩,⟨Z1564,(R (R Z5851 u63 63) u127 127),Z1564,Z1564⟩,⟨(R Z2612 u116 116),(R Z6656 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3735,(R Z7253 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5402 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u43 Z1779 43),Z6052,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2885,(R Z6811 u99 99),Z2885,Z2885⟩,⟨(R Z4108 u117 117),(R Z7571 u99 99),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4260,(R Z7612 u99 99),(R u1 Z14 1)⟩,⟨(R u84 Z902 84),(R Z5431 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1836,Z6108,Z1836,Z1836⟩,⟨(R (R u57 Z2948 57) u61 61),Z6853,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4561 u106 106),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,Z5584,Z1118,Z1118⟩,⟨Z2054,Z6358,Z2054,Z2054⟩,⟨Z3352,Z6973,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),(R Z4964 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R Z5748 u117 117),Z1288,Z1288⟩,⟨Z2401,(R Z6536 u28 28),Z2401,Z2401⟩,⟨Z3595,(R (R Z7130 u28 28) u99 99),Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5307 u117 117),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5918,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6710 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3799,Z7308,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4316 u91 91),Z7656,(R u65 Z30 65)⟩,⟨(R u84 Z947 84),(R (R Z5467 u91 91) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1894,(R Z6150 u104 104),Z1894,Z1894⟩,⟨(R u121 Z2964 121),(R Z6872 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z293,Z4640,(R Z7778 u99 99),Z293⟩,⟨(R u7 Z1148 7),(R Z5648 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2161 u46 46),(R Z6409 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3433,(R Z6995 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5041 u63 63) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1360,(R Z5777 u106 106),Z1360,Z1360⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6576 u99 99),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3642,(R Z7158 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5339 u63 63) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1704 65),Z5986,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2738,(R Z6741 u99 99),Z2738,Z2738⟩,⟨Z3835,Z7367,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4374,(R Z7698 u99 99),(R u65 Z62 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5498 u63 63) u91 91) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6200,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z6893,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4704,(R Z7800 u99 99),(R u71 Z318 71)⟩,⟨(R Z1203 u20 20),Z5691,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6450,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3491,Z7031,Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5208 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5831 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2560,Z6628,Z2560,Z2560⟩,⟨Z3696,Z7227,Z3696,Z3696⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5375 u106 106),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1744,(R Z6022 u116 116),Z1744,Z1744⟩,⟨(R Z2849 u63 63),Z6771,(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨Z3877,(R Z7522 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4466 u63 63) u127 127),(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R (R Z5541 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z6254 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3204 126),Z6919,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4731 u63 63) u127 127),(R (R Z7826 u99 99) u104 104),(R u7 Z335 7)⟩,⟨(R u84 Z1226 84),(R Z5710 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6498,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3547,Z7084,Z3547,Z3547⟩⟩,⟨⟨Z626,(R (R Z5267 u63 63) u127 127),Z626,Z626⟩,⟨(R Z1578 u63 63),(R (R Z5856 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2620,Z6672,Z2620,Z2620⟩,⟨Z3741,(R Z7258 u99 99),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z854 65),Z5406,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z6060,Z1820,Z1820⟩,⟨(R (R Z2900 u54 54) u64 64),Z6818,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4196 u91 91),(R Z7589 u28 28),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4274 u106 106),(R Z7633 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z906 84),(R Z5446 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z6122,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2952 121),(R Z6858 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z265,(R Z4567 u106 106),(R Z7765 u28 28),Z265⟩,⟨(R Z1126 u94 94),(R Z5598 u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6368,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3372,(R Z6977 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z427 65),Z5000,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5752 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2429,(R Z6546 u28 28),Z2429,Z2429⟩,⟨Z3611,(R Z7134 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5312 u63 63) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1649 80),Z5954,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2669,Z6715,Z2669,Z2669⟩,⟨Z3805,Z7323,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4332 u91 91) u106 106),Z7661,(R u65 Z34 65)⟩,⟨(R u84 Z998 84),(R (R (R (R Z5472 u63 63) u91 91) u106 106) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1899,(R Z6162 u116 116),Z1899,Z1899⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6878,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z297,(R Z4659 u117 117),(R Z7785 u116 116),Z297⟩,⟨(R u71 Z1163 71),(R (R Z5652 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2200 43),Z6416,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3441,(R Z7002 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5050 u63 63) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u84 Z1431 84),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2507,Z6592,Z2507,Z2507⟩,⟨Z3651,(R Z7166 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z745 71),Z5356,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,Z5996,Z1720,Z1720⟩,⟨(R (R Z2744 u54 54) u61 61),Z6748,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3859,(R Z7491 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4396,(R Z7707 u104 104),(R u65 Z66 65)⟩,⟨Z1032,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1032,Z1032⟩,⟨Z1957,Z6212,Z1957,Z1957⟩,⟨(R (R Z3093 u28 28) u64 64),Z6897,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4711 u117 117),(R Z7808 u104 104),(R u71 Z322 71)⟩,⟨(R Z1208 u20 20),Z5695,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u12 Z2255 12),Z6460,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3501,Z7041,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1496 u94 94),(R (R Z5836 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2585 u54 54),(R Z6638 u99 99),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3712,Z7235,Z3712,Z3712⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5380 u106 106),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1757,Z6030,Z1757,Z1757⟩,⟨(R (R Z2872 u117 117) u127 127),Z6776,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R Z3935 u106 106),Z7538,(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4476 u106 106),(R (R Z7743 u28 28) u104 104),(R u12 Z156 12)⟩,⟨Z1088,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z6268 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,Z6931,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z341 7),Z4931,(R (R Z7835 u104 104) u116 116),(R u7 Z341 7)⟩,⟨Z1235,(R Z5728 u117 117),Z1235,Z1235⟩,⟨Z2308,(R Z6508 u99 99),Z2308,Z2308⟩,⟨Z3564,Z7095,Z3564,Z3564⟩⟩,⟨⟨Z632,(R (R Z5273 u106 106) u117 117),Z632,Z632⟩,⟨(R Z1600 u91 91),(R (R Z5861 u63 63) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2629,(R (R Z6682 u104 104) u116 116),Z2629,Z2629⟩,⟨Z3760,Z7264,Z3760,Z3760⟩⟩,⟨⟨Z869,(R (R Z5411 u63 63) u127 127),Z869,Z869⟩,⟨Z1824,Z6068,Z1824,Z1824⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6826,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R Z4215 u106 106),(R Z7593 u28 28),(R Z4215 u106 106),(R Z4215 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4304,(R Z7641 u116 116),(R u65 Z22 65)⟩,⟨Z910,(R (R (R Z5453 u63 63) u91 91) u127 127),Z910,Z910⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z6130 u28 28),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2956 121),(R Z6863 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,(R Z4579 u106 106),(R Z7769 u99 99),Z270⟩,⟨(R u7 Z1132 7),(R (R (R Z5616 u63 63) u106 106) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),(R Z6382 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3378,Z6983,Z3378,Z3378⟩⟩,⟨⟨Z436,(R (R Z5011 u63 63) u127 127),Z436,Z436⟩,⟨(R Z1336 u94 94),(R (R (R Z5767 u63 63) u106 106) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6554 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3616,(R Z7138 u99 99),Z3616,Z3616⟩⟩,⟨⟨Z705,(R Z5319 u91 91),Z705,Z705⟩,⟨(R u1 Z1666 1),Z5964,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2677,Z6722,Z2677,Z2677⟩,⟨Z3818,Z7335,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4350 u91 91),(R Z7676 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),(R Z5486 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1921 u117 117),Z6172,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6884,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4679 u117 117),(R Z7790 u104 104),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R (R Z5662 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,(R Z6430 u104 104),Z2242,Z2242⟩,⟨Z3447,Z7010,Z3447,Z3447⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z5055 u63 63) u127 127),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5786 u106 106),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u57 Z2518 57),Z6598,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3671,Z7185,Z3671,Z3671⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5362 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,Z6006,Z1729,Z1729⟩,⟨(R u126 Z2815 126),Z6756,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3863,(R Z7505 u99 99),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4411,(R Z7728 u116 116),(R u65 Z70 65)⟩,⟨Z1049,Z5509,Z1049,Z1049⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6226 u116 116),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6903,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7815 u116 116),(R u71 Z327 71)⟩,⟨(R u84 Z1215 84),Z5700,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2259,(R Z6474 u104 104),Z2259,Z2259⟩,⟨Z3519,(R Z7048 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z606,(R (R Z5234 u63 63) u127 127),Z606,Z606⟩,⟨Z1553,(R (R Z5846 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2607 u116 116),(R (R Z6648 u99 99) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3718,(R Z7249 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u1 Z823 1),(R Z5393 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u106 106),Z6040,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2876 u127 127),(R Z6799 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4068,(R (R Z7559 u104 104) u116 116),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4508,(R (R Z7750 u28 28) u99 99),(R Z189 u76 76)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5571 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6281,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,Z6953,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z363 71),Z4946,(R Z7845 u104 104),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5738,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6516 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3570,Z7104,Z3570,Z3570⟩⟩,⟨⟨Z646,(R (R Z5291 u63 63) u127 127),Z646,Z646⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5867 u63 63) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2634,Z6690,Z2634,Z2634⟩,⟨Z3776,(R (R Z7273 u99 99) u104 104),Z3776,Z3776⟩⟩,⟨⟨(R Z887 u20 20),Z5415,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1828,Z6080,Z1828,Z1828⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z6843 u28 28) u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,⟨Z4236,Z7597,Z4236,Z4236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4251 u63 63) u127 127),(R Z7605 u99 99),(R u1 Z6 1)⟩,⟨Z897,(R Z5426 u91 91),Z897,Z897⟩,⟨Z1833,Z6100,Z1833,Z1833⟩,⟨(R u57 Z2945 57),(R Z6849 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4548,(R Z7755 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,(R (R Z5580 u63 63) u127 127),Z1109,Z1109⟩,⟨Z2047,Z6352,Z2047,Z2047⟩,⟨Z3337,Z6965,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4956 u91 91) u106 106),(R Z7851 u116 116),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5744,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2345 u110 110),Z6530,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3591,Z7119,Z3591,Z3591⟩⟩,⟨⟨Z652,(R (R Z5302 u63 63) u127 127),Z652,Z652⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5890,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),(R Z6704 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3787,Z7289,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4310 u63 63) u127 127),Z7652,(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5463 u63 63) u91 91) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,(R Z6142 u99 99),Z1885,Z1885⟩,⟨(R u121 Z2961 121),(R Z6868 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z290,(R (R (R Z4588 u63 63) u106 106) u127 127),Z7775,Z290⟩,⟨(R u7 Z1143 7),(R Z5643 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u46 46),Z6404,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3386,(R Z6992 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z452 12),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1353,(R Z5774 u106 106),Z1353,Z1353⟩,⟨Z2459,(R Z6566 u28 28),Z2459,Z2459⟩,⟨Z3632,(R Z7147 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5326 u63 63) u91 91) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5980,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2691 u20 20),Z6728,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3829,(R Z7358 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4366 u63 63) u91 91) u127 127),(R Z7693 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z1017 84),(R Z5494 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,Z6192,Z1928,Z1928⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6890,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4691 u63 63) u127 127),(R Z7796 u116 116),(R u7 Z315 7)⟩,⟨Z1182,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1182,Z1182⟩,⟨(R u43 Z2247 43),(R Z6444 u116 116),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3458,(R Z7022 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u43 Z512 43),(R Z5204 u117 117),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1464,(R (R Z5827 u63 63) u127 127),Z1464,Z1464⟩,⟨(R u121 Z2547 121),Z6616,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,Z7218,Z3690,Z3690⟩⟩,⟨⟨(R u80 Z799 80),Z5371,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1738,Z6016,Z1738,Z1738⟩,⟨Z2826,(R Z6762 u116 116),Z2826,Z2826⟩,⟨Z3874,(R Z7515 u99 99),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4452,(R (R Z7736 u28 28) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5532 u106 106),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1984 7),Z6245,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6911,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4728 u63 63) u127 127),(R (R Z7823 u99 99) u104 104),(R u71 Z332 71)⟩,⟨Z1223,(R (R Z5706 u63 63) u127 127),Z1223,Z1223⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6492,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3534,Z7062,Z3534,Z3534⟩⟩,⟨⟨Z621,(R (R Z5257 u63 63) u127 127),Z621,Z621⟩,⟨Z1565,(R (R Z5852 u63 63) u127 127),Z1565,Z1565⟩,⟨Z2613,Z6664,Z2613,Z2613⟩,⟨Z3737,(R Z7254 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z849 65),Z5403,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z6054,Z1788,Z1788⟩,⟨Z2888,Z6812,Z2888,Z2888⟩,⟨Z4115,Z7577,Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4266,(R Z7621 u116 116),(R u1 Z15 1)⟩,⟨(R u84 Z903 84),(R Z5436 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1837,Z6114,Z1837,Z1837⟩,⟨(R u121 Z2949 121),(R Z6854 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4562 u106 106),(R (R Z7762 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R (R Z5585 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2055,Z6360,Z2055,Z2055⟩,⟨Z3353,Z6974,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u43 Z2402 43),(R Z6538 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3596,(R Z7131 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5308 u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1637,(R Z5926 u99 99),Z1637,Z1637⟩,⟨(R Z2665 u99 99),(R Z6712 u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3800,Z7309,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4322 u91 91),Z7657,(R u65 Z31 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5469 u91 91) u106 106) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1895,(R Z6152 u104 104),Z1895,Z1895⟩,⟨Z2965,(R Z6874 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z294,Z4644,(R Z7779 u99 99),Z294⟩,⟨(R u7 Z1149 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2162 u46 46),(R Z6410 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3434,(R (R Z6996 u28 28) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z459,(R Z5043 u117 117),Z459,Z459⟩,⟨(R Z1363 u28 28),(R (R (R Z5778 u63 63) u106 106) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6580,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3644,(R Z7163 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5351 u63 63) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1706 u99 99),Z5988,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6743 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3837,(R Z7372 u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4376,Z7701,(R u65 Z63 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5499 u91 91) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6204,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6894 u99 99),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4706 u63 63) u127 127),(R (R Z7801 u99 99) u116 116),(R u71 Z319 71)⟩,⟨(R Z1205 u20 20),(R (R Z5692 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6452,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3496,(R Z7036 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u12 Z548 12),(R Z5210 u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1484,(R Z5832 u117 117),Z1484,Z1484⟩,⟨Z2576,(R Z6632 u99 99),Z2576,Z2576⟩,⟨Z3707,(R Z7228 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5376 u106 106),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1750,(R Z6024 u116 116),Z1750,Z1750⟩,⟨(R Z2850 u63 63),(R Z6772 u99 99),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3878,(R (R Z7529 u28 28) u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4468 u63 63) u127 127),(R Z7740 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5545 u106 106),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z6256 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6920,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4732 u63 63) u127 127),(R Z7827 u99 99),(R u7 Z337 7)⟩,⟨(R u84 Z1227 84),(R (R Z5713 u106 106) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6500,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3550,(R Z7088 u99 99),Z3550,Z3550⟩⟩,⟨⟨Z628,(R Z5269 u106 106),Z628,Z628⟩,⟨(R Z1579 u63 63),(R Z5858 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2623,(R Z6674 u104 104),Z2623,Z2623⟩,⟨Z3756,Z7261,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5407 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R Z6062 u28 28),Z1821,Z1821⟩,⟨(R (R Z2902 u54 54) u64 64),Z6821,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4199,(R (R Z7590 u28 28) u99 99),Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4276 u106 106),Z7634,(R u65 Z19 65)⟩,⟨Z907,(R Z5448 u91 91),Z907,Z907⟩,⟨(R (R Z1866 u99 99) u104 104),Z6124,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u121 Z2953 121),Z6859,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z267,(R Z4570 u106 106),(R (R Z7766 u28 28) u116 116),Z267⟩,⟨(R Z1127 u94 94),Z5606,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),(R Z6374 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z6978,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),Z5006,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,(R Z5761 u106 106),Z1316,Z1316⟩,⟨Z2431,(R Z6548 u28 28),Z2431,Z2431⟩,⟨Z3613,(R (R Z7135 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z683,(R Z5315 u91 91),Z683,Z683⟩,⟨(R (R Z1654 u94 94) u128 128),Z5956,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2671,Z6717,Z2671,Z2671⟩,⟨Z3806,Z7332,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z35,(R Z4338 u91 91),(R Z7662 u104 104),Z35⟩,⟨(R u84 Z999 84),(R Z5482 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1902,(R Z6164 u116 116),Z1902,Z1902⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6879 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z298,Z4666,(R Z7787 u104 104),Z298⟩,⟨(R u71 Z1165 71),Z5655,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2206 43),(R Z6422 u99 99),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3443,Z7005,Z3443,Z3443⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5052 u117 117),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1433,(R (R Z5783 u106 106) u117 117),Z1433,Z1433⟩,⟨(R u57 Z2509 57),(R Z6594 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R Z7172 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z746 71),Z5357,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,Z5998,Z1723,Z1723⟩,⟨(R u126 Z2809 126),Z6752,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3860,Z7492,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4399,(R Z7710 u116 116),(R u65 Z67 65)⟩,⟨Z1044,(R Z5506 u91 91),Z1044,Z1044⟩,⟨Z1960,(R Z6216 u104 104),Z1960,Z1960⟩,⟨(R (R Z3094 u28 28) u64 64),Z6898,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4712 u117 117),(R Z7809 u104 104),(R u71 Z324 71)⟩,⟨(R u84 Z1209 84),Z5696,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2256,Z6464,Z2256,Z2256⟩,⟨Z3505,(R Z7043 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z5224,(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R Z1497 u94 94),(R (R Z5837 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2586 u54 54),(R Z6642 u99 99),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3713,(R Z7238 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z811,(R (R (R Z5381 u63 63) u106 106) u127 127),Z811,Z811⟩,⟨(R Z1759 u106 106),Z6032,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6777 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3966,(R Z7541 u104 104),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4486,(R Z7744 u28 28),(R Z164 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5561,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6272,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,Z6947,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),(R Z4933 u117 117),Z7837,(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z5730,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z6510,Z2310,Z2310⟩,⟨Z3566,(R Z7097 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z635,(R Z5274 u106 106),Z635,Z635⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5862 u63 63) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2630,(R (R Z6684 u104 104) u116 116),Z2630,Z2630⟩,⟨Z3762,Z7266,Z3762,Z3762⟩⟩,⟨⟨Z881,(R Z5412 u117 117),Z881,Z881⟩,⟨Z1825,Z6072,Z1825,Z1825⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6832 u99 99),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨(R Z4216 u106 106),(R Z7594 u28 28),(R Z4216 u106 106),(R Z4216 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4306,(R Z7643 u28 28),(R u65 Z23 65)⟩,⟨Z915,(R (R Z5454 u91 91) u106 106),Z915,Z915⟩,⟨Z1871,(R Z6132 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2957 121),(R (R Z6864 u99 99) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z271,(R Z4580 u106 106),(R Z7771 u104 104),Z271⟩,⟨(R u7 Z1135 7),(R (R Z5631 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z6384 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3380,(R Z6985 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z440,(R Z5015 u106 106),Z440,Z440⟩,⟨(R Z1337 u94 94),(R (R Z5770 u106 106) u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2451 u127 127),(R Z6556 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3617,(R Z7140 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z716 7),(R Z5320 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z5968,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2678,Z6723,Z2678,Z2678⟩,⟨Z3821,(R Z7336 u99 99),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4352 u91 91),Z7682,(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),(R (R (R Z5487 u63 63) u91 91) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1922 u117 117),Z6180,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3018,Z6885,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z306 7),Z4683,(R Z7792 u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5664 u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2243 43),(R Z6432 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3449,(R Z7011 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R (R Z5056 u63 63) u127 127),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1447,(R (R (R Z5787 u63 63) u106 106) u127 127),Z1447,Z1447⟩,⟨(R u57 Z2524 57),Z6600,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3675,Z7203,Z3675,Z3675⟩⟩,⟨⟨(R u80 Z787 80),(R Z5363 u106 106),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1732,Z6008,Z1732,Z1732⟩,⟨(R u126 Z2816 126),(R Z6757 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3864,Z7506,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4412,Z7729,(R u65 Z71 65)⟩,⟨Z1051,(R Z5517 u117 117),Z1051,Z1051⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6228 u116 116),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6905,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7817 u116 116),(R u71 Z328 71)⟩,⟨Z1217,(R (R Z5701 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u12 Z2260 12),(R Z6476 u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3521,(R Z7051 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z609,(R Z5243 u117 117),Z609,Z609⟩,⟨Z1554,(R Z5847 u117 117),Z1554,Z1554⟩,⟨(R Z2608 u116 116),(R Z6650 u99 99),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3719,(R (R Z7250 u28 28) u99 99),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z840 65),Z5395,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1763 u106 106),Z6046,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6803,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4084 u106 106),(R Z7566 u116 116),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4510 u63 63) u127 127),(R (R Z7751 u28 28) u99 99),Z194⟩,⟨Z1103,Z5575,Z1103,Z1103⟩,⟨(R (R Z2024 u99 99) u104 104),Z6284,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3328,Z6955,Z3328,Z3328⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4948 u117 117),(R (R Z7846 u104 104) u116 116),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1251 57),(R Z5739 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6522,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3572,Z7107,Z3572,Z3572⟩⟩,⟨⟨Z647,Z5296,Z647,Z647⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5868 u63 63) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2635,Z6692,Z2635,Z2635⟩,⟨Z3778,(R (R Z7276 u99 99) u116 116),Z3778,Z3778⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5416 u63 63) u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1829,(R Z6082 u104 104),Z1829,Z1829⟩,⟨(R u57 Z2935 57),(R Z6844 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z4239 u117 117),(R Z7598 u99 99),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33390 ok33390)
