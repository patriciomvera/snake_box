import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s15586 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16107159664) (lf 286725) (lf 286725)) (node (lf 35738356162593) (lf 855765300040679444) (lf 35738356162593) (lf 35738356162593)) (lf 3244315) (lf 116560312827956)) (node (node (lf 46732801155093) (lf 1130522263658627092) (lf 46732801155093) (lf 46732801155093)) (node (lf 14295916739) (lf 118759604551754) (lf 14295916739) (lf 14295916739)) (lf 1035926877187244056) (lf 116556688949302)) (node (node (lf 2886000675) (lf 138001460543550) (lf 2886000675) (lf 2886000675)) (lf 1099008066820260036) (lf 7822194192156302082076) (lf 9150611983537613340730)) (node (node (lf 7449468971) (lf 7231979435594699227144) (lf 7449468971) (lf 7449468971)) (lf 2056437) (lf 864785693569187884) (lf 1080989262411497544))) (node (node (node (lf 10000343173) (lf 8855473108646722584676) (lf 10000343173) (lf 10000343173)) (node (lf 124258908405955) (lf 6308806678) (lf 124258908405955) (lf 124258908405955)) (lf 3178841) (lf 8486484157588052852788)) (node (node (lf 18143619768341) (lf 16844931098) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098995421161226388) (lf 972881980096708670) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1116994970222805016) (lf 123152416636982)) (node (node (lf 15369412773) (lf 134704670769240) (lf 15369412773) (lf 15369412773)) (lf 62129454243941) (lf 7084387479601361141788) (lf 7822338327135587500096)) (node (node (lf 3959857203) (lf 666609712141336588) (lf 3959857203) (lf 3959857203)) (lf 2007253) (lf 119858310889516) (lf 136353133035596))) (node (node (node (lf 106507) (lf 1117024657439916144) (lf 106507) (lf 106507)) (node (lf 1026937276495052932) (lf 101165808025632) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 112157300195339) (lf 1035930175722176566)) (node (node (lf 1286173) (lf 137999850127398) (lf 1286173) (lf 1286173)) (lf 15034163412) (lf 1117004865827602456) (lf 7822284280641524072506)) (node (node (lf 12416508041) (lf 7969660047360073564168) (lf 12416508041) (lf 12416508041)) (lf 60480320979018) (lf 954848890023739420) (lf 9150593972437638709312)) (node (node (lf 101716973625493) (lf 738667307118805004) (lf 101716973625493) (lf 101716973625493)) (lf 136905708437688) (lf 8855464070661142249516) (lf 8486529211176512684116))) (node (node (node (lf 3288473613) (lf 134699301781512) (lf 3288473613) (lf 3288473613)) (node (lf 1679437) (lf 118759604551722) (lf 1679437) (lf 1679437)) (lf 85770362912792) (lf 125351037042742)) (node (node (lf 6375596059) (lf 1130507971886301232) (lf 6375596059) (lf 6375596059)) (lf 15101264032) (lf 1026943867054456856) (lf 8265096210403906191418)) (node (node (lf 26941055131661) (lf 720650713478463496) (lf 26941055131661) (lf 26941055131661)) (lf 13503584177088541540398) (lf 1116978477951549468) (lf 14227767368)) (node (node (lf 34088820293674) (lf 972858889278242836) (lf 34088820293674) (lf 34088820293674)) (lf 3252619) (lf 8043618184630142189620) (lf 126458870415456)))) (node (node (node (node (lf 548899) (lf 1008926170412744794) (lf 548899) (lf 548899)) (node (lf 4362469408) (lf 87967909806102) (lf 4362469408) (lf 4362469408)) (lf 3309863) (lf 954862084163272756)) (node (node (lf 117110136283283) (lf 138000520839190) (lf 117110136283283) (lf 117110136283283)) (node (lf 1744981) (lf 118759604731992) (lf 1744981) (lf 1744981)) (lf 102258474139672) (lf 15435874358)) (node (node (lf 12013838499) (lf 138001460871230) (lf 12013838499) (lf 12013838499)) (lf 1099008066820014244) (lf 8486313007608072929308) (lf 9150620990736868098106)) (node (node (lf 1450033) (lf 855758702970912776) (lf 1450033) (lf 1450033)) (lf 2023651) (lf 1035922479140896812) (lf 1080990361923141704))) (node (node (node (lf 11074117765) (lf 1117018059967381604) (lf 11074117765) (lf 11074117765)) (node (lf 55531042054213) (lf 87965628104730) (lf 55531042054213) (lf 55531042054213)) (lf 3285391) (lf 9150593965840568942644)) (node (node (lf 48930482233367) (lf 1130507970812559392) (lf 48930482233367) (lf 48930482233367)) (node (lf 66526963769429) (lf 972885277557702724) (lf 66526963769429) (lf 66526963769429)) (lf 1116998268757737496) (lf 1080989262411497526)) (node (node (lf 8412526040113556504708) (lf 16845226088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 62129454243913) (lf 8412580074508629049372) (lf 9150539929242110165056)) (node (node (lf 12148170915) (lf 6124985642184786214924) (lf 12148170915) (lf 12148170915)) (lf 8121147495) (lf 136350985551916) (lf 1117004865827848268))) (node (node (node (lf 1155085) (lf 1130491476527284232) (lf 1155085) (lf 1155085)) (node (lf 48933166964805) (lf 882793492593016864) (lf 48933166964805) (lf 48933166964805)) (lf 125351439925259) (lf 105557948629046)) (node (node (lf 18143888187405) (lf 138000520839210) (lf 18143888187405) (lf 18143888187405)) (lf 136354476007636) (lf 1080980466318344216) (lf 8412580091001303466042)) (node (node (lf 12416589961) (lf 101164196741128) (lf 12416589961) (lf 12416589961)) (lf 16175177957) (lf 119857237147676) (lf 1026926276613275712)) (node (node (lf 1098979476296204436) (lf 76970511777804) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 2056379) (lf 1080958476085968940) (lf 1080980466318524500))) (node (node (node (lf 1204243) (lf 137997836861448) (lf 1204243) (lf 1204243)) (node (lf 15906480325) (lf 972878686393663536) (lf 15906480325) (lf 15906480325)) (lf 11543085080) (lf 136347495497782)) (node (node (lf 35736342749209) (lf 138000521297968) (lf 35736342749209) (lf 35736342749209)) (lf 7181492323) (lf 125351439925272) (lf 123157785346106)) (node (node (lf 97318390243469) (lf 828753600028393480) (lf 97318390243469) (lf 97318390243469)) (lf 62129789796400) (lf 864785690750533676) (lf 14630469704)) (node (node (lf 16778772667) (lf 828750302298767380) (lf 16778772667) (lf 16778772667)) (lf 3293449) (lf 8486367063997741006900) (lf 15033417824)))) (node (node (node (node (lf 1597587) (lf 8855473103149164445786) (lf 1597587) (lf 1597587)) (node (lf 106115288670369) (lf 91264163037206) (lf 106115288670369) (lf 106115288670369)) (lf 3244331) (lf 119858847760436)) (node (node (lf 117110136283269) (lf 137999446966298) (lf 117110136283269) (lf 117110136283269)) (node (lf 48384216547348) (lf 882809986878046270) (lf 48384216547348) (lf 48384216547348)) (lf 126450682740760) (lf 1032246)) (node (node (lf 55528894341157) (lf 134704670638150) (lf 55528894341157) (lf 55528894341157)) (lf 57731273252903) (lf 837755296490635292) (lf 102263037968442)) (node (node (lf 11215908654132681342992) (lf 882780300735184904) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 2056403) (lf 94566456295468) (lf 136347495776328))) (node (node (node (lf 13221798021) (lf 1117018060370149476) (lf 13221798021) (lf 13221798021)) (node (lf 125908377182403) (lf 972881979022753818) (lf 125908377182403) (lf 125908377182403)) (lf 3219847) (lf 98964503085108)) (node (node (lf 48929945329673) (lf 134701180829732) (lf 48929945329673) (lf 48929945329673)) (node (lf 66526426865689) (lf 118754235842630) (lf 66526426865689) (lf 66526426865689)) (lf 126450682888216) (lf 1080990361923141686)) (node (node (lf 10847144912193109417990) (lf 6051162634893771505672) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 66527500738633) (lf 1035913683047874588) (lf 125357211287616)) (node (node (lf 837768498751226002) (lf 7010429357724455305228) (lf 837768498751226002) (lf 837768498751226002)) (lf 7986798647) (lf 981879283881033772) (lf 126458065109076))) (node (node (node (lf 112711552966797) (lf 134699301552136) (lf 112711552966797) (lf 112711552966797)) (node (lf 48933166964745) (lf 972867685371428900) (lf 48933166964745) (lf 48933166964745)) (lf 864776894657298456) (lf 1008911876090232886)) (node (node (lf 10738704524) (lf 16844898346) (lf 10738704524) (lf 10738704524)) (lf 16779010258) (lf 15033171992) (lf 954865381221662778)) (node (node (lf 32438747504683) (lf 74773770190856) (lf 32438747504683) (lf 32438747504683)) (lf 15906676909) (lf 8412724189696705167388) (lf 1035933475868033088)) (node (node (lf 531454995955236886) (lf 855760899175432204) (lf 531454995955236886) (lf 531454995955236886)) (lf 69826975227967) (lf 1116987274044571692) (lf 1080980467258097748))) (node (node (node (lf 1812127763) (lf 137998104739852) (lf 1812127763) (lf 1812127763)) (node (lf 1843405) (lf 104465953570878) (lf 1843405) (lf 1843405)) (lf 1035922479140667416) (lf 1117004865827602486)) (node (node (lf 35736342700049) (lf 138001864130628) (lf 35736342700049) (lf 35736342700049)) (lf 15504007363) (lf 126450951569432) (lf 8486484160886587736122)) (node (node (lf 129753983254668) (lf 792708304429465608) (lf 129753983254668) (lf 129753983254668)) (lf 16175169712) (lf 1008900880973873196) (lf 868424)) (node (node (lf 69823350956091) (lf 720657311219318804) (lf 69823350956091) (lf 69823350956091)) (lf 3211535) (lf 1008905279020531764) (lf 136354743648356)))) (node (node (node (node (lf 1409359877) (lf 119855224012890) (lf 1409359877) (lf 1409359877)) (node (lf 106115221553312) (lf 12348882966) (lf 106115221553312) (lf 106115221553312)) (lf 3162439) (lf 131953475846196)) (node (node (lf 954862087519248516) (lf 138000520839194) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 117112149942421) (lf 104460584534078) (lf 117112149942421) (lf 117112149942421)) (lf 864793387331960856) (lf 119853881704502)) (node (node (lf 12148121765) (lf 16845226054) (lf 12148121765) (lf 12148121765)) (lf 15503999142) (lf 10469425180) (lf 12885491776)) (node (node (lf 132504104607917) (lf 74774173237256) (lf 132504104607917) (lf 132504104607917)) (lf 1728691) (lf 8265096202707324796972) (lf 136347898544200))) (node (node (node (lf 581639) (lf 1080990362862747750) (lf 581639) (lf 581639)) (node (lf 125908377182341) (lf 855771894291709984) (lf 125908377182341) (lf 125908377182341)) (lf 136347495350283) (lf 12482723894)) (node (node (lf 85231410240267290920763402) (lf 1130500274633703462) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 66526426767385) (lf 118754638626904) (lf 66526426767385) (lf 66526426767385)) (lf 8456306712) (lf 8456585270)) (node (node (lf 12416508069) (lf 666607513386516488) (lf 12416508069) (lf 12416508069)) (lf 13282196226605860028488) (lf 8412634117704157593628) (lf 136352327729216)) (node (node (lf 29140413874196) (lf 7969660049559096819724) (lf 29140413874196) (lf 29140413874196)) (lf 8121139304) (lf 1008900881645305900) (lf 14228111444))) (node (node (node (lf 112161730035853) (lf 138001058430984) (lf 112161730035853) (lf 112161730035853)) (node (lf 57729259970569) (lf 101166210678822) (lf 57729259970569) (lf 57729259970569)) (lf 1026906483658555416) (lf 1116998268757737526)) (node (node (lf 2214846487) (lf 16845176874) (lf 2214846487) (lf 2214846487)) (lf 53332690018337) (lf 16107044888) (lf 102263037689914)) (node (node (lf 90068884478223274941366282) (lf 828750301493461000) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 69826572574827) (lf 8486529180390187106332) (lf 9150666030031676768320)) (node (node (lf 16711688377) (lf 855760901323079692) (lf 16711688377) (lf 16711688377)) (lf 69826908110910) (lf 1035926877187260468) (lf 131956025983066))) (node (node (node (lf 115460667506835) (lf 134699570495500) (lf 115460667506835) (lf 115460667506835)) (node (lf 16107962572) (lf 12348637254) (lf 16107962572) (lf 16107962572)) (lf 954862082686615576) (lf 1026937269984591926)) (node (node (lf 15033704604) (lf 134704671424600) (lf 15033704604) (lf 15033704604)) (lf 57181383442500) (lf 136347495776280) (lf 981886981804605498)) (node (node (lf 4228259887) (lf 972878683709308936) (lf 4228259887) (lf 4228259887)) (lf 811059) (lf 8043618180232095678508) (lf 1117015860944044104)) (node (node (lf 12886466746) (lf 972878684514615316) (lf 12886466746) (lf 12886466746)) (lf 3162391) (lf 1116991671688036404) (lf 136354877866086))))) (node (node (node (node (node (lf 548869) (lf 16644030584) (lf 548869) (lf 548869)) (node (lf 4362584112) (lf 101165807435798) (lf 4362584112) (lf 4362584112)) (lf 3162407) (lf 8265096207105371308084)) (node (node (lf 46732801187861) (lf 137998642298900) (lf 46732801187861) (lf 46732801187861)) (node (lf 14295916691) (lf 12348883018) (lf 14295916691) (lf 14295916691)) (lf 1080962874132037656) (lf 14630469686)) (node (node (lf 3422904355) (lf 138001460576318) (lf 3422904355) (lf 3422904355)) (lf 1099008066820260004) (lf 9150359765465805717532) (lf 1026922978078392378)) (node (node (lf 4228243495) (lf 855758700689211400) (lf 4228243495) (lf 4228243495)) (lf 2007267) (lf 9150449846254446313516) (lf 1117018059967332424))) (node (node (node (lf 11074084997) (lf 9150621013826612281444) (lf 11074084997) (lf 11074084997)) (node (lf 1613893) (lf 6979895318) (lf 1613893) (lf 1613893)) (lf 3277151) (lf 9150566944242804670516)) (node (node (lf 13745439023113) (lf 16845094938) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098997070629994644) (lf 972881980499361854) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 102263037575192) (lf 123153758814262)) (node (node (lf 15369281669) (lf 16845176926) (lf 15369281669) (lf 15369281669)) (lf 66527500755045) (lf 9150422815860589019164) (lf 112163071557696)) (node (node (lf 3959873587) (lf 666609712409772044) (lf 3959873587) (lf 3959873587)) (lf 2007221) (lf 123156845821996) (lf 8486511192379956658252))) (node (node (node (lf 221195) (lf 1103458883646619656) (lf 221195) (lf 221195)) (node (lf 8412670172895966150788) (lf 101165808074784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1080976068271767563) (lf 102261695397942)) (node (node (lf 18143888236565) (lf 134701315325990) (lf 18143888236565) (lf 18143888236565)) (lf 136354476007636) (lf 14227767320) (lf 105565599039546)) (node (node (lf 12416589989) (lf 666607517949919240) (lf 12416589989) (lf 12416589989)) (lf 60480320978986) (lf 8855392004271011168284) (lf 1008911878103760960)) (node (node (lf 1098979476296319140) (lf 76968632696844) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1121531563521802424) (lf 9150611975841031946284) (lf 1035944469642133588))) (node (node (node (lf 2214731785) (lf 137997836697608) (lf 2214731785) (lf 2214731785)) (node (lf 5167988804) (lf 12348882986) (lf 5167988804) (lf 5167988804)) (lf 94561624227864) (lf 126450682888246)) (node (node (lf 4228112407) (lf 134701986136112) (lf 4228112407) (lf 4228112407)) (lf 1859683) (lf 1117015860944044056) (lf 8412670162993851039802)) (node (node (lf 24741897609229) (lf 720650714149552136) (lf 24741897609229) (lf 24741897609229)) (lf 1974385) (lf 8043591158634331406380) (lf 1026937269984591944)) (node (node (lf 34088820293658) (lf 81370839957524) (lf 34088820293658) (lf 34088820293658)) (lf 3318163) (lf 837768493851426868) (lf 15033253984)))) (node (node (node (node (lf 1204357) (lf 8855446081551400173658) (lf 1204357) (lf 1204357)) (node (lf 106115691389105) (lf 90162772344854) (lf 106115691389105) (lf 106115691389105)) (lf 3326247) (lf 8855392017465150701620)) (node (node (lf 99516339626117) (lf 16844931094) (lf 99516339626117) (lf 99516339626117)) (node (lf 46734814781461) (lf 12348932200) (lf 46734814781461) (lf 46734814781461)) (lf 105557411676184) (lf 868406)) (node (node (lf 15235063971) (lf 134703328313412) (lf 15235063971) (lf 15235063971)) (lf 1892455) (lf 8855247889082935050268) (lf 1035930177333149754)) (node (node (lf 35737416622125) (lf 855758703373565960) (lf 35737416622125) (lf 35737416622125)) (lf 2023635) (lf 94565114118188) (lf 1117019159478976584))) (node (node (node (lf 13221601413) (lf 125352782151780) (lf 13221601413) (lf 13221601413)) (node (lf 55531042086981) (lf 107764488110106) (lf 55531042086981) (lf 55531042086981)) (lf 3309935) (lf 8486529193584326639668)) (node (node (lf 48929945346057) (lf 137999447310368) (lf 48929945346057) (lf 48929945346057)) (node (lf 53332287332377) (lf 107759119417412) (lf 53332287332377) (lf 53332287332377)) (lf 105561572507672) (lf 1117018059967332406)) (node (node (lf 1368103) (lf 5460866824533992112136) (lf 1368103) (lf 1368103)) (lf 66527500755017) (lf 9150449837458353291292) (lf 954868682575216704)) (node (node (lf 12148170899) (lf 666609713483513868) (lf 12148170899) (lf 12148170899)) (lf 8121147447) (lf 11543756844) (lf 1117004866230616140))) (node (node (node (lf 42334217805837) (lf 1103472077786349576) (lf 42334217805837) (lf 42334217805837)) (node (lf 57729259987013) (lf 882793494874718240) (lf 57729259987013) (lf 57729259987013)) (lf 1080989262411497483) (lf 954868679756480566)) (node (node (lf 17594132365324) (lf 16845832234) (lf 17594132365324) (lf 17594132365324)) (lf 52232909840411) (lf 1117009263874179096) (lf 8486367067296275890234)) (node (node (lf 101166211170440) (lf 855758700152012808) (lf 101166211170440) (lf 101166211170440)) (lf 16175177933) (lf 125354795368476) (lf 1035933474525855808)) (node (node (lf 34638307581975) (lf 7010483400919983849484) (lf 34638307581975) (lf 34638307581975)) (lf 2056429) (lf 1116987273641803820) (lf 1117009263874359380))) (node (node (node (lf 1543675923) (lf 134699302060040) (lf 1543675923) (lf 1543675923)) (node (lf 13758931085) (lf 7969849220534656024624) (lf 13758931085) (lf 13758931085)) (lf 981879282806915096) (lf 8456306742)) (node (node (lf 35736342732825) (lf 138000521347120) (lf 35736342732825) (lf 35736342732825)) (lf 15504023779) (lf 1080989262411497496) (lf 136351925076026)) (node (node (lf 130304007577741) (lf 747672309632122888) (lf 130304007577741) (lf 130304007577741)) (lf 7584202800) (lf 94562832269356) (lf 15033172040)) (node (node (lf 16778748082) (lf 7010483405318030360596) (lf 16778748082) (lf 16778748082)) (lf 3326217) (lf 9150449850652492824628) (lf 126459138850916)))) (node (node (node (node (lf 1597603) (lf 1035947769519194202) (lf 1597603) (lf 1597603)) (node (lf 106115624272048) (lf 96760244813846) (lf 106115624272048) (lf 106115624272048)) (lf 3178801) (lf 123157382692916)) (node (node (lf 954848892909928580) (lf 137999715434522) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 46734747664404) (lf 882809987549134910) (lf 46734747664404) (lf 46734747664404)) (lf 131948911968280) (lf 1008926169741606966)) (node (node (lf 12148056227) (lf 16845094982) (lf 12148056227) (lf 12148056227)) (lf 61029808136231) (lf 864776894657511452) (lf 9150666026733141884986)) (node (node (lf 11216124826914795126800) (lf 972852292208869384) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 2056371) (lf 112161729380396) (lf 8456585288))) (node (node (node (lf 73735) (lf 1080990361923174502) (lf 73735) (lf 73735)) (node (lf 125908377247941) (lf 6979895322) (lf 125908377247941) (lf 125908377247941)) (lf 94565113888779) (lf 9150666023434607001652)) (node (node (lf 48930482233353) (lf 134701181108260) (lf 48930482233353) (lf 48930482233353)) (node (lf 66526963769417) (lf 6980091974) (lf 66526963769417) (lf 66526963769417)) (lf 7114129432) (lf 1117019159478976566)) (node (node (lf 15503515811) (lf 630578717441228808) (lf 15503515811) (lf 15503515811)) (lf 66528037642313) (lf 1116978477548503068) (lf 126456722931776)) (node (node (lf 1482805) (lf 7231790286609372577804) (lf 1482805) (lf 1482805)) (lf 16712130791) (lf 8855419034664868462636) (lf 14227947604))) (node (node (node (lf 94568470126724) (lf 137997836435464) (lf 94568470126724) (lf 94568470126724)) (node (lf 57729259986953) (lf 7969786163542802956324) (lf 57729259986953) (lf 57729259986953)) (lf 85766739034136) (lf 1026926274868150326)) (node (node (lf 10537304204) (lf 16844931114) (lf 10537304204) (lf 10537304204)) (lf 69825498701915) (lf 15301640216) (lf 12482838586)) (node (node (lf 58827831877675) (lf 720650709317664776) (lf 58827831877675) (lf 58827831877675)) (lf 15906480301) (lf 8486511165991677591580) (lf 1080969471202246720)) (node (node (lf 12953526453) (lf 972854491231895564) (lf 12953526453) (lf 12953526453)) (lf 69826975096895) (lf 12080037940) (lf 1117009264277127252))) (node (node (node (lf 3422773267) (lf 134702523580428) (lf 3422773267) (lf 3422773267)) (node (lf 1974477) (lf 107764488159300) (lf 1974477) (lf 1974477)) (lf 1116987273641295896) (lf 14227767350)) (node (node (lf 53330676293657) (lf 16443179078) (lf 53330676293657) (lf 53330676293657)) (lf 15504007331) (lf 1080990361923141656) (lf 981886980462428218)) (node (node (lf 1062946280693858444) (lf 855785093397463048) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 974931) (lf 94565113970732) (lf 16107044936)) (node (node (lf 69823350956087) (lf 855785094202769428) (lf 69823350956087) (lf 69823350956087)) (lf 3244303) (lf 1035926877187407924) (lf 15301853284)))) (node (node (node (node (lf 4630585349) (lf 1080983765792981082) (lf 4630585349) (lf 4630585349)) (node (lf 5033746499) (lf 12348932118) (lf 5033746499) (lf 5033746499)) (lf 3227975) (lf 136351522422836)) (node (node (lf 84022336846697872777953286) (lf 16845832218) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 119311307415701) (lf 104460987187262) (lf 119311307415701) (lf 119311307415701)) (lf 102259413696536) (lf 1080983764853276726)) (node (node (lf 11611185285) (lf 16845094986) (lf 11611185285) (lf 11611185285)) (lf 135255434215590) (lf 1035913683047727132) (lf 1008911876090298432)) (node (node (lf 16174817457) (lf 74773770616840) (lf 16174817457) (lf 16174817457)) (lf 9224480056518695862450) (lf 8412670155297269645356) (lf 9150539935839179931724))) (node (node (node (lf 9739988966106397196292) (lf 1117019159881777254) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1026937276964839618) (lf 855785095008075808) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 102261695397895) (lf 981886979388424246)) (node (node (lf 85232590831888008332066826) (lf 1130507971215212582) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12691900407449987481624) (lf 954875276826345496) (lf 1117024657037197366)) (node (node (lf 11208532105) (lf 5903624711100845686792) (lf 11208532105) (lf 11208532105)) (lf 61030076801099) (lf 9150503880653881835548) (lf 12885934144)) (node (node (lf 3557064724) (lf 666609716973174796) (lf 3557064724) (lf 3557064724)) (lf 8121139288) (lf 9150593961442522431532) (lf 981901274113589332))) (node (node (node (lf 918828892453707908) (lf 1130507969201946632) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 57730333745161) (lf 855775193363628070) (lf 57730333745161) (lf 57730333745161)) (lf 1035913683047514136) (lf 112155286896694)) (node (node (lf 6375612447) (lf 16845226026) (lf 6375612447) (lf 6375612447)) (lf 6510329888) (lf 16643981336) (lf 7822338323837052616762)) (node (node (lf 90068884532267569981440010) (lf 7231844327605877866504) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 69826572574823) (lf 9150620974244193681436) (lf 1080969472141819968)) (node (node (lf 136352328261812) (lf 720657306387398676) (lf 136352328261812) (lf 136352328261812)) (lf 69826907979838) (lf 98963160481844) (lf 136354072559706))) (node (node (node (lf 1220629) (lf 137998105427980) (lf 1220629) (lf 1220629)) (node (lf 1728595) (lf 118759604551750) (lf 1728595) (lf 1728595)) (lf 12080021528) (lf 1035944469373550646)) (node (node (lf 15033958561) (lf 16845832286) (lf 15033958561) (lf 15033958561)) (lf 57181383442468) (lf 1117024657037197336) (lf 1008908579568877626)) (node (node (lf 7449485359) (lf 101164197330952) (lf 7449485359) (lf 7449485359)) (lf 679987) (lf 837764095804915756) (lf 123153758814280)) (node (node (lf 1573055) (lf 101165002719252) (lf 1573055) (lf 1573055)) (lf 3227927) (lf 112162266251316) (lf 15436071014))))) (node (node (node (node (node (lf 286739) (lf 8412724223781565628506) (lf 286739) (lf 286739)) (node (lf 4362584096) (lf 87965628104726) (lf 4362584096) (lf 4362584096)) (lf 3227943) (lf 8412670159695316156468)) (node (node (lf 99516339626131) (lf 16844537878) (lf 99516339626131) (lf 99516339626131)) (node (lf 14698569923) (lf 118759604600920) (lf 14698569923) (lf 14698569923)) (lf 1116991671687872536) (lf 15033172022)) (node (node (lf 6644129827) (lf 138001460740158) (lf 6644129827) (lf 6644129827)) (lf 1099004218327990436) (lf 98966515908636) (lf 1035930175990972474)) (node (node (lf 7449468967) (lf 7969849198544423469064) (lf 7449468967) (lf 7449468967)) (lf 2007219) (lf 11543314476) (lf 125352782102600))) (node (node (node (lf 13221568645) (lf 1035953267077333092) (lf 13221568645) (lf 13221568645)) (node (lf 46734412161093) (lf 7382548502) (lf 46734412161093) (lf 46734412161093)) (lf 3318163) (lf 8486511179185817124916)) (node (node (lf 48929945346069) (lf 16845176858) (lf 48929945346069) (lf 48929945346069)) (node (lf 1777753) (lf 104460584730686) (lf 1777753) (lf 1777753)) (lf 12885426200) (lf 1035953265466703926)) (node (node (lf 125906229502117) (lf 16845226078) (lf 125906229502117) (lf 125906229502117)) (lf 57731273498697) (lf 837755301054070812) (lf 9150503900445091135552)) (node (node (lf 3959840787) (lf 5903624713299868942348) (lf 3959840787) (lf 3959840787)) (lf 2023543) (lf 11543593004) (lf 9150593979034708475980))) (node (node (node (lf 352267) (lf 1130480481410842632) (lf 352267) (lf 352267)) (node (lf 1026937276964839556) (lf 7969849211738563002400) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 112158642372619) (lf 1080966172666970166)) (node (node (lf 18143888236557) (lf 134701315375142) (lf 18143888236557) (lf 18143888236557)) (lf 16644776148) (lf 1026937269984591896) (lf 8043645209526441345082)) (node (node (lf 11879620745) (lf 666607518621007880) (lf 11879620745) (lf 11879620745)) (lf 60480320782378) (lf 9150539909450900865052) (lf 1026926275271098432)) (node (node (lf 1098979476296319124) (lf 792710503452557324) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 136905573990584) (lf 8855473077860397006892) (lf 8855473099850629562452))) (node (node (node (lf 3288473609) (lf 1103500665089097736) (lf 3288473609) (lf 3288473609)) (node (lf 5167988748) (lf 882809985133166634) (lf 5167988748) (lf 5167988748)) (lf 837764092583575576) (lf 7114129462)) (node (node (lf 6375596055) (lf 138000521052208) (lf 6375596055) (lf 6375596055)) (lf 6913040483) (lf 123153758814232) (lf 9150539925943575281722)) (node (node (lf 26941055082509) (lf 738665108498317320) (lf 26941055082509) (lf 26941055082509)) (lf 62129856913457) (lf 8486313016404165951532) (lf 1035944469373550664)) (node (node (lf 34088820228122) (lf 855765297221812244) (lf 34088820228122) (lf 34088820228122)) (lf 3178761) (lf 9150422829054728552500) (lf 131956428636256)))) (node (node (node (node (lf 1597573) (lf 1026940568922259546) (lf 1597573) (lf 1597573)) (node (lf 106115691389089) (lf 792723697592205334) (lf 106115691389089) (lf 106115691389089)) (lf 3162411) (lf 9150539922645040398388)) (node (node (lf 117108525670533) (lf 16845094934) (lf 117108525670533) (lf 117108525670533)) (node (lf 48933972254741) (lf 882809985267433534) (lf 48933972254741) (lf 48933972254741)) (lf 4832280600) (lf 16107044918)) (node (node (lf 1017911383462019235) (lf 134703328591940) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 61029942616135) (lf 9150395794262824747036) (lf 1080966172667363386)) (node (node (lf 62126769446957) (lf 882780298453483528) (lf 62126769446957) (lf 62126769446957)) (lf 2023603) (lf 1080958476085690412) (lf 126452293746760))) (node (node (node (lf 11074183301) (lf 9150666049822886068324) (lf 11074183301) (lf 11074183301)) (node (lf 117111747289283) (lf 12348604442) (lf 117111747289283) (lf 117111747289283)) (lf 3252619) (lf 8855473082258443518004)) (node (node (lf 18143619751945) (lf 137999447474208) (lf 18143619751945) (lf 18143619751945)) (node (lf 66526426865737) (lf 972885278631592004) (lf 66526426865737) (lf 66526426865737)) (lf 589848) (lf 125352782102582)) (node (node (lf 10846928735012479320070) (lf 630578716367486984) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 66528037642341) (lf 864776898818342940) (lf 119859653066816)) (node (node (lf 12550824099) (lf 6493920523659648335884) (lf 12550824099) (lf 12550824099)) (lf 8523800679) (lf 8265123224305089069100) (lf 123159530176596))) (node (node (node (lf 80999653353768227677749252) (lf 1130493675550572552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 40136939708425) (lf 87967239028768) (lf 40136939708425) (lf 40136939708425)) (lf 125352782102539) (lf 12885426230)) (node (node (lf 87971467526284) (lf 138001460477994) (lf 87971467526284) (lf 87971467526284)) (lf 50033349713947) (lf 116556688949272) (lf 864793390150582330)) (node (node (lf 101166882275464) (lf 972852292208476168) (lf 101166882275464) (lf 101166882275464)) (lf 16175177901) (lf 136349911810076) (lf 8855473088855513284672)) (node (node (lf 531458844581576742) (lf 720652910891106316) (lf 531458844581576742) (lf 531458844581576742)) (lf 2007277) (lf 94566456573996) (lf 116556689129556))) (node (node (node (lf 1812111379) (lf 134699302109192) (lf 1812111379) (lf 1812111379)) (node (lf 15906480269) (lf 104465953275966) (lf 15906480269) (lf 15906480269)) (lf 1008900880973791256) (lf 954875276826345526)) (node (node (lf 53328528777241) (lf 138001461477438) (lf 53328528777241) (lf 53328528777241)) (lf 15369789635) (lf 1117018059967332376) (lf 12483280954)) (node (node (lf 96768634421388) (lf 747672311242735624) (lf 96768634421388) (lf 96768634421388)) (lf 7584153648) (lf 954857684640120876) (lf 15301640264)) (node (node (lf 1564735) (lf 720657308937617428) (lf 1564735) (lf 1564735)) (lf 3195149) (lf 954862082686779444) (lf 15301689444)))) (node (node (node (node (lf 106663500726404) (lf 1080983764853407834) (lf 106663500726404) (lf 106663500726404)) (node (lf 106115624272032) (lf 104465953177622) (lf 106115624272032) (lf 106115624272032)) (lf 3211569) (lf 126455917625396)) (node (node (lf 954862087519248530) (lf 137999849668634) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 48384216432660) (lf 972881979022819390) (lf 48384216432660) (lf 48384216432660)) (lf 136347495350296) (lf 1026940568519524406)) (node (node (lf 15369281699) (lf 16442523718) (lf 15369281699) (lf 15369281699)) (lf 16510673122) (lf 85766739247132) (lf 1080966173606936634)) (node (node (lf 12953460909) (lf 74773099495432) (lf 12953460909) (lf 12953460909)) (lf 1859795) (lf 9150503889449974857772) (lf 1117024657037197384))) (node (node (node (lf 188423) (lf 1117019159479009382) (lf 188423) (lf 188423)) (node (lf 117111747289221) (lf 118754235842586) (lf 117111747289221) (lf 117111747289221)) (lf 12080021515) (lf 1116991672091082804)) (node (node (lf 396334361072533512) (lf 137999716040740) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 53332287234073) (lf 118754235842634) (lf 53332287234073) (lf 53332287234073)) (lf 131948912115736) (lf 126452293746742)) (node (node (lf 15436406946) (lf 6493884492663606050824) (lf 15436406946) (lf 15436406946)) (lf 13282196226605860044900) (lf 85770363273244) (lf 12885770304)) (node (node (lf 3557179428) (lf 666609715362562060) (lf 3557179428) (lf 3557179428)) (lf 16645021926) (lf 9150566939844758159404) (lf 131955623329876))) (node (node (node (lf 112160656171140) (lf 1130500272620437512) (lf 112160656171140) (lf 112160656171140)) (node (lf 57730333745221) (lf 972878685588357156) (lf 57730333745221) (lf 57730333745221)) (lf 954848888546885656) (lf 1035933474257109046)) (node (node (lf 87971467526284) (lf 16845094954) (lf 87971467526284) (lf 87971467526284)) (lf 1576329145188302878) (lf 15435874328) (lf 1008908577555415098)) (node (node (lf 58827831894059) (lf 101164196773896) (lf 58827831894059) (lf 58827831894059)) (lf 1080994217999302828) (lf 9150593952646429409308) (lf 1116998268758081600)) (node (node (lf 136902151184565) (lf 7969786150348663422988) (lf 136902151184565) (lf 136902151184565)) (lf 69826438225983) (lf 981883680853508148) (lf 125358956118106))) (node (node (node (lf 5570256915) (lf 134699570216972) (lf 5570256915) (lf 5570256915)) (node (lf 1974497) (lf 972885284000301124) (lf 1974497) (lf 1974497)) (lf 94566456066072) (lf 981901273039798326)) (node (node (lf 123708011454621) (lf 16443179082) (lf 123708011454621) (lf 123708011454621)) (lf 1876069) (lf 126452293746712) (lf 8855419042361449857082)) (node (node (lf 3288719403) (lf 101164197134344) (lf 3288719403) (lf 3288719403)) (lf 974899) (lf 1116987273641377836) (lf 16643981384)) (node (node (lf 69823216705591) (lf 882806691967041556) (lf 69823216705591) (lf 69823216705591)) (lf 3260687) (lf 98963160629300) (lf 15435907174)))) (node (node (node (node (lf 2483134469) (lf 8486529217773582450784) (lf 2483134469) (lf 2483134469)) (node (lf 14161584323) (lf 104458302767126) (lf 14161584323) (lf 14161584323)) (lf 3293511) (lf 12080627764)) (node (node (lf 10256524826167014998022) (lf 138001460477978) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098997070630109380) (lf 972881979022852158) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 12482723864) (lf 119855223881782)) (node (node (lf 15369347237) (lf 16845176906) (lf 15369347237) (lf 15369347237)) (lf 16510673062) (lf 1116978477548355612) (lf 1116998268757803072)) (node (node (lf 1466419) (lf 972852293282758664) (lf 1466419) (lf 1466419)) (lf 2040053) (lf 954857686116761644) (lf 119860458373196))) (node (node (node (lf 9740205138888510980100) (lf 1117024657037197418) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 954875284410613892) (lf 972878685319921696) (lf 954875284410613892) (lf 954875284410613892)) (lf 102261695397899) (lf 1008908577555300406)) (node (node (lf 85232590957989897477251082) (lf 134701315047462) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 136904298930389) (lf 1026932871938015256) (lf 136347898544182)) (node (node (lf 12416589991) (lf 828743704423596040) (lf 12416589991) (lf 12416589991)) (lf 61030076604459) (lf 8412670146501176623132) (lf 981890280339488832)) (node (node (lf 101716973740197) (lf 666609717644263436) (lf 101716973740197) (lf 101716973740197)) (lf 8121024600) (lf 8486529189186280128556) (lf 8855419056655101018196))) (node (node (node (lf 9961448981879765155846) (lf 1103489669972656136) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 58829979623499) (lf 855775195645329446) (lf 58829979623499) (lf 58829979623499)) (lf 1080949679992307736) (lf 589878)) (node (node (lf 2080595991) (lf 134702523875376) (lf 2080595991) (lf 2080595991)) (lf 6510280736) (lf 1032216) (lf 9150503897146556252218)) (node (node (lf 1417261) (lf 720650711867850760) (lf 1417261) (lf 1417261)) (lf 69826438324327) (lf 1116978477548781596) (lf 1116998269160849472)) (node (node (lf 34638576115739) (lf 101165002047508) (lf 34638576115739) (lf 34638576115739)) (lf 69826371108926) (lf 1116991671687888948) (lf 14630764634))) (node (node (node (lf 29139004497941) (lf 134702523645972) (lf 29139004497941) (lf 29139004497941)) (node (lf 6107603027) (lf 12348801094) (lf 6107603027) (lf 6107603027)) (lf 1008905279020367896) (lf 116555346772022)) (node (node (lf 123158188531868) (lf 16443179112) (lf 123158188531868) (lf 123158188531868)) (lf 55531914428452) (lf 131949851967512) (lf 1026922976736215098)) (node (node (lf 3154468903) (lf 101164197412872) (lf 3154468903) (lf 3154468903)) (lf 64877763379250) (lf 9150422824656682041388) (lf 1035953265466703944)) (node (node (lf 1564858) (lf 855765297758978068) (lf 1564858) (lf 1564858)) (lf 3277079) (lf 8486421107193269551156) (lf 16643981418))))) (node (node (node (node (node (lf 548883) (lf 8486511200076538052698) (lf 548883) (lf 548883)) (node (lf 35738289045536) (lf 972865486348091414) (lf 35738289045536) (lf 35738289045536)) (lf 3260711) (lf 8486457135990288580660)) (node (node (lf 117108525670547) (lf 16844668950) (lf 117108525670547) (lf 117108525670547)) (node (lf 14698569875) (lf 118759604682840) (lf 14698569875) (lf 14698569875)) (lf 98964502642712) (lf 15301640246)) (node (node (lf 11208532131) (lf 138001460822078) (lf 11208532131) (lf 11208532131)) (lf 9003074083391570215076) (lf 8412526031313100505116) (lf 8855473085556978401338)) (node (node (lf 7449600047) (lf 855758702299824136) (lf 7449600047) (lf 7449600047)) (lf 2056439) (lf 1008900880974020652) (lf 126450951569480))) (node (node (node (lf 10000375941) (lf 1080989262411546724) (lf 10000375941) (lf 10000375941)) (node (lf 55530505183301) (lf 855771894291628058) (lf 55530505183301) (lf 55530505183301)) (lf 3342697) (lf 1008905279691817012)) (node (node (lf 18143619768329) (lf 16845226010) (lf 18143619768329) (lf 18143619768329)) (node (lf 53332287332425) (lf 104460987465790) (lf 53332287332425) (lf 53332287332425)) (lf 1026926274868150296) (lf 125351439925302)) (node (node (lf 125906229436549) (lf 16442572904) (lf 125906229436549) (lf 125906229436549)) (lf 66528037642343) (lf 105563585773596) (lf 116561118134336)) (node (node (lf 12550840499) (lf 6051198665889813790732) (lf 12550840499) (lf 12550840499)) (lf 8523817079) (lf 131952938975276) (lf 9150611993433217990732))) (node (node (node (lf 614411) (lf 137997836304392) (lf 614411) (lf 614411)) (node (lf 12027736542807803314182) (lf 855771897110446112) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16643981323) (lf 1116994970222805046)) (node (node (lf 15944730714125) (lf 137999850258470) (lf 15944730714125) (lf 15944730714125)) (lf 16644833497) (lf 1035944469373550616) (lf 8265006138411358617658)) (node (node (lf 12416491657) (lf 720650709317632008) (lf 12416491657) (lf 12416491657)) (lf 58830449360938) (lf 954848891365916700) (lf 9150611986836148224064)) (node (node (lf 1098977826827436180) (lf 855760899175301132) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 2056411) (lf 9150620983040286703660) (lf 1035944470984310868))) (node (node (node (lf 3288604689) (lf 1130522262853320712) (lf 3288604689) (lf 3288604689)) (node (lf 5167939596) (lf 972881979022753834) (lf 5167939596) (lf 5167939596)) (lf 94562832187416) (lf 131948912115766)) (node (node (lf 1318945) (lf 138000521216048) (lf 1318945) (lf 1318945)) (lf 7181475939) (lf 1035953265466703896) (lf 954865384040333370)) (node (node (lf 24741830492172) (lf 6493992579054663139336) (lf 24741830492172) (lf 24741830492172)) (lf 7584202856) (lf 9150395803058917769260) (lf 1117009263874179144)) (node (node (lf 137451705688242) (lf 81368558288916) (lf 137451705688242) (lf 137451705688242)) (lf 3211529) (lf 105565196386356) (lf 136354475212896)))) (node (node (node (node (lf 1335443) (lf 1035947768177016922) (lf 1335443) (lf 1335443)) (node (lf 106115691323553) (lf 101166210138134) (lf 106115691323553) (lf 106115691323553)) (lf 3195179) (lf 954862085505450036)) (node (node (lf 117110136348821) (lf 16845226006) (lf 117110136348821) (lf 117110136348821)) (node (lf 48384216547396) (lf 7969876249829001691198) (lf 48384216547396) (lf 48384216547396)) (lf 442392) (lf 16643981366)) (node (node (lf 1351717) (lf 16844931142) (lf 1351717) (lf 1351717)) (lf 61029942616103) (lf 810733703289798684) (lf 1116994970223198266)) (node (node (lf 62126769446929) (lf 7969876220142187741192) (lf 62126769446929) (lf 62126769446929)) (lf 2056419) (lf 1116987273641525292) (lf 131948912394312))) (node (node (node (lf 13221666949) (lf 1080989263351119972) (lf 13221666949) (lf 13221666949)) (node (lf 125907840311491) (lf 118759604551706) (lf 125907840311491) (lf 125907840311491)) (lf 3187075) (lf 1116991671688314932)) (node (node (lf 48930482233365) (lf 138001058660388) (lf 48930482233365) (lf 48930482233365)) (node (lf 48933972287513) (lf 6979928134) (lf 48933972287513) (lf 48933972287513)) (lf 125351037042712) (lf 126450951569462)) (node (node (lf 10847144907794593103878) (lf 5903588682303826657288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 62129454227529) (lf 10469572636) (lf 123158187999296)) (node (node (lf 12550824083) (lf 828743704692031500) (lf 12550824083) (lf 12550824083)) (lf 8523800631) (lf 8486484153190006341676) (lf 125358553464916))) (node (node (node (lf 95118293049477) (lf 1103473177297993736) (lf 95118293049477) (lf 95118293049477)) (node (lf 57730333745223) (lf 87967910117408) (lf 57730333745223) (lf 57730333745223)) (lf 85765531074584) (lf 981890277923356726)) (node (node (lf 10738704532) (lf 16442245162) (lf 10738704532) (lf 10738704532)) (lf 51683154083914) (lf 14630469656) (lf 9150449853951027707962)) (node (node (lf 101166882259080) (lf 74773099102216) (lf 101166882259080) (lf 101166882259080)) (lf 15906676941) (lf 10470015004) (lf 9150620994035402981440)) (node (node (lf 531458844581576726) (lf 7969732107153134878732) (lf 531458844581576726) (lf 531458844581576726)) (lf 16779215084) (lf 9150666019036560490540) (lf 9150666041026793046100))) (node (node (node (lf 5570207763) (lf 137997836992520) (lf 5570207763) (lf 5570207763)) (node (lf 129756131000460) (lf 972881985465417790) (lf 129756131000460) (lf 129756131000460)) (lf 1026915279751708696) (lf 13690830902)) (node (node (lf 53330676293661) (lf 134703329247300) (lf 53330676293661) (lf 53330676293661)) (lf 15369789603) (lf 125352782102552) (lf 8412697184591615311930)) (node (node (lf 129754184655012) (lf 747672312316477448) (lf 129754184655012) (lf 129754184655012)) (lf 16175177905) (lf 11543167020) (lf 15435874376)) (node (node (lf 35738356244535) (lf 7969714097152671875092) (lf 35738356244535) (lf 35738356244535)) (lf 3162383) (lf 12080185396) (lf 131956697071716)))) (node (node (node (node (lf 872488965) (lf 1117012562409242714) (lf 872488965) (lf 872488965)) (node (lf 106115624206496) (lf 118759604551702) (lf 106115624206496) (lf 106115624206496)) (lf 3350935) (lf 12080463924)) (node (node (lf 954862087049461892) (lf 16844668954) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 119311307530389) (lf 104459913445438) (lf 119311307530389) (lf 119311307530389)) (lf 8456159256) (lf 1035947767908483126)) (node (node (lf 125906229436579) (lf 16442572870) (lf 125906229436579) (lf 125906229436579)) (lf 135255434215590) (lf 954848888547098652) (lf 1116994970625966138)) (node (node (lf 16174686381) (lf 74773770584072) (lf 16174686381) (lf 16174686381)) (lf 1859763) (lf 116559775957036) (lf 131949851967560))) (node (node (node (lf 319495) (lf 9150666050922397696102) (lf 319495) (lf 319495)) (node (lf 125907840311429) (lf 828753601639006240) (lf 125907840311429) (lf 125907840311429)) (lf 136347495350279) (lf 102259413696566)) (node (node (lf 50031738724379) (lf 137999849701414) (lf 50031738724379) (lf 50031738724379)) (node (lf 66526963769369) (lf 118754235891800) (lf 66526963769369) (lf 66526963769369)) (lf 136347495497752) (lf 136347495776310)) (node (node (lf 11879637157) (lf 666607513118081032) (lf 11879637157) (lf 11879637157)) (lf 13282160193960349040712) (lf 7822338307344378200092) (lf 131954281152576)) (node (node (lf 3557179412) (lf 666609715630997516) (lf 3557179412) (lf 3557179412)) (lf 2039929) (lf 8486511174787770613804) (lf 136353669906516))) (node (node (node (lf 112161729912964) (lf 134702523547656) (lf 112161729912964) (lf 112161729912964)) (node (lf 48933166948361) (lf 972878685722574886) (lf 48933166948361) (lf 48933166948361)) (lf 10469212184) (lf 105560230330422)) (node (node (lf 2214846491) (lf 16442523690) (lf 2214846491) (lf 2214846491)) (lf 1843297) (lf 868376) (lf 1116994970222919738)) (node (node (lf 90067113590792198824411146) (lf 74773770223624) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 62129856929895) (lf 1008892086894460956) (lf 105561572851776)) (node (node (lf 16711622837) (lf 972878683977744396) (lf 16711622837) (lf 16711622837)) (lf 69826908110942) (lf 1008905279020384308) (lf 126458467762266))) (node (node (node (lf 12013707411) (lf 137998105133068) (lf 12013707411) (lf 12013707411)) (node (lf 16175079629) (lf 107764488323140) (lf 16175079629) (lf 16175079629)) (lf 98960878764056) (lf 1008922871206674486)) (node (node (lf 12886220956) (lf 16845832266) (lf 12886220956) (lf 12886220956)) (lf 57731139018789) (lf 131948912394264) (lf 9150566947541339553850)) (node (node (lf 3288719399) (lf 101164197167112) (lf 3288719399) (lf 3288719399)) (lf 811091) (lf 94566456148012) (lf 1032264)) (node (node (lf 12886466746) (lf 101165002440724) (lf 12886466746) (lf 12886466746)) (lf 3293455) (lf 1080962874132201524) (lf 131956831289446)))) (node (node (node (node (lf 9463472261) (lf 1035953265735155812) (lf 9463472261) (lf 9463472261)) (node (lf 15235326147) (lf 972881979022753814) (lf 15235326147) (lf 15235326147)) (lf 3195211) (lf 8265123228703135580212)) (node (node (lf 10256632915856606773254) (lf 138001863180314) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1098997070630109332) (lf 972881979425620030) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 102261695397912) (lf 1035951066443415606)) (node (node (lf 12148056197) (lf 16845226058) (lf 12148056197) (lf 12148056197)) (lf 135255434215590) (lf 85770363125788) (lf 105561572573248)) (node (node (lf 3691421747) (lf 74773770780680) (lf 3691421747) (lf 3691421747)) (lf 2007269) (lf 9150539918246993887276) (lf 125358016593996))) (node (node (node (lf 1122436) (lf 136347898544234) (lf 1122436) (lf 1122436)) (node (lf 1026932878448541828) (lf 101165807943712) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1026932871938015243) (lf 1026922976333217846)) (node (node (lf 85232590957989897410068490) (lf 137999849963558) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 136354476007636) (lf 1035940071326973976) (lf 864793387868880954)) (node (node (lf 11879637129) (lf 7010429355525432049672) (lf 11879637129) (lf 11879637129)) (lf 58830516477995) (lf 8486457122796149047324) (lf 8412724209487914467392)) (node (node (lf 99517816152213) (lf 666609718046916620) (lf 99517816152213) (lf 99517816152213)) (lf 136905708437720) (lf 1026915280154820652) (lf 9150593983432754987092))) (node (node (node (lf 1140957193) (lf 1130511267736879112) (lf 1140957193) (lf 1140957193)) (node (lf 12175328519691862294538) (lf 972874282441244714) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1116978477548142616) (lf 119852807815222)) (node (node (lf 4228112411) (lf 138001058758704) (lf 4228112411) (lf 4228112411)) (lf 15101272225) (lf 1026940568519524376) (lf 116560715481146)) (node (node (lf 26941055131685) (lf 7969714090555602108424) (lf 26941055131685) (lf 26941055131685)) (lf 69826438291503) (lf 9150666010240467468316) (lf 1117004865827602504)) (node (node (lf 34638576050203) (lf 855765297221779476) (lf 34638576050203) (lf 34638576050203)) (lf 3187075) (lf 98964502659124) (lf 125359358771296))) (node (node (node (lf 46731190542357) (lf 138001058529300) (lf 46731190542357) (lf 46731190542357)) (node (lf 14698586323) (lf 12348883014) (lf 14698586323) (lf 14698586323)) (lf 1026919677798285336) (lf 1117009263874179126)) (node (node (lf 2617548835) (lf 16443179118) (lf 2617548835) (lf 2617548835)) (lf 125909316706469) (lf 136347898544152) (lf 8855464078357723643962)) (node (node (lf 4228243499) (lf 101164197462024) (lf 4228243499) (lf 4228243499)) (lf 2023669) (lf 105564659515436) (lf 125351439925320)) (node (node (lf 1581121) (lf 7969849205141493235732) (lf 1581121) (lf 1581121)) (lf 3195163) (lf 9150503893848021368884) (lf 136355548954736))))))
set_option maxRecDepth 524288 in
private def p15586 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4021803302ea01cc0bc805d07e210c420f840f07fe040c0ef80bf017a001c002806d0182055c0ae816102be0f241e3810303be1be4021833f04be0f540298883005a22d20acc8cd00ea010c019817500e605e402e83f50852108c1f8843107fe040c0ac417595ce05d2106c317102505d603988e101be2324021803300e605d402e83f108620ffc081820d017e01c44444361878e206c40a835d1021083e470810511d501ce03980df07be083c03a4073879207f4039810305ab234448c8901122604161e383c903be0f5437c4073879207f4021803300e6041402e83f10862107c19f40738206010c019810500ba0fc4218841f00e623340adc1eb02b6240a039c043006601741f8843107fe040c1e383c900e60b5219fc1030086249446a891b02b7086c0ad42d587ea10a4211810305aa236a03ac0df01c22412039c36103be1bcc37c80bf067e0f4c03a807306f90fde1f488c687bf0f2406b81fd115106061e483df0e0d040e0c08925071e0e1c1e4891b0206018c03288ad11ce083c48288d5067a077c489831512460c343824187918224941c783870792244c18f83130e09040e0c0891b02062b9c482410383022494021803301be061c02e83f10862103c08188d486770cec1be43e9862224a20f5cae712110606165891f11a60604070804300660fa402e806300ca22ac472820f1206077c1ea890f079207ac48e830d0e150fa616588d307920fa41b0c3f7084a10ac48f818103be0f54487891f081a0d8c1b0830d123910361e48711071e0e1c38a8357062a1c2a1f0c06507c10fa60fe89028207077c1e4833d0205041608288cd030224220acc42f078e0f241f486f9017e01c40ac43e987d2077c46a82d587aa0b52081c1030e21006e00d88a1114d097e43b887b0596056e19e825e820b05fc206410382b60f44166810502060df21f0c25300660f820bcc17502f2233221ec3c7119a234c1ea82cb102510ee571812e88130f1c1e4840903de07cc37c442d878e0f24327873d03ea1b120bac17f02ea2382208c33d123510360c388da88130f1c1e4869d03e218ea1f4c8a703be236a10bc1df00ba2ba405c420d9192077c470420b8d6207d441c41eb871e0e1c18a419183e2080a0acc88d07aa223a0a8c0a1036d04b60d081b680372b9c1e4889d003607fc10682171599006e00d8ae7113a082c096889902f20f2c0a88213112e10bc1f4816f112a051c080884702b2019420681eb032105461e4815087d322741e5820b02de04e444d420b87920fa42bd4151841a1b32096c01b025a0f240fb820b113504b60968151041a06541f4c5cd03ea15ca106c20d03de07d43ab420d8d7207c432b415182a206244838203071e0e040a183cb0606083409e83870b021d140cb875306420c5c3a5420d832a07640cd85c90b7e0cb42e54151825a05440ca85cd041a15ca0a8c12d02a2195c3ab820d83ea23b20a8c12d11da07c40f786b8825b0f24566857b032e0654366812d041a0f243868acd07020e3c1c383cb027a050c18186430dfa07cc4838321062e1c1200dc3e902a2006c096c89b041e22441e48149025a127a1f4c15100362b341c08393071e0f2c1e4889d1136050c44983030dfa04442f18ad107d110160f9820287d31b3410bc1f30c85083632181f311d905460a8889a83f303d410b41518036054444e889902f20f2400d843d0876225c0af889302722254452810102b6104421684050eb60c3c45341518792225c44d820d15f2127c448812d910a029c423401b83f2225c0ae81510c621ae40f88af711362be409c8143108e22544528899006601940968161081221c4212802907d2015c135889f04b2006c01e4af79126226c1c0838f07960c0c32b86a702222bda318c1f503de1d5c318889b027222540e588848c630e041c9838f0796224c568863102220c0c41541f983c6068c0d081f895f305240a3889902be224a0fcc89d079207e444d8af783a6176a57ac1a303ea078a450c897067a2282579c27d06f92bc60d081b491d310b4202441d85be03ea20dc3130fe90086010803e882722fc189890e8327104c0c94403803e00fa1f9c0f504310f8e01b875a87bf0f2438583590e09000e201840907be0f8c1f2841d00050fbe1f9805c87c301741f783f307be0f841f2841b0007000c01e475b820204ba20ac1530e0d0fb618788e8809b01340c883ed086210521fdc42d07f51d363ad875306ba1d32001c003048d10be0218045112d0fe621783f895df06240b74aed88620ffa20cc42f08312bae05d805d15d30ffc21883f0841f0f2410781f8880f01741f983e107f602721fec3fd0852101a573c3c903f92b96173834095c7102402e83e307ed08361e4820d03ed04b6080812c88270174209842f07dd2b861d683d8944b04845684a23874e0ee2508ca2514220c3c5114adf873a07641e04add873a0f02084c10900292b6e1d783da95b303bc10243bf873a0efa0f4c3c903d12b5e1c78383079d2b561d781f303992b4e005801104792b461d181d303852b3e0c9840303d710bc209410b879207aa084c10902160e6a1e2c39d07892b361e4871090c7218c165886895970e8c09083089593049c08b8014958f0eac15b83ba958b0d4c1e74ac387560eea560c2810506005255fc3bb06ea06d255ec18d06d92aee0d181ef03c1) (ReplayFast.packedGroup 6 0x1ce0398a29018e2732039c0c90186272202ec0ff00e50026004893b1256031449c4009801224bc063895280130324061892c80030024000805c8e970d441e7473d81020a5238ac3ad06b60f5a388c97901522522302c0a11291141e28380a7015a2772283c9e90146280a12fc1f315b505de1a8812504be070a039c1770171000e001807281c703fc0c28072813f038c04f44c587561a3223fc47f098a1164040853c898b01f404184c488ff11fc283807f0c091c361e483ce8e0b08a437ec2e705f11be6167837706810a2e1bb828b05f9009e06880cf004e015a37bc2eb05451bce19286ef85ca0be2366c1ab0112071a167c2d3059d1b160f982048d7300ac02d416d823205b2357c11903911a7615983ba87630ec4174837c8caf068c327c1f50859190e1d98adc8c630d241e745e3810206da2e6c3ab077117260cf85bf80fa06da2c0c19f036d15ee17382fa8a230aac2884579802e086a24fc11902e110f624f843d13d6031c4e5449f893e289a290c3a3079d144613e8290893f279406489c6887b030c06289b0887700ac02b443186ba2b82216c15303c1008e011803e88570cc4196878888530c9c19583230f01109e17382fc884b06341014423937202ac4d04407806a101a20fc04b04cd10660f681dc82d705ac02b441780a20352209c2e505f510460ec83c4813304640e140958132002c04a440f86b20f62122c395054508ee11d800d048910361c783ce88130efc1c482cc87ff067c0da425f872e097a1fbc1a702150fd613f820a83cb07c40f243f180a2034a1f6c19b06e10fa609081c887cb067c0f981ce868b0d641a243e181ea08521efc2ef00290f561d383ba87a7066c10c43d186e60eea1e1c0f305b90f06046820a87030bbc176801486df09fc0c34361811e071a1a3c12103850cfe0238045048d0cee0ca8212848f0b9c1a340558056015210dc21b04a60176123805d0079007e00f8054863f0d4c137430986fe0f3a10bc3a1079d05fe022817f042d0c1e026823c81bb05ac06e430586de0f3a0efc34b079d010e0ef80df008501de049809900ee070a181c1a303c50c061ce83ce85ab05dc1878365159e01ca06ec26d00ad01c606e80710139087656b82a280c309ac02b404d843e08741cd401d80c200740b28041009902e601b843a8073011c1f040038072000a03ac0d900e900f6019803c807700cc01d4043808602e205dc0430175091e01c8246826300dc098409f806a027a04ec03501390b4620b8426859b0e7c18141c78746071a14fc3a1053d0a8e1cf830085430e7c184429d873e0c1212fc39f060d083e1d082a2841b0e8414e420b87420a820e2c3a3038907261d181c883870e8c0e141e7873a0f0a0eec3c903cd061e1e382d083030ecc1df4005800a21ba0bcc00510d105d6002886682b7001442f4159800a21220abc005108904be0028846820b001442d40bd869e0f3a04dc26d079d01d603580a10135006e0028858800f0014003801b108e050444d401b800e001400d8007079602f40828075028204ec0b788f703be0f1c1e488df11f60b2c2bc815f115d01d608281df017a001c002812f00ea04e442c4075800a21541e383cb079221340b78074825f00144314105800e00144298141119502f6003813f000a04f442c401b90b605044764007800e006c44e88a3114e0f5444d88a7113200144238381071e0f2c0a3810311260dc44528303113e0d9417b882e800f006c00380bd1205040e012803e817b241416581eb11c20e3c1c383cb06e20c5c483836506c1001e00d8007123e246c1ea891f11ca22fc1c78387079604ba003c1030036001c05e810511820e3c1c383cb06e20c5c4918365061e1d340c081f1107104161c7838707960412003c0071249040e00d838f070e0f2c08188bf11ca247c48d83d5025f0dc418b891d06ca0c3c41c41038036084c1c783870796040c09788c1020b0dc418b8104825f040c05e838f070e0f2c1b88317020a248c1b2830f04160602082c3c705960f541b0881906ae204a081c00507020f1c1c78387079621bc4638925028e0b2c1b88317060624a408181cb111d040e34b869b06421a5205ec8eb11ce0b2c1ea88eb11720f1c1c7838707da083203ac15f0af101ce01b812e8037001400d80bd10b5006e1c3838f063e01cc00d83c903be01d445f888b123e104c0e5864080eb01cc03a801a817f14440f9852080e7006c46688d3116e221c0e588db078e0e3c1c383c911a20c7c03986410d2e1ad435781dd059a0f4419d40bd829223b203ac1df079201d419e871107aa061a03ac387071e0c7c48c892505960f1c1e481df020a0fdc37840078596001a002c005003501ce46d8313116d017620c83e4800b2b9c002806502060174039820f11cd01ce02e8103078e0e3c1c3807303d6240c480833d120e0c54186880e80e7040c02e83c70792077c3798073020a1042039c10300e60f241e38381071e0e1c1e58137027a0c0c494831507821bbc37883230ded01ce02e810300e607ac481833d117607ac1e3838f070e0c7c4808313101d01ce1e483c7020601740ef86f90de60e3c1c3831f0de20d7446383e912310176081838f070e236c46a82d511b20c54186843c800f1024216400595ce040c16a815900ea010c019817500e605e402e83f10862107c081815b02b2)) (q (ReplayFast.packedGroup 6 0xa3233bc8970ced298e179891c920f08b410542b7856e11a22b9cac30ae505fe0bf8600911f0aa42cb46f9822206ec0da807b06f22aa41054577919215dc44786f89127044c08f80148df323242bb86f907a915de48388c8886710cc56188930aed241e48382a9077a0cc4470cac30cd5232647088c9059e16a2464c8c907ee042c0ce8399059e298c4e482cf0c5e177417383af030e2bcc3114a63833a272431a492d859e186a481c3ff0cfd23862208895859e1fc2449c1111126225455f43698af60da40af89ca91930b3c3db48a99586175a453cabf02221fb6561856e851b109c14681ba8cdf186c34788970b5117ee30085fb0222165a2fdc3ff0ce5169e1aa83ce8b270ebc3f442cf8b260b3c2d2c4410fbd164e16785a3059e0fdc309811107fe1a121eec2a5077d0b3e22083dd0fda11041ee80470fe6298c46487d507920b3c1eb83590f3e22d43f743dd8bf6229c02383dd11c216921eec3c911520f7416785a7116a164c44b866e8b4f169c44b868c9153168444b8682914f17ec49685aa8c43044419f45fb914e0f2455683f7008e240c55888b50c2e17ec45488630c4117ee16785fa956328a41eb861706b21862556c3f70c3924b6088892c916f03cc36243dd85a60d6445b83dc955702040dd4aa984460bf2541c2d30fb1298e1d7868694530ebc2e94a2785a6133a4f5c2d30e5927a6073820493cb0cbc45249cd865e1bf24e5c2e70685272608881b48beb0c94209458b8cca162c44b85f4938f08a420349b1810216024c8c9910ec1264e4c9876a93430ad43b3499d855e17c2001c1ed0005265e090829c93270abc2684991856a130a4c7c08b024e071a4c6c3590bbd254e04082909273067c0db84a501021c9a497c9130056034a496c3ff0d2124a61ac8876924b0e3456e4923831a0da21a0c25d0681247e03d80ce923b04cc18d491b8692032248cc3490541241e340890715850f461e8828e9227015c069490f82460a823bcc779113d24261d583a90cf51de615582af0ef1241e15b84cc8c53241c2fc8629054e1832483c90702fe0acc2f649078be20ab4301489f89c612dc15384ca887f227c21f88f70f6d227e3d6889f0fcd110646d8440920b24141dd48e791ce0eea482c3ab0ba5240e30e82d30c21240615b847a91f70ccc2f948f7856e0acc25648eb89a20ae43b541af835a06bc00a48e787561a12318c39f0c610b3e12e82ce87d309741f448e582722b72220c37304f10f6e15a83c284c70974131437386921102167c2d3059e0dcc45b83da8def0d3c11986f691c304441ff868a91bf0acc56148db873e0d3c38648d985d60a72406c16503751a6634c832d06661dfa34cc82706621e3a2d8c5b1101a225c34c48d58466234e1a782a291a3225c35b46a1912e1a82466c34d0e19232e159877091930b4c3ea41b9822206e2463c2d30fcd23061a5870c917f0a941dd48b783da07a20dcc1b9116e0bf245dc2ef022a0b3218cc319077522e609982f3021922de111807b041519f6016820a8b3b167408883ff0cf922d61a58300915f0b9c4268570915b00c412048ab87520eea454c35d075a0f5a453c1fb03d12296088857a890f01fc24348a386fe0e0c18a48a1871a0e5c18a43df85420b3411b83de8427066c109489f855a1daa44ec1110895226e56185d89133067c56a489782220ffa44ac28d084d224e08881ba86830ba41ae83409123065c446437b81060a4e0db837b05250a1e1438186911f0aa41ea488d823a05ba445c1f307b5138607780eb09c122261d0870c910f03b416e4445888a14a2442c32d065e1e421e0c2350781220e03d81b690f7065c0b94877875e21c60f983d8812f0044006809688830f2422047c981de032a3e1c7c30f9121be16083c490d30ecc18a4867828e05240b947c386b61f0a3e2c35906ba1f12429c0830102118221ac2ab086920761ac835d0c591be615987608bbf0d5c3e344a786b62b82226c32b1039112e04181ba889308a4213444581da129a221c32f0e0911061cf83ce887f0a9c1548774886b0a9c256429185220dec0db44339586177a0bfc2a90556121206fc0df02fd10ae1918852863b089c379410182020c721f4c3590df10d16191842a867f0c84209416783a60fa203ac03500e9011e0c383990215010621a8167008e01041324167808e01140b38349069e110422183450889059e0b3843f0696112c2248047008a0d14226416782ce0cfc1a9886682cf0114020811102cd0cfe19f843290cf0cfc220486387662b7a42fc3970635000e0d381dc80030004001485b95062a2c19e8a62904708ac213445588aa114c156845e8f270cbc194833310451e3642d878d06ae1e4a42dc35b06b21e1a3c5c2eb06291e0e190832f065a1e2a214c78308521df242cc2f30029215608581fc820f041c09a485387520ee2426c19f06f9101e13e828e813b0364033840680d701ac04e4849831a0822423c259121521161c5829e848b08cc122820a90370d2437b481982a62aea409c35b03e62b823c4c0a713d91e06127825513190c7618e8aa904b62aaa18ec25706391d6e080891104ae242a080c24d04a6094455640b9820202e21f1c17d07c51d5e4cb824913211d4e1a683ce8e9b264c4c7824b133902f61cf80bc863b0964558431986ea06da064c2eb0599031e18e83890631) (ReplayFast.packedGroup 6 0x65c08c814e831b00bc569809281bf047406440cd831a081a034c9f912f2028c50b404d85a62b6a021c02b005e0332019c39f069200cc09083e68067013413b804d046e0d2445d803304660ed415183950912082a019c04d046e0d2445d803305460bb40218349009a00cc20682c907da09bc201843f00d1027e080874c80d3076c0fb8a75150e29bc4bc8a8504b217ec3024033809a0fb411b8349117600cc17582ff0439010e143801480670d24166810f081a0aa4206834911760b34026823707da08bc00a80690592030404f830b03b607dc5178a6114de010c20088e907c6295c09b813b14d225e4019806501bd027e026822f081a0d2445d823707da005403482c901820d2445d81db03ee28bc5308a1714de010c20083fb013e072c09a8a56855318a42ed8af10551181647088028b570e2c1c68078846f0d2411b890e87db0d241f6440d809a0e7c460404d86920e7c026811d07cf103416643b585da08c4151404d869201341b84115869208e4487404d809a0d241da881b01920bac1188239022a04dc1f3831b071616aa244c08700290f9e1da881b0876013414d82c705be03321dac3b5028a050c00d8630876b066c026834905420b3411c82ef043b04d40ed803f029501361a4804d04390c1e57683e6847b03d406a41b183e21222026c04d02470d241b8404d95a60dcc1cf8307024604540a28137028608f40d8801b009a031c1da430783360d241cf80c9059a0e3c1cb838905de0c1c09a802503b6052a2fcc2390bf1049e33b875c810b049c04241e582a60792283c50712b2181449e471b82be080a370c34905991b565308a6902c2275a313c62714be27540b18a528c4f189c0af816513a5189e4e7816114a1161e3ed85870ff90aa615486d5055a1b82154c2a90c4d1b4636889ef1282029c4f046d18d8225340568a068d830284051895e8d43231c3ed46238c4617421f2c3af07c919de38b81ef0d7917c60f882048b3316644ff4085959206ac0424385870a17c2042c085038917ee2fd866f83e21b4a325c1f1034210b2317c8f711d5189e15986d08c4720fc0a987168c3f0b341cb82ed05de071c304c085002906ae0d481ab002917e611885f880c300ac03045fb93d61c6a2fcc08f0b7117c636781f50cb1176e3bc889f13421efa2dcc6cd038e06a400a45b58e1e0d7438445b1811e07222d6cac10b570054043829e8b4b07c40f986388b4707c436f45998b32287a100ca6f14d2080451e459d83e20782251c1ef0945166605189848b2f289c2684435886a26422bbc6c103ea192a1c2c1f303e2191a136c3a70aed06be0d7817f01ea042c068838504da1c322c6c5b50f650a363db84db055e1dd20d7c17f04ee0a342c685ab074e06bc1dc458d835a0a341fb858c86d30ab41b4458d8b1a1dc415c84d68b1b163419882b9114a11ea2c6c65d112e17ba1eec597055a16121b4c2b909850a361fb828d0b5a0da42e885830b9e24a42ba43698b5a16c42cc88970d760da4334428d835a0a941e48301051a0f741c585a2851b0a340d685b90b2d0a361e48301035a0a942d283f7035a16342da858d051a17bc157847a8b1b16742c687608b6b16d426b45b988d20abc2c245b5855e1dc22c6c7b506d21ee213ec3d515861a420d6c1ad02fe09f42c685a781ea009a2ccc7990ba22794420458d879205fc1d083cf01ea09b406841ad8b1a229c0d6458d835a0fdc48241af86620cb42c641ad87ee09f41d085b9035e23040858399071a06b414f820d011a088c1df812903b629542cc8a81030e169c2e581110c5d169e12e86230fda16d20d7c3c904fa0e842dc81af0b4d175e03d81ba835f042c1cc820d078208b40d745a58b4a042a2dcc27d02fe0af41fb866e8b6318cc2b385f906d218d22d6c5cb11a218ba2d2c3990b4709a410645998b2a04442ff458b864a20da2c3c25d0f41131607a83d383a60f4a203c89303850ade26283ba84fb042c15b81a70b3a101c2c5827d0b61101e0d3861684fb09f42c342b7834e16642c585a50b460adc20345a58c221684088844902220ffc32f4407880e08a42c245a3938e17ba2ccc1a70bf5162e1cc818686d30cbc1ac83688b0f0a3c114858a8aef0ebc347457383aa08522b8c229064a1bf2167c32106ae0da20bfc17f059e1692219c19f08662b0a220c07b053d0b3e167844102fe1a1c56384d2859f110444a817f82fe042c0d382cf0c4e1a842dc42cf82fe042c1cc82cf125a15c4152820d044615cc3f6846d0572161a2b9c10b0ae224b40bf81a708fa0ae42f845718ae20b3c173817f021606741cc81b90b4515c608581a702fe22a449642cf8ae60b3c464817f008e15dc2cc85710b5a0eac13e88ae8aef0a3433b457391920b9c0bf810b034e06742eb86030756011c579861e859f2324473817f859e05fc2b988cb09f20ad43c84573821605fc2ed8577033a06d408885728aef176c0bf82cf0b9615dc08583990df1176e0bf810b034e0b3c2ed862e8b3b167430445db9586176a3f6c111084d10ce1528883053d0ade0ce89c882ff10cc0bf892d05ce042c0ce839903720adc3f64433925a042c0d38901120905fe0bf892d021606744e4888f0fd905fe496810b034e0b3c0bf860107aa10ca496c2cf0b5224b446482e7021606741cc81b8925b042c0d3892c90b30bc442c428d8222))) (q (q (ReplayFast.packedGroup 6 0x444205474b873a2b12385c1d3032a0464385474987462b1238fc35300a205c238dc5cd0cb91c2e3578021029d1b6615884ae8daf08b410646098116182231fc63f03891a661a5821686c3023c1b0863f87320a7a317c08f0415183e44a862701560122301c677057a21122f6c351042d178e08782fc8a8f07bc38d8aba8a5b023c107452580a20d4c0b9451f86a20c02154c2a9142d142e047820b0732071226cc479154d09161a7824489571c4c19786d689331a64414888510790c1e1d0843f124103261a780c880f30e5403c406d8572136201dc06d060e00ea241c8a912e502fe05f84ab0a4911f6169877680c7072c22e8083090500ee00c8063015a00ea23cc50b093111de1cc82810506224c1b042ab8c5e136c3ba82b50fcd0a9e15382ab133a180a153c47708fa0a9c23c42ab856a0aac2f645138cde1b6205bc0b715e9143608e8197123201540b944cd927e02ac4ef40a9815224da243c487099a151c03e860e817f02fc255c4ab0a5a07d42894485890a143403f807d0c191216265845f0106121203cc07910b112ae0f881ef0a3d0ff60d085e287c727c41438a08860703bc2f840c3818617c20f1c4ab0c7d07860f881e280e30c0c0f0807107fa0f8a1d3c3ab074e1a420d7c2f5035d06b617a81ac8177029405d406d818601b2360c0a50d810a361b4828c829b0d444484107820e0532084c02d02111c0e046808710b11b2619187868d8f0d3410b46b58c0e05fa356c2bd053d18ce1a982168c170cbc55e460786a61c322fdc39f0e95162e15e84108a870d440ca888c8a17142c41b835d1079142e1ac835b1069126641d884106ae20fa24bc8af12e5122e5218a1b014e25fa0bec35b02f90da61b484ad05621d8221ac43513261eb20b0c02f113d012602481611385120651b8a0f014e25a2214c1c3071a079a211c2bd078910760fa857c88170de417d43ef865e0cb43cc404980920584505816514250d16245834500fe020c2404345898e01f4303433783de07d438f4335924a07120dec3a315ba06f41cd41d183a203f451e42d58b4a193201cc0390f260b54198832b10410b563c9882d05ea1e4c2c5411b869a046c43d42d1853a0e5c0e3421d846a082a108c0eb0409072e0e5807f0102142a0e5c54300fa182a0d8c55f00fa18ca034c069036227740588948836302ac052893c82fb0c841b340b982fa02e20c2c5fb0d8d04c603d812c81ff088c10e40e380ce03fa070c1b1092e07cc0fa849880eb072c03a83fd026100e621483450f061e52000c9b7136a26ec4de800101c624ac4df830d02f6038401c4001935a26f419a8001061e26fa000c335137e0614071892b042226d412980008423038c108892a81ff05ec1f740e38d6a1ab44df89a705a226f407180ff066e0b52108c211136a094c256421180c6269407189ad0846084420e42d185a226a219ac3351351038e0338065134a038c495433782be26aa19ac13d135d038e07182d1828226ba071c103137a26a44df89b30d92038c4dc82550d5a0cda071c9bf0d9226f44d4830f0046269c45280e308160b4416f8335076e0b1a364c9bd06ca1ad219bc9a7114a0cda070c0e11345084610889ae8d6b26b40a489ae8173011405c46ad828e26ba329c1a3085919061a681971105017e02f870b03de1ad231fc6ad0e9207bc38144ab8956194c0fa86c8895707cc0f8863e8947017c0f981f10c81125e0d884a30955041e083814e836306c424b46c7947a25640558a02824f0e1409346518ca207d436340b3815602c405989da82c305840b1815f138905864e081611419133624384cc8a1f249c48a83131185090e01882428623143c1878311122d143e462830d1179122e22d853f010214220d8c1b10915121e42984870a1d1cae113841e8c7b07c40f9863c8dcf1a0437381ef0e551bb6376869103de1cea468c1f50cb9232e1d683af0cc523260cd814e9183044457843eb8242246a18cc07d06310ce61a6819706e100f60eb8642802f005c19c803d05a20faa457ca3b014e2852454c0a313e51816188899880e701cc3024895912a22a4498815f126922a60b0816312cd229e17583b306362394064485f871a217a452c9a705ee26ca44fc29b04812256499896502ca25c21efc34f07bd223e1a68300850b0a140c34883823205ba3f6c7ed0c1920361ce83a105891fb611585fe86f30de40da47bf81ea0b8202ac26b00a914362a280810a19165e2cb84dc8ef30ebc0fa83d88ea3074c109433b83b20cea3a6c1ef15de080a388c11d06a20b32365c233041919560fa81a303c1037e1a880de83070d3c1504131830604c202fc7510d9607d432a403d80be00f233bc2bd077d18164da89ed018a279a2fdc7110166029c50b45db84620d522abc0a713c513960ea83c489130eec22bc3ab0cb9103627684fb139a13e219bc30f01c6102c16883368803100407980ef08ad100625280ed0a4d07460e88743095603b429641d183a2155c07584e483a303cc0778460806b00d401b81d087f70d340b7406b87f601aa1f3c03102510c7e0eb8121061724940e142ff878e0c02072c3271445035e189830f14fd02ee072806a80db01b406b80ba8553295c0e58a6e83c706840f14287814602844b1426f83420df211bc1a303de07320ccc34d03320dc210ec051063d08264068208840f) (ReplayFast.packedGroup 6 0x58601781610022024a092c177024a01de03b81c8874f08a41bbc2f906ee0a3a061c1e1018604b215bc22f15920ada1bec21d0389072e413881f102620aa031c063039613221b4c3a30e190b361a882cd072e0caa1a7c34915950cae4c7861e864f11dc3174217869a0e8410b88cd064707dc003416982d21384222873e843b0e6410e4319876e0cb2176c3c911190ade1ef822f85da08ba0b8c281120d03561e58170810b021406a41698a521164079855082cf074c1758121132e059c03bc02f00ed007e0ca81d3023205a400f42b3953226241268a92856308a411384ba803f053c00f816c842707f410942a38452089c36d429d865a000c1de80030572173424742838856224c0e4421d835210ac10e81aa84fb074c1cc828304cb0a04203425580060e9c1dc416986a60952016c02d00af05a402b4255823206540b7411b8716298c56040ab942a02ac4b9404f809e046a02fc4a300bd09163eb82d30fc104260cd810680e3035408f811300e103560e181c9011606aa038c60903560712036c1531471000e036832700e2000c3b9406d80da1dbc038c33300060cac03686b1063213ca001c06d01aa0424001834911760484370839505da01c41d4824508560a8a122c3b709e101c633184b115860ac415286bf0ec9000e084806d01aa0edc03883b10ede0c8c36c80030861042606a8641021218b41a481210c3e1b841cb898e82130424195806d08ae0eec1d586888213099406a810904ee0952084c34b0466091448c80890211099619580d500da18b41a48acb044609f4132400180960002132c3bb07a2242212ac32b066201b435288df0899035606a825504ca01b415b829d0ede0c9c159878e84cb099412a85ee84cb095406a83a1076e09941a78033119a01c21a7c25501aa0d3c1d083490e1a01b421986650cc60df431b434f81aa095403683b1069e0c8c1b443b180da1b243bf426584ca03541d8843388660e541ff810f0dc10ec612a865c84cb0994191825501aa1dfc1b4c6610567067c1d8827b0865099612a806d0cc614c40cf81b700fa12c212ac06d076e0cc419582b3053a18ac0198331065618ac1b4832b0a12159413285fd0096116c12a826688b70cac44d4265865617641d5827704c90ace195833300da0acc3fb40878466021a159c2b3076e00cc3164319875617da159c2b306d218b2159c06d056609dc18c84578656095415c845b097e107c238431980da2b0c195851b09220ae418c42b38c5a0d2419580d500da045445d8ac10a1a115c12a82b30aa616dc20f87a288af01b456184568a1b03541db82c70d95115e195851b0d3e0acc18c849086d30d34286434f8cc616243be42658d3a189206ac36901aa099215bc663064e199a06ac06d0656035413ec2ad0572131a132cac300da22ac33140d5865601b406a889b06560ccc0368ac30cf61ac455f83d1021e088c48c40d586560cc456186a480db035406f827d00da03541db832d069a222403840d580da09f41db834f065a035415b81210bf10356036834f0b72099432e845707760a943b980d50c92164425c88830a690996036834f076e09f419686f7112219942b5851504ca196a2fcc5f911b116e613e806d076e0d3c1968183056f0adc2dc806d021e1c6a2dcc06d04fa0edc1a7832d05d6236411c85ef0dfe10ca132c04b04ca09741b7865e869f0d3c48d812100da09f41a786f71236043c40d8223076e00cc2dc871b87fe17ba2dcc56b0a2a107c32d434f869e01b41db83f700e10d3e036876d00da221415bc65d00db0d3c199806d056d043611c82310b7206ac215813302190ade199834f056d1bfe1c588448307060c0b38a250cdf08c40d4842a869f18b448d8349069d19260f9866e8c5b18b415c86488c5b2b0c19886868bef0ae41dd400180fe0002064c12101910ed604a8000869f0dc409b80c684fb0da413e42ef8cae1bfa117c22f11a5035638c83330e6d00b6014802d01a90a7614e832711f50a762fb832b0c59060e090829c810f0d3c1228183010e0422168c19507e50a7614e82d105da0bbc21542a3917e0a7a084c3b5073e0a8c1ca838f07120422278c28d0775137e1e48836888312fc41184f086fb0ba40d083a911560df40db82a508811136198844c897b13a426f84ef068212f236cc7850656209235fc29f0857024421541098212082a324c4ad0662134a244c15314c110ae044801487ab06241b6404d83ea01320e7c77500e3073c32e877700e21b4c1b780b70ed1073e1ea852e80e31ddc32e84890da619243b082b1034607d41d581cf039a10ac038466f840a039c17046498db21d8a1eac3d5091223dc3b543d58c921ddc1ea82a50f7d19ae3b482d30ed5192632e871b066e19240fb876d15860a9428981db11da1b1c4424513811e144a324c65d051a2b0a1f7c05101a10cb61f7832d0ed9144e23b829e87df288c33585cd0f0a0fbc3cb43378a26192428983370d7d144e28981ef0cde19aa2f9ca1f130a029c52245898be6225c2c4489187560aac1dd488d8d8e05fa220c27b088122162f788970b09012602480ab1129220e075884890f7015c068485981ea033a429c0f5011e033a422c91d15810cb61968772906f1d4c0d6482184ba2b920d7c607035d1eb644b865c8f27054c1a1471b8ee61db43ba832d0e351e1e1a585208f07)) (q (ReplayFast.packedGroup 6 0x992083c22d04390246029801103ee0af40488255024e05ac26d409180a60b7c02982bd002207dc0488255024e041c0828630820f0044029825503ee049c24b845f08e6073c13b84ed0e561302048c29b052e0244044810702420e040e182210355041e0298089057a00440e78107021e224c142825503ee02dc3ff83bb00b615ec0f1410780a60af40e782550ffe0eec1ea814e80b7125c26d4053802209540298099071a069c02d812f03ce041a097c2c100b7014c04c8023040e06a4357842b00b60e640df405b80a61abc04c81a908560a6c04c839905dd014e1fb805300b6004412a83c5020f10fc0fb8a6f070a074202dc2c100a70fdc00880fd03ee014c1e2812f0392071408f8399033a06ac36b810700b60aac100412f80a60f1400880fd0042061412a8113894212540d1810680a7014c0b881c4820f09540708473094210b427c40538306047c0298113002203f41d18021018a0c141638add0766041a062c1f7020a04bc0ac8157018a02fa0e9c0e105520a1a0c1c1c302e30e3456e82c682270fdc01182830226047c0c181710226047c56081bf87a208320b8c2830226047c0c18ac10242004407e81bf02e2141c02d818703a506fe1418113023e060c560829b037e0e24110427d87660b1a0dfc29b050606fc00881210226047c1b08ac1021e07dc07e827d05e2125c1b78597130e2a441268a9685e3078c02f82a9082509f61d182f104f90a0e00880fd03860e341418321004606121bec3990cde0832190c1e7019b038412a847308be13ec27184a901de0332141c1c303521b34190828286c307dc07e8343866e125c25643218392070c1cc829b05df0e5c11042b9866e125c23b42a980be0c940f142018a0e051409d820105521b542b441d381c207dc07e81d3087a1144229845d0c16116215bc15306ba0d0a143c97d1482029c50c4281848a1fea13ec01b07350866350880283ab173c41e87130d76195c42041d388c61194236846b009a11d2011c02308e105ae2418a1482031704354882f05de209a06ec5c3065e173a05bc0b70d6d0006299875f0ece12dc000858e813f0b2c4cd408b87c602b42ab4031813e04043c08432805b115415782b90a89007e1ee859f055e11ca008c01f03a6004401181c8803f004400f808b007d004600f801100620754016816b058203d4067801f002200c401681d502d60b0404580dd037e21541f040dd83aa0fcc07a81c307260c0406e80d082d7101c285402d803e00c40ea821902d60fcc07a81c9005a08f20b5c01f011600c410c81d507e603d40b5805701a105ae0ea83f301ea070c1c9830102d6034210cc01f00620754008814b8582052c285403184fa00462728011003e08643df82ab02ea00c2042c08f06f900c6134852080230a0400f803103a61efc0428011056d0a0600f87bf003e08641d186b50a5a0a3423e4219803e1efc13c80318432007c018827d050207540a5403189ca086400f8033050e023c1b08031053d0a1e00f803304320a3411d81750f0d086610c801f04fa07542858281898a0b0213ec01f058a214c1634219803e074c3df84e50a160a340cc817f006611f200fc1d3003d045e143895080630e4414080310d3208fa00fc01f082a045a0a5cadd078a0e3414d81c4822f007c3858117038607241c981a9012214840c1814b045a19bc46483548297045c10c814a816f20fc2ae870f016e205a10cc01f0642045c0e18399041a0e4c38581a907460b7c10c8305026a236422b4117822e0fdc1094117803e09f401881170e16007c13e803108360f2c1aa852109032b9c003441b853607141c981ab080e176c290427d803e106c13e820c8837007c19082bd05be086409b8121018e00e420d8a5887a713ec19784ec87a308b413c4321864203e41e942cf859e12ca190c01f06420f4208bc1170462060a190c2c70642007a0c1c1ab030511f604f81ce86330c6425b4477896a12c425c835b08ed119e233896b061a25ba06bc48b01ae120223bc49b091a1de425c447180420722120c02f0481007e00f875107ee07f2233c30f0c09106e42d8a7f08362a2a0bbc7cb044a1ea200fc01f03a6163423382c502ed119e23383f703a60f1416f81fd0ae5119e0e9801f0b1a0b04272817782ee2a1a22dc07f08b505de001817688b70a543e5401f803e0edc14682c50006074c54340938022003404942b7856e09e222bc3cf089b09c41aa444588f22ae2221c66b0ed211f43bd42cf859e12d2219c1010ead1056011803f01220722203c29b06fb08b41be43df8fce0ad426d43d184f20f2e13e820d053e08b4044821d843a101a1d4c23304f10c861d4832087631e343b943a9857a1392190c3f703fa03e42b942f387521f92178c39705e20bcc0c1c42b0389059e20a85c4803f007c15284e50519007e190877503a6007c19082c50306059c1d883bb865e1fc21d8c7b70e0a1fc200fc321058a074c00f83f70b9e1224389432183aa0ec41dd86430f1a2a2c0ea8643063e1db4190876e859f12c423382cf095d0eee1dd83b086af0d5c1ac87fa87770754431831f07760f2c19783290fd50f2e5458443077b0d5c3f543bb8f5e0cbc4c68a8a87731b8c0a9859a87631dcc3da8863063e1fdc2b887ee8757054c2cf43a9950620020c1c479151105de3c8883d09320ca40c181671069) (ReplayFast.packedGroup 6 0x15f43bc8574805b017c12a809b06b200b40294091894e02aa047c0110046075c0c140898e2e1d743a686bc80ef09543f8407184aa1d5432c85830cae1b3a02fc2550e2e1d7435e86231575014e2ae845b0f95014603484010aa9012629184a104221b3a01ec011007a008c0eb83f700bd00f6011803d028e05040448021007b014c08c803d1142071a01ec0530232012401e83a3011e08ec1a9805101aa0f3a029c0490046075c00883a304aa01c402483a30792014a038c12703ee0414029c077079d012601e83270046075c008825507ee07dc0e78127012100f6011805300aa00f40b6813d018d00f60298055002200f403883a300b6012414f82df00ee0da406283ce80ef09a41aa404980a6033401e802303ae015400881c10536031c09e83f703ee049c1b780b70092136a02dc38b072a0c52029c02303ae0334008805307ee07dc093807680a71e5438e87990cd224a43c8403d819a008c0eb801107ee026411d805504d2127c029805b005a00f40fb82c501262a8204cc01107ee07dc01181d7019a02fc029409381260372016c02d055e1f4c39486e501d617c202dc05b0131024e049882d084a1d1a049c32f0125033601181d7053902fe01e8091858a0a340484049824a01242d4409b89f213ec1ac84fe813313e427686fd09da08a426540538632014c29982110e3901c601181d700e20b1c04c40318062117a04cc039055609542224071804601c40a381410042022642f81c680e3008c0eb807101320222045c08b022e2512044c02303ae0b1c13c801107ee07dc01181d704aa049c0828749013501c601181d700220e8c21f82c904f205d41fb81f7039e2b1412a8089024e07541978070813707dc07e8255019a049c15585f281330b1c28940938abe08443ac4077856601dc4c08253151901de12c824b1305017e12a81f700bd00f605f816b007a03b2038c2c9087e2a8202fc127020d00f603f80e080470fdc02f803d04ee004402f80230126048408c811f00e201dc1e2407183ee09540938071011e244a049c023007a00441d1825503ee070c1c981df0c620e3456e81270b621d4c038c23b039e0b141468092807b0fdc0118071007a0cd401e831f002207dc010809b013205c4082830106aa2b741c5838904d2088204dc925007b00f4008825503ee03da03bc2df10f500f61fb8011007a008c12a812701360714047834703ee073c14682c501a6008403b409b804601c404d803d00460044047828d058a07dc0b88a6e81a707dc070805b1541026e01186af001a0e4c1d180d30136244a02fc05f034e02640bf405f804601c402f86410022008c02f814b0066073c12a812703ee0404111821f027602240b380850de604da0b3caa7064a04dc3844161954e2a6c129898a8277031c4508315038609f409d83df00ee049427c4101802209540fb850b069e21bc0e78127011210fc15f8a8f0202299a09bc5c7106a20ec32b86b2820308a40e840858b6a1c5a02fc011004609e409b81c9045e0584111808500be079c08083b103a60cbc19288330b8a1c1c35886571071017e02f81e3037e0c9419b4101839604020b0c279004606f409b801103ee08bc0e481610202072c53841618a16072400881f703ea0ec40b0822915262994192832f02ce20ca0fac01103cf07dc53841d38762058421a83a683a31f2c1d586e483970ef43a281cb0d4d05860b087c50f85072608c871e837f078c377805e826f09e4064801104aa07dc01e81cf024e031c45081c3026e0f7c1638a6b15462a841b287fe837b00440b841ab861e0c3452d40898e0220c435580890b8506a614a828b051d052e0a583c4830b1bec3a181ef0d45060e12a873882e305c43764177875e0f620b8c2d503ea169436141618fa2177c3e6412f8f9e0d643e9410780721362076c1e302d603b4114829481db049c156816a8157095423c883b0e9e21dc3594093951e299c0bb80930772089411487a68127089c114879a8113195c4144077815629ba034c0ed01d61d02018c4e301de12a2011c0230061016e04483d280a70cb438e866903e61e62018c3f700a600c40e2838d03ce00c4029805b002207dc03481068063014c02d801103ee00c418f812100ee246446c8255024e11e41468aa28063016c049805304820f140e780530061049654e8a67067a2a8a083c0e1051a29ba048ca8f130a0964550405380b6014c04882df01320e4c1cc8125040e00440fb82c5007a1d240978187020e125c26b8183097a139a0abc255024d024604882df00a502460ab81c9038a0e641c9838d072e06f4048415780b6024418f816100a6055c13b8091007a0c7c00881f702e20cdc24b82ce82e3024401e831f00b600440fb8171092e135c26981838306043c18541838bea11242634171863e00440e9416b8dce05662d1857682af024401e831f0022016c0fb8add071a070c087834303ee074c159849709a60c9422084c6825f07dc15c410783c6017c15482e505f20c7411482a30cda07bc39040f7824e11e4538409180b60b12044c333066213aa02dc0110112046402d842901ee0044044821700b61abc04c8399041a06141be8223039e0954206405b80a60b7c00882bd03ee0954093805a8113024431f809100220224097820d020e0dbc1e2825503ee049c2c38a6c829f095426d412f8732)))) (q (q (q (ReplayFast.packedGroup 6 0x2224160401780520d2408080171176048c09a8075033609d41608115007e015c06d80790502035c508814305420a6c045806700be1e2203cc9951442029c52640298246066c014405795362a5c03c8280805309d407d401786920e7c02b834905fe048c1a4807502862b741c48275002e23541604017824605141a488bb020204d40cd814d076e09d417a836300520dcc0fb8171002d01d6069840880cf119c140894312da258403a894e802f005c0b080790502019a00bc443002d036e44480e080cf261c1298aa4802f27644c380171549017612f81f3033e080c10283ff15aa019c06d805c834f13540d48733000218540d386888353000426a814b0352185420882a503b206943fb81ab0fc20b743fa815106ae286a0d5c14b0002104426a82bd0f62185404081b70353000430a819f0d11069e0d387e1033e06dc4d8807b0f62095430187f8834f0f6c01341a583b2054a03cc1ab00f1068e55282d9148d064e000818f84aa186a014c02908760a82086c10f0002240c306404180820432071c04101c50176020805c813b010404e418d95e21ba20c5c2af0e79061608885a082f704440d4417780fa136a0bac2550fb505be12c802682db000430b416b864a009a0b3c07b07e1010612a8447085e0004020415b80f6180a020c0410601055e00085e682a7084c13a82ed06e609cc160823b082210fc53a8a7b004e092c543414b84aa1fe20a3c3c90645014629d872501de1e92018c051006104ee43e887f079d04de1368802826309542d44129856a221a093c26904f104861bc82fc823f0204149411d88d20d3408e80890ced04761a6839d0ea609dc17a8027056208ec478815b0806219a08cc20315e20624087816e821b07cc2028205031e0462058c0b1021904660cf825f07fe2b5406d805c822f21040f88758804715d40118582822721ac48a824d121904365278a4b049a258a083c2090f9102be0578574820b0ecc33b41018692229a02fc0ad00bd03fe112802681ef094c01340af815e1aaa068c4850769004e20180d0801b004c006812881e30ba415b40ed83b221ba074c249004d003e1f78271001e03ea065c20901950396578810f040606241fd40dd826227a420b408581ce021206ac2550909034e0a183c4819b095435d402781aa037438c80d30eda0fb406687770ede1dcc1ad80e901ca1614013877102fe0ba43c986d2804f037438c80f501a61db404286d311b6009a072c0e5019a1dbc3bb877306b6034c3b6851f07921b4c46881ea81cb1dcc3bb8775019a03943b740e98a5e19742e484ac81a7034c06e87190ee209543ba833b03da03343b7877706ba232c1ec40dd8ee203343b7877706ba232c438865c81ab00042f740cd819a09543ba40cd8ee2218c38c8777019a1dcc494865c819b03343b680010bde0ce4069c7ad0b0903363bb88630e320ecc00085ef05d60c5c32e812b1131032620e8574818b24bc10740bf92ee25ec1658954817300040ed40b18162092c12c895c816f17ec059c38f0e2102be08880010bb9006600c821a81531b4405980a90d8202bc4a340a9816602a449d40b19492094c4ad40a58b32133405880a51295003e0ca811d0a49002e007800b025102ae031848706b60d12051c12907ce19f204dc1111555026607f86fc8127140c03e84728123207430b408f83fa0852044c3870611021648f812c80f32a641898a5c80db09ec1374069873a0c1a02fc0a31409015e1e7838f0dc1013616f8a40809709141ad82f28093200c375804d0d1d00a60148056808b0e5c03c403d879218ca01ac277058d00b62cf879b00961512011c1ef0af9001e1ad89228003001c3208000800f004401181d707ee0004003812104aa049c370839705c60d241f5891903ee00d401682770d7200f402285d10ac2188c3d5804b13a10116022804900be08442ae82b70ab5017e10885028093191c0428876808b128423984950ca613e201ec2550b061d3c3aa875d056e1b3a01ac121065500b601181d700220fdc12a812703ee00d4016820501e603ac2aa402d81fa160c3aa86cf005a01b201ac255094213fc254805f09c5001e008800707ee008c0eb8156800f00441fb81f7000200d41a68006806b095401181d71006008c0eb83f704aa023c00881f7000201a402480c1000e0d2c01a8671086e191c21c86ab0aea1adc10280e901e2054c101842d048e062c0d2825d15d6079201ac0010046075c12a8069011e0d8c04487f1040a03a407881a3075e080c1ec817b046e00d432a8045017200f40c9408980460fdc0eb807184aa1baa003c0070a410126034808f0046075c12a804904221472024c069011e008c0eb83f704aa004402482110aba194c28140698046075c12a83f70022044a02fc30308bd014e0c2863d0ca100f617283af07b208dc2a3830f05f500b625480690a55000601181d704aa1ffc008802303ae0fdc01e8121000200b4166805e805b00441fb802303ae00b412a8479024e2b84055402d807a004401181d704aa0fdc09380df00be01c4016842502ee15d2016c359084a172a000c0110046075c12a83f7007a0484000802d06a2022400883f70046075c12a812700020242016c255024e024402f400187ee00f4090802303ae004406482eb11b2037c0868255024e017c03886b904460634000802d084a) (ReplayFast.packedGroup 6 0x5d20e7c1190b0204a20e5c12d00fb01f40a741c9832204440ca41c586de07120c1c36f038a05240c1825f035d03be077810680cb0954032403184aa00c2024c2550091012e12a804a821b0954086402d84aa00b209bc255026d014612a8050822f095408b40af84aa02ba011c2550045034612a80d081930954064409384aa024a0e3c2550fd9071612a82188387095425541b184aa06c20e0c255118d06fe12a82ba837b09543ff41af84aa1a3a0d5c2550fcd06a612a8758834b09543cd419784aa19c20cac2550b29064612a85fe831709543d0418984aa1c920c3c2550f49061612a853a82fb09542aa417984aa157a0bbc2550a0505d612a85ea82e709542f2416784aa17720b2c2550c19058e12a867e82c309542cf415f84aa16ea0aec2550b05056e12a85d082af09543d5414d84aa1c5a0a4c2551005051e12a86bc828b09543e9414384aa1b720a0c2550af904fe12a871282770954323413584aa1b92097c2550c6904a612a857482470954295412184aa158208cc2550acd045612a854c8227095428e410584aa151200fc255003d040612a87fc81e309fc00240ed87ea0012075c4810d8d036e0c3800481970dbc00240bd832a07e40fe808f05a2076412a813703da1ffc3fe840f100501b6075807d019501a653b8a73059628aa023c5810d1900660ab80190e6e011c19c857e808f011c05e40198002179c0238731004e0cbc00c87830afd006601380190e5e011c398832f0002179c036872306da102c0c4810f0a4a149c09484a4803312940c180270002179c023873100d2069c08280190e4d01a600085e700da1c8c02387310c4215fc034873b02e2129a036c0470e62009c19782270dfa1cd2023c18301b61c8c00085e70e6a1cec02380df076615fc326819f0c9e1b0c0bf86771271011e39a873b034e0d0400282e9075a011c361806d030d036e00085e7094a193406d89b10e4d036e04385c90a4d034e0b3812c817b1cc444b864c8007000c26f40b980061d4a04dc00303bd023e00188cc8113000c1e7407580061ad2018c0b9006203f451f404b8c3601f42a640078322057c2ce4005800a001a006c2ed04f100160258175001a001413087d5002e09e2025c7dd02ea218c0d281a702fa1f62006c00d02ea0764168800504c2169a002c0050f3a000c0ba800d009606bc46d87d4809703d40ec808e807f022456f4011817a0e1c56f400582ea03b400180050d6a1e72002c175001a1e740438863013600143a587dd0faa004437a8815102203c42d940118fba004403a803f0e2a1a5c2d7880f0de2067c327403f8fba09140c2833e800b00341c883c10fba00fc0bc804b0009026e56f8387116901d603a85d4800f1cb400080070c2101d62b186170cae1782003c075099e001c07982d701a6026c08883ff15e219d406d88490d35036e176863a80eb133c00380f30fba1b14267800701e6034c0ba884900e9035e1948026800f034c3ee817501ae036c0808693057a009c0c080068203036c06b87dd02ea0404089815b0b01044e0ba8805100e005c409880a82031f7406d80d702ea04044028017101624a44044101820a05d206dc0d702ea036c00b87d481b7009c08080db0ce9040626787dd13621ef449487ba81b7133c04082af0521001e0ba80750d2e0ca400340d781ae133c069811101b6225c0dd80810ce9036e069811102ea0af41df838b0bae1ab206bc0d302220ffc34940d38b4205d40ff80d3028e223a069c6830fb201043ee40a783e20392050c003035d02760888120812f089c01340798452009a03ac695002e1a6a02fc05f00b901be07782da80d3000c303401f82ee160200cc2290315003600086110d0615242e484ce800700341ce80031146050400c4003804e000c479824f11f9000e00183cd06e20e741d082c5001a0e7c1c1837f073a248401c8317028223e2006c00d073e0e741d0801f004e20343ad823b04ee10fc488825300d1007e1ce83a1014e0e741d0828c801b00341cf839d114600e2006c00d101a21ac4598921004e000c1cf839d07420f3412b82511216238c11d826b02e621d40b2801e80cb04bc3e5400d801a04e41bf838306360e7400cc2550ff20c44287400d801a215c47e88f300320c3447f401991de23cc00188dd00ca0e7c1d083cd074601bc12188f50032025c09d406f80062374032809d0af223d2006c85702de23f2001c075000604fc09e88568007228c0068027073e0e7400180390622065c3fc83310b79000e03c806f00ea000c435406f914601d41ce806f0ff10276477826b10e501d6013839d074201d448a8251013901d61d08027073a096c12982c512210036013839f07420e8c0ae8075001a051445680d280eb057403a80a0814f0b1443240a18142009c053806101a7044c069884710c1034e125825310b9029e43c887504a6210a050c13f02920dfc1c1831b073a028447e409d858a248203cc14911f901d6013838306fe0e7403a807904a6027409f831b0143000c18887f8813b21440b1884a80f322cc0b188d680eb22c40b188ce80df213c430831310d9019e0f8811880bf0eb4172884d10ee16040f983e5040a1014037835f01420272020c8130081015e12a87b680532ad455b82cb1469005e091834900ea005c13a836f0581005e091819b002e07dc1a4807504ea)) (q (ReplayFast.packedGroup 6 0xae2a180068027001c0058013020200ac0a281610cae058a015c04b0027010c0384005800e06f40cc801b005a010c009800502c204d4578811107da01da002c01300560012009c00102ce006c0168043000205cc00381bd0332046409786570201001600081bd0036004c3098165029e18a42888295000a18c404d81c700ed004e00d802d0086004a016c001012a000406a802d037a006c161843f1102026a016c007037a066402c8001031e000400381bd0332006c06a80d1087e0a44016401b8016001a007c0850be1001e00381bd0326003c0a38049029d003e0808019125206ba003c001031e006c007803315e206840a480070261003e007805100e1003e007805706f60452019c00f0066007c00d8035026900ae040814e803700040ba87270066003e00c8223000200ac028800f026a059401a801b02c100d60538144803704d401a8349021a0a82007c19300560144027834d001e015411580b700ed003e007801a80ab055c0338142809f00ac027805100aa09d40c640558446043c48c8077022204c2027c13105ae010c11181b5021e044448c8076805700ac02a8275044604c4000805b031e013c08a405b8002184c0be815f113a112c03b810f12310156015800102c2041403681648057007c0388001031e04b4000818f069a019c0154051879218c4018404f810603ba026c43f052100764e5836706d6055417b801d04cd012e1fe814e808700bc0bf403d94fa28b41658a78803f023c000818f005e010c080801f007a16fc0a74043808605e2024c9b1028901160d9819703920ffa021c12102260104091402b8056051201ec19d06ea067c08381468073025c3774035918201da00fc179003e0332019c11f029d00c60d780770062225c0c94031826200be0f4802f017a07ea017c02f02160e6406d402f811e06f403a8149005e01dc0808359006220840c3403182020fa40c5402f879217ea008c13f022e00040d480dd0c31002e0088001001606bc2c0818e804b01dc0de818f03a61e0c01c401b80f201da009c141036d00462c581d90002002c0098025012a00440e6401384ea076401780f5017a004c00d844d011100be2c581d90002002c04a802593f600944fa89f701ee040c49e402583b627da005c00b004a000406a81d902a60094000800b01aa218c1a281d90156018c06b8a8a805704bc0418120804b01ec42c400b80f621640054015933e027c4ab400b8b160004025814e801300cc00583b30cee002400b83a88013002c0048015006621a438180448047261c07b8a968013002c01983b315be002c01983b30cee0efc08180fd00020a6c02a8008802b002c01983b30cee00bc000802b004a218c07d80430013002428280190a9e146402f854a8013002407b80728017002c00a82390045005600080350066037c03082310062031c3c588a1026600540a78103007a07742d5807b0536013409e813900e2183c0968118807b00cc4508854806b01dc0e9800b037900c600583a9004701dc0e981bc8017008c0058025005e09d40a782c701f202a2005c275001600cc08d803500ee07141f68023006100d6000822301b6040402881990305002e0198223046609dc03b810105ce04dc08d80db00160bf401a803d038a02bc0a4888b003100d602481aa801700cc119807702020b9c116822300160054531838d0bc622e2005c1990002066c11982770046015400582c70556189c0984023806a013c01980c7004609d40bf4023806a00cc04681370202013c000812b00b6008a046c04f0056023411a823d058e031201ac099000200cc049812b02662b040568387071a0e9401a822d020202e403080a301ce066c0a781030216073413e82ab03fa183c09280c902b5039e0858023813201dc17381d1028206e401140ad8066024c0998035043e0c5201ac099047e00d42d64093818e00ca028c2e705fa098c0e440398232024c0e74033829600cc07383a9007100ce0008051029604bc05680330242007c0a3415d83960532028c14b01ce01440d5407d85da06d2028c14b01ce01440568233075202dc0568223030a01f41f6815c830b02b41f6818880fb00cc20f83ed0245014600081ff0296039c0568233075200cc05b81a7030a06440ca807d00a1069e0a580ad01ce0ea401980b7034e088c08a841f0add069e0a588b7029d052e0d380170296039c08181ed03aa134c00c87df116e1fca0d3c0e7075207ac0d3816b0fdd052e0f5814b0d1907b60ec81088297005c0a541eb81ae069a0f3c0f1053d077e00085e881cf09d407341d582d6069a0a5c1a702d61a1a073c1a70296162c00086030cee01ec1c682bd01ae0b8407381fb03ba200400c81d50be219120eac5810c31052e0a580d704ea06f2056c14b02d601da026c103009a02b44bc80f714f502b6081804d03aa077c4ba404d820625f40268a8703ca29fa026c10312fa0134211829b029e02b44fd41c183820522013c24d004d0796128802683c7095c01341df849e009a0edc24b004d075e157802683ab096c01341d3865e009a002c3c70009043600b810c839b02f42d34099802e00ca043c099004e021c1978076820f106420740518322061c0c2818900a2041a036c06d029d02c60588026836b06d40a0c1a1033e04ea011c141034204a401181cc83a3059c0b981191032) (ReplayFast.packedGroup 5 0x32a011c02315490126058801101e6006200ec03507160834008802f001201240d18aa080230044025802d006a00741c5801504190046017801100ae001402c4011851200b400881e7041e018408180a500b5018654e8a9f059628c202dc1bf08420fe402d81e5152e287405d89fc80b7261c4a580bb127d004600880210012262455081e51531016600080190d0a1fa4309805f0fbd015e3f486850b261f9420787e28023008400840518036150201bc0ff023d00a6014835d0d1500a6014835d02d900a600c81f30406226401b83e5033e16040f9820501b2054403580e2802b008414c80db001200a400a81e500a1015600d850080a700ac16f803e80a32abc55982cb1465013e0b580790ddd005e00d853e8017002c0ef4005802e0012026c11d0009012e00580528093002c0b84045801605a2021c00b01c100fe00580fa807b002c0ac4035877e0012019c3b3000900c60058726805f002c0fb402d857a0012015c1810009009e00d853c804b006c28b401f83e6174a00cc00b003100763018004803719cc26180010b921802007c0790529002e002800f0822002c160400f800a0764007400d80ea0032007c00500362b741c5820b0042032c00780688037001401f800503b200142c58643020604240934013810202d2003c00709b9004600880131306078c54a401381d2009c4c24011951e26040f28a8c801f02fc013803c800f0b4c2684005800a003c00380b30bd9001e0008007003204c4008818f001e02640368114802305240c781bd008206ba007c013000e05c4000818f003a003c00880770316025c00d8077013a0394098401d80e2004e000818f00ee004c003801f0022011404b809c8027001c00f801b00ee056c02f8128801f001c007801f00620004012400f8002063c009814900e2063c007801a802704540ae801b002201dc06181430386025c37e81008023001c00c8011022a004c00e81c100de06aa00ec001000e001400e801f031e03c403b86f9026100760a48071000e00740f88018803b001c00880130032045456c81aa8027064c008801d000e007c03b801300350076000801d029e063c00881770b9204a200ec18f029e004403b811104ee1e0c0dd81d3036100460c980070062001403b8101003a03ac0438010803b01dc0188071118204c200dc0070031004e08a81cb029a017c09d40078016040400981bd0292001409b8359000d004e002800107da01dc009818f022201f2009c1990261001e0e283d6800b064c002805700360454041804c800b004c01780710026034c009802b0182040403b800506c6001c0ff814f07fa2bc4032801d0349))) (q (q (ReplayFast.packedGroup 4 0x4400a801700f2001c008801700160d14149401584ee001c160802a8023005400e8007002200c200ec01d0016003c00e816b0016005403c8897001201341bb80070869003e04081d7001d004600887b8803b0054002801900221fca00ac015000a1a1a00ac04f000e05ac3408029075a00941ec8039007a02843364011805221da005c007003211ec0058613054e0f0a006c2770011002e13a8008800b0014004c00909ba002c00484fd0032000423d849303e613dc218805c80170004004847b0032010424740098002001c004800b01021ee4003800b001202043da8007001600240408031001a24a400387b28017174c30e800b03e60062005c0070016002403d860100fe033c282400b8c3a174c02986190122014c25388770015002600080090c2e004430e8a29081e1862008c61d003e0062004c047002200242c0868b07fa06dc31c819d06ea041a008c581001b001c33940098b021a42003c007001200b400640098012083400a829e80130e64085800780220b5c01f801105ae00bc0048021020603b400e8043000e2a9454881db152d0076008801d054a0f0c00c4009803a012414d800901160124004801d0536000400882d7005e010c24e847b0046291c500898900321374003803b03c1012601780490086008c00882d7000e) (ReplayFast.packedGroup 3 0x17c00e400f8016004400784e713621a92007c00b002201e4007811f0921003e007801900be002a007c00b0022209400784f4800f001c3dc401f800e1b7a00ec0070cf5006e00387c0802f001c33c4015800e15b2009c0070f8d003600380130016003400d807906f500360048013001a00640058015002e118402f844e802f01e408f800a802b001c29b8051012e109c088833900a9004e003800d0016009c0098539006e1162009c00700390036003801f002a0034008855900a6002c013801708fe116404a8045002627c40b78294803f001c00a801d804e002c04180110522005e15281d70056139a00ac009000e)) (q (ReplayFast.packedGroup 2 0x1e00483390032001c007802b054a000c03c800b02f61cf4005801100ba118a003c00f00560a9400681ad0006002c03c8295010211d4460849c8007003c0068007001600640098033006a0a940048003002e0ce402f8014802f0444578801e80270064005801100ba005a007c00f0022004c00d80190016) (ReplayFast.packedGroup 1 0x800500160064007800300560a94003800d001205fc4a984ef09d211bc325849c8013002413b8003000e1e7c07f800b023e134a006c3390011)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15586 : (runProg 6 (evenMask 217) (s15586,get4 s15586 0) p15586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h85 h91 h94 h100 h103 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u101 := (R u104 (R u103 (R u71 Z2007 71) 103) 104)
  have u99 := (R u104 (R u103 (R u71 Z2010 71) 103) 104)
  have u111 := (R u104 (R u103 (R u71 Z2012 71) 103) 104)
  have u119 := (R u104 (R u103 (R u71 Z2013 71) 103) 104)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s15586 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5815 u43 43) u107 107) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1614,(R Z7143 u116 116),Z1614,Z1614⟩,Z3445,(R (R Z5373 u43 43) u107 107)⟩,⟨⟨Z456,Z6156,Z456,Z456⟩,⟨(R u121 Z2117 121),(R (R Z7755 u28 28) u101 101),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z4794 u76 76),(R (R Z5472 u91 91) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z6576 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2607 u116 116),Z4927,Z5575⟩,⟨⟨(R u7 Z1145 7),Z6848,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2950 121),(R Z5243 u117 117),(R Z5695 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1706 u99 99) u101 101),(R (R (R Z7275 u75 75) u99 99) u111 111),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,Z3725,Z5392⟩,⟨⟨Z547,(R (R Z6272 u77 77) u101 101),Z547,Z547⟩,⟨(R Z2187 u110 110),(R Z7792 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R Z4824 u76 76),(R (R Z5490 u91 91) u117 117)⟩,⟨⟨(R u84 Z905 84),(R Z6694 u116 116),(R u84 Z905 84),(R u84 Z905 84)⟩,Z2667,Z4966,Z5598⟩,⟨⟨(R u57 Z1242 57),(R Z6884 u75 75),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5277 u43 43) u107 107),(R (R Z5723 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5872 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1762 u100 100),(R (R Z7451 u28 28) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z4539 u117 117),(R Z5426 u91 91)⟩,⟨⟨Z652,(R Z6440 u111 111),Z652,Z652⟩,(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z4857 u76 76),Z5511⟩,⟨⟨(R u84 Z1004 84),Z6744,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5017 u117 117),Z5636⟩,⟨⟨Z1328,(R Z6903 u75 75),Z1328,Z1328⟩,(R (R Z3119 u116 116) u128 128),Z5300,Z5774⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6002 u99 99),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1924,(R (R Z7648 u28 28) u85 85),Z1924,Z1924⟩,(R (R Z4750 u76 76) u127 127),(R (R Z5448 u91 91) u100 100)⟩,⟨⟨(R u7 Z720 7),Z6500,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z2503 u110 110) u111 111) u128 128),(R Z4883 u76 76),Z5544⟩,⟨⟨Z1079,(R Z6790 u111 111),Z1079,Z1079⟩,(R Z2850 u39 39),(R Z5056 u127 127),(R (R (R Z5663 u43 43) u100 100) u107 107)⟩,⟨⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7049 u75 75),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z3322,Z5332,(R (R Z5797 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5819 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z7200 u75 75) u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z3505,(R Z5378 u117 117)⟩,⟨⟨Z476,(R Z6192 u75 75),Z476,Z476⟩,⟨Z2136,(R (R Z7765 u28 28) u119 119),Z2136,Z2136⟩,(R (R Z4799 u76 76) u91 91),(R (R (R Z5476 u43 43) u91 91) u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z6600 u119 119),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2612 u116 116),Z4947,Z5579⟩,⟨⟨Z1182,(R Z6854 u116 116),Z1182,Z1182⟩,(R u121 Z2955 121),(R Z5253 u100 100),(R Z5699 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5858 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1726,(R (R Z7300 u77 77) u99 99),Z1726,Z1726⟩,Z3823,Z5401⟩,⟨⟨Z553,Z6316,Z553,Z553⟩,⟨Z2254,(R Z7799 u99 99),Z2254,Z2254⟩,(R Z4836 u76 76),(R Z5496 u91 91)⟩,⟨⟨Z915,(R (R Z6712 u116 116) u119 119),Z915,Z915⟩,Z2672,Z4985,Z5615⟩,⟨⟨(R u121 Z1270 121),Z6888,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u57 Z3020 57),(R (R Z5283 u43 43) u107 107),(R Z5748 u117 117)⟩⟩,⟨⟨⟨Z247,Z5972,Z247,Z247⟩,⟨Z1820,(R Z7461 u99 99),Z1820,Z1820⟩,(R Z4679 u117 117),(R (R Z5431 u91 91) u100 100)⟩,⟨⟨Z663,(R Z6452 u85 85),Z663,Z663⟩,(R (R Z2294 u76 76) u100 100),(R Z4865 u76 76),Z5515⟩,⟨⟨(R u84 Z1013 84),(R (R Z6754 u28 28) u75 75),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u126 Z2809 126),(R (R Z5021 u43 43) u107 107),(R Z5642 u127 127)⟩,⟨⟨(R Z1340 u94 94),(R (R Z6925 u77 77) u99 99),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u126 (R u121 Z3157 121) 126),(R Z5307 u117 117),(R Z5783 u117 117)⟩⟩,⟨⟨⟨Z387,(R Z6020 u111 111),Z387,Z387⟩,⟨(R u104 Z1962 104),(R Z7693 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R (R Z4775 u43 43) u76 76) u107 107),(R (R Z5452 u91 91) u100 100)⟩,⟨⟨Z764,(R Z6528 u116 116),Z764,Z764⟩,(R u57 Z2518 57),(R (R Z4890 u76 76) u117 117),(R (R Z5552 u43 43) u107 107)⟩,⟨⟨Z1114,(R Z6808 u28 28),Z1114,Z1114⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5209 u91 91),(R (R (R Z5672 u43 43) u100 100) u107 107)⟩,⟨⟨(R (R (R Z1497 u77 77) u85 85) u94 94),(R Z7072 u28 28),(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,Z3357,Z5347,(R (R (R Z5801 u43 43) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1649,(R (R Z7220 u75 75) u99 99),Z1649,Z1649⟩,Z3521,(R (R Z5382 u43 43) u107 107)⟩,⟨⟨Z486,(R Z6236 u77 77),Z486,Z486⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7773 u111 111),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R Z4808 u76 76) u91 91),(R (R (R (R Z5480 u43 43) u91 91) u107 107) u127 127)⟩,⟨⟨Z882,(R Z6638 u99 99),Z882,Z882⟩,Z2623,(R Z4952 u91 91),(R (R Z5583 u117 117) u127 127)⟩,⟨⟨(R Z1203 u20 20),(R Z6861 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 Z2959 121),(R (R Z5257 u100 100) u127 127),(R (R Z5703 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5862 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1746,(R Z7366 u77 77),Z1746,Z1746⟩,Z3868,(R (R Z5414 u117 117) u127 127)⟩,⟨⟨Z561,(R Z6374 u99 99),Z561,Z561⟩,⟨Z2258,(R (R Z7828 u99 99) u116 116),Z2258,Z2258⟩,(R (R Z4844 u76 76) u100 100),(R Z5500 u91 91)⟩,⟨⟨(R Z942 u20 20),Z6717,(R Z942 u20 20),(R Z942 u20 20)⟩,Z2680,(R Z4997 u100 100),(R (R Z5619 u43 43) u107 107)⟩,⟨⟨(R Z1282 u91 91),Z6892,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u57 Z3033 57),(R Z5288 u117 117),(R (R Z5756 u43 43) u107 107)⟩⟩,⟨⟨⟨Z293,(R Z5982 u85 85),Z293,Z293⟩,⟨Z1827,(R Z7508 u85 85),Z1827,Z1827⟩,(R Z4738 u76 76),(R Z5436 u91 91)⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R (R Z6468 u85 85) u99 99),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,(R (R (R Z2347 u77 77) u101 101) u111 111),(R (R (R Z4869 u43 43) u76 76) u107 107),(R Z5522 u100 100)⟩,⟨⟨Z1025,(R (R Z6762 u75 75) u116 116),Z1025,Z1025⟩,(R u126 Z2816 126),Z5036,(R Z5646 u127 127)⟩,⟨⟨(R (R Z1365 u28 28) u155 155),(R Z6973 u85 85),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,Z3229,(R Z5312 u127 127),(R Z5787 u127 127)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z6040 u77 77),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z7740 u28 28) u119 119),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R Z4779 u76 76),(R Z5462 u91 91)⟩,⟨⟨Z775,(R Z6540 u28 28),Z775,Z775⟩,(R u121 Z2547 121),(R (R Z4894 u76 76) u117 117),Z5561⟩,⟨⟨(R (R Z1127 u85 85) u94 94),(R Z6818 u85 85),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,(R (R (R Z2926 u116 116) u119 119) u128 128),(R Z5215 u91 91),(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117)⟩,⟨⟨Z1557,(R Z7080 u116 116),Z1557,Z1557⟩,Z3384,(R Z5356 u100 100),(R (R Z5805 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5834 u117 117) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z7255 u28 28) u75 75) u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z3642,(R (R Z5387 u43 43) u107 107)⟩,⟨⟨(R Z492 u76 76),(R Z6252 u77 77),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z2171,(R (R Z7780 u99 99) u116 116),Z2171,Z2171⟩,(R Z4813 u76 76),(R (R Z5484 u91 91) u117 117)⟩,⟨⟨(R u84 Z901 84),(R (R Z6652 u99 99) u119 119),(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R (R Z2662 u99 99) u116 116) u119 119),(R (R (R Z4957 u43 43) u91 91) u107 107),(R (R (R Z5589 u43 43) u100 100) u107 107)⟩,⟨⟨Z1223,(R (R Z6868 u99 99) u119 119),Z1223,Z1223⟩,(R u121 Z2963 121),Z5270,(R (R Z5707 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5867 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1758,(R Z7425 u85 85),Z1758,Z1758⟩,(R Z4363 u91 91),(R (R (R Z5422 u43 43) u91 91) u107 107)⟩,⟨⟨Z620,Z6408,Z620,Z620⟩,⟨Z2262,(R (R Z7851 u116 116) u119 119),Z2262,Z2262⟩,(R (R (R Z4848 u76 76) u100 100) u127 127),(R (R (R Z5505 u91 91) u117 117) u127 127)⟩,⟨⟨(R u84 Z998 84),(R Z6732 u77 77),(R u84 Z998 84),(R u84 Z998 84)⟩,(R Z2692 u20 20),Z5006,(R (R Z5623 u43 43) u107 107)⟩,⟨⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6897,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5294 u117 117),(R (R (R Z5760 u43 43) u107 107) u127 127)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5992 u28 28),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1834,(R (R Z7595 u28 28) u116 116),Z1834,Z1834⟩,(R Z4745 u76 76),(R Z5441 u91 91)⟩,⟨⟨(R u7 Z710 7),(R (R Z6488 u85 85) u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2461,(R (R (R Z4873 u43 43) u76 76) u107 107),(R (R Z5531 u100 100) u127 127)⟩,⟨⟨Z1046,(R Z6783 u28 28),Z1046,Z1046⟩,Z2827,Z5042,Z5650⟩,⟨⟨(R u84 Z1438 84),(R Z7006 u111 111),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5322 u91 91),(R (R Z5793 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z436 u75 75) u77 77),(R Z6094 u116 116),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R (R (R Z7748 u28 28) u99 99) u101 101),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,(R Z4789 u76 76),(R Z5467 u91 91)⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z6554 u28 28),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4899 u76 76) u117 117),(R Z5565 u127 127)⟩,⟨⟨(R u7 Z1137 7),(R Z6844 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2946 57),Z5227,(R Z5691 u100 100)⟩,⟨⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z7133 u28 28),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,Z3422,(R Z5361 u100 100),(R (R Z5809 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5816 u43 43) u107 107) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z7192 u28 28) u75 75),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z3498,Z5375⟩,⟨⟨Z459,(R Z6168 u119 119),Z459,Z459⟩,⟨(R u121 Z2119 121),(R (R (R Z7757 u28 28) u101 101) u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z4796 u76 76),(R (R (R Z5473 u43 43) u91 91) u107 107)⟩,⟨⟨(R u1 Z828 1),(R Z6580 u101 101),(R u1 Z828 1),(R u1 Z828 1)⟩,(R Z2608 u116 116),Z4935,(R Z5576 u127 127)⟩,⟨⟨(R u7 Z1146 7),(R Z6849 u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2951 121),Z5245,(R Z5696 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5855,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1712,(R (R (R Z7276 u75 75) u99 99) u116 116),Z1712,Z1712⟩,Z3754,Z5395⟩,⟨⟨Z548,(R (R Z6284 u77 77) u111 111),Z548,Z548⟩,⟨(R Z2188 u110 110),(R Z7793 u119 119),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R Z4825 u76 76) u127 127),(R (R Z5493 u91 91) u127 127)⟩,⟨⟨(R u84 Z906 84),(R (R Z6704 u111 111) u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2668,Z4977,(R (R Z5599 u43 43) u107 107)⟩,⟨⟨(R u57 Z1248 57),(R Z6885 u77 77),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z5278 u43 43) u107 107),Z5733⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5954,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1763,(R (R Z7452 u28 28) u119 119),Z1763,Z1763⟩,Z4543,(R (R Z5427 u91 91) u117 117)⟩,⟨⟨Z653,(R Z6442 u116 116),Z653,Z653⟩,(R (R Z2291 u76 76) u107 107),(R (R (R Z4859 u43 43) u76 76) u107 107),(R (R Z5512 u43 43) u107 107)⟩,⟨⟨(R u84 Z1007 84),(R Z6745 u111 111),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z5018,(R Z5637 u127 127)⟩,⟨⟨(R Z1336 u94 94),(R (R Z6905 u75 75) u85 85),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R Z3120 u128 128),Z5301,(R Z5779 u117 117)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6008 u101 101),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R Z7650 u28 28) u85 85) u116 116),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R (R Z4769 u76 76) u91 91),(R (R Z5449 u91 91) u100 100)⟩,⟨⟨(R u7 Z722 7),(R Z6506 u99 99),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2507,(R Z4887 u76 76),Z5545⟩,⟨⟨Z1082,(R Z6791 u116 116),Z1082,Z1082⟩,Z2878,Z5200,(R Z5666 u100 100)⟩,⟨⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z7051 u75 75) u116 116),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z3326,(R Z5336 u117 117),(R (R (R Z5798 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5820,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1637,(R (R Z7203 u75 75) u85 85),Z1637,Z1637⟩,Z3506,Z5379⟩,⟨⟨Z483,(R (R Z6212 u75 75) u101 101),Z483,Z483⟩,⟨Z2145,(R (R (R Z7768 u28 28) u116 116) u119 119),Z2145,Z2145⟩,(R (R Z4800 u76 76) u91 91),(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117)⟩,⟨⟨(R u65 Z847 65),(R Z6602 u99 99),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2613,Z4949,(R Z5580 u127 127)⟩,⟨⟨Z1184,(R Z6855 u119 119),Z1184,Z1184⟩,(R u121 Z2956 121),(R (R Z5254 u100 100) u117 117),(R Z5700 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5859 u117 117) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1729,(R (R Z7354 u28 28) u77 77),Z1729,Z1729⟩,Z3824,Z5403⟩,⟨⟨Z555,(R Z6328 u101 101),Z555,Z555⟩,⟨Z2255,(R (R Z7801 u99 99) u116 116),Z2255,Z2255⟩,(R (R Z4837 u76 76) u127 127),(R Z5497 u91 91)⟩,⟨⟨Z917,Z6713,Z917,Z917⟩,Z2674,Z4989,(R Z5616 u127 127)⟩,⟨⟨(R u121 Z1271 121),(R Z6889 u85 85),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u57 Z3022 57),(R (R (R Z5284 u43 43) u107 107) u127 127),(R Z5752 u127 127)⟩⟩,⟨⟨⟨Z267,Z5974,Z267,Z267⟩,⟨Z1821,(R Z7466 u116 116),Z1821,Z1821⟩,Z4683,(R Z5433 u91 91)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z6456 u28 28) u85 85),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,Z2310,(R Z4866 u76 76),Z5516⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6755 u75 75),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u126 Z2812 126),(R (R Z5023 u43 43) u107 107),(R Z5643 u117 117)⟩,⟨⟨Z1358,Z6937,Z1358,Z1358⟩,(R u126 Z3197 126),(R Z5308 u117 117),(R Z5784 u117 117)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z6022 u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u104 Z1963 104),Z7701,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R Z4776 u76 76),(R (R (R Z5453 u91 91) u100 100) u127 127)⟩,⟨⟨Z770,(R Z6532 u119 119),Z770,Z770⟩,(R u121 Z2535 121),(R Z4891 u76 76),(R (R Z5557 u43 43) u107 107)⟩,⟨⟨Z1118,(R Z6811 u99 99),Z1118,Z1118⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z5210 u91 91) u100 100),(R (R (R Z5673 u43 43) u100 100) u107 107)⟩,⟨⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z7073,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,Z3359,Z5350,(R (R Z5802 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5831 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z7227 u75 75) u85 85),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z3545,(R (R Z5383 u43 43) u107 107)⟩,⟨⟨(R Z488 u76 76),(R Z6240 u77 77),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7774 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R (R Z4810 u76 76) u91 91),(R Z5481 u91 91)⟩,⟨⟨(R u84 Z892 84),(R (R Z6644 u99 99) u111 111),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2632,(R Z4953 u91 91),Z5584⟩,⟨⟨(R Z1205 u20 20),(R Z6865 u99 99),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u121 Z2960 121),(R (R Z5259 u43 43) u107 107),(R (R (R Z5704 u100 100) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5863 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1755,(R (R (R Z7381 u77 77) u99 99) u116 116),Z1755,Z1755⟩,(R Z4239 u117 117),Z5415⟩,⟨⟨Z564,(R Z6394 u116 116),Z564,Z564⟩,⟨Z2259,(R (R (R Z7830 u99 99) u111 111) u116 116),Z2259,Z2259⟩,(R (R (R Z4845 u76 76) u100 100) u117 117),(R Z5501 u91 91)⟩,⟨⟨(R u84 Z947 84),(R Z6719 u85 85),(R u84 Z947 84),(R u84 Z947 84)⟩,Z2683,(R Z5000 u100 100),(R (R Z5620 u43 43) u107 107)⟩,⟨⟨Z1288,Z6893,Z1288,Z1288⟩,(R u121 Z3046 121),Z5289,(R (R (R Z5757 u43 43) u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5984 u85 85),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1828,Z7518,Z1828,Z1828⟩,(R (R Z4739 u76 76) u100 100),(R Z5437 u91 91)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R (R Z6472 u85 85) u101 101),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,Z2404,(R (R (R Z4870 u43 43) u76 76) u107 107),(R (R (R Z5523 u43 43) u100 100) u107 107)⟩,⟨⟨Z1032,(R Z6764 u77 77),Z1032,Z1032⟩,(R u126 Z2818 126),Z5037,(R Z5647 u117 117)⟩,⟨⟨(R u84 Z1431 84),(R Z6978 u85 85),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z3230,(R (R (R Z5318 u43 43) u91 91) u107 107),(R Z5788 u127 127)⟩⟩,⟨⟨⟨(R u1 Z404 1),(R Z6062 u28 28),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z7742 u28 28) u101 101),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R Z4782 u76 76),(R (R (R Z5464 u43 43) u91 91) u107 107)⟩,⟨⟨Z777,(R (R Z6542 u28 28) u99 99),Z777,Z777⟩,(R u121 Z2548 121),(R Z4895 u76 76),(R Z5562 u117 117)⟩,⟨⟨(R Z1128 u94 94),(R Z6839 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u57 Z2940 57),(R (R Z5218 u91 91) u117 117),(R (R (R Z5677 u43 43) u100 100) u107 107)⟩,⟨⟨Z1560,(R Z7128 u28 28),Z1560,Z1560⟩,Z3385,(R Z5358 u100 100),(R (R (R Z5806 u43 43) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5836 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z1672 1),(R (R (R Z7256 u28 28) u75 75) u119 119),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3645,(R (R Z5388 u43 43) u107 107)⟩,⟨⟨Z514,(R (R Z6256 u28 28) u77 77),Z514,Z514⟩,⟨Z2177,(R (R Z7781 u99 99) u119 119),Z2177,Z2177⟩,(R (R Z4814 u76 76) u100 100),(R Z5485 u91 91)⟩,⟨⟨(R u84 Z902 84),(R (R Z6664 u101 101) u111 111),(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z2663 u99 99) u116 116),(R Z4961 u91 91),(R Z5591 u100 100)⟩,⟨⟨(R u84 Z1226 84),(R (R Z6872 u101 101) u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u121 Z2964 121),Z5271,Z5715⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5868 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1759 u100 100),(R Z7444 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z4405 u117 117),(R Z5423 u91 91)⟩,⟨⟨Z621,Z6416,Z621,Z621⟩,(R Z2265 u43 43),(R Z4849 u76 76),(R Z5506 u91 91)⟩,⟨⟨(R u84 Z999 84),Z6733,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2731,Z5010,(R (R (R Z5624 u43 43) u107 107) u127 127)⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6898 u111 111),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5296,(R Z5764 u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5996,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1838,(R Z7598 u99 99),Z1838,Z1838⟩,(R Z4746 u76 76),(R (R Z5443 u91 91) u100 100)⟩,⟨⟨(R u7 Z714 7),(R (R Z6492 u85 85) u119 119),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R Z4874 u43 43) u76 76) u107 107),Z5532⟩,⟨⟨Z1049,Z6785,Z1049,Z1049⟩,Z2830,Z5049,(R Z5651 u127 127)⟩,⟨⟨(R (R Z1443 u76 76) u91 91),(R Z7038 u75 75),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z5323 u91 91) u117 117),(R (R Z5794 u43 43) u107 107)⟩⟩,⟨⟨⟨Z440,(R Z6100 u119 119),Z440,Z440⟩,⟨Z2083,(R (R Z7750 u28 28) u99 99),Z2083,Z2083⟩,(R (R (R Z4790 u43 43) u76 76) u107 107),(R Z5468 u91 91)⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z6560 u28 28) u111 111),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4901 u76 76),(R Z5571 u127 127)⟩,⟨⟨(R u7 Z1139 7),(R (R Z6845 u28 28) u111 111),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2947 57),(R Z5231 u117 117),(R (R Z5692 u100 100) u127 127)⟩,⟨⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R Z7135 u28 28) u116 116),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,Z3425,(R (R Z5364 u43 43) u107 107),(R (R (R Z5810 u43 43) u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5817,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z7195 u75 75) u99 99),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z3501,Z5376⟩,⟨⟨Z472,(R (R Z6172 u75 75) u77 77),Z472,Z472⟩,⟨(R u121 Z2126 121),(R (R Z7763 u28 28) u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z4797 u76 76),(R (R (R Z5474 u43 43) u91 91) u107 107)⟩,⟨⟨(R u1 Z830 1),(R Z6592 u111 111),(R u1 Z830 1),(R u1 Z830 1)⟩,(R Z2610 u116 116),(R (R Z4943 u43 43) u107 107),(R Z5577 u117 117)⟩,⟨⟨(R u7 Z1148 7),Z6852,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2953 121),(R (R (R Z5249 u43 43) u100 100) u107 107),(R (R Z5697 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5856 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1723,(R (R (R Z7277 u75 75) u99 99) u119 119),Z1723,Z1723⟩,Z3756,Z5398⟩,⟨⟨Z550,(R (R Z6288 u77 77) u116 116),Z550,Z550⟩,⟨Z2242,(R (R Z7794 u111 111) u116 116),Z2242,Z2242⟩,(R (R (R Z4829 u43 43) u76 76) u107 107),(R Z5494 u91 91)⟩,⟨⟨Z908,(R (R Z6708 u111 111) u119 119),Z908,Z908⟩,Z2669,(R Z4978 u127 127),Z5606⟩,⟨⟨(R u57 Z1254 57),Z6886,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z3018,(R (R (R Z5281 u43 43) u107 107) u117 117),Z5736⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5956,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1764 u100 100),Z7457,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z4551 u127 127),(R Z5428 u91 91)⟩,⟨⟨Z654,(R Z6446 u119 119),Z654,Z654⟩,(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z4862 u76 76),Z5513⟩,⟨⟨(R u84 Z1008 84),(R Z6746 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z5019,(R Z5639 u117 117)⟩,⟨⟨(R Z1337 u94 94),(R Z6906 u75 75),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R Z3123 u116 116) u128 128),Z5304,Z5780⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6014,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z7652 u85 85),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R Z4770 u76 76),(R (R (R Z5450 u91 91) u100 100) u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z6512 u101 101),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u57 Z2509 57),(R (R Z4888 u76 76) u127 127),Z5549⟩,⟨⟨Z1088,(R Z6794 u85 85),Z1088,Z1088⟩,Z2885,Z5203,(R Z5667 u100 100)⟩,⟨⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7059 u77 77),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z3351,Z5338,(R (R Z5799 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5824 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1638,(R Z7204 u75 75),Z1638,Z1638⟩,Z3517,Z5380⟩,⟨⟨Z484,(R (R Z6224 u75 75) u111 111),Z484,Z484⟩,⟨Z2151,(R Z7769 u99 99),Z2151,Z2151⟩,(R (R (R Z4801 u76 76) u91 91) u100 100),(R (R (R Z5478 u43 43) u91 91) u107 107)⟩,⟨⟨(R Z859 u85 85),(R Z6622 u116 116),(R Z859 u85 85),(R Z859 u85 85)⟩,Z2619,Z4950,(R Z5581 u117 117)⟩,⟨⟨Z1197,(R Z6856 u99 99),Z1197,Z1197⟩,(R u121 Z2957 121),(R Z5255 u100 100),(R (R Z5701 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1743,(R (R (R Z7355 u28 28) u77 77) u99 99),Z1743,Z1743⟩,Z3854,Z5409⟩,⟨⟨Z557,(R Z6340 u111 111),Z557,Z557⟩,⟨Z2256,(R Z7813 u116 116),Z2256,Z2256⟩,(R (R (R (R Z4840 u43 43) u76 76) u100 100) u107 107),(R (R Z5498 u91 91) u127 127)⟩,⟨⟨(R Z938 u20 20),(R Z6715 u77 77),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2677,(R Z4990 u127 127),(R (R Z5617 u43 43) u107 107)⟩,⟨⟨(R u121 Z1279 121),Z6890,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 Z3029 57),Z5285,(R (R Z5754 u43 43) u107 107)⟩⟩,⟨⟨⟨Z268,Z5976,Z268,Z268⟩,⟨Z1822,(R (R Z7471 u99 99) u111 111),Z1822,Z1822⟩,(R Z4691 u127 127),(R (R (R Z5434 u43 43) u91 91) u107 107)⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R Z6460 u85 85),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,Z2313,(R (R Z4867 u76 76) u127 127),(R Z5517 u117 117)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6760 u75 75),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u126 Z2813 126),(R (R Z5027 u43 43) u107 107),Z5644⟩,⟨⟨(R (R Z1363 u28 28) u155 155),(R Z6939 u99 99),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u126 Z3204 126),(R (R Z5309 u117 117) u127 127),(R (R Z5785 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z6026 u119 119),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u104 Z1966 104),(R (R Z7735 u28 28) u101 101),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R Z4777 u76 76),(R Z5454 u91 91)⟩,⟨⟨Z771,(R Z6536 u28 28),Z771,Z771⟩,(R u121 Z2541 121),(R Z4892 u76 76),(R (R (R Z5558 u43 43) u107 107) u127 127)⟩,⟨⟨(R (R Z1123 u85 85) u94 94),(R Z6815 u111 111),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z5212 u91 91),(R (R (R Z5674 u43 43) u100 100) u107 107)⟩,⟨⟨Z1553,(R Z7075 u99 99),Z1553,Z1553⟩,Z3373,(R Z5353 u100 100),(R (R (R Z5803 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5832 u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z7248 u28 28) u75 75),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z3546,(R (R Z5385 u43 43) u107 107)⟩,⟨⟨(R Z489 u76 76),(R Z6244 u77 77),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7778 u99 99),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R (R Z4811 u76 76) u91 91),(R Z5482 u91 91)⟩,⟨⟨(R u84 Z894 84),(R (R Z6646 u99 99) u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R (R Z2660 u99 99) u116 116) u119 119),(R (R Z4954 u91 91) u100 100),(R Z5585 u127 127)⟩,⟨⟨(R u84 Z1219 84),(R (R Z6866 u99 99) u111 111),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u121 Z2961 121),Z5266,(R Z5705 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5864 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1756,(R (R Z7393 u77 77) u116 116),Z1756,Z1756⟩,(R (R Z4279 u43 43) u107 107),(R Z5417 u127 127)⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z6400 u119 119),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z2260,(R (R Z7838 u101 101) u116 116),Z2260,Z2260⟩,(R (R Z4846 u76 76) u100 100),(R (R Z5502 u91 91) u127 127)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z6720,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,(R Z2688 u20 20),(R (R Z5001 u100 100) u127 127),(R (R (R Z5621 u43 43) u107 107) u117 117)⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6894 u99 99),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),Z5290,(R (R Z5758 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5988,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1832,(R Z7527 u28 28),Z1832,Z1832⟩,(R Z4741 u76 76),(R Z5438 u91 91)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z6484 u85 85) u111 111),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R (R Z2427 u39 39) u43 43),(R (R (R Z4871 u43 43) u76 76) u107 107),(R Z5525 u100 100)⟩,⟨⟨Z1038,(R (R Z6769 u28 28) u77 77),Z1038,Z1038⟩,(R Z2821 u117 117),Z5040,(R Z5648 u117 117)⟩,⟨⟨Z1433,Z6988,Z1433,Z1433⟩,Z3231,(R Z5319 u91 91),(R (R Z5790 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z405 1),(R Z6074 u99 99),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z7744 u28 28),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,(R (R Z4783 u76 76) u127 127),(R Z5465 u91 91)⟩,⟨⟨Z800,(R (R Z6546 u28 28) u101 101),Z800,Z800⟩,Z2560,(R (R Z4897 u76 76) u127 127),Z5563⟩,⟨⟨(R u7 Z1132 7),(R (R Z6841 u28 28) u99 99),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2941 57),(R Z5220 u91 91),(R (R (R Z5678 u43 43) u100 100) u107 107)⟩,⟨⟨Z1566,(R Z7129 u28 28),Z1566,Z1566⟩,Z3386,(R (R Z5359 u100 100) u117 117),(R (R (R Z5807 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5838,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z1694 65),(R (R Z7258 u75 75) u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3649,(R (R (R Z5389 u43 43) u107 107) u127 127)⟩,⟨⟨(R Z515 u43 43),(R Z6260 u77 77),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z2183 u110 110),(R Z7783 u101 101),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R (R (R Z4817 u43 43) u76 76) u107 107),(R (R Z5487 u91 91) u127 127)⟩,⟨⟨(R u84 Z903 84),(R (R Z6668 u101 101) u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R (R Z2664 u99 99) u116 116) u119 119),(R Z4964 u91 91),(R Z5596 u100 100)⟩,⟨⟨Z1235,(R Z6879 u116 116),Z1235,Z1235⟩,(R u126 (R u121 Z2992 121) 126),(R Z5273 u117 117),(R (R Z5717 u43 43) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5869 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1760 u100 100),(R Z7449 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z4407 u117 117),(R Z5424 u91 91)⟩,⟨⟨Z623,(R Z6422 u99 99),Z623,Z623⟩,Z2280,(R Z4853 u76 76),(R (R Z5508 u91 91) u127 127)⟩,⟨⟨(R u84 Z1001 84),(R Z6738 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2735,Z5015,(R Z5631 u127 127)⟩,⟨⟨Z1316,(R Z6899 u116 116),Z1316,Z1316⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5298,Z5765⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),Z5998,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1879,(R Z7603 u116 116),Z1879,Z1879⟩,(R Z4748 u76 76),(R (R (R (R Z5445 u43 43) u91 91) u100 100) u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z6494 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z4875 u43 43) u76 76) u107 107) u127 127),Z5540⟩,⟨⟨Z1076,(R Z6786 u99 99),Z1076,Z1076⟩,Z2836,(R Z5052 u117 117),(R Z5652 u127 127)⟩,⟨⟨Z1459,(R (R Z7043 u28 28) u75 75),Z1459,Z1459⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z5325 u91 91),(R (R (R Z5795 u43 43) u107 107) u127 127)⟩⟩,⟨⟨⟨Z452,(R Z6130 u28 28),Z452,Z452⟩,⟨(R u57 Z2089 57),(R (R (R Z7751 u28 28) u99 99) u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z4792 u76 76),(R (R Z5469 u91 91) u117 117)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z6562 u28 28) u116 116),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4902 u76 76) u127 127),(R Z5573 u117 117)⟩,⟨⟨(R u7 Z1141 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5233,(R Z5693 u100 100)⟩,⟨⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R Z7138 u99 99),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,Z3427,Z5368,(R (R (R Z5812 u43 43) u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5818,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7198 u75 75),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,Z3503,Z5377⟩,⟨⟨Z473,(R (R Z6188 u75 75) u85 85),Z473,Z473⟩,⟨(R u121 Z2128 121),(R (R Z7764 u28 28) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z4798 u76 76) u127 127),(R (R (R Z5475 u43 43) u91 91) u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z6596 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2611,Z4946,Z5578⟩,⟨⟨(R u7 Z1149 7),(R Z6853 u111 111),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2954 121),(R Z5251 u100 100),(R (R Z5698 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5857 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1724,(R Z7298 u77 77),Z1724,Z1724⟩,Z3800,(R Z5399 u117 117)⟩,⟨⟨Z551,(R (R Z6292 u77 77) u119 119),Z551,Z551⟩,⟨Z2253,(R (R Z7796 u116 116) u119 119),Z2253,Z2253⟩,(R Z4832 u76 76),(R (R Z5495 u91 91) u117 117)⟩,⟨⟨Z910,(R (R Z6710 u116 116) u119 119),Z910,Z910⟩,Z2671,(R (R Z4982 u43 43) u107 107),(R (R Z5608 u43 43) u107 107)⟩,⟨⟨(R u121 Z1268 121),Z6887,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u57 Z3019 57),(R (R Z5282 u43 43) u107 107),Z5741⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5968 u77 77),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1788 u39 39),(R Z7459 u116 116),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z4615 u43 43) u107 107),(R Z5429 u91 91)⟩,⟨⟨Z657,(R Z6448 u119 119),Z657,Z657⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z4863 u76 76),Z5514⟩,⟨⟨(R u84 Z1010 84),(R Z6749 u75 75),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5020 u127 127),Z5641⟩,⟨⟨(R Z1339 u94 94),(R Z6923 u77 77),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u126 (R u121 Z3156 121) 126),Z5305,(R Z5782 u127 127)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6016,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z7656 u85 85),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R (R Z4772 u76 76) u100 100),(R (R Z5451 u91 91) u100 100)⟩,⟨⟨Z758,(R Z6524 u111 111),Z758,Z758⟩,(R u57 Z2512 57),(R Z4889 u76 76),(R Z5550 u127 127)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6795,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z5206,(R Z5670 u100 100)⟩,⟨⟨(R (R Z1495 u85 85) u94 94),(R (R Z7061 u77 77) u99 99),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,Z3352,(R (R Z5343 u43 43) u107 107),(R (R Z5800 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5828 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1640,(R (R Z7217 u28 28) u75 75),Z1640,Z1640⟩,Z3519,(R Z5381 u127 127)⟩,⟨⟨Z485,(R (R Z6232 u75 75) u119 119),Z485,Z485⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7772,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),(R (R (R Z5479 u43 43) u91 91) u107 107)⟩,⟨⟨Z864,(R (R Z6632 u99 99) u101 101),Z864,Z864⟩,Z2620,(R Z4951 u127 127),(R Z5582 u117 117)⟩,⟨⟨Z1202,Z6859,Z1202,Z1202⟩,(R u121 Z2958 121),(R Z5256 u100 100),(R (R Z5702 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5861 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1744,(R (R Z7358 u28 28) u77 77),Z1744,Z1744⟩,Z3866,(R Z5413 u117 117)⟩,⟨⟨Z559,(R Z6364 u28 28),Z559,Z559⟩,⟨Z2257,(R (R (R Z7821 u99 99) u101 101) u116 116),Z2257,Z2257⟩,(R (R Z4843 u76 76) u100 100),(R (R Z5499 u91 91) u117 117)⟩,⟨⟨(R Z940 u20 20),Z6716,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2678,(R (R (R Z4993 u43 43) u100 100) u107 107),(R (R Z5618 u43 43) u107 107)⟩,⟨⟨(R u121 Z1280 121),(R Z6891 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z3031 57),Z5287,(R (R Z5755 u43 43) u107 107)⟩⟩,⟨⟨⟨Z290,Z5978,Z290,Z290⟩,⟨Z1826,(R (R Z7472 u99 99) u116 116),Z1826,Z1826⟩,(R (R Z4736 u76 76) u91 91),(R Z5435 u91 91)⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R (R Z6466 u85 85) u99 99),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z4868 u43 43) u76 76) u107 107),Z5519⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R (R Z6761 u75 75) u111 111),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u126 Z2815 126),(R (R (R Z5028 u43 43) u107 107) u127 127),Z5645⟩,⟨⟨(R (R Z1364 u28 28) u155 155),Z6955,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z5310,Z5786⟩⟩,⟨⟨⟨(R u1 Z396 1),(R Z6028 u119 119),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1975 u101 101) u110 110),(R Z7737 u28 28),(R (R Z1975 u101 101) u110 110),(R (R Z1975 u101 101) u110 110)⟩,(R Z4778 u76 76),(R (R (R Z5455 u43 43) u91 91) u107 107)⟩,⟨⟨Z774,(R Z6538 u28 28),Z774,Z774⟩,(R u121 Z2542 121),(R (R Z4893 u76 76) u127 127),Z5560⟩,⟨⟨(R (R Z1124 u85 85) u94 94),(R Z6817 u119 119),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,(R u104 Z2920 104),(R (R (R Z5213 u43 43) u91 91) u107 107),(R (R (R Z5675 u43 43) u100 100) u107 107)⟩,⟨⟨Z1554,Z7078,Z1554,Z1554⟩,Z3382,(R (R (R Z5354 u43 43) u100 100) u107 107),(R (R Z5804 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5833 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z7253 u28 28) u75 75),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z3613,(R (R (R Z5386 u43 43) u107 107) u117 117)⟩,⟨⟨(R Z490 u76 76),(R (R Z6248 u77 77) u85 85),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z2166,(R (R Z7779 u99 99) u111 111),Z2166,Z2166⟩,(R (R (R Z4812 u76 76) u91 91) u127 127),(R Z5483 u91 91)⟩,⟨⟨Z899,(R (R Z6650 u99 99) u119 119),Z899,Z899⟩,(R (R Z2661 u116 116) u119 119),(R Z4956 u91 91),(R Z5586 u127 127)⟩,⟨⟨(R u84 Z1221 84),(R (R Z6867 u99 99) u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u121 Z2962 121),(R (R Z5268 u43 43) u107 107),(R (R Z5706 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1757,(R Z7413 u28 28),Z1757,Z1757⟩,(R Z4361 u91 91),(R (R Z5419 u91 91) u100 100)⟩,⟨⟨Z609,(R Z6404 u85 85),Z609,Z609⟩,⟨Z2261,(R (R Z7849 u111 111) u116 116),Z2261,Z2261⟩,(R (R Z4847 u76 76) u100 100),(R (R Z5504 u91 91) u117 117)⟩,⟨⟨(R u84 Z997 84),(R Z6731 u75 75),(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z2689 u20 20),Z5002,(R (R Z5622 u43 43) u107 107)⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6895 u101 101),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z3071,Z5293,(R (R Z5759 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5990 u28 28),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1833,(R Z7593 u28 28),Z1833,Z1833⟩,(R (R (R Z4742 u43 43) u76 76) u107 107),(R (R Z5439 u91 91) u117 117)⟩,⟨⟨(R u7 Z707 7),(R (R Z6486 u85 85) u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2454,(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),(R Z5530 u100 100)⟩,⟨⟨Z1044,(R (R Z6777 u77 77) u116 116),Z1044,Z1044⟩,Z2826,(R Z5041 u127 127),(R (R Z5649 u117 117) u127 127)⟩,⟨⟨(R u84 Z1435 84),(R Z6997 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z5320 u91 91),(R (R Z5791 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z6080 u101 101),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u104 Z2070 104),(R (R Z7745 u28 28) u111 111),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R (R Z4787 u76 76) u100 100),(R Z5466 u91 91)⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z6548 u28 28) u101 101),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,Z2576,(R (R Z4898 u76 76) u117 117),Z5564⟩,⟨⟨(R u7 Z1135 7),(R (R Z6842 u28 28) u101 101),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2945 57),(R (R Z5221 u91 91) u127 127),(R (R (R (R Z5679 u43 43) u100 100) u107 107) u127 127)⟩,⟨⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R Z7130 u28 28) u99 99),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,Z3388,(R Z5360 u100 100),(R (R Z5808 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5853 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z1695 65),(R Z7261 u75 75),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3663,Z5390⟩,⟨⟨(R Z519 u43 43),(R Z6264 u77 77),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z2185 u110 110),(R Z7791 u111 111),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R (R Z4822 u76 76) u117 117),(R Z5489 u91 91)⟩,⟨⟨(R u84 Z904 84),(R (R Z6672 u101 101) u119 119),(R u84 Z904 84),(R u84 Z904 84)⟩,(R (R Z2665 u99 99) u119 119),(R (R Z4965 u91 91) u127 127),(R (R Z5597 u100 100) u127 127)⟩,⟨⟨(R u57 Z1239 57),(R (R Z6881 u111 111) u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 (R u121 Z2996 121) 126),Z5275,(R (R Z5719 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R Z5871 u117 117) u127 127),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R Z1761 u100 100),(R (R Z7450 u28 28) u111 111),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z4531,(R Z5425 u91 91)⟩,⟨⟨Z625,(R Z6428 u101 101),Z625,Z625⟩,(R (R Z2289 u100 100) u107 107),(R Z4854 u76 76),(R Z5509 u100 100)⟩,⟨⟨(R u84 Z1002 84),Z6739,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2738,Z5016,Z5632⟩,⟨⟨Z1322,(R Z6900 u119 119),Z1322,Z1322⟩,(R (R Z3118 u116 116) u128 128),(R Z5299 u117 117),Z5772⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6000,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1897 u39 39),(R Z7639 u85 85),(R Z1897 u39 39),(R Z1897 u39 39)⟩,(R Z4749 u76 76),(R (R Z5446 u91 91) u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z6496 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u104 Z2498 104),(R Z4877 u76 76),(R (R Z5542 u43 43) u107 107)⟩,⟨⟨Z1077,Z6789,Z1077,Z1077⟩,Z2843,Z5054,(R Z5661 u100 100)⟩,⟨⟨Z1461,(R Z7044 u75 75),Z1461,Z1461⟩,Z3318,(R (R Z5326 u91 91) u127 127),(R (R Z5796 u43 43) u107 107)⟩⟩,⟨⟨⟨Z453,(R Z6132 u28 28),Z453,Z453⟩,⟨(R u121 Z2115 121),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z4793 u76 76),(R Z5471 u91 91)⟩,⟨⟨(R u1 Z814 1),(R (R Z6566 u28 28) u119 119),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2596,(R (R Z4903 u76 76) u127 127),Z5574⟩,⟨⟨(R u7 Z1143 7),(R (R Z6847 u28 28) u119 119),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2949 121),(R (R Z5238 u43 43) u107 107),(R (R Z5694 u100 100) u117 117)⟩,⟨⟨Z1606,Z7141,Z1606,Z1606⟩,Z3443,Z5371,(R (R Z5814 u43 43) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15586 ok15586)
