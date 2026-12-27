import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s28658 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85768350007324) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 1035953265466703944) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839618) (lf 1130525565817438282) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 141303956054201)) (node (node (lf 112711552835717) (lf 9150611975841031946284) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 1103469878763061256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48384216547396) (lf 828755799320117260) (lf 48384216547396) (lf 48384216547396)) (lf 3178785)) (node (node (lf 117108257235091) (lf 116561118134336) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702701) (lf 1130534358286712852) (lf 11879702701) (lf 11879702701)) (node (lf 53332622901280) (lf 855785095276511268) (lf 53332622901280) (lf 53332622901280)) (lf 1116994970222804999)) (node (node (lf 7969822190145161576596) (lf 954865382027067450) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564735) (lf 137999715991588) (lf 1564735) (lf 1564735)) (lf 1957999) (lf 8412580072309605793816))) (node (node (node (lf 1597587) (lf 8486529180390187106332) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 8486529206778466173004) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 6493920521460625080328) (lf 58829979639883) (lf 58829979639883)) (lf 7986733119)) (node (node (lf 81605370723245044590002182) (lf 9150422829054728552500) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 1130514566271811592) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967054487) (lf 720657311219318804) (lf 14967054487) (lf 14967054487)) (lf 3178801)) (node (node (lf 7822230220957885309074) (lf 116561923440716) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3959857203) (lf 134700241584150) (lf 3959857203) (lf 3959857203)) (node (lf 57181383442468) (lf 101166479114282) (lf 57181383442468) (lf 57181383442468)) (lf 125351439925259)) (node (node (lf 17594132414484) (lf 105560230395968) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362584096) (lf 1103478677137915946) (lf 4362584096) (lf 4362584096)) (lf 62129856913457) (lf 954846690329395224))) (node (node (node (lf 10000375941) (lf 7084387488397454164012) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 9150621005030519259220) (lf 99517413499013) (lf 99517413499013)) (node (lf 42336164282380) (lf 7010528434717234380808) (lf 42336164282380) (lf 42336164282380)) (lf 3260675)) (node (node (lf 10805715081) (lf 8043735278220454035508) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 1130491476795719692) (lf 1433647) (lf 1433647)) (node (lf 66526963769417) (lf 828753600967917590) (lf 66526963769417) (lf 66526963769417)) (lf 3342697)) (node (node (lf 18143619768341) (lf 126458467762266) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557064724) (lf 16845176858) (lf 3557064724) (lf 3557064724)) (node (lf 16577847527) (lf 882809987549134910) (lf 16577847527) (lf 16577847527)) (lf 774702703623634968)) (node (node (lf 4228112411) (lf 1026926274868412480) (lf 4228112411) (lf 4228112411)) (node (lf 1153027619828400288) (lf 1130522265537675312) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 679987) (lf 8855473066865280729112))) (node (node (node (lf 83572548509828) (lf 1116987273641525292) (lf 83572548509828) (lf 83572548509828)) (node (lf 11879637129) (lf 1117024657037197408) (lf 11879637129) (lf 11879637129)) (node (lf 1671312) (lf 7969660049559096819724) (lf 1671312) (lf 1671312)) (lf 3244303)) (node (node (lf 14161191059) (lf 9150620987438333214772) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 1130534357749841932) (lf 12819226795) (lf 12819226795)) (node (lf 137453853434066) (lf 118759604551706) (lf 137453853434066) (lf 137453853434066)) (lf 981883680853491723)) (node (node (lf 101715631349911) (lf 16107044970) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711688377) (lf 134700912672800) (lf 16711688377) (lf 16711688377)) (lf 13282160193960349040712) (lf 105563317338136)) (node (node (lf 53330676293657) (lf 1035940071326974024) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042021443) (lf 138004682702958) (lf 55531042021443) (lf 55531042021443)) (lf 9224480056518695862450) (lf 10469769244)))) (node (node (node (node (lf 286727) (lf 9150503880653881835548) (lf 286727) (lf 286727)) (node (lf 3422904355) (lf 126450951569480) (lf 3422904355) (lf 3422904355)) (node (lf 1026937276964839556) (lf 1103503968992739416) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1121531563521802424)) (node (node (lf 918828891648401540) (lf 1116987273641803820) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816082665643) (lf 1103473177297993736) (lf 102816082665643) (lf 102816082665643)) (node (lf 48384216432660) (lf 101164465848332) (lf 48384216432660) (lf 48384216432660)) (lf 3195173)) (node (node (lf 86321931657349) (lf 126456722931776) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607919) (lf 1130494776001740822) (lf 132504104607919) (lf 132504104607919)) (node (lf 6913040483) (lf 828759099599880230) (lf 6913040483) (lf 6913040483)) (lf 1080969471201902599)) (node (node (lf 50031738724379) (lf 9150566947541339553850) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 134702523793446) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 62129856897103) (lf 918817891968155672))) (node (node (node (lf 872488965) (lf 9150666010240467468316) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 9150666036628746534988) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233317385855918090) (lf 6493929528659879837704) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7919616062)) (node (node (lf 11678236816) (lf 8855301945472603127860) (lf 11678236816) (lf 11678236816)) (node (lf 26391299260428) (lf 1130525561388253192) (lf 26391299260428) (lf 26391299260428)) (node (lf 1827027) (lf 6494019607249497178132) (lf 1827027) (lf 1827027)) (lf 3244351)) (node (node (lf 1237015) (lf 126457528238156) (lf 1237015) (lf 1237015)) (node (lf 3959840787) (lf 137999446966298) (lf 3959840787) (lf 3959840787)) (node (lf 130307497435301) (lf 8781505956480817807402) (lf 130307497435301) (lf 130307497435301)) (lf 136347495776267)) (node (node (lf 88521223348365) (lf 8855355995265201438784) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389089) (lf 1130514568553513002) (lf 106115691389089) (lf 106115691389089)) (lf 7584153648) (lf 8855392002071987912728))) (node (node (node (lf 13221666949) (lf 7527136367765052981292) (lf 13221666949) (lf 13221666949)) (node (lf 1324083581831888902) (lf 119853881753690) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 130305886871749) (lf 1071931485487693832) (lf 130305886871749) (lf 130305886871749)) (lf 3178761)) (node (node (lf 1319057) (lf 954862084163272756) (lf 1319057) (lf 1319057)) (node (lf 7449485359) (lf 1103475376589717516) (lf 7449485359) (lf 7449485359)) (node (lf 16711885013) (lf 855785094336987158) (lf 16711885013) (lf 16711885013)) (lf 3252619)) (node (node (lf 48930482233367) (lf 15301640288) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098979476296319140) (lf 1130496975696117792) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1108016365720846502) (lf 1071961172301643838) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 774702705905336344)) (node (node (lf 6375858207) (lf 1116998268757999680) (lf 6375858207) (lf 6375858207)) (node (lf 6644392003) (lf 138000521297968) (lf 6644392003) (lf 6644392003)) (lf 2007267) (lf 9150666008041444212760))) (node (node (node (lf 614411) (lf 954857685445673004) (lf 614411) (lf 614411)) (node (lf 12416491657) (lf 1080989262411546724) (lf 12416491657) (lf 12416491657)) (node (lf 1745107) (lf 6051207673089068548108) (lf 1745107) (lf 1745107)) (lf 3195157)) (node (node (lf 1220629) (lf 105565599039546) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 1130494775867523092) (lf 16040583343) (lf 16040583343)) (node (lf 1826911) (lf 855785095008075808) (lf 1826911) (lf 1826911)) (lf 12482723847)) (node (node (lf 119309428007063) (lf 864793389479493690) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638576115739) (lf 1103475378200330276) (lf 34638576115739) (lf 34638576115739)) (lf 58830516477995) (lf 119856968712216)) (node (node (lf 88521357631641) (lf 116554675683400) (lf 88521357631641) (lf 88521357631641)) (node (lf 55531042086981) (lf 1130522266477199422) (lf 55531042086981) (lf 55531042086981)) (lf 2007221) (lf 7084387479601361141788)))) (node (node (node (node (lf 286739) (lf 981870487116922908) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 136347495776328) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 138003608305758) (lf 48933166948361) (lf 48933166948361)) (lf 2105595)) (node (node (lf 139271) (lf 116560312827956) (lf 139271) (lf 139271)) (node (lf 95669055742114) (lf 1103478674856214536) (lf 95669055742114) (lf 95669055742114)) (node (lf 1098997070630109380) (lf 7969669061156398088212) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260711)) (node (node (lf 117108257235077) (lf 14227767368) (lf 117108257235077) (lf 117108257235077)) (node (lf 132504104607917) (lf 138001058545686) (lf 132504104607917) (lf 132504104607917)) (node (lf 15369789635) (lf 972878685722574886) (lf 15369789635) (lf 15369789635)) (lf 112157300195339)) (node (node (lf 85232590831888008332066826) (lf 1035930175990972474) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935583406) (lf 1130511269750145062) (lf 105565935583406) (lf 105565935583406)) (lf 110620845065368920025317422) (lf 1026904284635660312))) (node (node (node (lf 1409392645) (lf 11543314476) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 1026937269984690260) (lf 125905692565667) (lf 125905692565667)) (node (lf 13691871426) (lf 6493974564656153624584) (lf 13691871426) (lf 13691871426)) (lf 17248952513)) (node (node (lf 3288473613) (lf 981883680853655604) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125901) (lf 1130534357481406472) (lf 130303739125901) (lf 130303739125901)) (node (lf 1108007568621060246) (lf 101165002719252) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3162443)) (node (node (lf 1252013892092182534) (lf 14227865684) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12550824099) (lf 138000520839194) (lf 12550824099) (lf 12550824099)) (node (lf 9003074083391570215076) (lf 882809992917844030) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 702645109585575960)) (node (node (lf 10537304204) (lf 8855392024062220468288) (lf 10537304204) (lf 10537304204)) (node (lf 106115288670369) (lf 1130534359763107882) (lf 106115288670369) (lf 106115288670369)) (lf 16175177905) (lf 1026904284635856920))) (node (node (node (lf 319495) (lf 864785693569187884) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 8855473103149164445786) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906480269) (lf 6051198665889813790732) (lf 15906480269) (lf 15906480269)) (lf 3293449)) (node (node (lf 1812111379) (lf 8855419039062914973748) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 134702523580428) (lf 4228243495) (lf 4228243495)) (node (lf 136354006204568) (lf 101165807435802) (lf 136354006204568) (lf 136354006204568)) (lf 864776894657298443)) (node (node (lf 48929945329673) (lf 16643981408) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098979476296204436) (lf 1130507970812559392) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 66528037642343) (lf 810731500642664472)) (node (node (lf 12819095703) (lf 9150611986836148224064) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 134703731900490) (lf 15235326147) (lf 15235326147)) (lf 2023651) (lf 8412526031313100505116))) (node (node (node (lf 80999653353768227677749252) (lf 8412697176895033917484) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768164659336) (lf 1117019159479009382) (lf 96768164659336) (lf 96768164659336)) (node (lf 1794259) (lf 101164465209356) (lf 1794259) (lf 1794259)) (lf 3227927)) (node (node (lf 46731190542357) (lf 119859250413626) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 1130507970007253012) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510338079) (lf 101165808025632) (lf 6510338079) (lf 6510338079)) (lf 786443)) (node (node (lf 119307280490633) (lf 954865381221662778) (lf 119307280490633) (lf 119307280490633)) (node (lf 34088820293658) (lf 134702523777060) (lf 34088820293658) (lf 34088820293658)) (lf 58830449360938) (lf 10201415704)) (node (node (lf 106113677893785) (lf 1117009263874179144) (lf 106113677893785) (lf 106113677893785)) (node (lf 97926681115941660810297348) (lf 1130534361105285182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16712130791) (lf 864776895194464284)))) (node (node (node (node (lf 1204357) (lf 1026906483659112476) (lf 1204357) (lf 1204357)) (node (lf 15235080355) (lf 8855419052257054507084) (lf 15235080355) (lf 15235080355)) (node (lf 50033081294923) (lf 5460866824533992112136) (lf 50033081294923) (lf 50033081294923)) (lf 2007277)) (node (node (lf 385031) (lf 126455917625396) (lf 385031) (lf 385031)) (node (lf 1417261) (lf 1103486371437723656) (lf 1417261) (lf 1417261)) (node (lf 1098997070629994644) (lf 6493974571253223391252) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195179)) (node (node (lf 117110136348821) (lf 15435874376) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686353) (lf 1103500666028621846) (lf 16174686353) (lf 16174686353)) (node (lf 1035953273856082082) (lf 855775195645329446) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 119853210615819)) (node (node (lf 18143888236565) (lf 954868679756546112) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844126878) (lf 1130525563401519142) (lf 105015844126878) (lf 105015844126878)) (lf 16108085422) (lf 918817893310365720))) (node (node (node (lf 9463472261) (lf 126455380754476) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 1117009263874277460) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 6272631650169745866760) (lf 1679437) (lf 1679437)) (lf 3195139)) (node (node (lf 9731940489) (lf 7822338320538517733428) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907620) (lf 1130485979237498892) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332287332377) (lf 7969714098252183502870) (lf 53332287332377) (lf 53332287332377)) (lf 3211615)) (node (node (lf 10671562903) (lf 131955623329876) (lf 10671562903) (lf 10671562903)) (node (lf 29140480991253) (lf 138001863180314) (lf 29140480991253) (lf 29140480991253)) (node (lf 65428391780391) (lf 909834889216999492) (lf 65428391780391) (lf 65428391780391)) (lf 8855139800492854706200)) (node (node (lf 2214846487) (lf 8486484164185122619456) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 1103489672657010736) (lf 869299194036617376) (lf 869299194036617376)) (lf 974931) (lf 8486529178191163850776))) (node (node (node (lf 79791760533807327459983364) (lf 954857684640268332) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879637157) (lf 1080989262411497568) (lf 11879637157) (lf 11879637157)) (node (lf 7449731147) (lf 828743704692031500) (lf 7449731147) (lf 7449731147)) (lf 3260685)) (node (node (lf 3422773267) (lf 1080962874132398132) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 1103500665357533196) (lf 11879702695) (lf 11879702695)) (node (lf 51683154083914) (lf 1071947978161569818) (lf 51683154083914) (lf 51683154083914)) (lf 94565113888779)) (node (node (lf 84122774184073) (lf 136354743648356) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 1103500666699710496) (lf 12416622745) (lf 12416622745)) (lf 62129454227529) (lf 8412526029114077249560)) (node (node (lf 1318945) (lf 1116998268758081600) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 138003608961118) (lf 15235375299) (lf 15235375299)) (lf 2056371) (lf 105563585773596))) (node (node (node (lf 112710479126669) (lf 1026915279752134700) (lf 112710479126669) (lf 112710479126669)) (node (lf 1400875) (lf 1103463281693196296) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 828750301761896460) (lf 14698569875) (lf 14698569875)) (lf 3195163)) (node (node (lf 83418980732527781374738436) (lf 12483117114) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333678124) (lf 1130522263658627092) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14967070879) (lf 828753601907441700) (lf 14967070879) (lf 14967070879)) (lf 981886979388424203)) (node (node (lf 119309428072601) (lf 1116994970222919738) (lf 119309428072601) (lf 119309428072601)) (node (lf 1126004372998078634) (lf 1103500666968145956) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15906676941) (lf 864774696171208728)) (node (node (lf 864779649745649816) (lf 125351037239368) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 125908377247941) (lf 1130525565414785092) (lf 125908377247941) (lf 125908377247941)) (lf 66528373178456) (lf 8486367050803601473564))))) (node (node (node (node (node (lf 155653) (lf 1026906483658915868) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 125351439925320) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 134703731245130) (lf 954875284410613892) (lf 954875284410613892)) (lf 1153058410315284696)) (node (node (lf 112711552966797) (lf 1035922479409578028) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 1130491476527284232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48384216547348) (lf 765688909446594572) (lf 48384216547348) (lf 48384216547348)) (lf 3244321)) (node (node (lf 99516339626131) (lf 119859653066816) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 137998775828502) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510329888) (lf 101166076461092) (lf 6510329888) (lf 6510329888)) (lf 1116994970222805003)) (node (node (lf 7969822190145161560200) (lf 9150539925943575281722) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356244527) (lf 1130534359360454692) (lf 35738356244527) (lf 35738356244527)) (lf 62129856929895) (lf 864774698452910104))) (node (node (node (lf 1597603) (lf 9150611967044938924060) (lf 1597603) (lf 1597603)) (node (lf 29140078338083) (lf 9150611993433217990732) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979607107) (lf 828743704423596040) (lf 58829979607107) (lf 58829979607107)) (lf 7449862207)) (node (node (lf 1302673) (lf 864790089333997620) (lf 1302673) (lf 1302673)) (node (lf 26391299309604) (lf 1103500665089097736) (lf 26391299309604) (lf 26391299309604)) (node (lf 2023641) (lf 6272631656766815633428) (lf 2023641) (lf 2023641)) (lf 3211569)) (node (node (lf 7822230218758660702340) (lf 119860458373196) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187619) (lf 137998776467478) (lf 3557187619) (lf 3557187619)) (node (lf 55531914428452) (lf 1071957877793341482) (lf 55531914428452) (lf 55531914428452)) (lf 1080989262411497483)) (node (node (lf 17594132414476) (lf 1116998268757803072) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738289045536) (lf 1130500274902138922) (lf 35738289045536) (lf 35738289045536)) (lf 7584202856) (lf 8412670144302153367576))) (node (node (node (lf 11074117765) (lf 8043618180232095678508) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 1080980466318524500) (lf 125906229502117) (lf 125906229502117)) (node (lf 5167939596) (lf 855785093397463048) (lf 5167939596) (lf 5167939596)) (lf 3285391)) (node (node (lf 11879456905) (lf 954862083492184116) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 1103472078054785036) (lf 3288719403) (lf 3288719403)) (node (lf 53332287234073) (lf 6494019608349008805910) (lf 53332287234073) (lf 53332287234073)) (lf 3244399)) (node (node (lf 13745439023113) (lf 14630600794) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973740181) (lf 138004682096666) (lf 101716973740181) (lf 101716973740181)) (node (lf 135805726941351) (lf 8781532989073698357310) (lf 135805726941351) (lf 135805726941351)) (lf 8043555118842196099096)) (node (node (lf 6375596059) (lf 1035933474257371200) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1103503966308384816) (lf 1597507) (lf 1597507)) (lf 64877763379250) (lf 9150620972045170425880))) (node (node (node (lf 106507) (lf 918828888426643500) (lf 106507) (lf 106507)) (node (lf 12416508041) (lf 1035953265735155812) (lf 12416508041) (lf 12416508041)) (node (lf 16107798672) (lf 8191020978444014092300) (lf 16107798672) (lf 16107798672)) (lf 3260687)) (node (node (lf 12013723795) (lf 1080962874132480052) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 1130485979774369812) (lf 16040452267) (lf 16040452267)) (node (lf 137453853434058) (lf 828753601639006240) (lf 137453853434058) (lf 137453853434058)) (lf 1026919677798285323)) (node (node (lf 119307817394327) (lf 16643981418) (lf 119307817394327) (lf 119307817394327)) (node (lf 16711622809) (lf 137999447556128) (lf 16711622809) (lf 16711622809)) (lf 13282196226605860044872) (lf 10201137176)) (node (node (lf 87045020344130017658339344) (lf 112157300195400) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 1130511271360757822) (lf 46734412161093) (lf 46734412161093)) (lf 2040053) (lf 126454307012636)))) (node (node (node (node (lf 548871) (lf 8412670146501176623132) (lf 548871) (lf 548871)) (node (lf 6644129827) (lf 1080990361923141704) (lf 6644129827) (lf 6644129827)) (node (lf 1892547) (lf 134704670769240) (lf 1892547) (lf 1892547)) (lf 1153058410180837560)) (node (node (lf 918828892453732493) (lf 9150666019036560490540) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102815948431523) (lf 1130494775062216712) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311307530437) (lf 855760901994168332) (lf 119311307530437) (lf 119311307530437)) (lf 3162407)) (node (node (lf 99516339658901) (lf 12885770304) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460909) (lf 1130496975025029142) (lf 12953460909) (lf 12953460909)) (node (lf 7181475939) (lf 855785095410728998) (lf 7181475939) (lf 7181475939)) (lf 1080969471201902603)) (node (node (lf 50031738740763) (lf 1116994970223116346) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691405487) (lf 138001058676774) (lf 106115691405487) (lf 106115691405487)) (lf 7584211023) (lf 954846689523990552))) (node (node (node (lf 1409359877) (lf 8043591158634331406380) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 981901274113589332) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 828744803935240200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7382745150)) (node (node (lf 1187857) (lf 9150449850652492824628) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 134699302060040) (lf 97318390292645) (lf 97318390292645)) (node (lf 2023647) (lf 7010528441314304147476) (lf 2023647) (lf 2023647)) (lf 3309887)) (node (node (lf 10256524826167014998022) (lf 131955086458956) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550840499) (lf 137999715434522) (lf 12550840499) (lf 12550840499)) (node (lf 1099008066820260036) (lf 972878686393663536) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1117024657037197323)) (node (node (lf 87971467526284) (lf 9150503900445091135552) (lf 87971467526284) (lf 87971467526284)) (node (lf 141300197744825) (lf 1130522265135022122) (lf 141300197744825) (lf 141300197744825)) (lf 17248952559) (lf 9150539907251877609496))) (node (node (node (lf 13221798021) (lf 7822284272944942678060) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 1080983764853325914) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 5534689831825006821388) (lf 112713566560397) (lf 112713566560397)) (lf 3211529)) (node (node (lf 1450129) (lf 9150539922645040398388) (lf 1450129) (lf 1450129)) (node (lf 3154468903) (lf 1130496974353940492) (lf 3154468903) (lf 3154468903)) (node (lf 14564368537) (lf 972878684648833046) (lf 14564368537) (lf 14564368537)) (lf 3187075)) (node (node (lf 48929945346057) (lf 15435874400) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098979476296319124) (lf 1130500274231050272) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 62129454243941) (lf 8855211858086892765208)) (node (node (lf 10805829783) (lf 8486529200181396406336) (lf 10805829783) (lf 10805829783)) (node (lf 1614019) (lf 1130534360165761072) (lf 1614019) (lf 1614019)) (lf 2007251) (lf 8043555121041219354652))) (node (node (node (lf 1155085) (lf 954857686116761644) (lf 1155085) (lf 1155085)) (node (lf 12416589961) (lf 1117018059967381604) (lf 12416589961) (lf 12416589961)) (node (lf 14698586323) (lf 6272568601973985820684) (lf 14698586323) (lf 14698586323)) (lf 3227925)) (node (node (lf 29139004465171) (lf 12482838586) (lf 29139004465171) (lf 29139004465171)) (node (lf 1450033) (lf 1103478675661520916) (lf 1450033) (lf 1450033)) (node (lf 53332690034767) (lf 882806692772347936) (lf 53332690034767) (lf 53332690034767)) (lf 12482723851)) (node (node (lf 88520954912905) (lf 864793390150582330) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576050203) (lf 1130496975964553252) (lf 34638576050203) (lf 34638576050203)) (lf 60480320979018) (lf 10201333784)) (node (node (lf 106113677910173) (lf 1026937269984591944) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505150469) (lf 1130525565012131902) (lf 55530505150469) (lf 55530505150469)) (lf 991351) (lf 8043618171436002656284)))) (node (node (node (node (lf 548883) (lf 981870487788011548) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 1117024657037197384) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 1130534363252768862) (lf 57729259970569) (lf 57729259970569)) (lf 2056429)) (node (node (lf 253969) (lf 119858847760436) (lf 253969) (lf 253969)) (node (lf 102266259734699) (lf 1130500272620437512) (lf 102266259734699) (lf 102266259734699)) (node (lf 1098997070630109332) (lf 675621314945531924) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3309863)) (node (node (lf 117110136316053) (lf 14630469704) (lf 117110136316053) (lf 117110136316053)) (node (lf 132503030833297) (lf 1130507970141470742) (lf 132503030833297) (lf 132503030833297)) (node (lf 15369789603) (lf 999900283486847014) (lf 15369789603) (lf 15369789603)) (lf 1080976068271767563)) (node (node (lf 85232590957989897477251082) (lf 8855473085556978401338) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935583390) (lf 1130514568285077542) (lf 105565935583390) (lf 105565935583390)) (lf 132507192058031) (lf 83569997840408))) (node (node (node (lf 2483134469) (lf 116559775957036) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436579) (lf 1035944469373648980) (lf 125906229436579) (lf 125906229436579)) (node (lf 14631403723) (lf 828750301493461000) (lf 14631403723) (lf 14631403723)) (lf 141303889133760)) (node (node (lf 2214731785) (lf 98962489540660) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 1103463281961631756) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 792716001010728982) (lf 1777753) (lf 1777753)) (lf 3195211)) (node (node (lf 1252017190694215686) (lf 125358553464916) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 12550824083) (lf 16443179034) (lf 12550824083) (lf 12550824083)) (node (lf 1099008066820014244) (lf 972881985465417790) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 8412417942723020161048)) (node (node (lf 87971467526284) (lf 9150539929242110165056) (lf 87971467526284) (lf 87971467526284)) (node (lf 141300197695665) (lf 134702523875376) (lf 141300197695665) (lf 141300197695665)) (lf 17248952497) (lf 83569998037016))) (node (node (node (lf 1122313) (lf 8855301941074556616748) (lf 1122313) (lf 1122313)) (node (lf 15503515811) (lf 1080983764853407834) (lf 15503515811) (lf 15503515811)) (node (lf 130305886822541) (lf 6124985642184786214924) (lf 130305886822541) (lf 130305886822541)) (lf 3178765)) (node (node (lf 3422724115) (lf 9150566944242804670516) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 138001058463756) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 855771894291628058) (lf 1794139) (lf 1794139)) (lf 1116978477548142603)) (node (node (lf 48930482233353) (lf 126459138850916) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953526453) (lf 1103489671583268896) (lf 12953526453) (lf 12953526453)) (lf 62129454243913) (lf 7822230218754297856024)) (node (node (lf 14966579351) (lf 1035933474525855808) (lf 14966579351) (lf 14966579351)) (node (lf 1663171) (lf 138002266783818) (lf 1663171) (lf 1663171)) (lf 2023603) (lf 8486313007608072929308))) (node (node (node (lf 81000833945388945089052676) (lf 981879283881033772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101166211170440) (lf 9150666050922397696102) (lf 101166211170440) (lf 101166211170440)) (node (lf 1728707) (lf 855760899175301132) (lf 1728707) (lf 1728707)) (lf 3277079)) (node (node (lf 46732801155093) (lf 12483035194) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672337) (lf 1103489670777962516) (lf 62125695672337) (lf 62125695672337)) (node (lf 6376087631) (lf 7969849211738563002400) (lf 6376087631) (lf 6376087631)) (lf 16107044871)) (node (node (lf 119309428007061) (lf 981886979388538938) (lf 119309428007061) (lf 119309428007061)) (node (lf 34088820228122) (lf 138001058660388) (lf 34088820228122) (lf 34088820228122)) (lf 16175177957) (lf 131951596797976)) (node (node (lf 106113677893777) (lf 119853210615880) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289283) (lf 1130514570298343492) (lf 117111747289283) (lf 117111747289283)) (lf 2040055) (lf 7822284264148849655836)))) (node (node (node (node (lf 1335429) (lf 85769021292572) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 1035940071327137868) (lf 12013887651) (lf 12013887651)) (node (lf 58829174317131) (lf 6051162634893771505672) (lf 58829174317131) (lf 58829174317131)) (lf 140754267570412)) (node (node (lf 647175) (lf 12080463924) (lf 647175) (lf 647175)) (node (lf 26941055131685) (lf 1130507969201946632) (lf 26941055131685) (lf 26941055131685)) (node (lf 1777875) (lf 828750302298767380) (lf 1777875) (lf 1777875)) (lf 3244331)) (node (node (lf 117110136283269) (lf 868424) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607889) (lf 1130522263792844822) (lf 132504104607889) (lf 132504104607889)) (node (lf 1876069) (lf 828759099868315690) (lf 1876069) (lf 1876069)) (lf 119853881704455)) (node (node (lf 18143888236557) (lf 981890277923422272) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 134701315325990) (lf 1581121) (lf 1581121)) (lf 131957436235950) (lf 8412634115505134338072))) (node (node (node (lf 10000343173) (lf 11543593004) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 9150611997831264501844) (lf 12148056197) (lf 12148056197)) (node (lf 42336231399437) (lf 6493992579054663139336) (lf 42336231399437) (lf 42336231399437)) (lf 3219847)) (node (node (lf 10805715085) (lf 918833286473154612) (lf 10805715085) (lf 10805715085)) (node (lf 1062946280693907596) (lf 134699569856524) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526426865737) (lf 720658410730946582) (lf 66526426865737) (lf 66526426865737)) (lf 3318163)) (node (node (lf 10671546515) (lf 136353669906516) (lf 10671546515) (lf 10671546515)) (node (lf 3557179428) (lf 138002265882650) (lf 3557179428) (lf 3557179428)) (node (lf 16040911075) (lf 972885284000301124) (lf 16040911075) (lf 16040911075)) (lf 9150287705672744402968)) (node (node (lf 4228128799) (lf 981890278997311552) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231119024) (lf 1130511270421233712) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 974899) (lf 1026904285038542872))) (node (node (node (lf 9740205138888510980100) (lf 981879282807144492) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 1117018059967332448) (lf 12416508069) (lf 12416508069)) (node (lf 7449862223) (lf 7010429357724455305228) (lf 7449862223) (lf 7449862223)) (lf 3293453)) (node (node (lf 5570256915) (lf 1116991671688233012) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 1103503963892465676) (lf 12819243183) (lf 12819243183)) (node (lf 51683154083866) (lf 972874282441244698) (lf 51683154083866) (lf 51683154083866)) (lf 1116987273641295883)) (node (node (lf 101715094462613) (lf 15435907174) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622837) (lf 1130522264463933472) (lf 16711622837) (lf 16711622837)) (lf 66527500738633) (lf 8486313005409049673752)) (node (node (lf 35736342732825) (lf 9150666030031676768320) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 16443179112) (lf 1613893) (lf 1613893)) (lf 1859795) (lf 10469572636))) (node (node (node (lf 112711552868493) (lf 1080958476085887020) (lf 112711552868493) (lf 112711552868493)) (node (lf 32438747504683) (lf 1103464381204840456) (lf 32438747504683) (lf 32438747504683)) (node (lf 1744981) (lf 7010483400919983849484) (lf 1744981) (lf 1744981)) (lf 3244315)) (node (node (lf 83418980840616371656237060) (lf 131953878499386) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11216124826914795126800) (lf 1130525562193559572) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967062686) (lf 828755800930730020) (lf 14967062686) (lf 14967062686)) (lf 102261695397895)) (node (node (lf 119309428007049) (lf 8043699252721969889338) (lf 119309428007049) (lf 119309428007049)) (node (lf 137451705688242) (lf 1103503965503078436) (lf 137451705688242) (lf 137451705688242)) (lf 15906676909) (lf 7527136356769936703512)) (node (node (lf 864779649745649808) (lf 7114326088) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747289221) (lf 134703328591940) (lf 117111747289221) (lf 117111747289221)) (lf 8121139304) (lf 864776897476165660))))) (node (node (node (node (node (lf 286725) (lf 1116978477548503068) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 1080989262411497544) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 138002266128458) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1153058410315284664)) (node (node (lf 774704907479523460) (lf 8855473077860397006892) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90068884532267570048622602) (lf 1103472077786349576) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 396363501956268052) (lf 792710507210866700) (lf 396363501956268052) (lf 396363501956268052)) (lf 3277089)) (node (node (lf 117108525670547) (lf 12885688384) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460911) (lf 1130491477466808342) (lf 12953460911) (lf 12953460911)) (node (lf 6510280736) (lf 828755801064947750) (lf 6510280736) (lf 6510280736)) (lf 954868679756480523)) (node (node (lf 32437539397651) (lf 981886980462428218) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592315) (lf 1130496976098770982) (lf 4362592315) (lf 4362592315)) (lf 7584211051) (lf 8855301930079440338968))) (node (node (node (lf 106663500726404) (lf 8855473069064303984668) (lf 106663500726404) (lf 106663500726404)) (node (lf 55528894341157) (lf 8855473095452583051340) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 7969660047360073564168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7919747166)) (node (node (lf 1433745) (lf 8043645206227906461748) (lf 1433745) (lf 1433745)) (node (lf 26391299309580) (lf 1130522262853320712) (lf 26391299309580) (lf 26391299309580)) (node (lf 1777815) (lf 6493992585651732906004) (lf 1777815) (lf 1777815)) (lf 3244337)) (node (node (lf 7822230220957683957892) (lf 13690994764) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 1130534358420930582) (lf 3557187603) (lf 3557187603)) (node (lf 57181383196708) (lf 7231979454286396899370) (lf 57181383196708) (lf 57181383196708)) (lf 1117018059967332363)) (node (node (lf 15944663597068) (lf 8043699256020504772672) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362469408) (lf 138001058709546) (lf 4362469408) (lf 4362469408)) (lf 62129789796400) (lf 8486457120597125791768))) (node (node (node (lf 13221601413) (lf 837764095804915756) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 1117009263874359380) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980293) (lf 972878683709308936) (lf 13758980293) (lf 13758980293)) (lf 3293443)) (node (node (lf 1187977) (lf 8412670159695316156468) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 1130493675819008012) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769369) (lf 7010528442413815775254) (lf 66526963769369) (lf 66526963769369)) (lf 3285391)) (node (node (lf 48929945346069) (lf 131956025983066) (lf 48929945346069) (lf 48929945346069)) (node (lf 99517816152213) (lf 1130493677161185312) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040911015) (lf 909831585313407038) (lf 16040911015) (lf 16040911015)) (lf 774702705234247704)) (node (node (lf 4228112407) (lf 105560230592576) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 1130525564072607792) (lf 5033730115) (lf 5033730115)) (lf 2023669) (lf 1080947480969691160))) (node (node (node (lf 221195) (lf 9150503889449974857772) (lf 221195) (lf 221195)) (node (lf 12416589989) (lf 8855473108646722584676) (lf 12416589989) (lf 12416589989)) (node (lf 1966224) (lf 666609717644263436) (lf 1966224) (lf 1966224)) (lf 3293455)) (node (node (lf 14161207443) (lf 1116991671688314932) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 137998641610772) (lf 12819226791) (lf 12819226791)) (node (lf 137453652033738) (lf 7010528447911373914144) (lf 137453652033738) (lf 137453652033738)) (lf 98963160465419)) (node (node (lf 101715094462601) (lf 136355548954736) (lf 101715094462601) (lf 101715094462601)) (node (lf 1116998273120764056) (lf 1130534359092019232) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 61030076801099) (lf 112160387203096)) (node (node (lf 87046200935750735069642768) (lf 1117004865827602504) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505183301) (lf 1130514569895690302) (lf 55530505183301) (lf 55530505183301)) (lf 2007269) (lf 10469851164)))) (node (node (node (node (lf 155659) (lf 8486457122796149047324) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 1117019159478976584) (lf 11208532131) (lf 11208532131)) (node (lf 1884354) (lf 1130534362850115672) (lf 1884354) (lf 1884354)) (lf 2056411)) (node (node (lf 918828892453707908) (lf 105565196386356) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102816082649251) (lf 1103475376321282056) (lf 102816082649251) (lf 102816082649251)) (node (lf 117112149942421) (lf 6493929535256949604372) (lf 117112149942421) (lf 117112149942421)) (lf 3211559)) (node (node (lf 117108525703317) (lf 136352327729216) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174686381) (lf 1130500273559961622) (lf 16174686381) (lf 16174686381)) (node (lf 7181492323) (lf 882806693175001126) (lf 7181492323) (lf 7181492323)) (lf 1116998268757737483)) (node (node (lf 50031738707987) (lf 8855464078357723643962) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691405471) (lf 1130507971215212582) (lf 106115691405471) (lf 106115691405471)) (lf 7449960551) (lf 981868287690866712))) (node (node (node (lf 2483101701) (lf 9150395803058917769260) (lf 2483101701) (lf 2483101701)) (node (lf 12148056227) (lf 8855419056655101018196) (lf 12148056227) (lf 12148056227)) (node (lf 120410282221763) (lf 7969669054559328321544) (lf 120410282221763) (lf 120410282221763)) (lf 17249018097)) (node (node (lf 1140957193) (lf 918833285130944564) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 137997836943368) (lf 97318390292621) (lf 97318390292621)) (node (lf 1826967) (lf 855785094202769428) (lf 1826967) (lf 1826967)) (lf 3350935)) (node (node (lf 10256524826167014998022) (lf 136353133035596) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12148170915) (lf 137999849668634) (lf 12148170915) (lf 12148170915)) (node (lf 1099008066820260004) (lf 101166881767472) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 85772107743256)) (node (node (lf 10738704532) (lf 8043735284817523802176) (lf 10738704532) (lf 10738704532)) (node (lf 106115691323553) (lf 1130525563669954602) (lf 106115691323553) (lf 106115691323553)) (lf 141303419363505) (lf 981868288764755992))) (node (node (node (lf 73735) (lf 8043645201829859950636) (lf 73735) (lf 73735)) (node (lf 1324114368157466630) (lf 1117012562409160794) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15906480325) (lf 666609712409772044) (lf 15906480325) (lf 15906480325)) (lf 3227913)) (node (node (lf 1204243) (lf 981883681256456244) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 1103478675124649996) (lf 4228243499) (lf 4228243499)) (node (lf 16711884953) (lf 101165136936982) (lf 16711884953) (lf 16711884953)) (lf 3219847)) (node (node (lf 18143619751945) (lf 868448) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002839869819446395028) (lf 134702523744288) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 66527500755045) (lf 9150359763266782461976)) (node (node (lf 12819112095) (lf 1026926275271098432) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 138001461477438) (lf 13624713411) (lf 13624713411)) (lf 2007219) (lf 9150359765465805717532))) (node (node (node (lf 24740152582149) (lf 9150539918246993887276) (lf 24740152582149) (lf 24740152582149)) (node (lf 828759099600830600) (lf 9150666049822886068324) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295916739) (lf 6493929530858903093260) (lf 14295916739) (lf 14295916739)) (lf 3162391)) (node (node (lf 46732801122323) (lf 112162668904506) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416622125) (lf 134702523645972) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510338139) (lf 909828290536620064) (lf 6510338139) (lf 6510338139)) (lf 12885426187)) (node (node (lf 119307817394325) (lf 8855301948771138011194) (lf 119307817394325) (lf 119307817394325)) (node (lf 32439015923739) (lf 1103478676735262756) (lf 32439015923739) (lf 32439015923739)) (lf 60480320978986) (lf 125354526933016)) (node (node (lf 106113677910169) (lf 116555346772040) (lf 106113677910169) (lf 106113677910169)) (node (lf 55531042021381) (lf 134702925938750) (lf 55531042021381) (lf 55531042021381)) (lf 8121147495) (lf 837755299711893532)))) (node (node (node (node (lf 548899) (lf 8855419025868775440412) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 8486457149184428113996) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 134706147213416) (lf 57730333745161) (lf 57730333745161)) (lf 2105589)) (node (node (lf 385041) (lf 12080382004) (lf 385041) (lf 385041)) (node (lf 102266125508770) (lf 134702523547656) (lf 102266125508770) (lf 102266125508770)) (node (lf 9002984002601856041108) (lf 101165002080276) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326247)) (node (node (lf 99516339626117) (lf 786504) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460881) (lf 1103489670912180246) (lf 12953460881) (lf 12953460881)) (node (lf 15504007363) (lf 101166210678822) (lf 15504007363) (lf 15504007363)) (lf 1117004865827602443)) (node (node (lf 85232590957989897410068490) (lf 9150666026733141884986) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299262110) (lf 1103500667102363686) (lf 864796144299262110) (lf 864796144299262110)) (lf 16108085478) (lf 1116976278525247512))) (node (node (node (lf 4630683653) (lf 119858310889516) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 116555346870356) (lf 12148121765) (lf 12148121765)) (node (lf 119860459299010) (lf 7969714090555602108424) (lf 119860459299010) (lf 119860459299010)) (lf 3162371)) (node (node (lf 3288473609) (lf 98963160629300) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577741) (lf 1130484879725854732) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287332425) (lf 6493974572352735019030) (lf 53332287332425) (lf 53332287332425)) (lf 3260747)) (node (node (lf 1252017190627065862) (lf 126458065109076) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 837768498751226002) (lf 16845832218) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1892455) (lf 104465953521726) (lf 1892455) (lf 1892455)) (lf 8486204919017992585240)) (node (node (lf 1302559) (lf 981890278326222912) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 138001058758704) (lf 141300197695649) (lf 141300197695649)) (lf 1153054011731837104) (lf 1080947480969609240))) (node (node (node (lf 40133852274697) (lf 9150449846254446313516) (lf 40133852274697) (lf 40133852274697)) (node (lf 15503581351) (lf 1117012562409242714) (lf 15503581351) (lf 15503581351)) (node (lf 1062962225558880396) (lf 6272559594774731063308) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3195149)) (node (node (lf 5570207763) (lf 1035926877187604532) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 1130507969470382092) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 972865486348091418) (lf 52232909840411) (lf 52232909840411)) (lf 837764092583575559)) (node (node (lf 396334361072533512) (lf 15301689444) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 106115288703129) (lf 1130511269347491872) (lf 106115288703129) (lf 106115288703129)) (lf 66527500755017) (lf 8043591147639215128600)) (node (node (lf 14966841503) (lf 8855473088855513284672) (lf 14966841503) (lf 14966841503)) (node (lf 1728707) (lf 134704671424600) (lf 1728707) (lf 1728707)) (lf 2056419) (lf 9150395794262824747036))) (node (node (node (lf 81000834017446539126980612) (lf 8855419034664868462636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166882275464) (lf 1117024657037197418) (lf 101166882275464) (lf 101166882275464)) (node (lf 1728659) (lf 909804095509053452) (lf 1728659) (lf 1728659)) (lf 3293463)) (node (node (lf 46732801187861) (lf 125356808634426) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446929) (lf 1130514567077117972) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376087583) (lf 855771897110446112) (lf 6376087583) (lf 6376087583)) (lf 16643981319)) (node (node (lf 101715631349897) (lf 102261024423994) (lf 101715631349897) (lf 101715631349897)) (node (lf 32438948806682) (lf 1130507971080994852) (lf 32438948806682) (lf 32438948806682)) (lf 16175177933) (lf 136349643374616)) (node (node (lf 7084274890716363292816) (lf 119853881704520) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 125907840311491) (lf 1103500669115629636) (lf 125907840311491) (lf 125907840311491)) (lf 2023655) (lf 8043645193033766928412)))) (node (node (node (node (lf 1597573) (lf 1080949679992864796) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 1080976068271931468) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 6272523563778688778248) (lf 50032947060803) (lf 50032947060803)) (lf 7986864223)) (node (node (lf 647199) (lf 131953475846196) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 1103489669972656136) (lf 26941055131661) (lf 26941055131661)) (node (lf 1827033) (lf 7010483405318030360596) (lf 1827033) (lf 1827033)) (lf 3260715)) (node (node (lf 6641530511650192507012) (lf 16107044936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827497320592) (lf 1103503964563554326) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 57731139018789) (lf 792726999885283370) (lf 57731139018789) (lf 57731139018789)) (lf 1117012562409111563)) (node (node (lf 15944730714125) (lf 105559559307328) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 137999850209318) (lf 35738356162593) (lf 35738356162593)) (lf 16040902830) (lf 9150503878454858579992))) (node (node (node (lf 11074084997) (lf 131952938975276) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 1035944469642133588) (lf 15369412773) (lf 15369412773)) (node (lf 5167988804) (lf 828753600028393480) (lf 5167988804) (lf 5167988804)) (lf 3227907)) (node (node (lf 11879456909) (lf 8855355988668131672116) (lf 11879456909) (lf 11879456909)) (node (lf 1062944631225090188) (lf 137998104739852) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972287513) (lf 6272631657866327261206) (lf 48933972287513) (lf 48933972287513)) (lf 3228009)) (node (node (lf 86871620378770) (lf 14630518874) (lf 86871620378770) (lf 86871620378770)) (node (lf 3557179412) (lf 138003205521434) (lf 3557179412) (lf 3557179412)) (node (lf 131407143526567) (lf 107764488405060) (lf 131407143526567) (lf 131407143526567)) (lf 94568200896536)) (node (node (lf 6375612447) (lf 8855419045659984740416) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231119008) (lf 1130514568956166192) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 811091) (lf 8855464059666025971736))) (node (node (node (lf 9740205143286557491204) (lf 94564443029548) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11208532105) (lf 1117019159478976608) (lf 11208532105) (lf 11208532105)) (node (lf 16174915729) (lf 7231790286609372577804) (lf 16174915729) (lf 16174915729)) (lf 3162383)) (node (node (lf 10134659219) (lf 9150611980239078457396) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 1130525561656688652) (lf 16040468655) (lf 16040468655)) (node (lf 51683154018330) (lf 1071953475719790618) (lf 51683154018330) (lf 51683154018330)) (lf 864790088797028363)) (node (node (lf 119307280507029) (lf 131956831289446) (lf 119307280507029) (lf 119307280507029)) (node (lf 136901614280857) (lf 1103503965234642976) (lf 136901614280857) (lf 136901614280857)) (lf 66528037642313) (lf 9150395792063801491480)) (node (node (lf 53328528777241) (lf 954875276826345544) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412128323) (lf 16845832296) (lf 46734412128323) (lf 46734412128323)) (lf 1859763) (lf 116558702215196))) (node (node (node (lf 95118293049477) (lf 1116987273641721900) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831877675) (lf 1130485978969063432) (lf 58827831877675) (lf 58827831877675)) (node (lf 46734814781461) (lf 738667311682322444) (lf 46734814781461) (lf 46734814781461)) (lf 3277083)) (node (node (lf 86321931657363) (lf 136351925076026) (lf 86321931657363) (lf 86321931657363)) (node (lf 91882494649641645491191824) (lf 134700107366420) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332690018337) (lf 765702103586127908) (lf 53332690018337) (lf 53332690018337)) (lf 102261695397899)) (node (node (lf 6789122479188201341064) (lf 918836585679126586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 137451705688234) (lf 1130525563267301412) (lf 137451705688234) (lf 137451705688234)) (lf 15906480301) (lf 7822284261949826400280)) (node (node (lf 864779649745617040) (lf 131948912312392) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125907840311429) (lf 1103512763743715396) (lf 125907840311429) (lf 125907840311429)) (lf 8121139288) (lf 8855301932278463594524))))) (node (node (node (node (node (lf 548869) (lf 8412634117704157593628) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 1117018059967332424) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276495052932) (lf 1130534361910591562) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9445854497302812229816)) (node (node (lf 918820095555379332) (lf 1080958476085968940) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 90068884532267569981440010) (lf 1130493675550572552) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 46734747664404) (lf 882806691430170636) (lf 46734747664404) (lf 46734747664404)) (lf 3178789)) (node (node (lf 117110136283283) (lf 125357211287616) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686383) (lf 1130493676490096662) (lf 16174686383) (lf 16174686383)) (node (lf 1859683) (lf 7010528451209908797478) (lf 1859683) (lf 1859683)) (lf 105560230330379)) (node (node (lf 50029725442067) (lf 8855419042361449857082) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592303) (lf 1130500274633703462) (lf 4362592303) (lf 4362592303)) (lf 7584211047) (lf 9150449835259330035736))) (node (node (node (lf 1089541) (lf 1116978477548781596) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 1117004865827848268) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291179273090748661770) (lf 666607518621007880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7919747134)) (node (node (lf 1433759) (lf 864790091615698996) (lf 1433759) (lf 1433759)) (node (lf 24741830492172) (lf 1103503963624030216) (lf 24741830492172) (lf 24741830492172)) (node (lf 16577667223) (lf 828753600833699860) (lf 16577667223) (lf 16577667223)) (lf 3309873)) (node (node (lf 7822230220957885309060) (lf 125358016593996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959840803) (lf 134700912082970) (lf 3959840803) (lf 3959840803)) (node (lf 125909316706469) (lf 855777394668585002) (lf 125909316706469) (lf 125909316706469)) (lf 131948912394247)) (node (node (lf 17594132365324) (lf 918839884214009920) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691389105) (lf 1130507971483648042) (lf 106115691389105) (lf 106115691389105)) (lf 7584202800) (lf 954846691000483864))) (node (node (node (lf 11074183301) (lf 9150422824656682041388) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 9150666041026793046100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980237) (lf 101164197412872) (lf 13758980237) (lf 13758980237)) (lf 3318163)) (node (node (lf 11879587985) (lf 8486457135990288580660) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 1130494775330652172) (lf 4228259887) (lf 4228259887)) (node (lf 66526426767385) (lf 828759098526138390) (lf 66526426767385) (lf 66526426767385)) (lf 3342703)) (node (node (lf 18143619768329) (lf 136354072559706) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973625493) (lf 1130494776672829472) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577781927) (lf 972881980096708670) (lf 16577781927) (lf 16577781927)) (lf 8412490000317058220056)) (node (node (lf 6375596055) (lf 1080969471202164800) (lf 6375596055) (lf 6375596055)) (node (lf 5570650179) (lf 134701986414640) (lf 5570650179) (lf 5570650179)) (lf 2056437) (lf 1116976278525526040))) (node (node (node (lf 352267) (lf 8043735273822407524396) (lf 352267) (lf 352267)) (node (lf 11879620745) (lf 9150621013826612281444) (lf 11879620745) (lf 11879620745)) (node (lf 6107603027) (lf 8781316788803793485836) (lf 6107603027) (lf 6107603027)) (lf 3178773)) (node (node (lf 945853788350218387) (lf 9150666023434607001652) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16040452263) (lf 1103472078591655956) (lf 16040452263) (lf 16040452263)) (node (lf 1126021967331868874) (lf 828759099197227040) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1116991671687872523)) (node (node (lf 119307280507017) (lf 8043645209526441345082) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 1130494776941264932) (lf 1531963) (lf 1531963)) (lf 61030076604459) (lf 116558433779736)) (node (node (lf 87046201075363972919787536) (lf 981901273039798344) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042054213) (lf 1103500668712976446) (lf 55531042054213) (lf 55531042054213)) (lf 2007253) (lf 136349911810076)))) (node (node (node (node (lf 286731) (lf 9150539909450900865052) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 131948912394312) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745221) (lf 134705073422430) (lf 57730333745221) (lf 57730333745221)) (lf 2056379)) (node (node (lf 139275) (lf 12080185396) (lf 139275) (lf 139275)) (node (lf 837765199746654370) (lf 1130496974085505032) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 119311307415701) (lf 828744804740546580) (lf 119311307415701) (lf 119311307415701)) (lf 3227943)) (node (node (lf 99516071190661) (lf 13690830920) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 134702523662358) (lf 106114751766673) (lf 106114751766673)) (node (lf 15504023779) (lf 909828290939273254) (lf 15504023779) (lf 15504023779)) (lf 1026932871938015243)) (node (node (lf 85231410240267290920763402) (lf 9150611983537613340730) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299262110) (lf 1103489671985922086) (lf 864796144299262110) (lf 864796144299262110)) (lf 7449960527) (lf 83569326751768))) (node (node (node (lf 4630585349) (lf 105564659515436) (lf 4630585349) (lf 4630585349)) (node (lf 15369281699) (lf 9150566961834990714964) (lf 15369281699) (lf 15369281699)) (node (lf 119860459299010) (lf 675614717875765256) (lf 119860459299010) (lf 119860459299010)) (lf 17249018049)) (node (node (lf 2214731789) (lf 954862082686779444) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 1103512759717183496) (lf 95119232770189) (lf 95119232770189)) (node (lf 2023575) (lf 972878684514615316) (lf 2023575) (lf 2023575)) (lf 3195205)) (node (node (lf 1252017190694215698) (lf 119860995244116) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12148170899) (lf 138000118136858) (lf 12148170899) (lf 12148170899)) (node (lf 1099004218327990436) (lf 855780693203468336) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 7084252369413516525592)) (node (node (lf 10738704524) (lf 954868681233039424) (lf 10738704524) (lf 10738704524)) (node (lf 141300197744801) (lf 138000118644778) (lf 141300197744801) (lf 141300197744801)) (lf 16175194289) (lf 9150566928849641881624))) (node (node (node (lf 188423) (lf 8412580083304722071596) (lf 188423) (lf 188423)) (node (lf 1324114368627269638) (lf 1035947768177016922) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13758931085) (lf 5903624713299868942348) (lf 13758931085) (lf 13758931085)) (lf 3260681)) (node (node (lf 1543675923) (lf 981883681927544884) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 1130500272888872972) (lf 7449468971) (lf 7449468971)) (node (lf 136903762026649) (lf 1071939182069088278) (lf 136903762026649) (lf 136903762026649)) (lf 10469212171)) (node (node (lf 48930482233365) (lf 16107044960) (lf 48930482233365) (lf 48930482233365)) (node (lf 1098977826827436180) (lf 138001058627616) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 57731273498697) (lf 98966247473176)) (node (node (lf 14966595743) (lf 8855464081656258527296) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 134703329247300) (lf 14161584323) (lf 14161584323)) (lf 2056439) (lf 98966515908636))) (node (node (node (lf 42334217805837) (lf 981879283209945132) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882275492) (lf 1080990361923174502) (lf 101166882275492) (lf 101166882275492)) (node (lf 14295916691) (lf 765688905285713932) (lf 14295916691) (lf 14295916691)) (lf 3211543)) (node (node (lf 29139004497941) (lf 116560715481146) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605713) (lf 138001058529300) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510338127) (lf 972878685319921696) (lf 6510338127) (lf 6510338127)) (lf 589831)) (node (node (lf 101715094446217) (lf 9150449853951027707962) (lf 101715094446217) (lf 101715094446217)) (node (lf 34088820293674) (lf 1130500274499485732) (lf 34088820293674) (lf 34088820293674)) (lf 60480320782378) (lf 126454038577176)) (node (node (lf 88521223381137) (lf 1080980466318344264) (lf 88521223381137) (lf 88521223381137)) (node (lf 97926090784102505085681668) (lf 138001460822078) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 974951) (lf 9150422815860589019164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150566931048665137180) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 9150539935839179931724) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 138004682096744) (lf 1663051) (lf 1663051)) (lf 2105581)) (node (node (lf 647185) (lf 125356405981236) (lf 647185) (lf 647185)) (node (lf 102266259726498) (lf 138001058430984) (lf 102266259726498) (lf 102266259726498)) (node (lf 1098995421161226388) (lf 855765297221812244) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162411)) (node (node (lf 117108525670533) (lf 15301640264) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174817457) (lf 1130514567211335702) (lf 16174817457) (lf 16174817457)) (node (lf 15504007331) (lf 1071957877524906022) (lf 15504007331) (lf 15504007331)) (lf 1117009263874179083)) (node (node (lf 1286173) (lf 918839882200711232) (lf 1286173) (lf 1286173)) (node (lf 105565935485086) (lf 1130522264866586662) (lf 105565935485086) (lf 105565935485086)) (lf 131957436235950) (lf 7822338305145354944536))) (node (node (node (lf 4630814725) (lf 11543511084) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 1080980466318442580) (lf 11611185285) (lf 11611185285)) (node (lf 14631395522) (lf 720650714149552136) (lf 14631395522) (lf 14631395522)) (lf 3187075)) (node (node (lf 3288604689) (lf 1116991671688036404) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 1103464381473275916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769429) (lf 828750302432985110) (lf 66526963769429) (lf 66526963769429)) (lf 3293515)) (node (node (lf 10268893331) (lf 14227947604) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 138001460477978) (lf 1482805) (lf 1482805)) (node (lf 61029942616103) (lf 1071961177267748926) (lf 61029942616103) (lf 61029942616103)) (lf 702645111867277336)) (node (node (lf 2214846491) (lf 8412697187890150195264) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 1130507971886301232) (lf 141300197630113) (lf 141300197630113)) (lf 974947) (lf 1116976278525444120))) (node (node (node (lf 9739988966106397196292) (lf 918828887084433452) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 126455515504802) (lf 1035953265466703968) (lf 126455515504802) (lf 126455515504802)) (node (lf 6375989323) (lf 6493920523659648335884) (lf 6375989323) (lf 6375989323)) (lf 3244301)) (node (node (lf 1812127763) (lf 98963160825908) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 1130514566540247052) (lf 11879702699) (lf 11879702699)) (node (lf 50033349713947) (lf 101166210138138) (lf 50033349713947) (lf 50033349713947)) (lf 981879282806915079)) (node (node (lf 88520954929301) (lf 131956697071716) (lf 88520954929301) (lf 88520954929301)) (node (lf 136902151184565) (lf 1130514567882424352) (lf 136902151184565) (lf 136902151184565)) (lf 66528037642341) (lf 810731502253277208)) (node (node (lf 999903581619609750) (lf 1080969471202246720) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1859779) (lf 134705074077790) (lf 1859779) (lf 1859779)) (lf 2056403) (lf 102265050841116))) (node (node (node (lf 95118293082253) (lf 9150566939844758159404) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166882259080) (lf 1130480481410842632) (lf 101166882259080) (lf 101166882259080)) (node (lf 14698569923) (lf 1071933684510310412) (lf 14698569923) (lf 14698569923)) (lf 3162395)) (node (node (lf 83417800140907063963435012) (lf 126456320278586) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11215908654132681342992) (lf 1103500665894404116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12913153249393756454942) (lf 1071944679627227168) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 16643981323)) (node (node (lf 119307817394313) (lf 102261695512634) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911276715) (lf 1130514568150859812) (lf 105015911276715) (lf 105015911276715)) (lf 16175177901) (lf 9150422813661565763608)) (node (node (lf 725166411895472272) (lf 1117012562409111624) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125908377182403) (lf 1103503967650562116) (lf 125908377182403) (lf 125908377182403)) (lf 2039929) (lf 8412580074508629049372)))) (node (node (node (node (lf 1335443) (lf 1116978477548699676) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 1117004865827766348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 6493884492663606050824) (lf 58829979623499) (lf 58829979623499)) (lf 7986864191)) (node (node (lf 647215) (lf 136351522422836) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 1103492968507588616) (lf 24741897609229) (lf 24741897609229)) (node (lf 16577716441) (lf 7969714097152671875092) (lf 16577716441) (lf 16577716441)) (lf 3309867)) (node (node (lf 7822122132367603810436) (lf 16643981384) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 1130525562327777302) (lf 1466419) (lf 1466419)) (node (lf 57181383442500) (lf 972878685991010346) (lf 57181383442500) (lf 57181383442500)) (lf 136347495694347)) (node (node (lf 18143888187405) (lf 1035933474257174592) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362584112) (lf 1130534359494672422) (lf 4362584112) (lf 4362584112)) (lf 1974385) (lf 8043735262827291246616))) (node (node (node (lf 13221568645) (lf 136350985551916) (lf 13221568645) (lf 13221568645)) (node (lf 15369281669) (lf 8855473099850629562452) (lf 15369281669) (lf 15369281669)) (node (lf 5167988748) (lf 6494019600652427411464) (lf 5167988748) (lf 5167988748)) (lf 3252619)) (node (node (lf 1187981) (lf 9150503893848021368884) (lf 1187981) (lf 1187981)) (node (lf 1062946280693858444) (lf 1103469879031496716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426865689) (lf 6493992586751244533782) (lf 66526426865689) (lf 66526426865689)) (lf 3309929)) (node (node (lf 1253401) (lf 125358956118106) (lf 1253401) (lf 1253401)) (node (lf 29140413874196) (lf 138003608223770) (lf 29140413874196) (lf 29140413874196)) (node (lf 15504007335) (lf 972888582535184458) (lf 15504007335) (lf 15504007335)) (lf 7084324427007554584600)) (node (node (lf 2080595991) (lf 9150566950839874437184) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231053472) (lf 1103500667773452336) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 811059) (lf 9150611964845915668504))) (node (node (node (lf 9740205143287027277830) (lf 1080958476085690412) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589991) (lf 136347495776352) (lf 12416589991) (lf 12416589991)) (node (lf 1966284) (lf 7453151215494289850380) (lf 1966284) (lf 1966284)) (lf 3211535)) (node (node (lf 12013707411) (lf 8855473082258443518004) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 134699570495500) (lf 11745452199) (lf 11745452199)) (node (lf 50033282596890) (lf 107764488110106) (lf 50033282596890) (lf 50033282596890)) (lf 918833285130780683)) (node (node (lf 88520954929289) (lf 136354877866086) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 1130525562998865952) (lf 12953526425) (lf 12953526425)) (lf 13282196226605860044900) (lf 102264782405656)) (node (node (lf 53330676293661) (lf 112156629106760) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505150531) (lf 134706147819630) (lf 55530505150531) (lf 55530505150531)) (lf 1728691) (lf 119857237147676))) (node (node (node (lf 112710479093893) (lf 1026915280154820652) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831894059) (lf 137997836304392) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972254741) (lf 828753600296828940) (lf 48933972254741) (lf 48933972254741)) (lf 3293467)) (node (node (lf 99516071190675) (lf 12885491776) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124835161333678096) (lf 137998642249748) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6510329944) (lf 792723701350400036) (lf 6510329944) (lf 6510329944)) (lf 1080966172666970123)) (node (node (lf 7969714099905612644488) (lf 9150503897146556252218) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 137451504287914) (lf 134701181108260) (lf 137451504287914) (lf 137451504287914)) (lf 1080994217999302828) (lf 8043645190834743672856)) (node (node (lf 864779649611399312) (lf 136347495694408) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 125908377182341) (lf 1130534361507938372) (lf 125908377182341) (lf 125908377182341)) (lf 8121024600) (lf 9150449837458353291292))))))
set_option maxRecDepth 524288 in
private def p28658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38545494dfd809e37f270ac263176937b6027802d0166051c6e1c0570142370c3244091830a0b9436b8e13040a0b3c03381cd03a207540da86130572183c306829b01220e441cd82f70d42362c31b86970506159c58b804f1b9902463068091016e37b46f88b569c2707340e881d5036a2e8c5978b0b175a2d241648065009e116c05b80a10cba18dc35082c90c1e0e441cd82ff0b422eba33ec6c50cf937b616780670c1a11642b3887305061a6431d865f014202dc59484d516bd37361678067177a2ddc5ab8c01053602dc22d8dc88daf183c70941858c26183c36b81851b9a0b946f682b91c27085414b4e0d840a019c227844717fe301c01b83c5002d38063078e009b9b061436b86130c1e38340da8dcd16ca0eb415c8e1185c20e62707cd8505ed38367068bcb1bdb183c6f683909c1b06145cf86d70532184c17582b905c22d0c0328e0d1c1602dc5b28dff17c138361708db71b7602a40ea8c129c170b14028860f1c0b374c6e44185830a06d470286d7055e2ec403382b317960b0c0ea8c131b760744592804f039a2d9405b80a10cba18dc350829905ee183c6e9c39b07210616307818505ca0e620c2ce050dae0acc5e58e0b156202d41578bb1173e081c0288dd3032e2d0c0218db7010e0b0c03382990c1e0e441cd82f70d4218dc22784470c6a1a5c5ff8c07050200bc1e28185002d37566ea868a9baf18346e48dbb1bad37ce0df812a9ba7374c6f98e0b156137ce70286d7055e2ec46f582e5173e081c1598bcb0586183c1c8839b1be5382e1348be09c131b2c3454e0595c21b5c70183ad16ca02bc03186131c0a2ec415e8e0903aa07446098b25168638340a38e0a9c1b013c6dd8dcd1bee02841658259173d382636b8e0305b6183c7044e0b84ce2ac2704cded0729381e36686789c0b2b8436b8e03075a2d940578dcd05b6018c14c860f0c1a0aac14b8b83004600cc5a1819b00e2194c31b86771c0a0e540ea81d1086e304c5928c0701ae13540c84e058dae37b4701c6130c1e0aec15f82e10d6937e615f86b5841e0a5a321c0a10cf21b3432f400b832219e433e863b0c86197c35a80a1001610921d6c1cd0c1e0b6c1d683948daf1b5c5f04df781ae013c6fc46d78c1e37dc6ff86d7179638061d383909bff183c0e683a907291b5e6ed8bb10dae0a6c5c18df716ca09a4558804d016e373416180671bd607540e88c13164a2d0c6dd81471bfb035c6fdc0a11bf3198431f8671025937de36b8ddb1762183c05280a705820b9416d8b9f1796081c14d829d17062b840218085032e0e441cd83a916ca37cc1348ab09be737cc09f814d028e2c045928df581ba04f26f9c0b71b9a01440f186810d0618dc31f868b0c9a092c02b8535005e358c5ff4def8ce61b143484de58256015c3368dd58d9619223e5c6cd0cd11b5e30787cb0dae0e423e5c60d1baa028c0ea81d1039a304c5928b4301ae1f2c6dc4dc18872109236bc60f07320e6c6ed8bb10c1a183c6f2884310e609fc36b8dd500ce0b6c5e58dc116ca0ea45f04de59bb637945d84ded874e2f826f2cddd073637946ea860d00ce37bc6098deb05820b9416d8b9f179601446f64def80ce37741cd8de51baa183c1cc8dbb0c1a0b0417282db173e2f2c5a180511b9213540588def180d37c622384329bdf10cc2238ae09bdb37046b08b649bd7183c1cc4de98c8e1a4a6f3c50b0ad5379630681d518262d0c6f1c4d51b7137863498ddf8142191c3324ddd8c1e0e426edc60f1bb30b841494dd79ac2304a6eacdcd1ba72d945f08dd18c1e373e1d483909b9b06dc5a14dcb840e09226e4c2f71b8f02846e2c6a11b871b2c32e4dc18c1a02dc17b86a10c6e19740508dbb09f6304a3e5cb4316ca36fc6dd80650c1a13543e58191035e06b433e80410112190c21c86b5084a0f142278bfe9b7f065c0cc819b16022b846dec041010936ee30684571b73362c6034db78c1e028c6dac0a5073136ce2f786268c0f17ac2fd43938baa173c2a443918726029c1c842198bce13243034217842e08642f04db183ba14026d7c189034107ee06481fa9b5b178c31686048c07178c31686029b5708440124da78bc611a42648da686bb042c1ae4da983c20e826d3c11909250d762f1832b06ba0d2a6d2c5e708d2132c08684929b47077c1d04da186b2179c19581130695367e2f186028637183c1bd837d06620a42184c31b061202a228cc01f004214626cec21d1b370b8c1484d9983e601e40d74d978baa172430d4d9585be0a426c9c0190042100a6c8c37b06fe083c6c7c2e10521363625684a901cd10be1e9842e9b170f4c21b4d898bd20d4c1a44d8785f636163458d838d961a821bfc60f06fd36062fa840c82d703040b580609aff1b14339421386560d22108c211042617826bec5f30c0535ee0bc84d083eb03040e5815f03e9182e317860a9af317c43044d7789da140a6bac0c10396057c0fb4d73818205dc0304d7189a635846b44d6f82da13420ffc0dd023d07e60ff80a303f135b62f1860a9ad7119405184fa9ad32a8426a8aa89acf17a411e85329acb12c42fa8d63879610326b0c1cf09f5357e06280609abb091411980249ab7172c30d4d59883e13626abc41f0add35562be861a9aa715146a64d5188da11bc0124d4f8bfa16ec19d45a985e216a26a6c21505be095a6a5c2f10545) (ReplayFast.packedGroup 6 0x183c5698b0b05c20a4c29c8299160a02dc58181b71c152b4e2b38ad29b6f1a6471082fa95a7184c30885d50b9e16d42a48b230c77168429b8a6e801313c45888e29039a00240e3860d09f62f62004c4f11c5214e4170860f0b9e0e441cd8db71b9e061422c8069011e0b2430685d7174a00245698b3501ae35845ec84d50c7602d454b8e598072393e6b984b08c77014470580a105320a6c32f8b730c76010c33c8085032e0642562c29b158905ae01d816a9b9f02446e78b8a9c2313ec5cc4dcf8122183c7088dcf168d38460c28091011e13c4584804f08b201a4164860f016e06e4050865d0c6e1a845ce85a11c9d14e63078dcc89e33844048853909e2395e72a8b928cab1b3432a4dc79b8e0bea72ac60d1b1513c60c284f10a72183429b8d8b1809393e6e982fe8a7313c404881850a722cb438dc537168114e60c2871b09e2024429c8e4e9ca3183405b8d61168d393e2b38e4f095a2e6229cc18509e20e0429c862909e2061438d85671c9f184c308860d09aa161c2da8a528e3738742788185011e0b24048860f0c1a2e1459780511b1612b438d8ba9175a11640e180a10cba18dc3508e1787220e6c2c382fe9c0b02fc393c043010913c60c2808f059202443068d8b095a13c47088b85175a2cbc5d4845b00d21c6c02884ad175a183c0e187271c091c6e05580b7016a02c45a48a8f0e362b2a393c4ad175a13540e1806900a20a6439380a1015602d40588a8f159638ec71e4727853201a4028865f0cc218ec31f86790d661a3c1258011002a36dc0c88425032e10e4037808b159513c62568185011e0b2404884f10e4e159c7118b2d1c2e2e62711c06700a2081c1e182830d1a1b3434c4e17830a024404784f10e4e159c30685d50b9e1354524c549149d1c9e03384ad0c1a362c59d8b931802070c22d8e0b015602dc05a80b116ae2a8456b871b82be1b0e01c806089e3019c256860d1b160b2414c829b053a1b0c2d082f309e22cec5c98c01038601441e1845b1bc113d6711868e89e3183422c85670e4e13c40288e510e3513c622c85670e4e019c278863f0d1e0f0c5ce44f18c1a198405084f109ea2922393c06715ba2df45cc804300a202fc04483c30872113c3468bf90c760f1470b46c3895a0b2472784590ace1644361863f0d1e1c9c5cc8e5380a20f0a393c6130c2216d4306872714a60f0c728c4d51659393e14e829b0532019c256860d1b160b2456b8b9316ee300402883c30086116c346868f0c7618fc33c86610d86164413e860d1b162cec16480bf010a12b40cb8c0108b6070c050818f016e03445ab8e1915e939363078e3f14dd392e5c98aa1078602d46c348839106161404d4e49836e066c05080731c8f197436586529c8b02fc2278e43808a0222720c0b105420bea71ec03901092646307858513212096307860d14a2264c0c488249c7738ec030815f02b206b271dc039007606c271cc661014138460e88e109c6f07446f54bc984020a5a1e1c2070495023e0488185170e38e471e808f01560f0c0e88e11174638dc01c820716620b4c71d868d0c762f242568bc49c770b4c0288e3a9c6f2a4c0598b4b1ba209d25e4ce350d321acc5318bbd0ace13541418429053210e40444a638c1a37c21e1ce3d07862a4c0598e3716950f0e04881851c720f0c7088e3d01562ed401c8b871746184c2ea85cf0b8e09a42a48bc916de14b415c853714c6022271fc27d1325298e227844717762ef428e856714c50f0e5868e3d0156023c71c818501222e1c16985d50b9e029c0e68b311696035c0598a931c5209a42a48bc90a6e0f0a714c6110c1e38a21e1c03900a2184c3078b6f0406092c346863b0c72103401183c3052e005c15c80370112113c5dd4e3d830a38d40488b8705a601443078e3d014e06d459880650142198431f868f179214dc1258201040e0a5c5d14e3d81222e1c0c28e3d1c222e8c10382d300a238ec5988e3505a60144306868f0c7e19840508e3f038639045a54e118c1e384271ec065166138de3078e37072138e60c28e3501222e1c16980511c062b3c6ed8063174638e471e80a11c7e2d2c3068b31038639066b08bc49c7f06dc5984e3d840e0b4c02886610c7e1a3c71dc24b0a6e2f2271cc60f07222b3c0578b4b1c6f0ea45da4e358c1a1164719cd8b1779024630782e50122384e0da8398813722142c6888681230614709809105ca183c04d8dcd839a0e6204dc6110c1e38a416780671c06376c172860f04b6098c1c88399073607540e8809b1b9a00245608ab9158a37b453b4dcd96962dbc5498ded16190026033829d0162002204dc60d013611646c58dcc9c2702447018ddb05ca06143078e13073138c66c58b3a9c5f015c716c00302550bf617e80a09c571954710c6cd0d450246048825b0c22183c71081cd1c530f041c84e278d9219c2712c9d70b1a2752711c6c90cc138861728dea85fb199417e86478c8e1a9a004c2c90c1a0bdc6e486a10012013c31b8b0b0d2e362c1418e1f8ace2c5a70ec06500ce2cba048c2e50c1e02441cc4e1b965e06fc5854e19835236f270bc6b3084d3856365866c81230b9436b8185036a07540e881cd1c26019c167809116de2c1c5958b4516fa02dc22d8dfd028e2dcc1318a868123061417286d71c260b3c03381cd03a207540da809116962c345e2845b1bda)) (q (ReplayFast.packedGroup 6 0x146f24e2f809a194433a8e2e9d2b116c6dd44f589ea093a749c60d0c1e0e144784e919b162d5a747cdff16493a3673f8ab89d17183422b8d8b162d3a2606b81bf00ce0dac743c18f1cf23a16713867a9d071994140869f8d761a7a35ac60f16de1ad45d14e819d022d0a58dc20f16353a061b58bb09c9703747254e7f8c1e0ab41494e479c8e028273ecba306d62eda58dc60f05560a52441c88303c52a9658d8aa49cf71f0432b4e7981ae04aa73bc067050139d61c2839e9ce7183c7364e71809a02cc0dc81e30256389c341465b8d76196a737c0bd05661c9a736c21505be0a5a5adc69f002e1aec3224b1b96362c140a98a7c9637052c0a48a82954b2c6c5ad8147154937fe2d785989b071994050490b86420cf2443cbf10b422fba43fc297174d1b5e1cd860f0dad09ee485860f166e09ec1cd86d7910e23e213dc27b12162cdc41d887f16620b1c3088613139a0eec36b8b2f1c3a39c415c8b2d04d2081c53f8283016a1a5e34b8d8305ed1b5e308887f12162cdc4e683bf0dae0b8c6ff437586420dd24e6c60f139937fe5a1860d0c46358459f46d7921621fc13d86110dae2cb46ff8e6d1cde0efa36bc6d71ce3184c41d82b904b62cd2736cdff073639b2737c60d039e2cfc4a184ed129939b643f8b3112162cdc163827b13a61a2c36586a105ee39ae05580a89c6f2d0c3118b3e9bff183c47c890b110e2cda4e9c0510c1e372c1248bc9165d2736443896a9217183c1c8887f04f62cc44858e610c22183c1cd8dcd165a0b140288e610c1a37ac6ff81b503aa2ca459f80b71b162cec03484571b91242e5128e610c261b5c71b825b057121fe13d887f0c1e0e441d38b3490ff39ac43f8e71110f0e14485487f9cde0bac5f7839f0baa171c13286130a5a21fc12f85cf10a22734186830113ae152c73689d290ff0c2c1b08317110e21fc2ab88889cdf39bc738c30b107539be4858e6b070a2f32736c5990a9109ee13d8e6b8c1e23e2734c2870d363996364868f1b951ade5e6825b04be2dd414d8bb686e339545f2432997ca11645f84327841e0a5213dc32904f60dd419382990c1a183c59782950526006c011820f042a029416082d705c610dc5958b2d16622d0c59d82a100a209240348459157a1a4c04486bb08721adc21383c5089e2ce213dc29904f60e141b88b351cd2096c1328a7f165a2d04598804d016a372c14e8693157a1aec0218651017e02242278b391cc7104c017805a86e32cac59a85c70baa184c296890b12aa0894731432986e20dcc194832104f6399453f8b351cd309ac1348b3105362caa732cb37009a019c3078e611cca0e540da81d103aa07345818b3f165202cc0a3812b0ce61b1433180a11ccf115c72a8b3a9ccb2cd4731c3531135398617482db0011386605d8e188cd319a4366864a9cbf0c841b84e5d965e159c59d4d699ad229fa72dc60d1ac128965128e369caf0b0c1628b849c6f0bac00482e90c22183c6ee8dcd9b9a0f02512cddb05d6289400482e91bfe38dc6f581b503aa16742cc8e1d0b3e15143068b09170a2d1c5cc804f058602dc6c58dc708ae2e4a726c4570c75384e05c8e3c9b7b028c6de4a25944a384a70dc0b71581384e7268e131c2e0ba46ff8ddb1bd6386c05180b1016e1b0c5604e4d9c26385c1748dff1bb618dc70dc2e9058a01446f581d50b32167c70e8e1b1b8e382c22b8bac9c97074409e4e1b85d20b14028859d0b3214d42cf8d870785384e70b82e90c1e384a70bc2eb00112b4e3658696958b2b4c5628aca9c1718346c58ba89ba300a40394b818d921a3a569c2a1053a2daa441c6830f831b2432644f18ace2e4a04dc04f1c15023e06b8b2c8013023c04880091cad023e3068d8b011e00245e9408f80a200242788185011e0b2404886130c2217542e78a25013609a42da85491caa2c5c5508c050b4214dc3e0814716ae37fc1708ba91c9a392a38dc3210675026e004808f0122061430986110baa173c2da854901362ddc5c0871b0b4214dc15c8b6b1c9a220a04dc271144a026a38dc60f0c1a1c6a04dc60d1b16301456985a10136380c6e7c0b90d852b4e14c829b1bb62ea2412c0c903f91c6e1708297004610da31fce5517a518ee6c58b928c6f02dc05a8a828013023c04881851b9e002441285670c6e02dc6ee83a90c7518de0c288250ace2b4c0048dcf08b201a404782c9012218fc0dc81bf0c6e18ec1d486130c2217542e785b50a922d8c178871b14dd2d8e4e985871c4918de103860f05061a5c31b86a11ba60bda512c60f06be0e4231dc6130c2217542e785b50a9218ec5b1463f80a20b2430780a10cba198431b863f0d421a3c70b83c2904b2b4c0048dcf00a2061422c8069011e0b244128ddb144a37445a481b90142198431f868f1c362a3c1348baf16d614dc101824a9c3701440dc80a10cc218fc347865d0c6e19240a38057000a2ebc29b824a9ba337440044e0b8142198431f8671026928966ed80ab016e02d40588b49151e2b2c0ba86c2904b00246e78051030a116403484f1011e0b243098299104a0ae41348baf151e168405a8e1b1b8d2096701829915a6373c0c2845900d2023c04886130c2218342ea85cf05c214e472d8e0b016e2ca42da854916c6168429b8a51104a29bc20f80831449396e0dc81bf16512b4e6e7818508b201a4278808f0122) (ReplayFast.packedGroup 6 0xb44306860f0cb22eb41b588f1177623e232cc1b5014e183430782970526008c14c84371b921164600463b809a0b4405a8d8513a601940da80a70cb218ec311860f1bae3a0474cc29905253616053859d0b3214d42cf8d85049d274e16880a70c9a274c34586cb0d42188c5a185990b3e37dc59880b505fd37de0538dfe8d6b029c31d836b0d6a37dc1d8863f09da24126fbcba516362dca31dc60d0c1e18ec4784ddd9bba2cdc6fb808e96c70b4c02680b50142197433086cb0d921a8434782ff0496167c2c1853516c53a5e16280a70b3a166429a859f049636166c282fe9bbb029c02f8589011e14e46ee8e97058a0b2c1698b4b16922d946ed83110b313a5e053804d0c1e2d3c1d38b4b016a3a645b2859d0b3214d42cf82ff0d4a1b24347824b07863a5a75ec29716913a662c080088b13017c05385891d322cdc29c8b289d5f073c0ea8b509d3316241cd808f1bba37de43f80d7036a01346fb8e2d8cfe09226fbc0a70c1e0b1416582d3176e2e9c5f88293061a166233fc6930d7619d409a45898736023c02f804d05a23a4c36b85890c9a0194393867f178a02d45ddc1b50c1a2eec12786930d76199405084211ba3362c6004bbb814e2eea33fc3810252075c16881b5014e013432d867f0d761a4c1278bbb8a6a16342ce8c128cff035c032804d0cea19fc73c818f027e065c0fc465b80ca0b44053804d0c1e0dac0c48bad052e0a4c73f820105322b7412480ad005201c432d86928e4f0b443934ae585320a02393c1cf0cb3035c0da804d026a19cc36286911d31193659f81cf16511626749860f070a162231dc60f0b1313b4479408f80be029c3068b2d168e14e40e78b8d173216240478e928b13017c5a381cf173239340538539171a2cb403281b5009a18343078589173e16642cf863b170a0a5c1498023053210dc5c984d50c7e0c445c380b5058e0bf231fc60d120518ee02f8b47039e2e640538539171a2cb4306860f06d618ec04789668c77029c02f8b470a722e341668589173e16642cf81cf173239340f5863b170e0ec45c5463b965a01940da80a3009a02d417e8299053a0a6c563872716cd162602f8b47039e2e640538539049b188c5c6408f89aa18ea02fc659049a16240478147016606d40268b9d1ba2017c02b8ea3082a009c014802b17222e5c5638ae9089e0f2c24784028b13051c059804d0b121a0c364864d0ce2015c0a381b5009a38b22c4c63f028e02cc0da804d03c6065c572866d0ce61b2c36286490d42198c3488057004e00040028029005e2eec0da80a3014e0b1417b82ff0142092c14c859f0b1202142cc8ae09777028c5678eaf17752b960da80b3028e078c0cb81e71d7a1844307839103b218fc1e081d5009a37dc5958b3f09fa2cf409680cd019e2b94023834702e6047275ec60f0c7e051c05980a7009a3ad4324864d0d961b2433686a51bee2cc416282f705320a6c1498b2e9bef06d473c463f83aa051c05981b5009a380459a8bd901ae18fc5b98dd11d6918fe59a8065028e02cc0da804d16362e946fb82cb0142115c31f4eb5809a3ad232cc24d028e02cc0da804d0cb23aec75e8b37176e035c73c8e710cda065c0cd86cb17d22b5432480591cde00b45ba4ebd836a19640a380b31d730b446f24659849a051c05981b5014e01345968b8d01ae39e432c8e710ce22b1c0cb81990d922ba43548dbd1d722e14166836b07113ae614c804d1cfe0abc5c38b67058e00b417b80571d671f043524659965a01941268147016606d4053804d0c1e066c0f18e870d0a0dac3628b850cb20a4c14c802900e13a1e06b80651d0d374632486cb0cda04b243fc0a70c1e0804103887e97d3076409481d71ba22f8c208849d17d1374659b80d700ca051c05981b501460134096866d0d96194c75984610872113c6e88ad49d67028c0cc819b15e22b540208eaf889e021a717c04d00bd09360a380b3036a0134757824d165a019473c866d0ce61b2c36286490cc638bc0508eb316ce3ad601680569d6702cc051804d00ae009c0148ac71cde02145c382af1cad3ac60148eb89c5f18347268b9903aa2e3474986d7084218ea126c147016606d475d8eb1166209345958b1b1d662cba126c147016606d4053804d0406379471782d30d762d0c349824c9d6306d475d8eb1028e02cc0268e790cda1b2c3248eb5159e00a402b4ebb828e02cc1628de49d6b01340a381b51cf219cc36286910cda1b2c32480b3014e3ad46f2805705a600140168eb7049b093429a859c9d73066c0384eb797622c6c5c14eb5828e06d40598eb385963792757ceaf03b206bc758c04d028e06d47588e790cda1b2c32486730d8a1a440a380b3036a029c0268de500ae0b1416582d3000a00b435a824d1cfe14d42ce8bb09d63051c05981b5014e379416282cb166239fc5974eaf83b206bc0cb8147016606d40268b2d00ca035c73c86730ce21b1436486630cf6063c0c88eaf14c62e4a757c065036a13545cc81d5171a1b5c1c1842101413ab60268dc29d570b341618bb69d53029c22c8c131d4f15142ce4ea58ace3002751c04d005e104c02c4e4d8c1a3932750c2d517613a7e1ce82fe9d3b18346c58b769d37362c5f24be19706096c5f04bc9814e183c6e5824917922c2a74cc0a70c1e372c1248e9797922d226f2c04d1c5e1aec34982490022))) (q (q (ReplayFast.packedGroup 6 0x1a1c2c58e1d036a013430683c70d6e2d0c5b28e810396073c5928c1301ae36ec050865f0d9a19e46f181948d6f013402f858b012239cc34383c70dae1adc43fc5670c1a188c32d81cf1d21196e3068dd08793183432d845b07911ade5a4861d839e188c5d643c9839e37421e3ce731c3a06d41b8ceaf16a22cdc5f88ba717d6072c3938b130142035c32f86cd0cf21acc1b8856709aa10ac1e38195079218741b685c28b17017c053887f0b32024435b858b073a221a2c5c87f00be029c2cc80910c2207641df86b71c5a39cc3438e1d036a013430686130c1e39242c58b4317623a04420896712d60aec6e4842114c6301a2c5c05f1ce638740da804d0b15392602f8e731c3a06d40268bf10b17162c6e44e2d814e166444382f1139a029c2cc805f1ce616145d8829b17c11ade30881d900be029c43f859901220efc739860d0c1e38b435b89bd12da275c13e8bb1165e2e9c311818d03122eb40e98b0b028e39c235bce73073a1adc5d34e2d80be39cc053887f0b320244343861103b20efc0da804d1c5a387430782fd12da275c2c78e8117e138b61ce8bf11c5a11641b84e2d80be39cc70e81b5009a371a6f0cbeb03a62c4a6eec65d0141305e5318be490830e741b5884090ff1844309808f0b691a1e75582c7174d09360508dc70cba1b2c3508e9f174e0a6c5ba408f80be029c753405f836a029c026808f00be07440e5824d0b32167c343887f165a2d1c5c68b991c9a019405980a10cba1b2c3508c171d3e2e1a60bc0a71bfe093243fc0a7049a017c0e5808f009a183c43f8c1716be02cc6fb8bc5073a3a5c1008207052e2eb260bc687014e09342ce853500be072c0da804d0c1a183c60b8b290166399c6e282970046080421b86b500d22cea6e2ce1d165e081c35a4c178d0e029c126859d0a6a166402f81cb036a01343068065182e37146eb86b508ae3a426ebc0b50b5e2d2a6e2c0a70c1e08041038ebc982f019443f8687014e09342ce85350b3206d4026860d0c1e02cc6c58c170402081c14b8e0b08ae13d627a80a0982f167c35a824b08ae1a2c36585af0d423a7c5de4b6381420e746e282fe90ff1a1c053824d0b3a14d402f81cb03a2023c0da804d166e2d4443f8beb00ca02cc35a87278c1a115c74d4687814e09342cc805f03a2183c39382d1058a0b2c5d38687176d1c9e053824d0b32017c0e8860f171a0b341638b85170e1a1e1868292849b017c0e8824d0a7314e416982d5171914e65cf82d117e1093629c805f0396074404781b5014e0134307824d173e2d0c5b28bf1182636ec03280a10cba1b2c32486870e4e2ec414b82930402083c14c8b83005a1ad402d82270a9e305a393cb4300ca06d40268dbb0142197c36686990cf2028c306836b040e0a0414c8dbf031e064c00184d5180e10cc21c8e4914c62b82126c53900be0744047860d049a2e645f58b3f0e4e2eb41b58b63177711646e84b638e4e2eb41038b3f00ca06d4026860d0142197c3668699050e274e2b38dd08e4f2cfc03281b5014e0134306860f052e008c1008437180211645dd424d8a72017c0e889d30e4e2d8c1268dd703a2188c43f4dd788b606d402680650142197436586a103a21ad431180a70c1e2e9c5db82930532161c17d4bc989aa2ef25b1c05f03a2188c59b47278c22017c0e881cb13a60efc22d81b500ce1c9c5968b3716522cc4103839d16c5274e22d85390c1a274c13d8b2d1792362c72e4bc9836a029c026860f052e39fc0118201157a018c5ddc6b5164714d420649d380be072c0e889d30c462d424e9c45b0a7206d4026806501421c9c32e86cb0ca6017c0e8862300ca029c3078ba7052639fc14c8eb115a91c9e22d8539036a013403280a10cbe1b34359805f03a218346c5806508b61834307862317ca1354354c567130a10ac1b6863b8c3a18ea094c60d0c1e04a45a845898ace261229cc05f0396074404780a70c1a183c05980b5015a2ca45a88b5f16ca2d2c5608e7f14c62d24094cb5706d6159c26a898480bf023c02f81b5014e01345818b09163e01940948e8b0a722c2c3548b2505a6162435a80b5015a3a3458646a980be2c0c0478b1f0c1e029c29c8b0b16120a4c745812900ca06d4026859d0b3214d435486b5058a0c3458646b59bc2092a29cc05f011e2c7c7458b0902522c0c03281b5014e01341658539164a16742cc853504961a4c35d866501421aa605a85af161914e602f8b090596023c58f8e8b160601940da80a7009a18343078e55162e13542b389850c3a188c1b68b130a722c1405980a10cbe1b34359842b0c770f1c1e485c2811f017c0e98b0903aa2c4c0e78b05014e023c1ce86d71d262c3474781291606019416880b3036a013431d86930d76199405084211caa2c5a31dc2d10496162629b8b228253029c3078201040e0a5c585408f809a017c0e981d516262c0c58481cf160a02cc03282d1036a029c306860f17921a4c345868f0d761b2c36486650d421aa4050838906d62c2c14b829300460a6421b82f7162e2c3422c8e8e80bf017c04785891bba18ec0944659836a19fa094c9d301ae0b441c08129036a013439381d70cb21ad41018e2c8cb7183422c8e908cb30e0430781d717b22f141d8863f0cb623a231dc05f011e16246ee89d305a2013405a8d850c761c9c32c8c128e4f1c9c4e9465980ca) (ReplayFast.packedGroup 6 0x2d5c02f8e731692082c5b285670c1a183c5a8812906d60f144c28b55083a113c4be4129811e02cc0568ac114c62d5c02f8e731692082c5b28567016a2d2c04a8e1d16a204a41b58b5f03a62c1406b828504b22d12142c04d005a08145ad82868417023c05980a71bae1662047c05f014e18340478d8b1d4e37da047c20b00be39cc70e81b5014e01340478371039607340e782851ba2028432f86cd0cf21a643598ea70c1a362c43f842715e2035c0ca836b06da2fac5f2863b0855109e5928bf101ae0dac0ca4371811e017c7398e1d036a029c026860d0c1e2b940ea81d3050a0dc431e8d8b084e221c33c86cd0cbe028435b832906d626142c5858f16c9221e0c8819301ae0dac5894427814e109c02f463d86e22b940e981d5011e017c7398e1d036a0134306860f110e2ae46c586b70652035c1b58985032a163c33d8b651b721b240cd841b0c7a2b844bd8e0d17c12ae60cb888706e2029c02f8ae503aa0a140e9808f1ce638740da80a3009a1834050865d0cbe1b2c36686490cf21a643598ab91b162bc406b819506d62d445f28be9028e10ac003805895e32c4c58b83c70855221e1b880a700be2b94213c1d5050a39cc213888695cb017c7398ae506e2029c1428185059e082c7008ba495cb0dc402f820b1ba2023c7398e1d036a01340508ae51c0207440c2805f1ce638740da804d0142197c36686b3011e18345788d8b15ea004c06b842b162d2bd65a7805f1ce638740da804d01421984364867116212bc602f8e7317492b9632f86cd0d661a6433c8e1d036a183457281930322004c43f836b17e2362c2158be495cb06d4051860d032e21fc55c8ae516a2362c0cc819b17ca2bc456a8567008210a421c808695cb1834307836b130a362c571c6231d492ae65b28bf11b7e0dac14c819500220a0243fcba70d032eb43118bb0811f082c02f8e731c3a06d4053804d0c1a023c0e681cf1d020a147388dd10142197c366869906e2362c0c683c90833188c60043c986d608262b38208831b304c26a8db8811f017c0da80a70c1a1a040ea81d3011e0a140c684191b163a9c194836b0d6e162c1e446b7964a116458b458b809a162a20cce731d4e109a142c285059a0b3c7538bf0850b39cc5d38ea70d6d0636047868103a6017c7398e1d036a029c026860d0142197c36686790d32362c7538285031a063c00880d7050e387c592418d8d020a1433086c90ce2075427481b5031a0dac6f08b50850b1984364867100be39cc43f8b48811f1a040e9808f06e20a141e4c3c916c90a1602f8e73084e027c0c38189032e082c70e81b5014601340cc819b050a116472a8b1715ea2b5c7378dbd16ee0a6410282810d361b243388e2c850b066c04f81870312183c6dc8dbf15c2108420c8299056625f41428b831c1a1a6c4e9c6c90c79109e70584591761023e34081d500be39cc04784270d6e3932213c68103aa023c0c4819700be39cc70e81b50146013430680a10cbe198436686c90cf21a643598671110e362c4e98b651d5e2d5c1e38567084e0a1421c806f0532022c56049d3830e06240cb81d30416017c7398e1d036a06640cd8e2d15c62ae47378ae4910f017c7398e1d036a013405086610d9219c45d3888717611a06105805f1ce638740da804d0c1e39c46e889d303ae023c0c282cf0142197436586811c923a1c58f8dd316bd3a1e02f8e731ce2274c0eb808f030a0b3c1058dd11c3a06d430684d51b162d5c58b81471bf9392602f8e731c3a082c6e881b5009a39c44e981d7011e061416780a10cbe1b3434c860d032e06247468189032e017c7398e1d041637440da804d1ce2274c0eb808f030a0b3c050865f0d9a1a6430684d51b162d5c0cc819b15ea2b5c7378e491b79274e02f820b1ba239cc7388e1d036a013430681d11d020dac16680a11d16197c36686790d320dc40c78011050e3a1c4e98c129ba3029c3068dff1d2a3aa46e84e8b832e017c7398e7103a23a04166836b1c3a06d4026860d0142197c366869906e23a2c6098e8d96be362c0cc819b18022bec56e85671b7a0a641424e8b9d023a1e26a86231b7318346dc4e818c1a2fac6c584d517c939c670584d5175939762b38be49c9b2e9c1678bf09bc338b46f04dd3828e374c0f14b119c5a2c42724c29900be39cc70e8281050a08145c185671d392c1e050865d0d96192402d4ae596162ae45838dbd040a2b92716c04d028e04b26fbc05f1ce6378e13d8e5d168510ae2b3842a9b77188c603487f80be39cc59781b5009a21fa443c05f1ce62d2459781b5009a188c5d6887f83a62c2c0a38e788d6f0b34750458b828e3a1a1b8cdf70417017c053837104162edc75380908417017c1b880a7041638d47538bca8417017c739837117460b34598836b1c3a06d4053804d0c1a183c050865f0d9a1a646c58bbd1d4e2f2c2b3898504130a1c30f84d7041608242e143c7859a0dac0098015032a108c143437180be029c753858b00be39cc70e81b5009a02443438371078e017c73980910d0e162c308860f110e0f2435b8b2916920efc1b5887f12d50f2622c83c88d6f073c2c5805f012239cc34383c7110e38740da804d0142197436586a10c462eb45ec825b0d6e2df2443c05f1ce638740da804d16ca2ec40e78c131b76028432e86cb0d422f8435bc29b05ed0f1e02f8e730122)) (q (ReplayFast.packedGroup 6 0x134306860f12fa028432f86610d9a1b2433c8671181a25dc58f8ba31cfa03645e24dd786d623c2606c60d1c6530161c282fe97d33034252818b1649001e032804d0142197c36686b30cf2061c0138007000600a4212819117d22b8421c8197053202325f8c293174d2fa6032804d030e3a4c6e44b1f895a127458f4bbb80aa25da5a7c59f1d260bfa572cbb714a32f2c3118bc492e71834529858d14a1036e4b980da95c7188c2c446a98142374c32f412d809a04b22c4c60d0c1e2eb46098d8b06d6162460046218382070c5f540db80aa183c5f480da875b015416d860f072a0e9c1d68b4e81b7183406d862106da362c194462181b60194026862117d6264c0db836d0a72028433084ad0d922c4c3388bf08c43036c065818700ca0154026860d0c1e070c1b685390c76028432f86cd0d66362c5f280a905ae1aa45d340db80aa183406d84fb0c1a0db474a8bbb1825036e20e836d180a0db429c81870c1a183c6c580db0ad20dac57189848ad301543118bad078f032c6e840db8382019402680a10cbe1b3435986990cf2061c5728db901960dac10383c7084a064c140843900de065c14c808b15c103664c281950ad2188406d80d90b85374e36686b29ba30b5c0544dbf809a028432e86cb0c92016c00286b4982f0c4c0544c059732188c5cf4bf9808a021a5f9cad507922e9a5f8c0d71c591ade17486b697d30b6c1cc49938c1a35845a849918c1e26444c94be18ace23e25e4c60d1ac22d2a5e0c60d1ac22d241e48ac097572ec41e48ae084131a641044b7785ce3a9a5adc39d12d5023e026808e83170704032818a84130dac166806504112d5630f85c2825b12b458580d7093a04b40a58baa968b01342568b0901ae1274096814b172d2c7e0268bc1161a052c0994b1184021ad24bdc2d500ca0704256897a830f10740c34af58c1a13ea572c6610d921a3c5d88e73173e0e0429c804d1d6e2ae6101824893eb052c6f2497d858e0b445c3497b83162c2a4bbc2e306e11076306805509f50db616e8dfe8317035c04d41878c1a362c0c5836d1826019402a8c01030e02ac05980b5015a2d7c5e28add075a2fac1e48bad0ace0dac20e887f85b202a220ec0b5178a02b456e83c9175a02546098b99040e0a1c34d86c90d1e107429b8c10883b025402683c287930b5c73f418786da30040c38beb03160db400480550c1e0b6c43f8394830f062c1b68c1308b2019402681c105aa028432f86cd0d32061c73983c91759061e0c5836d1826116403281c1009a0b54050865f0d9a1a645cc8187175a159c1b58207050d061e1b68b990316304c22c80650382013416a80a1030e2f1420e85a1182118e62b285c2883b0b5405086610d921a3c3078dc705320a541008248830f197c36686390cba1b2c329836d00ca013430782d71cfe0a4c14b8add05320804014841900e210740c3801692e7015416c8887819602a231dc18517e10db63068d8b06d91066014807486db135420c836d09aa062c6dd44198316135402a860f1b7618ea1b6ce6117c9062e3068d8b0832062c032804d18020db416082dd05ce0ba41718bc517322fac5d680b5040e070444384211cd1221e02680a10d6a197429a86cb1ac619245fc8e6318210db620c8c010316019402a860f0b3216bc5e28371175a0db416180b50b3a14d40268ea71732081c1e186b50d1e1084364869b050d0db60e0836c90ff0e9c5ec46b780aa37aa20cc41909aa070c032860d1b160b8c17382dd058201345d48bbd172602d410386b70b2630146b18bf3005e104c02d86490d961a2c12446b7840e165429a84f30d69106626a8055009a183c35b85990b3a167c2d7853506e210645f28ba9177a0e5405a82c307360bfc35286c90d1e0f0c7538b928d6f135402a8599083201542cc85af06e202a45de8ba907021844309860f019202fc5ab83bf15ae0aec31ec29d1081106630686b686e3184c3078293052e02a4107820a8317062c20c82e906e22faa20cc0550c1e0dc41b6c39917d5062e0c4818b00ca013420c863d05820b7417482e306da2e9c3938bb7015a00a414e8e4700e118f602a860d0b3218f435bc58b086518f620c84d500aa183c31dc39917c9187614d8a2486e30154309860f06d60dc45d6458b88ba02a220cc0550c26183c1b58e7106e30b8c1498297041e166405485af041702fc15f41298c1a10da047c5350d69017e171829680ab029c04780b5015a01545988abd14c637fc6fb405580be029c306860f025207340e78e5504163a9c1b8805517d63004609836b0b1101561b8820b1caa04a40e6860d0c1e10644c280550c46397202ac419036a017c7398e1d041604a40e581cd06e2029c0478ea7084e19ec3648671164a035c026860d0c1e04b402a8972883304a40e680a700be023c753837106d62fc40568e5517ca159c56a820b014618344fa8461089e2f8c2098bee86e3029c02f8ea71ce62ec409481cd0c3a2e9a105c129039e029c04780b5015a082c0c681cd1d02395420c8129039e029c02f808f016a02b4105818d1ce639c40e68e8106d613542b3808f039e02b456e80a30c1e25dc230844f17f2104c608420b841616621b6cbeb15aa135460b4285975a2b2c26a8a631751082e2d78acf178a298c5e44129811e02d40598b4b025238045a74129811e02cc0568ac114c6) (ReplayFast.packedGroup 6 0x6c01c8297031916260518139827201820c6c60d0c1e1a041b5818d0b12188c3f586b316c9063630784d5031a2d7c56e856703361fb2339c60d0c1e23e44788567031919c606b82d100a2081c33843bd84d60ef2278c00709e1196e306860f11ee25040c487e28c7f0dac5f04639800e2a3c1b5865a80db0f1c036436986d22d52310c0071562188c55441f5802e274c32b408b9c8e01d2036c06d0c4218fc59b406d9c3a001c0fa85391bc618e4278808b0c1e0dac0368b93162e301c028820701ae23e42c686718cfe0942036c36b0116196c061836b0c1a183c37488f111f2108406d85670846035c5cf8207031604d433986710d8a1b24320869d0cf6005c140818f004e01b414c8197010a2b82278c4f11535196e003860f17c22ac231cc5391bc607d40458007151e2e14585805101ae04d433986c50d22099c55c8b6a8ad30da426b861f0c7114e616e888689e309ac5e64209800e18343078a9b1ad2375a0fac53906da378c2b480c303ea14e41b68de3095a15a4061808b0c1a08245f28b511d0218ec2b380a91c7613c4409819b15a908262568de31c3a1adc10486230cb508261b584ad0186183430784590ace1bec4c284d5041202a45af86cd0cbe028405784f115b91ade1b584ad018618343078b65031a02a471d84f10fd61ace0cd8ae083eb07d4061830501511a1e18380a88cdb36ec6004569800e18343078a9b15422ac41b58567130a12b46b441f59c7607d229cc007151e09ac5d244f1818638ec1808e3c8117022c16682cb1719022e0458ba6884f13545ec43ad9732061e26a812c80ab0a040088207032a2e4c26a8b98800f001c730860f00aa0e64003c007166e18346c5842709e2109c1d68539000e2d0c0c38b3116762cb403484590ad218fe0e28015095a2c0a2b4c0b5000e09ec026860f01421984364868f09ea09242c18201169d13c6739818683c70e740f140db81b62c92215cbbd1746159c5e5442796ee0eb44be800716622cec59680b5084e12b424e8b03167a07144fa4427800e01544bb8b2f00d22cc405a8015167e399c5b3441d9d561a1c5d143ad800e2cdc306805509f60db40038e36830f001c6f140db8ace2c2a045c2d1170900560e48b3e800f015400380ab002a022c004808f85d202a2045c015000e02cc1d64015800e02d40598015011e0154003808b015621fa045c08b00aa061c00380ad002a02ac30685d50b9e036c56a863b14c62f942b380a9060e294c2c38a4881b7022c13c8187000e0054059860d0c1e0dac4c28d8b01b6188c2b385891ac22d5a06dc60d00aa001c055860f030e022c1b580b501520c1c2d389868117001c05a80150166022c047cbc915c9022e00380ad17e6001c05680b3178200542b48baa802b0db400380b500aa183c3068187002a375c5db400781b6001c00486b7000f001c06d81870c1a1844307808b084e3a54047841d06d626142c78c131ac20efc5b28429873a259a20ec007084e3a5420e8bea884f2ddc0458007013a027c02680530c1a10a43938b8d17d6264c6b084ad093a2c4c55280d71c5a19b433986cb0d8a19243488057078600bc29a84268853183c30681871bae022a1c9c29d1085064e1df812d9d2618fa045c00701b6061c0458e95011e04b422c841d0cb504b630686110c76304c6b083bf16ca03661ce863e811f38d45e5408b800e036c02a89771c16115c20e8bac802b25dc5d1400781b6001c00486b7000f036406d818700ca01343068621000e39cc34380a10cbe1b3433c86990d66023c09681930c76362c5f28567085610a4009801508720644141819705320a7456a80bf0115064e343862100ca0dac0ca81930022034406b819705020a6414e829b1caa0e4c5788623095a16221c9cb0115c22e0c0238bba825b023c3108065009a036406d80071ce61a1c05086610d9219c45d38bb1030e04b4571408f96ee001e31080d9030e0194026860d011e14e4050865d0cbe198436586cd0d92192435086790d661a3c0038393171a18ec6c58be5078610ac29a83c5084f358c5f14393830e14e4306860f06d6261472a839309e22e7a1c9c62100ca061c1b581950006033402a804d0786015c5f4813f027a109a003c62100ca013404785390142197c36686b301b6061c02a860d000e2e9c6c5837117ca02941c98d6317c60f14212897b88721182003c62100ca01340478539014219843648671000e2e7c5a28b1e800f1884032804d011e14e4050865d0d961a8406c818712f6303429a800717d31834307858d0b0e30144c2400781b2019402680a10cba1b2c3248db9000e358c02d8bff08222fa24bdc08f030e2ec44bd8ae2981b028432e86cb0d42183c35a82011d260a5414c82f6977702fc0424b4f852a0a646e34b1f8c462e62047c62101b601940268b4f1d56028432e86cb0c922c7c5c68207011e358c5f18e6317dd2c7e032804d0142197c36686990cf203640c3836b032a064c008819705020a6414e829b163e2d9e02680a11cca19825a7c0db00aa2d3c4bb8ba6969f188406c80db030e019402682c70142197436586a11776382c5c28b4f00ca0134050865f0d9a1acc0c385990b2a02940478463002a3702310c1c1036e264c3104b1f958e38145b340d981b6036400486b701b3036c06c841d15c903665bb80db176e07040c3806500aa)))) (q (q (q (ReplayFast.packedGroup 6 0x16d42c288fa825b0a64096897d03820194097839d016e2734210818b05032e7c0288dc8825f04b426b860f1796062c36b8d59070a23b4041858d025e196a0c5c12d09ae183c14089cc81b718441df897d0c1e022c06d8b490c7e2d9206dc12d073a02dc4e684210316036a0c6c61100da0efc0c6858884a3015430682511b7613ec600425180da183412884fb03190a062b2836911d10636308806d077e01540c68621050a0a041d6428596ca188c5af4281817218441df82810382019405b805112fa1164050865d0d961a8474f859f08c90a0660984d501b1063630883bf035e063430883bf030e2d7a0c6c60d0c1e0e741408187031a2b72140c60d18262b8426a819b0fe9094630883bf0c1a061c27d8bc48413014412541938c26183c6fc8292831b066c3fa87e90ad21fea09cc0070c1e2ac45478a830ace0dac5ad408b8c1e10ac73e88f880ab01b4309860f00aa0b8c1498297041e0afc04580bb015201b402a82e30c1e0a5c0458201003625f42e785d70396073c2ce85351c9e072c0038a8b14fa014412580d70cb1022e02a860f05c60a5c100806d01162e4c5de8b5700a20e7405b8e9712ed022e308806d077e184c02a82e30c1e0a4c14b820f057e080400d829912fa25dc051859d0b3214d42cf808b03a604bc09c8061093a04fc137846102de113c041818d168e2e745cb8ae917220e740cc840f0fe106360e0805104961a4c34586bb0d9619d435082f9073a39e45824139800e2a2c541863700a20e7474b412f8a6a080400d897d0382001c5498b87161a014406b82510d261aec0308675027e04ba045c0a30c220efc00d897d038201940eb85890272001c5548457000e2a2c541863700a20e746e44055838201b402a80a70b3a14d40458b93175206340e58671162d06365d4820700a22ef45ab839d016e3a5a045c055014e167403685cf0bae064c0e581cf0116063472c8208831b072c29a897d170a2c2c02880d70cb2093a045c06d01160634331408b8c260aec003860d151e2e8c5d684d5011620d41348ac48327015405385990b3e167429a80a300da25f40e080650c22183c1df819303a604b41c9828506d60f2401c8061027e18e41408b471ca22c241ce8e9f009e25ac35384211bbd0a061b581c100ca014410383c30d261a3c35d86c90cca1a6c143828108420a640508e3d016e065c7448b048c7325f40e08b87161a01441e18def1cf10f26003860f15262a0c1ce88e88727184403683bf00aa029c2ce812d0a6a25f40e080650c26183c15d81af050a0dac1c983c9168e18f456343c980a20f0c10380510d261a3c35d86c90cca1a6c143828108420a7470d80a08727183c5a58681159d0a164be8ba3170a2d24028839d016e36120c9c06d050a2e6426a819280ab01b44be81c100ca01545c98ba900a2081c1b583930792001c550803909e605d45e944f3818201821e4cba9177a1834309860f05762b5c14e80b110860a0434c86cd0cbe02842798d6118010e4e5d4836b177a183430883bf16ae0e7427d8392877b17bc31243938c1a183c4b38c0109da25a202ac06d0c1a18e46b080c90c9a198c0c6839300720ef41b580c90c1a35844be81c109aa2e6402880550d9a1a346e5405580ca19e434c83c900a90e4e3068d61041106361b5806d12fa0704032860d0c26183c15d8393031a0a7405888430daa211426a8421173202841038e828727001c306860f1ad20e4c53b466386d603243068d61000e184c3078a93178a1354045817504d20ae45b78843053e1b0c567464d819218346b0897d0382001c5478ba3170a2eb4028845709aa022c0ba86c3000e2a3c0ba80c900ca2b2c05880a10cba197c36586cd0ca619e40fb80b100ca065c0c8826900062b14038463980da1834308860f077e18e45c28b87168e0dac1ce896709aa384231cc60d09f60a12278c16500c110a633180a0850b0144308806d077e25f40e080650c1e10a4278828506d616240c984d516be0e7405b896b0842028432f86cd0cf21a6402a829b16fa09a45ec41938c22064a2c4c18717890a160358611077e2e8c5a4828501b113c6309860f057606bc278836b0b1218e426a8b5f0c7a2b7231cc60d0c1e259c421839d053a2b022c4c60d0c1e2d2c5678bc5033613543f544f18c1a2e8c5658b49175a066c1ce84d50fe910a6003860d0c1e2a3c5498a831ad20dac21443c9853238f470c819715f603440c743bd811605d4030418d8c260aec306860f159e2b7426a8843158a09a4045c611077604b2036c0070b9e183c2eb806d014e028c0da818d166e2cec53f8b2d00d20144168836d1bc62d0c58d83c905260a5c22c8b2b157a0a6400d8033077a022c057864d165213a40e58e4e877b10e41868462831b13c40c68007154209ac5e9418d8c1e01b4053818d052e008c2e7836d0baa19ca0c6c06d0b12073c2ec85cf031a0db405185c70baa183c2eb8639077a00e413380610a9204fc135840d1ac60d24010849d092206040928197174a0dac5f08b9f164a014474443bd8c72184430781af0cfe0dac34e85670dae0ef44b5469d8c1e2d94570868183361f5a33fc60d0c1e2ec45658b4903361f7c3eb85690fc916262e7836d00da029c2ea860f0b120a5c01186738a9210322c4c68106d619ca0c6c36d00da028c053860f0396074c3108e3b0b12) (ReplayFast.packedGroup 6 0x4d233fc0d70269036602880d8801701a4005428785860a1a33cc0510d6919de0288e9689eb014427a467380760182338c1b91bd919b61638e9e8cd7073404746658bc635f2331c60f1b2101b60dc806c8cc306e4716465f83723aea20cc063083119761658e22800f001c6b4405b809a016a02bc04d00ad0176026805c80b3013402c418f80ca063a124c051049101d603180748507019c141419180ca06420cac065032901c60318070849f01441274135809e04d2098c04f026104ce02781328257013c095442580d21092039c06300e5196e36486bc8cb31b24335464d8d963772305c6cb0c15191636586b08c831ab4363463f8d5a1b0231ec6bb0d7d18ee36286848c731b3435746358d9a1a2200bc645002d188632080168c1718d400b428181660134140460981ae013c6f9427b836e09ea302ce611bd508662f982188baf178c6bc45c78bc6182a2c4c0c508c914b62f2852c869b17a41a6434f8bd20d3a1bdc60f06f5124e2f3849289c3183427044e38c1a138a272c60d09c914ae2f2852a8a671794299452f8bca14ba298c5e50a6112662f38498892b179c24a44918bce124224bc5e7092d0d2e2f4834a86a317a41a843498bd20d222b4c5e30c0915962f1860886fb183c1be43798c1e0de2273c60d09cd04b620b812c89e3056c72544d78be2180a109c5e9042510ae01f8d72884f001c5584421800e2aa220ec00715410f260038a928787001c54743ad800e2a2a1c9c007150d0dc60038a8286d3001c53b4329800e29fa17cc00715350bd60038aac850f1a5c141428582a60792140c88300ad055e0e581571be909ee03280d10332063a128c1cb02be04f2126c57d0571092e16380b7073a0bda0c9ce210d3106360e080511cf1061e09f8dce830b0324232413989f611c4272412f8d761aaa096c01505b6183c1c8860d0baa173c0968139062e16645298549025e061209cc12d027209ea096c0151c022cd400a82db0c1e0e442ea85cf02720c5c2cc812c8273005416d860f073207547008426825f161c527412d8a9206142c2897281b71b2c33b40d99b9609f470740a180c602c4150803300e101b60678141025501560038a968073013c0288b08802b001c00a803914fe098c59a4039802a001c02a8039002a39cc309806d01420364131825d05722f4c72d836b0c1a183c5da8bd909aa210c14d8b7281b302841b5806d00720054739800701b2036c12d8a9681b7001c549860d0c26183c54382b9025903660038d70814300547398007151e098c5d2406d802a0984036408b839602a2036c00704be2a5a01cc039002a001c02aca9b04c62f3201cc61100720efc00a8e730c26183c02a8bbd16ae2ea41ce836b12d62ddc60385850b6a25b202ac61100720efc00a8e730c26183c03680a101b2097415c808b00aa2d945c1829b108103660e08611077e39cc20e8e1d0c262e8c5d88b4908b202dc1ce825d0b6a2ebc2d08709049902865bb801480db39cc0038a9316ee04e201cc015000e01b400a800700720db400a8261000e2ac40038e7300aa2a3a036c261153500e61308aa0802b18340508d61014200e459d806900da2cdc59f80150c462d0a00acb37025e2cd45968b31167e399c00a800714fe03044be85c70baa184c0ba826903162cac5a0852d1672147406d80d90162061a06cc20300a21ad46e38535053603642ce40db9662184c2cf80db0b320bd417982e30572213a097cb2d16622cfc7338b37002a001c53f80c100a225f4308839b077605d41348b2b025e061e3618abc81b30b8c59740a180722cb40288b3b00d201b459b897d166209ec308860f077e2ca40dd839d016e03646f18b4308b2028432e86cb0d42372474f82990b062c4414a40d9966e2cb413d8187084203620c3c0b7037601a40c3859f01b5061e05b81bb00a22d8a06dc0510b32165417185351b8900e6036860d00722f9406d8d61030e07644c98beb09aa2f340038a9b0182171c2ea86130c1e05d4134818b17c614c40c682e3052e006c030418d96ea2edc3068613174e0ae414d88710a3a2fba0c5c03f1abd036e01c806d17ca2d4406d83290c762edc05b81b7171a0b14028806517de14dc27a418797d6135431d8bb70baa173c30886130b6a15245f785a112e5036e5e68bb716a202dc5c682c500a2001c54d860f01b609a45ba8203030e167c57a80a70b3a14d4125868b0d961a8417d829905362fc20c3c60d1ad5036e5a881b7000e2a6c032860f17d6115c06280db05c60a5c1b8801b09e2075a06dc00715362edc05b8051058a028433086c90d1e2e9c06d82690499036e16280510b3e165429a83c28073183406d8d6100710156307863e80730154336803900aa01b40c38a510c462e642ea85cf0c22184c2da85491822168429b8e25070a26420c3c187182500e6308806d0776036c02a8039163e00e452885d50b9e184430985b50a92188c60885a10a6e2572097c2a10162372201cca51073625f40e08065000e2ac4609817504d23a540978ae10072001c2798ab0825f2e0c05882a1050104b614d884281b70154036897d03820194308860f077e094405380db17262ef46038b5700a20e7405b89cd11d20dac2c7858517523a6417e40db84a2028c053861100da0efc02a86130c1e063427481d301b60a4c14b8193025a2d940c586d7070a)) (q (ReplayFast.packedGroup 6 0x2dd62f88b749b83037400c80211b7727342034db9828e3ae26dbc32b06f5365614d824a9b23075427d4a6787d22c0a506c5590aa615745334a098b0e16145044a058a9615642ab8a0c9403281c5028a0080e300a40384d879bde04ca43cc87907d221a26c2c46b09c1360e2f086971afb145c0124d79842a3652038c0ad00e2015a3f2c0dd0fc935ce0e883969ae3083412b41959d0a06526b5c5e70bc61342567c1b9016e2b3a6b4c44f08c1357e067812a9ab3071c0954cd385e20e9264ec2650a591a6e067814d016600ac34d4699819e1a6264bc19f015e01ca64ac031033a03e2647c6590cf51b0601880af0d8132065ff84d098f7192402b4075854201d257ac3a915e931162b98b6e87670ecc30d4c2b8406092260bcbe908c9304e05a82c51823193456786490006015a606c2070cf1301e1128340980b0b2c729461d8c3a0f0a096c12d083930062dd833c97ff11a424b4bf38d323ad25f8c50f0a592fbe3188b9697d700a46e14be98b6209d2360c19f0d812f9601580cf0d35293e2348a4e97c717ac3124be184062ea25ecc173091e13425e9c1bf1bf92f2e23384808d8301cc36080f8979315cc2954bc58af6186a5e0c5f316e92ef60798488976f3acc17d4bb5988a05246154bb1828230aa5d7cbaf028e05346474baf9936050c65b46818d0208225d6c57508c12eae316846494ef29dc1a44ba9858a19e25d3c5db0bbe087a5d2c0df03592e8e10182d304112e7e052859c973b03440ce8190918b13540ca467f837e19fa3e8c1c502691d663ac87d10e6603cc40547d181de03d43d147598eb21f4407888c497331cf4037872c972f183c30d4b938aae181a242c3e7090a16f42914b918b7e0cfa5c6c3e7170f142c28f4b858aae14842db85fa9707073456b4b7d89b216f42b545f98bd617e223ec5bd08fa148a5bac36116892dce0d781ad008202225b7c50f0a552dae2a78b678a12147a53ec52d0a56012c53e4b658b0a379a5b1c32f020e0d3a26cc4ed09b12d7e2be808305752d6e022808c96af03a419f4b55846a0d4237dc6fb00b52d466908c89053a34b25a7c2a119012d2e3178b498be615a25a3c5f10ad12d16317856896870fa42404b418ae6186a59fcc9b192a066c62c4b3d81e60cf259dc0f506792ce607481b0966f142c2904b3589722c02598c467097203cc2414b2988d61392592cb2516512cbe23384ed1ab12c965928c9d033a31ea594cb2919a52cb62f4861a89b713b426d4b2b88e21392594cc97033e31ca592c1990336316a58fc58d1b652c6e13e836e8437086c10e85e0962f178410e837e962725a421b4b1180d2115c3264b0d85a2072471c4b0b821e0d42155c0c715a90a3e16b82ab041e0a3a584c55b0aae282a582c5ed0bf528162a885550a9a2812409c46910252c0e28585229603119c2414afb85e20e7a57ac1cd03f92bc6284850d12a92ba6630814b18952b9626a842495c7011c0914ae18a8a095a56ec0a503f901c673d80708d5f00d43574ad785c202a2334c41108fe19a402c40d7819e035c62646698cd203e256ac1cd01512b3e0278dfa9597081414f8e7683270b0c17b81931ced2b1e0378442958b15b4560c38104f20de215ac5b70c4902f615a80bd01112af613e85851a512ae628485208b8f0d842e34ab182160d2a556c2350691049e089835506950486093801902412aa62c28626954b176c2954aa185c20e5a54dc46b09212a5e1e9840c9527183430d4a8f8c5a186a545c06300ce2a1e11282a6881316fc2914401880200742044a83817e022253fc045089629f61e6840294ef17742984a6389da1402529c46b09252946235849686e70e141b94a4f87f2125a524c4c10bf927d631883170b69274e2ed852d0a56012c1e78402939b11a4249456f8b0a15ba4c9c4b712f9264618f833c930b144c01244dd80ca01a427684dc89bf019403484de92fb17ac2fe49738c620c5c1e0439585c20e524b6c1e10a0925ae08b84968d13144c344496988e2138247dc303182d23e625985fc91db04641a742a585e20a92474c0f50349220e2f3861a90e3083c148484f80d2018c21f484580d2019c420484386160eea0d1c06500c6077c0d148418a1615c2409c1190925137e23384de8fe3073c3f6c0c901510e2601780b50826016a097c2c7073a360c09783888fd715f422a47e9814a16623f2c15b02791a2e2f082110d151c9e1ce81bb05011c260e2812a85070a6c102828285670acc0d481f88a83020c0d743d78a7615042f042b3876238640d48041056a0acc36285e7076d0f561eb83d50bc11bee6ea8208831b06346f782488dd31a5c20143b7876e186a36bc46909211b5602380dd068e056c08e45b18b6616c430d46cd815a00a402b46cb89a606520c7c36b0382063a364c5750c351b1e0ea808e8d8b047c09380df06911b0e0e8808e8b230b1429b85a10b211b0632c86568d7f37bc12746bd825635fc31046bb86420dba35bc3cb08051ad601184048d67105471746b1858a14dc2d08d8704111abe23f80f88d5b084412346ab8bd2178c1b2403d807a0182141c2c31b6e0a0a1c7c36707360e3a353c3cb08091a761e584068d37015c34cc6491c2a1982143c06705360814143469787a20f3c2f046938c5a35b2347c0c908c11a2e12386898a220092342c46707c61202340c6911afe) (ReplayFast.packedGroup 6 0x29561e684309497107c26c4a278bca183c19885130bc127de20f8b088883292c1fc84411dae289c22f85e50c1e15cc4f98bef14aa27dc4df8e931b4a1eba749c4c312d9295626c841f1259289e76b8a4b0882289c7498a54944f0f6c2768a270886140c03581d9035d289e1fc8e93144d3b5e52583f908823b5c77e897d098a13046d2878c958b14342c68ac51b653bf626c841f12fa3b7626284c11b4a1e2276bc5eb0bfa13142608da50f25292e5258edd154a251a525ca4b08813a361c0856d04f20df2525c4ed0a0613fc0ec84b3035a124407485df067a0dec2dd8e8c93f70c7c19d49f38ae62a3a220c9fb0882292c76b89f30ae23a4c5264ed79dae2a945264ef38bb6144c297c5111cb2125a220c52f07f2253422089fb129e355c50f8e9387fe0fdc2f2860f08d213244e681051d1e17cc01283310bc13a3e287840c8a5f253422089fb1bfe14bc6ab8aa5143d355e2c2841f1e1e355a6ffc5790a563a4c299452f954a2982220c9fb0a5e0f6c1fc8ef31bfe107c747856f0c0e0c7c2ae833b08820a7c42e4ef3943a3b6620f843c9d1f107c2b7827906f20e047854dff8ae2277a552c4691df914be4be8ed90966176c24c852f143703a46ff49fb927a3a3c4fd8a1b083e249250dc60f0ae62a3c4a88573154a0f6c50d8bf104423bcc4be4a1b9d0e10f450d4aa58ae62a924fdc60f0ae62a3c52f897d13f6131c6d287b29d1f15cc1fc8e8f1e252a965528ed89e2715cc1fc86630a653c4605381d506353afe2f28579172d15c62ae860689b313b426c85bd0b7215c475f86289e1f3c2c75fc2791d7d3c362df833a9e1716142b585b70c4d2ce619f82a700d62ce2784c4cd0bad3c1e07481d903593c1625984fe9ae70dec1bf82e11ae53a561788e949e07143c2974f0185e2169a77fc60f004a0cc46c14efd8992124277dc2a1068129a61e68434940729a42ab855d140529a6534855b141d3b4e1fc8ef90bb63b4a77cc3f91def15e42954ef592c625344be84c112353bce1a084b301d22732778c577172d3bbe2fa8d829ddb144c2954eeb8992135a774c22516053b9e1128ec69dcb089441f4ee383c21402770c06104ed363e1bf8d8f06f53b7e2f3857517dd3b6e76d837c9dbb11a476c4edb84f215c276cc491092e12cc0748c009daf17ac2fe8ed589661b5a763c33f1d8e148a769c8f909213b46289822f0a59300660085fc8463144c118852c834303bc0d04ecf892e0f6c5814ecd8bea1782765c04908093b2625985049d8f0f6c0748496932303a44c84ec588d63b0e0258047092d0f662b983d89d830d8418b826e8a6314c41484ebf87020df275ec575151d3aee1f48bca93c70fa41f389e28a63144c298440988120cea75cc4b507ce120275bc04b080d3ac674388d4877b16341de4eaf87c63aae25a8bca867311fc19c8b029d5308946a74ea7872e0c6a752c31f06f13a8613c82bc9d3f089459b4e9d8bca2fba242c4bd09093a6e1f48dc6930b14cc29683fd130929262f58a489d330c5c1dd4e97898222ba74ac1df07493a4e2ee86628ccb13343324e918be6180a747c5dd0a553a361c086288907120c19f4e8b8bc62fba343c3190d0d3a261f4884108820a7c53344878c0e0d0419e851d090d3a1e286858d0ad53a162c089f49ab7356c2704dd59baa0a42741c06f08813a0618682b88b83088417582b8890f17042434e7f8966372273ec47909c139e603582be9ce30fa421e4e6987ca10f2733c0f51b8f371c2434e6587a610c2731c23905713986032806311d139760ef81db0f61396e185826f04e20d7c0304e59820a009272ac1dd0a09377e6ef87f69ca7130426287908e6f077c39b4e518aae15645084e4f8ab214924b5c3fb12d52a4e2f38a929c9b25a46c54e49804200740914e4788e6009271ec4c113d538ee18682be9c4b239c71288da83d307a40544e2d81ea242a1ecc3d91c59375616b8dd49c6f12dc25d89fa9c6b12dc25d89fc9c670e0431344838b82120a718c4b3090538b61e6852a9c4b2c244694e2383be069a6f0c5090a96147a521c30b1bc128f651e8a429c43077c2814e1f9a9a09ba70ec5f30bc128f62c38a3c941716142c68a0a947f16142c68a3e9c3700941998e1988ea1782708c0f501e61cba707c1df0a012a3e2f18a8e89b7119c26d430f861e0afa706c58517c514c610785309c170c2c15f4a099412283a702c5bf0679291e41480f5148d38062c38db29bff08841a04dfd81ea0d026fdc1df1bf30e141d04df78bda17f26f9c2390a6537b625a84b7140d37ae25a84b71421378e1f38b029bc308e415f4ddf83ba1e026eec0f50911375e2ac8b8c9bab0b8c2da4dcb83be276a6e4c4831b8f170419e4dc585c6166264bc4b5096e22da64ac1df0a092c162a68b04961b0144586428581660a120c6c2d103192df6062867280eb034464a4033806601d2584c58516f923160e188c495c3153458442ab85b60aaa336c0b70cd92a2e064866a908b00c464b47238a962ae2390c2e715c101b6027806c883302b420c471380ca18340348e308e2310cc218846b079a125a387c01d08611b7e032806706e91b6636f884f00d2019c36c85730af21b96388856f0e251b6636c870f0aea1c8c39086e380d2019c2b746d995161b642be86e28db3211436c46e3908a1c4236fc84f0dbe15e437288450dc5))) (q (q (ReplayFast.packedGroup 6 0x3cbc3c142ef829e0d0215ac9bb114a3aac2ac899a854b07d403f835d054a369c3c682b505de1d240f08d7685df16145848ee3083e215a15ace4f19a607843b842a586ba369c1528f36854f21244fb8850854b3ce415389a7054a1e0a153c58516123b8c20f8996854b12e475d41f5825e183c75e81f512ae07d4097807f127e25542c284ed056a267a0fac60f1d7a17cc21c807f054a251441782f3099a1d2c4b08da5127220f4285819709b2267c03484230ace2274379822515ba2c0c15182a7064a0c8c1f682ef03ea01ca3a5c60f1d7a22a44eb8853044a142c4cf84d90ace105c6cf82a71606185c03583db08a90bce417807f0c1e3af4152894509da21ac17987c503c214042618a0e85e701fc3078ebd054a2514417886b09da1ea417988bd0e950bce23d850b09b2267c2b382f3063e2b7444e47a989da183c75e87a90e96078428084c310bd1ea627685f30c1e3af42f183bd0f5211a42648aa5139a041408b83db07e62c0c77f822511bd1ea63d481e10a0521ae3c288a913ae214c1128b0307b62a9459889b0905f183c75e8da706ba0cac03f82a5128a24e478e80e9166a1dca152c2a51076393c43542a590d60a9441782f11c9e226c1128d4b055209e40358b5690d701fc4358834914712e4439c0f31b9121ae152882f00fe250c2c28de71e02089444942a5905e01fc1ae8da70f1a13b4152886b10e622f43a44873905e369c03f835d1c9e1e32435c86b0b0a3b8c42c42a58656334c0ec82a48f1b1e3443985851dc6216a3c6c8a319a607843d68dd70f19228e51585851dc6279a417c5f31e6220bc45c807f1e6e228c74688a716621e0a746c07f1e6e393e2858585133f13b4746862a9147228c45389af044a2a944d083db1c9d228e2f985e30b0a240423484c9154a2734082811707e63bfc77188a3133e152c74f4f3b81e60d0245ccda700fe3cdc2768f3911721e0c25c84fe917301fc79b84ed0b0a22e43154f39935e161477189989e6f26ec2c28ee313353cd61ad85649e6713342f98f2e9e03352c2b38f0096af0dfc0d8831f16ad0a961bf81af04f201ac1524f31899a3cbe1b185649bff08846ff4f2d87b6148a59cc5851d612b761128b3893df06b478780a7039a0c6a03fc07f08e227ba03fc5e30be625a423884f909ca10b458b8f1300fe3a9c7968add035d2c5e3078b171b1d3cb6084807f03613ca61b082189dc715642d14eb18a1615b2755c84d1d3e26da179c2f31b1d3a5e20f8de69c6b089419d4e3181e6301a55cc54f1571212e1f2843d1606105c112884b165221324f1ce3113c63aac48d4e319c1a243c1f48ed89c1b12d41f38bca9bff0d6c1094c9781d238c2550c4fb096127be73284e491af130c4f848cf897a22ca464c359156122f625c8ee291730e046db48b586560dfa122c115048a0d3a458c35b0ad114c629888b311ae230c46683e3083e2f2c75884b31aae135c46c4531887222d4467882b114a22c43168531117922d621c88b51172232245aceaf149622d2458c8b1114a3a4c33287548def3c8c37ac04503611a164f38e930f3d16de1b1856888373c0441a412f825e37fc22f412f825e183c4f943d986fe2a841bd42f38036007c64b42338c2e0f02097cdff04661a141ec896909d227bc4a88367127638344b2892d0dea20fc37b85850a0618ac31285a7037616dc179812f083615aa706cdeb09fd14c617885850b4d0f662b985310bbe13941ec84308a630dfc1bd82e10a6127be3428dff13de3a5c4be8e371c6a38344b44e979d2e08cc7944f2b89d2138a4f7ce9704663cac794893712fa13044b489ef1c1b13a47064f2b84663a5c4f48f290ae228da794c57314fa274c2724f2789d213fa45cca4b11713c962b98bf0965f15cc29949dd83c20e92342cdff046627743428993128e24b47578b2f142128be27684fe8d0b08cc4ee89510bf2249448a86851279277649889dd13ce292451749dd93ba29145258a169e4706b40d880bb01113c862c285a28a6314c4148801b0046100a78fc03f04e116e62fe85b9090127764be84c113ba279c52589ec9e3308fc2994edd9dba110278ac4b709763bce25f878e946713045194edd897212f44ff4ed792a212d448f4dff8af237fc74b852d0cc6177c2e983fd07ea389274bc5dd0a26363a712c5e50c1e3c4c2f04c9782463c72513ca27116e236c25a88ca944f238c64b8e9691c722cc25d88c28bf324c425d891488831edc3ca84b50f55087e10f828d015108ce2fc823307ee0ffc23485f3144e3c52119c5f907fe0fdc220832b02320d3c1198f14888317e4220846b1dae1392468c4c509821d42220c4410bf20fe46d288d11c4a3b7447184c109861d7276ecedd117d389646884ff09da224a468c8db11a223963ab84c71165238e45a8a4b116122b628685830ad917e62fc846b1b0a127424845f9954a11042348491092e12cc08c8ef311c623942fc8f191c4a22742ae88ad13ee22c2471c57911c614aa779cbc911c711a424b81171de523464be88da917b22f44688a4b11c53c76787837b1e3707340d64f1991c6157445a4e259166157446c48e591ca234c45f841f1c493c5e789837a9e2b363c789c33106660092787c1ad036202ec0fe4efd886e11524c8c455093f02fc2324441888211ac2728d851dae125c248849f144e26446c74ed787f2) (ReplayFast.packedGroup 6 0x43403f80730656239215ac97d00ff01fc03981f50656236c2ef813910fa0c7c233413986620ad40398837027224c2198c07303ea0cac44a407383ea01cc198831f0676089441d433180e607d4195889a80e701cc0fa85df0662369419c878d12fa1304262874086730cac4be8da511a10cc6039833112fa12dc4194331866207d418f8e34866307d4195807312fa12dc448421d83e20f82039c21d00e607d418f85df00fe119c41f421d83ea0cac03f821d11a60ce403985df090e22fc20f8e8711c20cc424b83db08790cc61998331022e102c01244879dbe393c473421d80e607d4195833306620c7c2ef807f09ca087408b889f082e119c012842d10c239a443244678a163b9a19cc0731b4a07d418f85df00fe0ce4233822510aa1d340f0833d01d23b244e644678a163b1a19cc1f500e60ce46d2832b00fe1d2c46943399b4a0ccc19885df1b0a139427c89ef1d4e045c052802503fa10b404481ae843b125c0d8844b0e2107d60fa8837067211a43c6821c884b17d42f083ed8a2a35f219cc1f5129a0ad419c8073043a07d449881390eaa07c41f08b9310f504e61128138867307d410e80730d0a0ad42f5850b07da24f423385c30672121a1f6c1f512610ad64be8072843b07d41f687490bce087415a860f0e8612cc23489cd0922045c777842487db0fb43a4c1f50e92087447187428eab21a425f87448e93232410e85eb03ea1d0c2fd855b1de627a23a1c97d0439109658288d488470fcc24b421d83ea01fc46d81f500fe01cc52f8119084a0d3a0fac74903ea13b42f5862907020dea0fac749084608743aa8da508d207d43c984b3098a12443a187ad07b63ba20fac1f5084608744494755884608743a481f50eaa1e4c26284b70f3e219c0f8822507c22e14516479392fa1d223aac21d13262302298c6311d31108e3a481f50eaa14c43c984231326219a211c423096e24ba3aac74903ea14c441587a7118236943aa47a7896e108a298c53112d11e4e41a84690f191d564158755098a108a3c6c2250ca51d2e27688ab0eba078428084c3116d1d26039846900fe07d444f8ee50ca70d0419d80e90b7e3cb424b46458b1a3ac2298c4f907b107d61f68073132607d226dc8f90925109611084691d9d0fb608c8663069d0a9e116823b004907d6039897d098a07d2039c073043f01fc097895880e701fc4a8807300fe20fa10ec37f0cc6363c6bc837f043a008c1bd838d08e2139410f8d99086101ce1538073063e38d43c643e186be25ca039c531054e01fc3a5896300fe065c1b3878d0e9201cc13c837e80e7089458183ed07c2142c420856d150e0a8c2c780b100e6194c06d8645084a13b426d850304f60d023c6c07f113d1d2e4b1837f04f20dec1c0889f15ba21042dd84171e5618a23a4ca4b14ce089446942a780fe0a9c4a8468587b23c444b442a78d0a0a9a379c4730a2a3b32342c32b0d090a9e03f82a712c6251c285899f0b0216344af835d8bea0d72153c32b1b6e0dfc1ec838104f23c44271841710820a9a342c6631b1114c603f893a88473aa4449435d865617a458b837f0bb635e42a442f384422c0a153c9d90742078446487c683eb23243b34139960611fc1a0407f80fe07d4097894880ff01fc0fa894c80ff0a9c09c807f03ea04bc179835d10de218c20f8de709b21614316887a86bb2a941ed84d90c5a2c0c11288cd1176355c46c42f38be60bcc437886310f221a46ab8bcb10f612cc30142f39262249453382f3044a2332153c13900fe07d41ae8da7054e21bc431874510d23aec25e885c854f24f449882f30f32277c1f384bd179504e60fa860f1d7a0a9c09c84230de614c43428e9f0ab22452342c8c31bae22ca242c0f3090904e60fa883703ea04e43078ebd129d04e615381f5120a04e434246f390f621a46eb885c8a63236451b82250a610a9e03f81f5054e20dc6d3832b0c1e3af42f9893d0de628dc233835b0696325c2b246f39bfe2cdc2ac899d0d0b3c045b2453196060f9c4fe42b5803e363a09cc225112901fe307896909f204e403f862f0569108e3178f28883703a41ab41f5978207d21abc4c913990ad67328d9901520e2c1be8dd106c20eea153c5f306ae2d12152c3331b1d07d6097807f03ea0a9449f892714962552152c1f5054a0a9c15a8a4b12c218b42f989e3084624da15ac4ed0be624ac3168f051b3d0a9e15382a503ea01fc2f982b5083621d4316885b1d2616dc3a1441b80fe250c03f81f5054a0a9c15a8923128a18b426c8665083513662f984238992367a20dc68514ce089429842b5914a26944dd884d044a266c533884a854f07d41ae82a7056a369c27684230836292c3d38eaf0f25106e2f981e109da106a211c4230f2e119c75c8788884717cc0f0841b8a0212cc79a42f3883e3a22177c11906950ad603f894300fe07d4152835d0be6369c15a82a706561da434283e90972122453380e904420d3a15ac2b514310a9e1ae82a503ea0a9c6d382ef134e26bc75789a085df17cc177841f05e63aec25984b90c061e12179ce6913310bbe2f989a9056b18b445842a780fe07d44d289bb1b4e26b41f48dff16050a9609781f500fe0a9415382b51c9e20ec44d82251a9609e44fd837e856b04bc03f81f5054a0a9c4a1858508350a9e15a82a709da17cc72788a7044a140c27f84b305de)) (q (ReplayFast.packedGroup 6 0x67c4fe4a1985a2093a507ca0f164e067c55d4a0f833a066455f49fd98f2066463849fb833a33424f7c2e90b3127b65da8153028e332a4f3c01f02392796172827093c7170c08e42f7853a0b0c17b49df9d660bda4bac01913bd1a2e4ba868b1841064e102829b03250a1e62b8c51050e31524efc02108091a5e0118021066a1a5a4ebc2c305fd274e2bd852a93633c3c0e581ac935f03040fe45618a6e2e8c34a863f0ac126b630b82b88ad315dc15c43d186b608f41a485d30bba15a430b852c869b0d641a640ff8f4e009407f834a869b15cc11e8ed11ace14b41a683d1009203fc01246b98bbe174c25844f789ee064470386b8935309e435d49a7862e18c479285b50a6616745cf82e704de09c41af803f00c126965ba83611c3d2686188899f8c620efa4cec57717dd266e1e280370c4126660268b06932f2eac6b64993805603440cc80b30322237c02c498b838e357a4c4c0d1036e0642142c4fd037a0a12334c02b0cd10ebe1d7861a9303071c09a4975829a051c64649718286050461b492b8aee18c418885b48fd7020c3f5427f8af637ca019c0b1006508c62bd823081b309fc06c49278d22193c02b8005041124960328bd292473bec1d248f9861a08d413b48d78092364c08f482b84722fc2297c04908050e8e17883a2895f38dc4f684c114690c3e03b830e83df029c2cc40dd8ae6037411e852d031f144474740dd8ae607bc06e8083047238ea06ec1ef07fa15cc76880dd07f214ba06ec57301ba311429581378a22103206ec13703de23e41fe85731da20374287852706ca063c05283071dc1063e1b2825711ae0c6413740dd8ae614b4110813700e620ac03985731da207bc1fe88f9026e0fd401284d1032e179423a818f01ba038c4928391002a12bc2f0418f819a15cc768829506ca0e446708d1f199634cc0c7867b1c4e1f42415ca2708821c6c41541378ae6248c29585110bba176c76881ef07fa009407e8136924b29fc0d8492383de0ff42b98ed107ea009407e844f03610ff62b983fd1e3123e62b985e50c6227d46cb861b0a56113c22281af151600520f7c57303de08e418682bf116701dc230450d8a220fdc29541ef8ae614340f78c4507ee2394768874b0a1a23e4622468b829a0504614450d8ae63b442f2857303de1434459861111ca354449185330a56125c2ee85d1020a1a2a491c1ef11ca0fdc3a588f983de23942478f2291cb15cc2d6c3ff1e3114362b9850d17e2099c132805504b2143c2f2861b0b5a0ce2286c50d045e08fc0f7857311ca14be29585db0a5d23960f788e387ee1032286c30706320c5c0f785730a6614b41ff851304ae143446bc36500c209ca286cda503df01cc2b981ef1dda3c6462285330a56144446b88e104421432470c6311165237e703864a91af15cc0f78f190a660c5c2958511044201cc7768c450a1b17e446b850c91b7150c2f048d982e605c413a46e9870a1d7a0f7c8d903de08fc35b41ef8bca15cc46d852d0baa17742e886e9008a00fc024827703660d940f7846091b711840f980bf035d23666c9857313a601cc2f2831711b2088411f8527045e099c13285f914fa0cd402a8eef09ca143246cc3191c8615cc2f2852d0baa17742e886e9009206c2286c97d0a19212e789884a8e87031413a45f98bf21d0a1cac395039a06ba425cd511096009246bc853004923560e681aa91a70a5c468c0a508c104de09b80e6919b0af415f8303052d23260e683d890f3340c644829f1a41219e5d78c331762308a431c3c910f20da23a4c46d092d1a162fa8e188a1b14343a4886310ce0e1434248c18ae614b245ecd1b169e33ea45dc1d506f518761e480150c3a0e4a45cc2d7052522de051846091671184454cb9f0b691d264c1874917962622453c04b0a5521e66ed8a25053a0f0a43bc32b069521d613e837490df0f34012482b905625d425d8980905712dc415485f90be327c6128147192121ae18882be90bf217c616814d1971217e0a0814318691a1642f84ed0d0a18a42dd85ef163629c242fc86510ee217c436461d9bb21872433c8db0e36262a094c1290029218e469871b131117e62fc84c11091217e757886090b70ba42ce485999b60e7466a4857835a072c073485388f2214621884e490971d2c08280e7035a058c78e48499222245425b891e8e231c44486483d870a23aa41bc3cb0f4d20be1c28321163520ae26089708f8b14b42ee85110a260d3c3d6c10300491ea642e84b710b11e9e196832f00491e7e430887d096a21b225fc4bf0f1613144f444bf897e12dc3c7479380a2304a220cedd0882235c51c4755870a18a23a5cd51004a0414249450d8a1a27223a4c98312fe0f8c4bc410b82160d423a1ced712751d06695839d19dd1c461c288fc8d0b260c4c4897f13163abc4bc436f870a0dba2e1c0df01c217820f4c1ef03d114364d589bf13663abc4d1448780ee06ba233c1d5072d0ce62fa8548866302940518396856b09d401e826e843f153c53941f586a625ca097c2a7069101fe1f4807e821b222c11288e680ff0f9c4f2407380e604bc4a4807f00e604bc0868da51ca625f403f41398a1a15b2086c07f00e604bc4be84b71c7901fe10f807380e6253403981f50bbe04e403f82b50966124c248810d07b60cc47748745098e2172198c13903ea177c15a84b30926) (ReplayFast.packedGroup 6 0x318c02d81b5156a2acc3208c67025631844cc8ea31d6a015c62e8c51004e00141e58d630bea126c29a853b0bc219e45d48f130596315c1478c54933308546298051036a028c3248b11058a315c4c0c5af08c904ae10a8c5303a6318c20a8e2f0c921f0470a8b0d0256316a127c2d31919027e1e981d31625025e10d829680b7025c0e98c6308ae317c02d8413049d016e04b81d318c6027c324845718be016c017824f98ba111445b41d3842a314c0da81d303aa073c6258b8318b5027e704809f042a314c4c08535049d1b2e21b83670d95260670a8097042a314c0da899918b6260463181d3039e312c5c1cdb9189d26660e681d1189e312c06b86609303115c54b8c5e842b06d410a8981189e022c0e781cd183231346318c5b012a01946338c5904be096c6328c5718a202d4163802d1706266422b8c5f0a8a2a5a5c1c41318ba15146b149819b7e08540a382cf0d2312946254215842a32fa340c0b7016a313c0458c18842b029c62c826304b6306462886810ca2191c5c18c5b0d22312c0e58c4f1b2a092c62a829904291a4662c82630d22318c4c08e1501ae35625c1c9811c2a04ae0da81d11896035c09549818c921a046df46bf85921afa340cc65197e029c05a8e2f1d6a10546288c611ae2151463384a50d02312a02ecc2b00b91a860e58c4b0c123132348c1d5039e30a462742cf98c22ba40a981cb189d0256167809518c90b3e22d8c7b18c6074c5744095812a314c1698537059e312c0a38c4f039e035c631824f0d2235fc4c042cf8396313c0a984a518c102560268053036a1a0404a82cf1896316c0e58c4d189e0194059864d18b21a845c14c7b88b6127463146818d0207346278c7b028e36fe2798c188d0313cc3408d9780ca3132340cc1918b61a040a38c4f039e33863118c628d03306462d82d51852313c0e78c4d18c6116c670802d18a2096434080b518ad33860e78c6308b60b5402781b51b8602d465fcba318ad31ee27981d518c6116c6268c19016602544924c299746029c62b89df9832316c1ce82c701661e8462889df05320a6c62a8215842a0a425d1c25f18b12e0e12f8c57073a1afe2d082fe8d0301940da85618ac23ab2167c1cd03a2313c6258c4d0166051c49240958146306404a82cf05aa0b2462a8c5b18ae2e0c0e88c4f1896035c0a3825917e63142320c04d05a614dc33c864d000a31ea2c8c0a915ae0b0417282db18aa314c62b82070d02082405a86950c8216442b38cbf18bd15860168d7c8117022c279c26318b1022e6298561011631541038c6509e60304670803d00c23144612801d004e103429a8c050d1a18d462c822704d630a22b0c56109e7338401f84f28ac331946298c6718ba1afc5d18c61081e32e42b04ba398ce1afc6328c530a6e05dc6cb8c51184a2e8c34a863f0abe17dc6404d9782ee2f8a35fcc650b42336a2b0cc51184a1582099c6bf026530ae209867f881a0f2c62e408b81822e0c1718c5b01160b446258c4d0cfe19d46f48c2b1aad1a0629b808f811e319a2c7c1c5009e163c71c809b170234aa2c7c00d001e1a02257cc67014a116c631849d18c212744e6846509ae163c2578a1114be12d45224d93827e051c09e8c4a871f0b0c14d89df071e39da6c4c0c9189d35f662c825b18a135b629b8c649aaf32e46284d2b8022082268fc067059a38e267dc16118b10f1e16282cb18ae0f1c62a4cef80220922670c17518b1336e62b8cd584d63162668c29b05f530360338c0c9997111452a4c8d8a6e1bec6464cbf8a6e2b5c62a8207180a1ac4704829b0c923144732844518ba0e2460c8cb984d2316265bcc4b17df12b463146fb8002003c37d4b7398962ba46f247a184b6316225fc57516e5110622084bf1e2a131c26087a0967f15dc1868bee93f727ec59f4cad920e0e1447a48f792120e1447b4ca58946126c2f04c9f9ae209da636ccef1866052c65b4c6998d20a7c14d8c6c98d331a414e8cbe936726cc3ff80f51155325e5188b78992312940a18b0e824b01240924c8d85a636fa3e9c045169d1cd639a880d01e61f4a374c6e90ec131c60f08df8987f11a476641a780de03d40d34c3b883e2102600c0ef1801290e2bd8a42987309f47584c37853e0a746524c35861a16d2616c62d1691307e6748147199130760a18cac983730746168c1b0536307a616c29d053e30ea614c29b18ad3096628851d18b9307660e8c39054230fa611c5f30ac926162bc89849843373c15f410b846a042a609c577151d2fe623b84e497df08d415c40eb864a03ac19e44199cf610625f1c0c100792f4e3a7876701ea1cb25dac41117f52ec610182c504112ebe2278bf891bb17942f185e911ba03d44114bab903e03d451c4b35966a02a25c9cd5f16412e162f485e30bce289c2f2879f044a2d9651d8ded14b528c62f185e70bf127e625d8a3093d727e46f689ea946313045184b57807e1a725a7c5e50bce1a725a2c55914c12cd62e285cb039e072c2584b31901e03cc3ea4b278b261fb258bc5930b69210e1b08842961301dc15f4b0785160dfa35ac01b0d692c16112871a848715ec1218bf095bb08e455dc57b0a5929f6191833c93bf277c75a4a4b89da2f8a51bc129079a0052512c049092127f62c2856c905715ec41549fb944a27ec4fe4a358af214ca516c0e109c128ae17187ec944b))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb140458c190d020134002809d18ca02a41718c5500ce039471c8c0d0f8214d41c4867e81cb027400280a905d2039204ecc65013a317c0348c67011e017406c8c53058a022c60c8681000a14dc2c884f501cb316c0e281c9196d027654b853501b20174633809d18b6023c62982c501163064340858f189612942568c6118c60724632841519190276047808b183200142c88c64811f017406c8c53058a022c60c8681000a0274072819515d2316c56b8c55011e04ac6338d6318ba00bc02b864918ca382429b8c048257001404784af0151023e0478c6300ba036462982c50d02022c60c809d01ca06543638c5a811f017406c8c53058a1a040458c19013a03940ca8c5b000a116c04740e5800a31ec633849d18c6115c62f80a9152e164c232409d80a2001409e809d0116306402e8681027e12942568c6118c6116c6338c65082a1b0c0e08c5b0d0631640b0812b189d036607282df18aa0b9c633805d0d02022c60c8c650b421e84628828301b2159c3528c5f0f82332c1c48c5c81cb001405440d98586334202ecc5700ba319204fcd93189d0176072805d000a14dc04f8c6680bb04d4633808b1832001406c8c5305a637440548c5500ba0b6c0338c0518b62e047048649032638bc09f818d18962ba40e28c7b049d064e0458c19082a318424e8c7b161a318a06cc00510fd03361648e388117336c65c80d918ce031400280a918a2033463285a105821a040458c4f0a6e080c10486b117020a6c3528c550cda0b8462d40d9818a0014054868105d6022c62782e705c60ba46298c5518b60e7465c8c51050e03640c941c18d02014400287c11c5e04fc09e8ae8832b312c0e28b7280bb30640598c4f00ba33ec0c6c051000a04f202ec0b3189e1a0462b8005189631641d8805d027e209202ec68118ae0b6462982db18b60b74633853701260172098c1bd162104ae27e839d03cd035e0028539189e306462b865f18a6035c60c818d0261035e6278c19000a063406b8c4d025602746c884d3032a19820c6c2e70cbe314a09ac0050a7104ce16c82568263051c4ef40cd89e6314a028c051189606340108019000a103429a80cd1832022c10a80c5189e01840dc8255027e04cc62940cd8382315c010840d00a2312c0668005156a2acc098849d18c6071c09a8d7f051e04fc0a38c59189e0324412846508c20ed4364428f8d0214d40288c4b031a249c629854518ce313422d89248263070462b8681004211d46c0805118c212c457481311afe193c3598c648263014462580cd093a2ba4098424f8df613d20e0c0511896033401081c105b20b6c16b8c5318b6315420685350fa237bc60241c1800a221a072cba318a501460c680cd0042313403280e50382093c63382dd05d20b8c1738c5718b63154629868106d601442568c631626317c46284570c85093e072824f18ae0b6c62d80e31b1a3382127c24f18a6039401082550819093e34081c1189a01942568c6308b6093c60c8d6d0d022f846ab424f8382093c63284a5082a3182127c24f18c9070662681c317dd039600280a91b12039463382cf189a06dc1478c5300a23134032818d000a02a405584290cfa0b2c62f81c118b6033401086cb07310b2e0728c6708b2001405480ab0382316c1478c5300a2313403280e3031a03346c6839918c60d9c0e18643118903960e08c5b01ca038c55a8ab307ae216a0e0c1c101ca038c55a8ab307ae16740e0c0051cd60704010840c838314d46338c4d03820e041478c5301c6063400f82cb18aa3034167c0e308b6363463142cb86f60a5a147c0e501c6007c55a8ab304ae089e29f85470bc1085606280a8831b063410a8c67059232fa10ac18d0582007c00280a9042a0a5c62a82c318ae151418c8596842b0b040c680210032007c55a8ab31e2611d412b81d38a7a236a0c6cc5302c700141e3412b86ce0e6204fc2dd0151026e059815300b102560b1882480bb361c50c400580ba315c0028cd5183101760028c1918ca017404d80950b42319c04f821518a60b1462c821518a6029c1348c510406082429a859a813f04fc0da8c5902ca361c625409b8146085462982c518ca001460c80a70316018401e8c25003600740138c5104062c8c104868d0c6a089c14c829b0522315202ec0051832022c10a8c53058a3194051859f1972314402e8203012a062c0308c25165e00743c8809b0d4a2e0459182088137313c05b821518a60b1417f81db0356200a04ac21518a6001460c8cb918a2080c175826f0116313c05b82c500a206d409f816518960254352866d18b607546268c6300ca38e46c384570412317c29a8a96812b085462982c51702092202ec59f05d6001460c821504de017404a8f251ac501766328c2500b902560c5803f02f60f2c6dd405d842a314c628820305d609bc0028c190116313c05b82c518ca028c62e8037081e31840bd8061003a103429a82090d1a1a545c086350c7e1a94114855f05fe0cdc2fb839b06c9016e6bf8660800b319410a8c5300b602cc62781cb039a312c6268c5b012a1a840c686751afe00146f4864f00ba14d450c409580b602d462b80a3012a2604633405b842a314c0e98c6300b606d404f8c5f00d204ac167828f18b62c345c0869105a20924008809a851f07340e88c4f028e312a095c09f18be01a410a8c5303a6) (ReplayFast.packedGroup 6 0x8d4476498d81e6371a0bfc4cb02fd262604181929303046424b89258bbe0d2a46fc5731acd160e2c185a2890f07cc24346f580921bd2089c4cb0225236e5a289fe824f0e3c6a441138226049c2ef84928acf35246a285671a4d12362f385c3091a19b2469c9950ab225e2467ca0314d6394453a42098c2a0f02048c3cb081a062c130803f04ba0f2c46785470a8a2d3c23484cb11a604041048091146d234e4e688cf880e100c2bc8bf0919b018c0348c74918f354424b444387d2110a461c709092922be664839d198d193623c84770049092e12582c70c9a1a9243fc69511be1d5a43acc1d188521ae4f08a1507ce28821c4c0b5176e0e2242ec0a308c912de25d84b710b9218e23884b090b730dc00048258722206e78983d88eaf00ac059814d00ad1d4e2ef846d08de0a9c47647518ea2206c46788c28ea31d443ab84b50ea5206e26184b9115d1f660198e2b1c811f5e11c830d165e1a0c15f4217842e1f5a113c22b046e009210bc3850fb1068610b8335044d06260c481a08ebb1d7459880f101de232a3aec7ab0e7603d43ae48038bba0ce232ecd190cba349a3fdc5850ad51fce1f184b5091214140cf84428fa30c8459e47b3994225c465d47a594ba0ef452f47a1939e31c44c6479392ea125a3c2c8bf01de2022320c641138a206c0ed87b28f071ed43c281df0e711d6e5308dcb105106660cc8df88e9308e45974737870a397a39ac5d30b9a17642ef809680bf17742e985d90bbe086c736805f0a911c26080811100490a3e0db828e8df7179c61f42f7885a2fe2058c0b105ed1b2e0e781fc8d9315cc4d341e78c62079a35fc3631e111ace0b88672801f032c007409583960252358ce0310c5042e1ac810a8d430c442b4469583322622348c57710d502ee0d480ba8d1b18346c589ef00291a0e05f8bae841f083c46946818aee233230ec60f0c3919fe1e587488cf3327c13a4075973a323c03a466d808e36aa32fc1ed077119460b78b7c8c9b389c5c08cef0e11190e08b810507d9190632081dd03c21fea320c7370f0518fe08980d88b530e4469a45a18aee220a2cec4af00e5166e2bc83f90a1a2f242ed8513092e25ac72c4315862a07cc1e04597863224aa2c8c5e51681163e31686648ac315f4441453981d206b227ac5590b5113ce2f88d9e897f161c2d144af8afa2e5a1ebc5e517890f1e2bd830b1cc50586318816087630b7c6a68378871f0e3c539858d14e90e3e2c2858714e10dae60f8c42867f018c02680ad17d50c662988a8b12e509261248c6918d50bce266856485c7338c660814718790b7e172825685b711a44e6849105b3012435342d79e1a1482167c3e709110b2e184899e851f05344c9428781de03cc3f942838c5a30d2127c0491c92101a124c06b18d232f41508cc28483006c00f811e8207045408183ec843f1cd410f80f101ea1d6a10fc7a501de231a10cc45715c908560708e46841b18b410c4209842e00920f3c577152502ee05d8041010d07262f487a702521782002c005141a07242ad855514c907265068a6d0a36283410f41c580460a520e0c17116f906e62bb84be833b15dc11b8e3a832b0fec24b41938afa0afa0c6c021003a0472013c027190a31f414d8c8282c7185c1dd416186220eea09ac0cb08c904ae4f68c6c81cb0c84112887504fa2a1c0ce833e81b3132c4e640d78c622cb2066c37f055e06aa063c2bf07b60bca04fc24102360d3a04ec57d00e5023e30b808b9776115202ec0b70199016e0368def1431009e0138d1d053e33fa013c2a1053a33f2007c2dd0b5e0c72006c4470e1e2a0a002ca0115c228145094003888232ba000c00118a62e8c0018c568003058c000400380020b0c62a82c918ce0b146a98c528003017406480010116003462f8c4f013a312c60c800518a6000c3248e151c122a5c29a8d2b0cc1003604e8c4b0116116422b800e8007313c0028c53013a312c0458c19028e01740558057001a000c62e8d630a6a016c49340059afa0274625808b1832051c04f8c5700ba02ac05280051d6a19243288ad30c8e023c62a8d95004e316a047c6510c8e027c62b805d0156354c6338c650b421afc336839b011d027e065805c801f319c06b8c628003000404e8c4b00ba022c60c800f028e316462783a906610146195834e801f01440074027840a0e3a007c00f18a6365c02e80ab0116158460c400f813a312c02e808b1832003c0a38d88801f0274625805d1b2e009c007405180ba0274625802783723622007c00f18ae0274625808b0f263062007cd97013a312c02e80c7189e06e4055808b18320134608400180ba02ac0458c19009a02746258c5b038a000471c8b811c4e003c629824900221f42007c09d1896316c0e2808b1832013402e80ab00021934324800d18ba003c013802d18a2083402883cb0049003e04e8c4b18b607140458c19009a0174055800100a2001404f8dc2801b022c60c802f01b10006000800f001a314406c86491c1209243d08c5281b30174055808b183201440028057013f032404f400d80ba36240458c19001a0274625805d0156051c5f9409d80ba032c2528c610116306404e841518c90276252808b1832315c0e08683095a318c2528c6118ae022c60c805d015603246278153037a13f40f3839b073a023e1988c5a80bb023c02e80d918a6)) (q (ReplayFast.packedGroup 6 0x23042ee82368487090c118c0cd046229242b9823d0f8a23042ee8244869b15dc59f8235061a353415f827104de0d646e7423184620334524823d0ae62d8c59e430f8aea0fe45278b2f020e1742118c09f0462155449a87e312521fcc4a54237869a2eba118c57514921554066809f0bee17e449a8ba71acd033611b80cd040f027c10340cd846e027c2fb80cd01ba08c2121c09f046308c448c40cd848608ac121823710f60332121c237048610fc1e185ed10621f6c2b98ed1046e243c48d80cd0a1a24542fe84b3098a1d8c38489c50a260c3c4894243887e0f0c2f68242887f0f0c2a68237122d0f0e11b809f12310c3e20f83db1d0508de04f82370aaa226211bc5550aba027c4ae80cd046e027c1e185730b3616b428685551da200940828853118e0f6c4ad89291db2250211bc2370456292211bca49019a027c11b42439da6033211bc5730a1a15543f1894b12b620e426088e51da23004012876f02022cc4494806f158e10fc1ed841f14a22502118c54d122d08ae2bb87d6840f24642a8891c819b17dc2fc80cd013e37dc48c40cd813e15545198555013e033444c85550aba027c49a895d1a9e16e411083db165d03362aa855b12a5027e06687451752081c2fb82430aae0cac04f860f046a2d8c34840cd840e2ea43a288f5019a241c118830f044208ac11b8d51122e194c447430f840e2ea43a288f5019a241c11885f7061e0c342bb82bf1b4a1ec2118c57b046216b4286884a920f081c2fb87450aae143c55d8221120d03365d488f50e8a081c4ef85e70bee183c4ce830f0a1e15ec11885ad157614342958f170e963c4c1d7848f0199277e3a282070bee20ac2ab48f58e8a20ac47a42db85b61182483c88f0e3623aa47acba9040e1d1443dc5f7061e1f6c48a887b11fe077c28184e909da3614489487b83ce24ac489858114951d1643d8ba9040e17dc3a2830f098e243c48d891513be141427f81d909d236140d7891300d6107c21f487b9752081c2fb8745061e131c48d88310fb6243c037843f082e107c59489128e8b17dc3a280dd040e2ea42638c4507b620c43ed8ac7121d1d161038ba90e8a25f23dac32b0df6145c57447458bee155c48b8831122a131423487631b421e3444744c78a1e3be2103ca49105629245d4850f1df2081c2ae897d081e131c26087b510f628746d28ac71039081e3a2882b040d0b6e05f82ba840f1d1410382350e8a081c5d48b6305b6183c195809f0d23179c52f42db8e8a081c2bb830d167e2e8c15f8e6d1b9e09c2103c6910e8a081c5d485f505b608dc115860f061a179c2fb840b1e26386c06c836511ea22dc1ec48f588ba14fc15a42db861a15dc2fb82b9057e0a2c3d884cb0f320b6a3d8c3651b9e09da348c55b0e8a081c18685770bee2ea4348822b11ea132c205870913991e662658ae481b31c2406c4691857239b4137827106ca05ec0b789cc840f1d143188ba90bce3bc43a28ba90d22079c2058437040e0f0e3d8897c840f1d142cb892b0b26096c188863117520e6c2bb822b04d208dc14b82bb017e021c184899f0786005454583ad0792081c31b86768d231a8434880bf08c23b7c0408e6d1cb51d165248c4507b62ea42878ef90bee0374483897d098e13043a28799158e1f82483ca4917523c9423484cb092615cc286810115a523d648389490eda31c447a4a498ab629244a447b18982131c2ad8da50f612ebe22085fc975325f42fb85f8974f0f6c2dc4ba38bd208d45038359167e017c1a443ed87da15225a0c5e50a4e2d025cec3f51ded2e0e2e1811e9703010c5b9c047036526162bc898496b719342734ad3847e08bc01245d18a1a179429585db0baa1744569412d825a00525a2c4b103aa2a82519c4bb14652d0624585e0918722dc0fd45138a1a14ac2ed851311852cf6299852d07fe1a222c8c6310b21261629983f513092cc628683f9149e14ac289870896471a1c1384b178c62058c2da43098c620c2458b80a8962301140d9412d825a1ac2586c28b05712ba62ed851509262a4e08d8a9295cb2b94249849107e61c22572c46d1aa21c241fd8498944b28942494ae1831609c2569c66d092d2ad60258f1e956707540544a93820e009210ac2151d992a0e239842494eb01f42024a7386be1342501c557123d21264fa85750d1d155e2ab8849122e23ac501891512fa13143b18113111e0d7c2cb8a72940717e44be4849909220f43ed88ff1b462452424c84912fa277e48a84c513bd21262ab8849140625f2424c8eb11fe212448a8c7113bf36943b14849909225f22abc91f061f155c303410b86a6042c5aa82350616277c08a82770c2e0c3c03045578aae245a41ec83d11fd29ce582883094db0d7c2cb4a658b4201ca52fc469084929766a8849281cf039c0ca802494a70294173806104e123b619588ec94431a5c2024a1984a62e9a509c273142609ba50ac27304de00fc509c0c300c10906120834e941b0c344c4478987d21e22503c32b06b22ab2502c0830361280e10e84409403089416b49df86a60c2c11a89de93db17a46aa49e18afa020c15e4557923a155c48f42838aee0a0a4efcb5504ee05ac1e049cf811a2d6c020849680ff27c403f8a068f1f077c3c749c58996294a4d3c3f309211eb608a87ac933f15d444140d78aea035a4ccc119092d264e2bd888291db) (ReplayFast.packedGroup 6 0x174c047856505ce042a061cb7d011e0b9c0618693021711041c887111a65030e047839105ce07e42f481ff02561ba43ba82f907a2175c061823b023e14642f985c281871b1400e840c810b04bc06183510696042c11d87a7065e023c14980851cde0294106429383f20a9c1498866854f0e440fc86e9164a1cb2149c3d5027a029c1a9820d881619e2061c1c1025e030c11d8bbb0bd2023c1ea84d107a2117c08f8021080e17cc0fc83291706146434086171dfa127451640c387aa030a0ffc08f03fe37d41a2835304ed04be103820d025e0d441a5884b047620da097c12f041a1a4c047839105ce07e4083811b054e384c0428dbd014a04f4149812b0dd21d3439d87770f6e1e1c3e3827d03be3392153c11b020e04bc1068693011e07e45be832905be08b41538d51134e0da418742df96fa0b7a1b4c8b7027a04aa187c2e70ee90836047812f03f20c3c116823b0fee0084106834b08460c7c2e98dad06d222dc09e810b10cd0da617386e90e9a1ddc58d87c6841b0c3c11d812f041a023422e8084841b0c3c1a2822d04761fdc11e812f011e07e42f48b7d065216c41b484a300420e44173820d15060e8c1b5874d0eee1efc3e387c304fa19121b4c021027a2a0c053867886530e4417c832906e20da40cd821687471ba41aa81f4861f04bc08583490bb20b7e2f4887a825f081c0974257814a1192097c12f02170314085412f84ae08b411d87f7025e08b411d8d51074504be12b822d04761fdc11e808f03f214fc097842310ce023416f412f811e095c11e822d047614fc09785f5061d04be12b8345011e08f4116823b0a7e3544097830f899207e4187800503e904be2f487fd025d14fe3fb802110ba04f21d1c3cb09210c3e37482e70e9a1cec3e487b70f0e077c1d1425786920cb45b1830f06a2046c061810b065a102c12b44f58f1e1de212bc0a504ae284a251c4c91405030e09a8276812f17a40858dcf0186029404b43d5985a13421aac8f70a9e32b21a9c0a701460c72182ce4b06f50b7e374839103f21cf4592872f0e621ce427a8732826704cc50942458a7e22620facc4719e2051c666412f80aa1782085c03d00c200ec1a8408f86a6023a04bc097056d023e08581f5011e05ac424835506a1042e2c4808f825e042c047412f811e0d4c09782450c620eec1e081f30cd62eb42da4245811e01cc1a9812f030a20e20cac875199104be18b8134822722042ac888a81af234c4c7408f86a601541a98b4b11ca035c08988e5026a04bc54b835311ea08f411a822d04761a740478244825f0d4c205812f06a20d2c19782a6825f04d41a985e904ee011c1a2822d113214fc13a411391ca11a408983530bd204bc0ca84a31902041c47d82df0cda0d141ea42df82260d4c1a4832d05be0c1448348fb881623ea472c8e508bd241e1a48273065a095a47dc7fd0df60cbc196830e91eb0d4c13b48e5862e18c41a9868f0781235e0db8328919b2f6426883c3069d22c624788d68f671ecc0a68147192522663428a83004921265f18848826704cc13b488587822a2c1dd487b8b6209da1dcc971185d058e30b8dcd02c50b7e13a867905be0ee2434c7e71caa2542429c7c90ab21efa1dcc81d077121465058a088fef1e9c3fb484b924a1252424c16b06a1210e024840686ab0d54318826707820eec5458848907320e41dc481d814a207241cc85d1b6a119240ec0a703ed0fd62bc83f514ed1ec64368b8d110100a601580290001091613a82df0775065624783f30f6104be122849109260fcc0838195025d20661fc845e8ffb177428a85170fef2a4c1a547f39c7e22123d4c9190a96245a2dec27d10d907fe1a4834b008e07fa28fc4810b7a147a340c5f111610f3623587a9079a13920ccc7370332242a189c313010e1a023f1c4cb0dad1f5e47d8b0901511f1634489d28f6b008c18682270aee2c323d8c19506951ea623588508efb0e445e6473583b61b2a143ce11050e1df2189c577014a0c4c39a82b88f3f01dc05447978ea626623a2c22114291c261fc8a348d971ff40f0881c8aab155472e8ddf138106562ef81948d23183c53246698232281202fc5cd00bd194e31788428bfb032436545ed8042214a288c5111739176e03288cc884711b421145d18c1e386a27bc1c309ed16e61f1843c8b5b032459a459b80d2266a2abc1510cd112de25b879e8aab1fdc39981e1103112de3d484b7098221a2180c11b0d210af62be823516aa2ab419685510d8a020415f8301057915464f0898906030c0414b43c38bbe0d0c1e1454d87ce0f943cb452f84762c2a289c8b904dd136e30787b4898b08b411d834714b911be2f48837084910fe2ef83c388460652187ca93054e0d420cac32d152606543d342e7813e181a122c3530bbe11bc236812e842b08546a8424381d2294210ac28b1431052e664814b1885040e0818214833b01f40ce424189ca138c2ef88ba846f0c5c13b82751ae20b9c1728b16822b045411d822d046d04561a48351022a1e9a11bc7ad0f4e0d2a118c0a5014607cc1cc82ca84272e643b242078656198c10940cd865a090204fc09f019a081a04fc09f019a15742aa895c819b027c0668231046e090c2b98ed1047a23042ed8511123217b46b382451526136a122c5110bba14bc1a74237819a090c1878231013e17dc48c85ed047a))) (q (q (ReplayFast.packedGroup 6 0x77c4e8411981961182089c2eb1cf101fe149807e821f0714535410388d21e4a066c68b193230c40a18cb480bf216c651405180be0d6c173895103fa023c02f835b00a20b9c3888da900be0d6c1ac830e810b04cc06681e1103d0146081808500a20d32081c07300a20cac042805f0206043c11e85731da2044a087c05f06b6023c173810300a20d641958d73025e08841a3822d0476046446383db123e0b9c0878958823307e422084d11276217c08c8126825f017c042810300a20cac2f4812f04e2183c2d8412f9a9a0dfa089c3b1025e2c8a081c269022503363c381330ffd0146195860f010a17a406681d3046a06740ff810300a1074e03980cd810a0cac307805f06b217a410380cd046a0c342bb82bf00a2373c02082710a86074c29e8215170503361958085040e164c1bf805f06b2183c43882911b3a1bec0664207810a017c1ac832b0c1e17a41ae8235061a15dc0ff8051057e373c020824504e104be053829106fd046608c8794810b017c1ad82e712ca023c097805f06b60ca4042808f00be0d6c173812f0e2220ac0f78afb107d056613c88ac825f0cac02f835b025e05620ffc28b116905661bd83811c020832097c0850656023c287882b025e056419c41fd811e0b9c02f835b121907be173890c82b307bc1ec412f9af20dfa093c10b0f7d047e1298270823709240a18c1a82331efc1f387aa810b017c1ad808f010a04641348113024d046602f835b010a023c093805f06b617a404786330232167422f411980be0d6c042808f024e023c02f835906b60214195811905ee014208cc32b000a0c1417381f90b2a0e3c67b8c49199e051c06bc11f0e75021602f8359011e035c1348263010a373c328834f100606cc0f789ae810b023c02f835b06b2035c1348113010a2d8c328834f0bbe0cb42058025007e125a042c1f914060e4422084d1010a33cc6a38555040e0bca089c65100a1035e02f835b011e18cc1ac85e902b20b7c1c88a03023604643cb8753102626c4173871105f2186c06b89750afe06c403e846e81af17a41ad808f0c660be430d83590bea1d4c3cb81190a6a25ac466843f13da11242298d8304ca096c19381b310ae07f43f481ff025e233c06b811304fa32ac6628143188104be2b3812e85df1ecc1dc8c26840f025c2ae855b0f42296208dc05f06b60d640ac82df02360b9c10383430966280c5ff82ef10d2025a179c5590eb5081e047839100be0d6c173871105f2280c37d85070a2e1454549834f04420cbc10385208237117c04782df00be0d6c0ac84c502350b7e0ac82df11da01ca16fc32b0c1e056402f835b011e0d6417984b30df6145c28a82e715260144110831317fe0f6c16f43138aaa141452d42f389b6056602f835b011e0d64179839114060b9c4ac871112ca15640ac42f7846a198a179c08f065621741ec411b87860d3c23483910bd20d0c083811b05ce1c4417c842485df0f6c167c2e712b22e1c4b142bd899e1a4a14bc78b0f121e42093c59505ce0e44093426d89423612097c12f0cb9021610b82a7010a0b3a103c55b0ab225920e2c98f04fa22020acc4d10882351a093c711024d021607886e880bf017c1958085155a01ca08ac4731c39017e0428115038a05645568b3f00be0d320acc085038a081c06e8a0302b20b9c13683db081625645b5895e840f36b410385d305dd09b60118295011e0b9c1c8898111be081c501871112b209b4205829707ce257c2a78d40840f1a4c6d6820707a90a5e522858d148109b66a18d2907ce0bca0e2c3cb02b2117c04282f70816023c1c88511038a255c15e8d36838b2604011826d038a023c1c8831310a20a5c1f38d411a4a153c2ac87f314dd0c4e04783911a6d0bde042898108be1444205808f107a32b415388f707ce0d545b342f3948a16f44c142bd8b0a255214bca3f147909b611a8550840f174c5584159811e0e440428207002a0a5c08a815904d90a5e042811508162e7c230426d88161652103c3d3022905662ba85ab1659042e244847d090103fe4f589f916c9021607f8085140e081a07fc08502162ab42e982f302162d540428235155a0cb42e985df0a5e0af407f82f7061a2cfc736829704da029c0b8815915410bde0858aad0bb20af4047863313d9049e0028126859f32b415382f7059d0af6042810b046a2ab4196852f0626117a149c293057a28ea197c2e712b10ca6173838f0e2236cc10642f78e2212ec15342df8a4a2c0c46742a792020e14477410b8216308c08584cd01090836173895e8217042c11e8221041a280c17382a681ff0bdc07f42a792c625646f1893a821f2ae45818a7082170d242ee831f06a203a4047820d021e230450182e70e22042c4b182a70bf20b3a15ec3e307ce288a149c3e507ce285a087c349065a0c7c0428351021e0834173829308be0fd407f4293811e1c4414942a7931e2c6c440410b821621b2149ca0312ca258c4ac85590f622e34085420d8c7e02120a5c14b1a6507fe3e387770f922af43a6413383ba076c4e4412f9a4e34bc14e8c8a823f1edc0ef8786812f025c429410b948a2c6c4c140c385ce1c4204bc55d0ab61ef2042c085046a030c55685d90bbe0cac2e9809711f20af422f40c3810a2ab42ec82350bbe0cac2e98097065a2d5408d8a93065a102c0994085840e04bc04280c30696) (ReplayFast.packedGroup 6 0x21c68683c500b2329c01a802b037a01a400580cf00da1af404d8c3d02e231fc0688d090586341413782af0786384a068c20104ce33e41028d05055a0a4204dcd7f0c9e0572043c087198213c40b88d6918fd021e04d8087187a345420a8512810f021c03a8d0f0056115c02c8ca70316059c68884fd06a2335a04dccd70136344401580751a1e016465384d5051e1a5461e867b0316389c0b3816c813704940ec80590056021c27e81ab1001021e02c8ca7032e067c06f402b83b201646538d1309b634440a18087187a00ac04d86491c2a12b40b6408783b2344c26d8059010e34342568059194e344423f81d900ea343c0058cc10302033c6e780d118fd050e688805909ee30f404380fd1a1904962788d6881a310ec3604087836e062a03ac07509b6021c671807509e20504337865502a21182043c08718fe111c3474087828601d402c808702ee0614049cbff07a9021e0a18d0d00ea002c61e80ad093a344c0a08d7f0c9e049203ac07518fe111c38781a91a1a01646538cd701a201d463f8d11001613c404381970d5e199c06d814f19c610cc2f684d30322024c0df85571982094461e414f80b2329c6888cd701a2002c3578659029d06a603a81a918fd01d66c58059194e34442788461088a343423f83d31b022a5c03a886308ca344c02c8ca71a22343423f89cd09ae110417389f11472104427e8c3d02be338a03ac4d300b2329c00584ad1982335c0df8074836f12b40c0414180b2329c00584a5028106a62258a54828711140a141878c5a2d1a0b8c059194e13c4036866f0caa25ec422416d80da33020aec0590eae329a0a8c059194e10e4223884518fd053e02c8ca701a206dc33d819109a6362a0a4c0b703c505064c58cc081fb103c68a40df8d0631fa02cc14101fa0164671816d09e20f54232405989e203f43598c3d01be343428380fd001605240a7808f02a2133402c415189ea1cc20a7c14901fa01640a084cd024105260ec805909e22e2c23281b9151d04967518d1480b303f406f8d0d0282002c2688d6f02e205746718c3d198202cc017812500b2192470a860919ad049607e814109a205c461e80df0a1103f60a08c230bf2344206fc04902822e245c5869d01fa049406f8d630a1e1a12092c051024903f60a080490d3a0f2c5c48b8b029203f42938d810b8503f627880fd0ce609ca0a4c14100921a741e584a9080505060a0814389e211820a0cb8b0282050c36b844d1105051615081d28287050421c847b1716123c0a1899f0309050e68681c1187a050c6714141887205040a4816d028a338a0a4c1410fc609140a08101022202ec2c48d631b0216ac1f64141887213c45c48b8b0282338c0a286d70316305a0a2c47b0382123c61e8d0d0287141c059802f00160164324864b1c2a18e41f78013094a1984660414196fa2e245c58be90309002e00580bb97122e2c5f484f108c9002e005814119c604fc278818b0176070401e81b103ee07e442e8ec1190102ee09f80bb16fa329a070c121023a038424840bb81d205046718d11028a33046ba81b1001704fc0058dcf1879002e0a784471a1e114421c814119c602ec66b81a9194e03440cb8b891716050c0a88cc11a2202540a484a1075e0edc6898d0b1a12115c26a82c7016a002a0a7c1410d1e338a05dc14119c604fc27881f7030e30f402686831a1a0504671813f171606d40e781cd0396335c6898d0b198201940a18ca7056602ec6848439088e02d41638d0f078a115c35482188293070c2508d128283053c6608141194e0b8c61e84f102921acc688414f8a2a329c0a785128a2b04fc1718c3d09e219ca171c1d900a6054c1718513894a3442284cd0d0a0f104c68a44f7882a3452278c0cb0e85136e24e8d12898b2bfc57e861a89571444254cad313090f5e1eb878287730e141dc44a38286074a1b8c8d706e112062a0818501ba0e961b48c128227077c1d281131c4511f613c8ea488e71c6c110839f0d760bac13c856885ef37e40ec82f688df0a2415d446d9c0a15b2229c44508bd1126173875c869f1f9c07a893a8237122c203405f82360d3c02f443f8036279a212c2e712c9000e268800286a3034426a84f685970d4441641f3859607cc054442391c62a9220cc0ef03ba36ba1fec3610b2d0fd6447822510610f5e36581dd07ad0f662c28d4887af1cd44e343d18dee12621e1c073064d0ee62c28f0b0c56135439b43a38b9a0dfa1b5c3d706d3175456e435d844a0d721b1c39100290d76028889e86b703a46034345895612a410841158b862b8c6ae834502290d66464837a86ab0c9c2894353803e006412343018ae63b441fe85110049041e083830086a321b407a87cc869f000442d82a119510d360c684228697045c37a849686931ed40124313844a0c4a1a1c047048d0cb659b889a865316cc13b431397221482182ca2b12550be65c0824685ef14e448542f389e206b216fc22505450b7628482bd844a148214bc79b0f460f8c3c842938a9a0a5a08ac5e3022909261b182bc848b11b44d3423d8c1a362c6c88014834301440d040e78846039a11dc2dd14a508d602886ac845b0d7c32f42158c621a42103c86f16b504260848b1083ff063c4604009861600220fecf211235074e20c86cc838b17d42e841338f5e107c3ce412f8aee1f5a093ca5b1046)) (q (ReplayFast.packedGroup 6 0x1fdc675843b05ce1e143ce410380562734081846914d2125a081c4cb010a06e40fc84b304da294408186b510de00fc17388670a0a1eda06bc0bf08c100ae01581b100ee020c6d28469092e06b41e68a6901ae052c57a83b5002a168422f414b805611a40d8808301ae3694249834b092e090402a820108bd035e234802b092e06c40418da509260d2c12080df03720154113867f01ad00ae10281a904a23694234834b0436037c11e81b905ce0e443888c431a6600ac3b187c70f921054790402b87221c446998c430296054c0ab802a840b11a41288491020a0d2c10241a988d209442488da50696086c0d4810501be08040dc82e7123e0974102c3cb040909761c887111a66310c20a8d3484a3369424782510352080412e827f116606ba13fc68f04bb15043f585fd1c99094622f8247830a150211ec1a90402121c232421b82d6018405c81ae8353037c6d284690c1e06a4247821b03720b9c388877c8437121c3068d8b0fd611820d4c60d0b9e362c00a8e4b047a12c206fc0df0c22136206fcaa506ae11a42f983cb020a369c1a585e7004a0814336821b13c2037c0d48422848310ac03080b90365089e1ab899301ba18ca103c1b903f233c4042c2e7010900ae1c8802a814b06e40fc82e7014a02146764205804a3c4c58342018c6216820cdcbdd04d20bd206bca75092d03460cd80d0810b021406b40e183d60efa001c263000600ee1308631078203041dd82e515a9000e01d826300a2062c24c85c701c2000c04d84488007126400140e181821192048caed15de186a01dc26104c605ac119825d18420b9c028803b0402048404880e08403014407485c7113e0cf4190807311f9064e173883e808b10042038045032502ce5e980b30fba03cc3e741fd8bba2b120f1c0e30d0907462a5854f1239073e02881a08397242c47941c390c2153c44041bf809608d202ec1bd08b601720dcc05106c903860708498836f0e7c38d82eb044226a415c40fd81fa10c20a4c1bb0291046e1e7811a8353143c55d41a185ce239a0c7c5470341060676a844082e303cc74d416d8442044a037c91702e224740d4818f00de246c0c088ea80df1f6c48a8573035220c4173891f02da3a2c48788ff00de077c71181a701de2444124876283530e940c8c2e7123d063e06e818f074a01ca0c7c8eb01ba246c316836b030320c4190871b16360884364883c82e3245c0c0818f02e2243c24081a882e3245c0c781810872246c0c889130bda05c40d4c0731062246c2c2859f11d60c8413e8b1b070220f45ba862f06c216541dd88b91a4506464fb8914831f05b403a418183fa027c48f417195ba08e4415857b04fe1a2448c891b008a3a84456416d8fb605b44888a4f14361c220b6c0f51bfa371c11083db1469057e0f68b2682bb0c2c1e3823913490546181846e829f089417882a90682067c669414393b6298464a882882670c4416d41258e9a20b4079886c81e303c441f41118c62220a07ec043086d037e34b8eca807b062c01e853281a3209c40b841f1011029609987c68117229c2964081869e227a03dcb2f031609da021c0fd010218b403d863100e6050c2ba82e70116029412084550b66162c709804304e235e4172825501a20de2052c0810116029403d812501fa014403983011c9a18b4173801b1b1e177418f84e9082e04444af85ef0c520e041be827905ce256442080de814b0294051858a822316ac19c825515660c6a07ec0510102050c52886310c5a022c088803b1d8a0d94194408b828601ec039857501fa022a0a1c14308d60fec07e84e482870204316807b0c6201cc30a860d199609040a1801b0b62162c55a825505ce0ec4068c5df01a213a42704143810201ec09283010c5a18c4039840700460b9c10384e908160342092c01f054903f604086311c9a13e4216881a81e30d744ac40d192be1e941de80d08103020430685750746186a06fc82711362cec52240d1904e29144ec8deb1c1d020603d85750102375414684f90b1502063068d5a80f703f42ba860d0102186c12080df01e20c342e6857505760de403d86c70b69020630a80fd01a2020409241418f320d32092c4e50bbe2c1c32640fd81be15d4306812501fa186a092c5cd11760dec1bf845d15ad03f618680fd085a15d411382bf135a0204145802481fb037c19988bb06fe03c6144858a81bf393473e84e70b9611dc06880810691034612085750c1a16c4237858a819f15cc74e40bb80a22272059c0f101de224204dcdcf035d0266144838b06f9024e0f88540810f008c00e824680eb167c22f405986d2164201ac2d7065900ae3888ce8801702ec0058ce300b200ac0bb842b01261622015c00b19c601645c48b8b0056358c01f818b079617d40af89cd08061a74226818f0a923b4444c86b9039e2c9c0c2402b80b2329c6888d0d08fe13c468a8997081e126404f89f08017026c0438d0d005601d46878059194e002c63f843b108a195c71381408017026c04c80751a1e021c68683c500b2329c01a802b08ae06f4034800b09e212940a08cc11afe013c06784290c422b3c0598d09187a034418384648137021c6868059194e344423f849901fa00ac68884fd13d1026604c8cc101363424160836d1a2e0b5468581d1110d026e27882c70592342c3618d168133026416080751a1e) (ReplayFast.packedGroup 6 0x4c6288840c821f043c24e84d6824f18b42b98461023222a2087c573021e18b45a48c9d0baa27ca087c62d0ae6043c06286650079043e2f28e910ae618b476885b50e4209c40878511081a143c1d28b6f1c8a11140968ca5063e09d41b08593094a08fc11084b3038a162c1c881d703b20cec02885051129043e11f85730c5a16d4230810f188a2e7a087c4c90d6d040e415813715b903ee037888e81f322dc3f640f789663a42076c577061a082c230406383760b1c0a4863b00c5036e295848d0a59035e260893081ab179c10881bf06861252031c0630851034e0318e38802f018c00b40cf80c60bf2057c0630ce101c65188bd480bb219c0be877480a70f9c6e3404d844a042a018c031053e0a845d0403196d20a745b640138c2a0efc3554011829a0044067805d037a067c3ab864b0caa211421c807100620a0419f82ed073e035c00940118eae192c32a81bd033e02bc327863b03ca2114038803105020044067805d08721f2c324804d08ae13ac2dc887f01f6034c009c11919b9004603181bd033e02bc3ab864f0c7607943258655108a0a1431a87cb00e200c414087c1002603dc07d801101aa2d0c114805301b60e7a029c1bd009a1c9c07c82a2802706f40cf80af0eae193c31d81e500a6033c02e864b0caa21143e586390c9201c401882810f820134069839f01ae03b400980f989de347a009c2df0546088c00940ed887a04c41688cdd04be3362009c0f9002603b41f840f980c6040c07c40d380c602bc0cf803105420bb4069833b026203b4191843d02070f7430540cf80c606f40cf80af0eae193c31d81e500e200c414080cf01b70bb42778eac81a703e407d80d30675033e0de819f0eae193c31d828500e200c4140839b053207641cf83810d36033c0078741094a22ba067c031033e06f41408071073e0e6c14c800f019e035e03181bd033e02bc3ab864f0c76079432480db00620a0413d8695070613ac75640cf837a067c3ab864f0c76192c32a884508720a143248e1500e20a64018828103b203a44c5806b035632cc42c81690425017603181bd033e1d5c01882810f82013422d805d01ae0cfa029c1bd033e01c4018828100a60bb406780d785aa0e7a067c29905da033c1cf82d1059a002c6bc8d1a819f0bb41cd8299001e0e7c16882cd001635e46914053833e02bc3ab864f0c76192c32a884508720a14324804d03b203a409880531cca34fa029c053094a05f43b140c99052161441340b1960a1d7a050c5bb063e16fc03fc9fd15822aa203dc0e9140901a606e822a808f0d1c21f80470242354436a818d091e0fe403485cf0c1a10d45a2801480d30d1c0908527008e04742f385c30a520fe42f385f503720ecc470881880cf173c2ea82f50d1a027c2a4838f084d018e03180670bd6018a033c09f0bf6018a032c1210bce278a031c05100ce018c034806480cf1bc40d1806580ce1b3a031c06700f6019403186d100fe1b72034c06900ca018c20d81a480ff23a4382406980ce1b4c03d870d03461c7a033c07f016201fc05086db00fe01a4033872910821c94240884f0e29028603f806500ce028414c807280ff01ec03f409d81e624c203fc07f00e61bac06486ec80ff01fc04e8d8b0bb5027603f80cf01be176c032806700c631bc1458289013a01440d885db035e0194033806318de0a240f48e49086102760d781b1013a10b40f487ad01be1fc40d781b11cfa138457185df057e0aac1bd40cf80fe1834609806500c6019c6378dc5072a31dc63986230c3e035c2c280cf0e15035e37e87550e0d033e1c286fe81930194033837280ff01fc3168083109e01a403386e480ff178c389807f0c3501ee064807b019e137438e40cf80a2137431785e30dc21b6436f8b970df1032603d871f0e32171c26484df126101ee5e0807a80ff014436c407b80a21b9c03f872900f61b4c0398099090e1b8c395899d12d2173445d80a880f701ec058c0510dcd01ee032806301621b6c4748717034a01ec12140b19cc21c5c034806703ce1cac2b7872881430dd4381407f8dbe1c0a03dc3db00d2018c0338a870e4a3a0c1fc8714807718c407081f2800704fc0018531071a0e2c4b980c903ee0854067858b07aa10042e384411a760b9c03f40338bce13442208bd480070c5c001813f018a0ad401d800380060c5c13a825502c60c644fa4003846e30b409f820d00062f8c4b94003827e373c2cb80d7185a0c5c1cd807b04de000c019809f038622f4087854f12f209f45084033827e34b46448d2116a202c435186551a060b9c4408033014220b44308439032e03bc1f28cb1116234f206bcd7906a903460e58894814b183c1b14021804200ac4614021805602940dc84cb00422a6c173895101a213b44a340d1921a38843f340a5814a008616c8020814b029406b802b010a132c54d8103085e0b9c09380d1029720244d581df143d03461f28d39190e034466f410385ce27fc40281df1345029606b80210532118422f80cb066203142cf857719ce0afc6748c33058e011c3538ceb071233c2010c02b139a12cc26581f903720214010826d14a2062c43385050ed5008601589cd099606e40fc80851936035c63c810319da00840a58ceb037207e445b818b027a219c052414b98f210ec4fd82e71011008604281b903f2007c00c802112ea)))) (q (q (q (ReplayFast.packedGroup 6 0x2c2f285e70802113c1e5843910863adc0228c97012e2b6457b87d900220b042d68b58805b00a4037804f00162efc20a8bc68053179c2f280710092178c20083cb1d6e113c34e801b001601142e6802d17b2363c14a8031009e00a4268813f094a00bc21c805b012a06f402b81d30c922adc0008e151abd02560e98abe80e301bc027804900e2104c0168b610092178c2f384d102e601bc02780710826185430c84c500b606f42f185e709a204fc02484a500de013c03884130eae192470a8b9280e300b400585e30bce2ee45a980b509a2129409f8173162a2f94579405b8092013c02d8b1d00e21294604407180de013c20a8c0e80b7303c0058bc300de17942f38415082630245fb802d0fa60f2c2008b5d15b63adc21c814700b5012605684a500de01c402785e50bc6179c5ea841100662f3c024818280e3001405680af012a01c2057c00b0c2a186407885b4815b01bc02780ad08262f6a056c04f0016179430a85e70c322c3c5d98bcf0fa60f2c2008eb715a2210c21c8b710122027e15084a280b705145bd404f8b8a172c02d84b100b62a9c53d85e30bce134454a813f038e013c0058a91005a05cc5408a79016e357c33a8e270c8e37a40058a91000a167c30a86190b6a027c29a85930a8a2a241628bb1180a0bec5428a8d053221c204fc0050016186430a85b51522103454b8023153e1c8422b8a89058a034a02dc5e30bce016c51884d11545016e54a816914622a8a009c5e50bc6179c46e8a3a800b027c0098005001601bc13880ad017e02bc227805a817f103c2098aa2815f2a7420a8bf4815b004c002800b04e201bc23180bf00b71864005805a813f004c002800b0bc6179c13b84d102e60d7c0c2849f096606cc173806f0bca178c0a1855912b1016e15f809f1af2035c018c00b00622b34561829b1591004e02d80ad00262aac0c2800500162f1c5bf8b61182a1294164845b015e2c82056c0050159035e2f285e30bce2224445886d1bae2202056c00b16ee09c2009c013015a004c002800b13c902b60c280ad181e178c2f381d514e60e5a056c00b0412119c5eb401380262aaa016c5e30bce35ea009c0ad00b6001400585e30bce09dc6bd800b178e2fb401684b30c2a178c2f386190bd20efc5b0801303760e7409f8173050213140cb85ff136502b60028b7e812f01bc2f380d71709016e5188c0a805f002c05a80ad1599001609c80ff00de025c0028aab010e003c12d802f0bc6179c2528b2109a2002c5e380b50c2a186409f88d902f2015c262869916c1001604b80ff00de002c2f285e308260014207814904b614d45518a89094a29ec6b588d902f20d7c53c8a8100b62a64174885d072d025e07f8097153905262f285c90b8a178c002825b0a91025e03785e50bc62fec043800517ea096c29a84a5162a052404b8185028e2d4a0a4c00b17722e3c162806f010e2fd405a813f11b205e44938af316a635fc03640ff81fe2f3c09cc04b169d03fe54a8bdb01f7104c03740f1801618544424087882a2ed2007cbf50826302a005c00b0b9204d4043825f001d021e1738135061a021c5b885e50bc603c2043c00b026a172412c800f8b5e0ce2005c0870016003c2f18595071e3052043c607001f002c2f285e30009002e043826b00162f6c00785e70bca178c07f897c801f156c037400b81f6021c13583170bc6257c186800b17b614dc0078bde810f03ec2f18087062e04e43ba830d0d56179430a85e70c3217a41398a9506a62b8c0388c91012104e609c809f16fe09945ed4139862e021c07d82210d5609ca043c5af01f60c34183808704ca021c037813f02722e6c5558c1516fe0b4c0a48bfb0822302c24e84a502f2303c5908b6108b602ba0a4c5e50bce1004222844f0b16300c56f81b508b20cfa09cc06f0292358c09c41498bca104c5428a89155e147429b89528273178c5fe8b8f0a6e0832043c5e50bd209cc043840c8093012434e40fb84c2097c0378a9517b6104c6b18bce81df0e140db406f832203ec5ba88ff029224543b1806f1222228c0a6406f922a1d8c09c802b0fb60144037888f01de053e0b68340827304e448e891510620bc40ab814981f61afc0c84139832203ec26b84b30c5a24542f885b712da1d8a07dc91901f604e42f7853503220ff432988511c6504e629a8149123a21447008381107a053c13c81391235053e07d853510a2247403783790bba2b7448b81d10e4617042d2414981f606442f1862d050616046d98ef1107903ee0a4851b00a203ea0a4c831122e05340a4814f02a6163448d41539b66054c48a81910b1e055e4ee876282a706441ce891501ef03dc2824149829223fa0a7c1d105b90536028888e80df0144447806f029a23fc0ab86130322053c48e8ebd121d053e0a9883102ae185c0c885e3044a053c38d890f11d616743ed41578322055c0ac82250bee280438d833b12361bbc475831f06460c945818ac507d60f7c2b1863d002d05660a9883082af053419b815302ae20c41fa8afb1a960cec1c0847d1079054e48d857d121e06443098c13123a16142d186170322146c3098c13123a1ea435f84d902a61d8a0abc14d11fd054e0b88910829b06441b08617169206420a4cbc1032104de41583c702b2257a06bc4bb01ad049e52688f3112a062440f40459d6e0112087c10f024e) (ReplayFast.packedGroup 6 0x62402940fd865e383407cc9011b4602fa063c14b074205a2034cb871de90166186800900b207341cb82e116be1a3a02cc1cd03f60026318857700b200240204059811e29b4022844109a218c42bb844902422be4020404594da023c1878003008a09e402c832f125616047588ef4808b01140f38005062218c42bb86a1057609a409984471b22001c2b04045808a26840b0806906be20743f640699342029c0348edf01f101a64d081ed061e076402281e7000a023c078812702a61064060404980d200ac77a832f018e012407e802380460502063c043000a3b7c34187e3010a060453181248093183c2bb84550092031a05cc1df017106261738baa824f0b9c093413785ce04da02ec2e700b90206173808081930b9c064414b85ce052a0c1c2e7059505f6173834e821b0b9c086417b85ce291a0bbc2e711b505d617389b282e70b9c2af417185ce25ba0b7c2e7125905b6173886482d70b9c45f416985ce26aa0b3c2e7145105961738a1e82c70b9c414415985ce1f320abc2e71155055617388a082a70b9c44f414d85ce232a0a4c2e71275051e173886c828b0b9c445414385ce21f209cc2e710a90496173895082370b9c4bf411585ce211a07fc2e7132903c617388fc81db0b9c4c140e185ce1c0206fc2e70ffd035e17387ee81a70b9c41640cf85ce1f52060c2e70fcd02fe173880e816f153c03740779cfa0012031c0b700c501562718004808b0024100403989ce001200ac3e300dd0026308860d000a00241858989002a07c41df83c11b2210cc0d6816f000d0056004861306160ae4739803904de18341d48d8b002900e618580390c220efc3028b7d1e3500e6004861306160ae473989890c220e6c1e4805507260eb41018039077e18dc70b867712ed00e630683a908660052004c6110072099c13483c107760c543358008807301543068039002a37c4308830b01c20efc00a860d0c260aec2198305008900e6306829907360ea40d783a704b60bcc1b8807701060abc1e480391cae385c31b86c7084227bc2cf8433019e115c20e40b99246388a05ac5750c620102057ceaf00dd025655a82710236025203dc07b121500060008a20815b00040f1409f80020d1204bc0010de502560008234812300040c7408b80021672043c0010b8501c600083b280b700045cb4049800216c2020c0010c35004e0208f16801f39d414d836e801700047618234800b003c005801300b6043c4de8005137201bc2a9858313750016009805b000a012427986170c222fc45b783cb0002143c0458ed115a622645d281e31ac21ae2024c01300b60014007800b00921dfc08780710a1e17c422f85791d7e14440458bf112ce088424d83910e36072445240718002132428785f1021e185c308860101162fc45b78115048226c40c2886680b7003c00589b700b626f4009858f0016003c3bf8051001e002c45280130c5a01bc00284d9120212147188221109a2834076405b801e002c4db805b0016003c4db806f0ab224041f38b871375016e007800b002600146d380df06ae22941ad884c80170144449804900161da449e81e100b638c4112871b125e01c4669894480e3004c002862d0d2223c2005c769127a078402d801319a6002a036c55300dd016e49e8835000a00ac49788a30ed1015e261806e809f0e1423940499e66004a022cd9908c900ce112840880630f94037402f8ab201ba016c1eb035d006e1f3806e801724fc0878944800b0144449800b0026001449e87690be6180c26488a3125d002e3ef8013000a002c07a8249125d002e00d893d1b46242c19e83810015006e0078902800b006c0178005130e003c4de8dfb10290016018800f005a00144df402d801e006c028803112ce1fd44528321005a242a018c02f00361f7c0ef8df911e100be0288895001e006c47989b503322042016cb3b01d20d5c480401b8fbe003c481893d128a250c74a8da3106a0e041be8279115a25044158b39127d004e173894680230004257400f85ce2f044a3400b863e0dec47840058ae201ba000c001000a002c30a86190b6a1622000c011001e001400986190016000415f826301720a640b2817b027e006c2e285cb14622d645df8b19172a092c5f386c70961004e13480048003006c002800f002205bc00081ad1c250006002800f002205bc0bd801b05ce06cc0168001192e0014007801102de006c0d982e7002600b42f185e9044a283c3ea400180162b9c57582a1000100b603780050bca178c2f385e9110221b416583e716ae2bca008c01b05ce003c002800b0bc6179c2f482691b9e026c3ae801104c62b84016401b85ce003c002800b0bc6179c30c85e9018205d4134816b00c2373c00d803f057e00b40928d9b006100b630c800b057e179430a85e3098a2b9c5758af3000214741508880805303cc0aa4011800a179c2f4816f0241003e5ed85e3006601bc00286150c32003c5e7840f17aa070424e817702ce03140488bd7169a2c3c230806d087219bc6e98655108a2b442238bd1078a0864599400f800a17942f38b56800b28c4002801115450016002800b0bca179c0078011177e2fd420087d3079612b421c8ad910863adc58c8af7013e2de2008c49d0009003e0378413000a12746054005809e01bc0148005010e003a002c02d0052016c02780050b3e)) (q (ReplayFast.packedGroup 6 0x42009c08519d1004601280670022011c1034011808e019c03880110afa00d2008c02500e2019c011846900d212445ff80e9038201e442e81851bea00d40a98059004a0c3c008830b057e004c1d581f4806b007c012832f007e00d203ccbff01d200940c0801f061e0cbc0048edf013e0c4c44a8e55019d01a60338071089e0f6c00f80251c160cbc01f852480cf01c4012801f065e11a46d2896b0146019c1ed806880cf007c01280a900562ffc074806700f21192033c32f08aa105c77a850b0ff6019a054c451030a06ba051c02d0aea117403082f5022206e406185a880e3117c012801f00420cbc167803102d5012e0188b66808f007c3f183db004a0b3a01fc30f0326089444a80cf007b015c72a4027865e2cdc77a401f808e293c22f804708d2125c2b98025008e293c02584cb061e007c01f803d0d1e0bba00fc0a3004a012c265857301ba011c5278469094e04f400f80e3015223042ea822b139e064c468803f052221e40138071037102a65a080010335028e0238a4f116d012e4e68047804a012c051830f015203740558047000607e4042800119e102ae2b9850d188a1032054c45f098e04c2051c7e307ee0404569804b83fe1c2422f402586ae02a455282d908d213245128245092217cc01280510c0602a42e3804b096237047258df5023a029c051802b0e960c740308d630252002c08f404b899209142348a250be6009430180a9081a367c308804b00561d2c321800b04a60ce411d8598809717cc2648245004a10342748469144a1244028860301d202a42e3804b0a7602ac0ea882481573c5c06880ab0dd2085c02b8db0815707e4055803f19e902ae1eb801907b21902012c5f3004902a621185f3099213cc287840b0c2e184406d8356813f03a4069890b02290266582832e812b035c07a80ec8123063c517408d843a0c3a02dc02f05ad00b6039801d805a040c1978ef50a16023400e804306f6177c0c684171db500760468091011a18cc02d809506fa36dc1bd82890562177c19981af03620634218801d03d200ac0914095811a0254158837706b206ba04ac37f0bbe39940c6408d805a040c1978ef5011a010c04a841f02dd02562858eda811b0254212402d8116023401640958b3e0254045802d805a18ca04ac103065e3bd42c280951d2e059204acef513ee05ba048c099090e05640488004810701440a9402d810600b404c8487015102460b080a8811b004431680431b6e02340418133012239343f885408123020c09984810fd606c42a081e9049d0236008862d0cd20122044c4b91b91021e04683150111019e0a28c070341019621285bf063e16ec03f8ef480bf00544c6405d80360cba02cc0590679014e07e829680970d5c26c861100c900fe00084c9007e00046b184d710ba114c093403f8002358c2648c2308d23bac1ab8d6510ba1f92012c4cf1e5d00662aa802f07ad000600088191ac60094000845f08d22064197844502ee00e4517846900021194062813510320cbc0bb8d630966015c4e68d65061e056c00c8274804b1194062845f026a0cbc0bb8f270966015c18787990032019c04f82708033117c1298ae48003014400083ff065e0fec1ed802100a6332c00c4021808a008200cc469031900060288d63003217d4012803f0baa143c000403f80321a9c6b18019004a17d42cf85350a360fdc792882b02e622dc468868f08c2046456983270cb60e6405580c50d4a28dc24680ad00ba096c0bf805d061e06e4066839b05fe275c16282c71a0d00966b185f508d21a9c1fb850f1c4900666b1844507f211341f980190d0601442fa803f04aa094c2c580d9004a04ec187818b009618c4004831713ea37541a9861d0a7a021c02f819280970c3c0fc81b90256123c02e403f9ac617d41fc832f088a3bd428583f3007e0fb42d5804b014a267a025cd630bea00641fc83f3065e3bd4285803f07da164c2c585af08d20144004804b06be132c0af822d04de38a406a404b888a0fe43418051031604740968095139900fe1978051003e036401f8009062e0d4c570403f87b606e43a285228033332c073803f07f6358c02581170032369445b868f037204f402e404b833a00fc025811707f6006418b83d10c3a2ad4039848b0121039e6b180e704a609540a0802b1b4a3914187818b08161014012858b0276041403988d5035607ac0dc80c30329039e23481411ac60f2c6c086a700563694222844f031604b4005827106da1a1c19c880307da145c321813b01cd014e77a850b0a463b64029419196063bd20b6c20d016e0cba0b5c16b140205b2037c4bd00dd063e25a806e800b1384002418d89ca00120b0c4f90009057623c800482b311c400241518c1a001209bc15d026d052e0878148800701440014141821e0372099c57702a1049e59584fa81fb146c14940f994fe1f1201ec0c50079031e0ac81df0271016619080f080a705ac112816c8087010c02980510091014e021800902060082021c0530aee3a041c08043041a2c7c77a404380120e0402182211dea040c063805300b20dfc07e807d16e5031e19780c714ce03e207ec40b1e2503e607c893080a73bd413c8103065e014c0028841082e2caa029c2790086040c1978ef5187605ba021c06f00b20e042a0805100860014004810300920cbc07e88951262) (ReplayFast.packedGroup 6 0x304c00140818cca000a03ec283000501ee00786e880f3003c2fe4077801e0a9a03acebd000501c626b800280db180c001406b899a000a034cd9f0005019e2f9800280cb17c400140638c5a000a030c00f1385017600787f880b7003c4804059801e270202bc00f063901560078396809f003c0fc4049801e1dea023c00f0f01011600789ca8087003c4ea403f801e242201ec00f0ec100ee007888c8073003c39f4037801e241201ac00f138d00c63008002805f0084405402d80421f72002cd77000a140a015cb011121009e037805712610096498800b00de1222010c0211266003c00180511202043c7998931016624e474a8833047215ec08940239e66000a010c93100a20084007890103be24e44488199074223bc1c0837d04f22ce449b4021801e000c48081df01ed00160ac8004803b006c6f0400589d213b4002401189da0562007cbc10005003627484ed152e00e2005c09d112900264c8845e800f03ec24440038002020c003800f001a002c08a800301da3bd41858137065e002459c822104f20adc126806b0886046a005c0110015003e14c800b001d002600680ed001237f406b400f81e200360a480091c5a0302004c0070012007400688f301da003c521807d031e28bc27f815909d200e403b80f8801f002400e800d01da23cc197800f0236063c27f84e91ce213b420b8054801f002400e800d01da001c18589890442024c79d830e801b002403d8075000500260a48125001200b419b800f0a1e00343e8830f000e063c27f84e91b9203a4010823f045e008c29583db1796054403b8ad3066a025a011c1f106be185c2bc8087036500860f8835f17e23c0c2bc82330366042405e400f8006083403684be801b000c016819701da045447980e1031e141427f809109d213bc0ac8039082e3bd42c28f0b0ade169c031829b1e750026004800300b60cba004c32f044a000c0a3801f0285000e00384250012000c0168083001a051c076871b04420894364832e801b020c00784250006001c079808c800701440038003001a003e0288153084a001c004800b00b100361af84488007003c0068003004a020a007c425000e00240054003800e1094001808c801b10940038003061e1b24007800d065e006c0288007084a002451384b7044a0642007c425000e0024005821d00a20cbc0a68147017e03b40728ef4801b10940038003061e1b24197801b0012087402884890306042c1128152800f003c00381cf00460084007800702f6242c00680fe8047003c0108007039e05ec485800b01fd007e0c780178036007a003c1ef001e0084011802701063bd4003858501ea0d040158385070e038459d8e6701d629f423685bf006e15ac1e2859b002e19f434f8acb0b7623a446286248057189c2dd8b3a800f3bd406b80c9070a0ee4785862b082e001a011c00f004603b40288901004202fc0cc814c804f003c011c00d0015008601681ef01e20bdc041400f80a2054c007871b001e0d9c061802103de1aec1cf829b0325003e007802d01e1003e010800b001e008c07640218022008407840239cce035a010c1ef002215dc06181b6801f01440078157004604e400881710042003c01181391202009c01581688047003c028815707b600bc016817100461c6a017c051001e055c14c890101be38b40058170801f0144007802d005e03b40a6804f028e03b40a58098805f003c00d80dd065d00ae1ed83e90e920cba013c48100b9008e1108225165e0cba007c02b005e0f6c018805102a6008c00d818f065e2cbc1108483001603d400740238016009a007c0d700460c84007403180a222540c4890b001623ca017c02b00a202fc0a68199001603b2015c01100a2054c2bb802b005e02540a780d6805f014402781528057004402881530aee03bc4794027822a04e40a180c71bf1009611080238e3602541a0402182ea242a00fc02f0a3d004e000893080230004006801d008636dc0a9837b063e020419e400d80a200340008148801b00740a980c101ea019419e400b80e6002c041860f000200340608149024a004405a816e8023064c0d381d903ba0f84187400d8002020c19b8081018204940f780b90325002e212800d00163bd2006c083000205f2005c0a1067a020a003c4e900a90006012800702a600f426580250042009c0008edf0372183c00f801102da0cac08388768003009c012803d099600040158045002500060038021004e15d4012801f065e000404780d302aa3a1461c8ef48003009401e84cb003e00440b685f5065e11a40dc839101862f340058d010a3a00046984007804e0084012803d09960c3c00f801102da17d41978469004600ac016896b000e06e41c880c3179a002c6808225028636a409c40078aea0444118815106120184053831713ea00ec35886c7001a001a011c027004a00f4265801f065e11a401880230f1a00240c94031804a0cdc0138021003e0cbc234878d0092064a013c011004a007c197802f08490086012803d09960c3c00f832f002200bc010805102ce00c401a802b004d00d601a832e8043009400f8469004201440c9832f0f1a054a01ec025002211a40008490806b04340c84027804a007c1978011005e00840bb803d02c50046012801f002208840134023804a004e0dc80c3072207e4009401180a2))) (q (q (ReplayFast.packedGroup 5 0x16c0088017001600cc021805d01ea019c012800e8067005c01380010046021c03280690966003a005c0270066019400680690966009c005801f0116005c0118541006a005c0588038806b000402d80f3001f000402d800f091100ce008803e8057167c002400b800a000400f805b00360044005806100e212cc000801100c2003402d80170912377407481ad0fc1002e000801f00b6006c0058001004e016c00b8081131a0122005c00b00120004057805a8017000400f805b0036008c000805b002e2634005401f803e008c023401f800a0004008804500b60194012801e804f018c0024025896601b2008c0010006008c00889330eda01bc00080030022005c499802310e61db2008c005012e000405b80110bde00b40318627009601dc0458920803f21cc00bc0010076008c3a7889503c21d44282400380060012004c1510105001601180050ee6005c00280090e7a1dac57d8e9500f601cc39640098012005c00280510ee215ec3a780ef0ebe20ac56e81fd0edd005e002803c8013000400280090ece1db400f876a801700cc01c40098ee6001602880010012005c0058001001203cc002805a802f009444a801709721412012c001027e002478380b2802f00044484009806a00040288025112200240288025112e01bc00b400980a200940048001004e2252004c001004a016c037802b08be15e4255800902ba15e45b78445031900d605d80258002009402d8089004a00da018c1db005100960008025004f07840138504804b253c0028337067a03442df831f0b7601fc4a6400583c2001200ec0fb194100462c380110b1a2582008c0510b1a226c2c0807d000616344aa8af1107602dc15e400f8002006c02d400d801a003c0bc8079001a003c01881850d1e15d4008840b1625004604a8040801f01c40c2400d8002003c006808f0c2e143c29583db00060244259805100d6117c255847500221114517818c802300943b5400f801a000c098845e801b0244035800d012212cc0008067011a1db43b380170ee50036033808d00020244259800d002224c2006c01d03c2003c04884b3001a140200ec067011a0004007805b009e018402c801d0069013e007800d1e0a0242007c09308be003c04982470126095c007809100a2013c0358185013609d413b825305f1013e0658056801f024c000809100d60144059800e8023253c00b8948801f014402781211962003c64d400d80220032004cd63152e002204bc0b700362d9a00cc0211019003e00780188007043c0014095801e0292049c187000502466118002811f2d1c001408d9b5a000a043c00f050d021600785548107) (ReplayFast.packedGroup 3 0x560008832801f000447740078002001c00b800f0042006c733400f800e003c396801b131a005a007c0010059001e0008007002e00bc011800f100e017c399400f800a000401181210eb2001c01780170022003c00a87b91cfe01c200ac001005e005c0378ddc801f00040058011002e014c00a886b00de076c018800d0039001e0118001003e003c00280111042003400b802f00321d643998121010a00a40038ca0803f0004007802f002e03d400880051b920066259818f00e2295a007c0050002004400780190036008c00080110032005c10f8dc6801f0004016801b00e212cc5e5815100e9002e000802b003e)) (q (ReplayFast.packedGroup 2 0x6c00880090046150475d8bbd0ec90046000800500e212cc007801b002e008c0268bbd0e79003e0008007000a019400e84b3002e0064009801100e60054112871b001d004651780088003007c0088000803f00444a98023002e004400d898d0edd001e0118006803b009c0344001800224d200cc0011265) (q (ReplayFast.packedGroup 1 0x1eec3a3882f0ebd003600280070aee0004006807d033a0c342a08593116e04bc3cf80550576102c78b820e8013000400280710966003c0068007002e) (ReplayFast.packedGroup 0 0x288003002e002c0038001001e001403884b300120034039802310e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28658 : (runProg 6 (evenMask 217) (s28658,get4 s28658 0) p28658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h77 h84 h91 h94 h99 h100 h104 h107 h110 h112 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u103 := (R u104 (R u99 (R u71 Z2010 71) 99) 104)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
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
  have good : Claims4 f s28658 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4995 u100 100) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R Z5693 u100 100),Z811,Z811⟩,⟨(R Z1759 u100 100),Z6664,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z3116⟩,⟨⟨Z292,Z5301,Z292,Z292⟩,⟨Z1044,Z5970,Z1044,Z1044⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6972 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3469⟩,⟨⟨Z470,(R (R Z5433 u27 27) u91 91),Z470,Z470⟩,⟨(R u84 Z1209 84),Z6168,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7522 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4413⟩,⟨⟨Z595,(R Z5544 u112 112),Z595,Z595⟩,⟨Z1553,(R Z6396 u116 116),Z1553,Z1553⟩,Z2825,Z4832⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5042,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5738,Z864,Z864⟩,⟨Z1885,Z6737,Z1885,Z1885⟩,(R u63 Z3230 63)⟩,⟨⟨(R u7 Z317 7),Z5338,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,Z6008,Z1088,Z1088⟩,⟨(R u107 Z2222 107),(R Z7080 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3545⟩,⟨⟨Z489,(R (R Z5454 u27 27) u91 91),Z489,Z489⟩,⟨(R u57 Z1242 57),(R Z6226 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7650 u28 28) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4679 u117 117)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5594 u100 100) u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6450,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2885,(R Z4861 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5222,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,Z5781,Z907,Z907⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6820,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3323⟩,⟨⟨(R u71 Z365 71),Z5374,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,Z6044,Z1129,Z1129⟩,⟨Z2259,(R Z7217 u28 28),Z2259,Z2259⟩,Z3800⟩,⟨⟨Z547,(R (R Z5483 u27 27) u91 91),Z547,Z547⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z6288 u77 77) u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u99 Z2656 99),(R Z7774 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,(R Z4772 u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z5632 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1658 u94 94),Z6520,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u57 Z2947 57),Z4895⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z5256 u100 100),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u84 Z1002 84),(R Z5850 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R u104 (R (R Z2078 u100 100) u103 103) 104) u112 112),Z6897,(R (R u104 (R (R Z2078 u100 100) u103 103) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u103 103) 104) u112 112)⟩,Z3385⟩,⟨⟨(R u65 Z422 65),Z5410,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),Z6100,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2344 u77 77) u110 110),(R (R Z7358 u28 28) u77 77),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,Z4283⟩,⟨⟨Z578,(R (R (R Z5503 u27 27) u91 91) u117 117),Z578,Z578⟩,⟨(R u84 Z1438 84),(R Z6342 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2689 u20 20),(R (R Z4800 u27 27) u91 91)⟩,⟨⟨Z777,(R Z5658 u100 100),Z777,Z777⟩,⟨Z1720,(R Z6568 u28 28),Z1720,Z1720⟩,(R u121 Z2964 121),(R (R (R Z4959 u27 27) u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5010,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z828 1),(R (R Z5698 u100 100) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1764 u100 100),Z6690,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z3121 u116 116)⟩,⟨⟨(R Z296 u69 69),(R Z5308 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1051,Z5978,Z1051,Z1051⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z6999 u28 28) u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3489⟩,⟨⟨Z477,(R (R Z5438 u27 27) u91 91),Z477,Z477⟩,⟨Z1217,Z6184,Z1217,Z1217⟩,⟨(R u57 Z2509 57),(R Z7578 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4457⟩,⟨⟨Z609,Z5564,Z609,Z609⟩,⟨(R Z1574 u27 27),(R Z6410 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2831,(R Z4838 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5054,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z888 u20 20),Z5750,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1895,Z6753,Z1895,Z1895⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z5349,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6020,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u107 (R u99 Z2226 99) 107),Z7107,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3609⟩,⟨⟨Z493,(R (R Z5459 u27 27) u91 91),Z493,Z493⟩,⟨(R u57 Z1254 57),(R Z6236 u77 77),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2605,Z7659,Z2605,Z2605⟩,(R Z4715 u117 117)⟩,⟨⟨Z689,Z5605,Z689,Z689⟩,⟨Z1638,Z6472,Z1638,Z1638⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z4865⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5819 u112 112) u117 117),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1956,(R Z6883 u116 116),Z1956,Z1956⟩,Z3351⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5378 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1139 7),Z6054,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2271 107),(R Z7248 u28 28),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3854⟩,⟨⟨Z553,(R (R (R Z5488 u27 27) u91 91) u112 112),Z553,Z553⟩,⟨(R Z1336 u94 94),Z6304,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2661 u116 116),(R Z7796 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4780 u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z5636 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1678 1),(R Z6528 u116 116),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u121 Z2951 121),Z4901⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5270 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5857 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6903,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3413⟩,⟨⟨Z440,(R (R Z5418 u27 27) u91 91),Z440,Z440⟩,⟨(R u71 Z1175 71),Z6120,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2401,(R Z7444 u28 28),Z2401,Z2401⟩,(R (R Z4313 u27 27) u91 91)⟩,⟨⟨Z582,(R Z5514 u112 112),Z582,Z582⟩,⟨Z1459,Z6354,Z1459,Z1459⟩,Z2738,(R (R Z4805 u27 27) u91 91)⟩,⟨⟨Z785,(R (R Z5665 u100 100) u112 112),Z785,Z785⟩,⟨Z1729,Z6588,Z1729,Z1729⟩,(R u126 (R u121 Z2998 121) 126),Z4966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5029 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z5703 u100 100) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,(R Z6704 u116 116),Z1833,Z1833⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z303 7),(R (R Z5317 u27 27) u91 91),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5986,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2183 u110 110),Z7049,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3503⟩,⟨⟨Z481,(R (R (R Z5444 u27 27) u91 91) u100 100),Z481,Z481⟩,⟨Z1223,(R Z6196 u28 28),Z1223,Z1223⟩,⟨(R u121 Z2541 121),(R Z7593 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4539 u117 117)⟩,⟨⟨Z621,(R Z5577 u117 117),Z621,Z621⟩,⟨(R (R Z1601 u91 91) u127 127),Z6420,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,Z2848,(R Z4843 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5210 u27 27) u91 91) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,(R Z5768 u112 112),Z897,Z897⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6782,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z337 7),(R Z5355 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1112,Z6028,Z1112,Z1112⟩,⟨(R u107 Z2238 107),(R (R Z7135 u28 28) u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3661⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R (R Z5466 u27 27) u91 91) u112 112),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u121 Z1279 121),(R Z6252 u77 77),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2611,(R Z7733 u28 28),Z2611,Z2611⟩,(R Z4739 u100 100)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z5614,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1649,Z6492,Z1649,Z1649⟩,(R u104 Z2920 104),(R Z4883 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5243 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z943 u27 27),Z5829,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 Z1966 104),Z6887,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3357⟩,⟨⟨(R u1 Z392 1),Z5394,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R Z6062 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2294 u100 100) u112 112),(R (R Z7297 u28 28) u77 77),(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z4071⟩,⟨⟨Z561,(R (R (R Z5492 u27 27) u91 91) u112 112),Z561,Z561⟩,⟨(R Z1340 u94 94),Z6316,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2671,(R Z4787 u100 100)⟩,⟨⟨(R u71 Z748 71),Z5641,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R Z6546 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2955 121),Z4946⟩⟩,⟨⟨⟨Z268,Z5286,Z268,Z268⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5864 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6922 u28 28) u77 77),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3425⟩,⟨⟨Z453,(R (R Z5423 u27 27) u91 91),Z453,Z453⟩,⟨Z1197,Z6136,Z1197,Z1197⟩,⟨(R u63 Z2411 63),(R (R Z7451 u28 28) u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,(R (R (R Z4343 u27 27) u91 91) u112 112)⟩,⟨⟨Z587,(R Z5522 u100 100),Z587,Z587⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6362 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z4809 u27 27) u91 91) u117 117)⟩,⟨⟨Z796,(R Z5670 u100 100),Z796,Z796⟩,⟨Z1736,Z6600,Z1736,Z1736⟩,(R u121 Z3046 121),(R Z4979 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5036 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z5729,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1873,Z6713,Z1873,Z1873⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z312 7),(R (R Z5322 u27 27) u91 91),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1076,Z5994,Z1076,Z1076⟩,⟨(R Z2188 u110 110),Z7071,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3519⟩,⟨⟨Z485,(R (R (R Z5449 u27 27) u91 91) u100 100),Z485,Z485⟩,⟨(R u84 Z1227 84),Z6218,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2556 u117 117),(R Z7603 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4623 u112 112)⟩,⟨⟨Z653,(R Z5588 u100 100),Z653,Z653⟩,⟨(R (R Z1605 u91 91) u127 127),Z6440,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z4852 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5217 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),(R Z5772 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1924,Z6794,Z1924,Z1924⟩,Z3319⟩,⟨⟨(R u71 Z361 71),Z5363,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1124 u94 94),Z6036,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2255,Z7198,Z2255,Z2255⟩,Z3752⟩,⟨⟨(R u107 Z526 107),(R (R Z5470 u27 27) u91 91),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1296,(R Z6264 u77 77),Z1296,Z1296⟩,⟨Z2631,(R Z7742 u28 28),Z2631,Z2631⟩,Z4748⟩,⟨⟨(R u7 Z710 7),Z5627,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1653 u94 94),Z6502,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u57 Z2940 57),Z4889⟩⟩,⟨⟨⟨Z163,(R Z5248 u100 100),Z163,Z163⟩,⟨(R u84 Z997 84),(R Z5840 u112 112),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1993 7),(R Z6891 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3376⟩,⟨⟨(R u1 Z404 1),(R Z5400 u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1161 71),Z6086,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7331 u77 77),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4239 u117 117)⟩,⟨⟨Z574,(R (R Z5497 u27 27) u91 91),Z574,Z574⟩,⟨(R u84 Z1434 84),Z6334,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2678,Z4793⟩,⟨⟨Z758,(R Z5648 u117 117),Z758,Z758⟩,⟨(R u65 Z1704 65),(R Z6560 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2960 121),(R (R Z4953 u27 27) u91 91)⟩⟩,⟨⟨⟨Z288,(R Z5292 u112 112),Z288,Z288⟩,⟨Z1023,Z5958,Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R Z6936 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3443⟩,⟨⟨Z462,(R (R (R Z5427 u27 27) u91 91) u117 117),Z462,Z462⟩,⟨(R Z1204 u20 20),Z6156,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u107 Z2440 107),(R Z7491 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4391⟩,⟨⟨Z591,(R Z5530 u100 100),Z591,Z591⟩,⟨(R Z1495 u94 94),Z6386,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u126 Z2815 126),(R Z4826 u100 100)⟩,⟨⟨(R Z807 u112 112),(R (R Z5687 u100 100) u112 112),(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1755,Z6620,Z1755,Z1755⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),Z4986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4996 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z5694 u100 100) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u100 100),(R Z6666 u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z3118 u116 116)⟩,⟨⟨Z293,(R Z5303 u117 117),Z293,Z293⟩,⟨Z1046,Z5972,Z1046,Z1046⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6980 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3471⟩,⟨⟨Z472,(R (R Z5435 u27 27) u91 91),Z472,Z472⟩,⟨Z1212,(R Z6172 u77 77),Z1212,Z1212⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R Z7529 u28 28) u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4415⟩,⟨⟨Z598,Z5549,Z598,Z598⟩,⟨Z1555,Z6400,Z1555,Z1555⟩,Z2826,(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5045,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z869,Z5741,Z869,Z869⟩,⟨Z1888,(R Z6738 u28 28),Z1888,Z1888⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z320 71),(R Z5340 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6014,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u107 (R u99 Z2223 99) 107),Z7083,(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,Z3546⟩,⟨⟨Z490,(R (R Z5456 u27 27) u91 91),Z490,Z490⟩,⟨(R u57 Z1244 57),(R Z6228 u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7651 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4683⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5596 u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6452,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z4862⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5227,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R Z5783 u117 117),Z908,Z908⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6839 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3324⟩,⟨⟨(R u71 Z366 71),(R Z5375 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),Z6046,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2260,Z7227,Z2260,Z2260⟩,Z3821⟩,⟨⟨Z548,(R (R (R Z5484 u27 27) u91 91) u117 117),Z548,Z548⟩,⟨Z1317,(R Z6292 u77 77),Z1317,Z1317⟩,⟨Z2657,Z7775,Z2657,Z2657⟩,Z4776⟩,⟨⟨(R u7 Z720 7),(R Z5633 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z6522,Z1659,Z1659⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4896⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5261 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5853 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6898,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,Z3386⟩,⟨⟨(R u65 Z427 65),(R Z5412 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z6104,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z7413 u28 28),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,Z4291⟩,⟨⟨Z579,(R (R (R Z5504 u27 27) u91 91) u117 117),Z579,Z579⟩,⟨(R u84 Z1440 84),(R Z6344 u116 116),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R Z2691 u20 20),(R (R (R Z4801 u27 27) u91 91) u100 100)⟩,⟨⟨Z779,(R (R Z5659 u100 100) u117 117),Z779,Z779⟩,⟨Z1723,Z6572,Z1723,Z1723⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4961 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5015,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z830 1),(R Z5699 u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z6694 u116 116),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,(R Z3123 u116 116)⟩,⟨⟨(R Z297 u69 69),Z5310,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1054,Z5980,Z1054,Z1054⟩,⟨Z2164,(R Z7007 u116 116),Z2164,Z2164⟩,Z3498⟩,⟨⟨Z478,(R (R (R Z5439 u27 27) u91 91) u117 117),Z478,Z478⟩,⟨(R u84 Z1219 84),Z6188,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2512 57),(R Z7588 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4459⟩,⟨⟨Z615,(R Z5570 u112 112),Z615,Z615⟩,⟨Z1581,(R Z6412 u28 28),Z1581,Z1581⟩,(R u63 Z2833 63),(R Z4839 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5200,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R Z5764 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1897,(R Z6754 u28 28),Z1897,Z1897⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z334,Z5350,Z334,Z334⟩,⟨Z1103,(R Z6022 u116 116),Z1103,Z1103⟩,⟨(R u107 (R u99 Z2232 99) 107),Z7109,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,Z3611⟩,⟨⟨(R Z514 u27 27),(R (R Z5461 u27 27) u91 91),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1268 121),(R Z6240 u77 77),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2607 u116 116),(R Z7693 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4723⟩,⟨⟨(R (R Z699 u77 77) u94 94),Z5606,(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨Z1639,Z6480,Z1639,Z1639⟩,(R u104 Z2912 104),Z4866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5237,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R Z5820 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,Z6884,Z1957,Z1957⟩,Z3352⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5380,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1141 7),Z6056,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2272 107),(R Z7253 u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3866⟩,⟨⟨Z555,(R (R (R Z5489 u27 27) u91 91) u112 112),Z555,Z555⟩,⟨(R Z1337 u94 94),Z6308,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2667,Z4781⟩,⟨⟨(R u71 Z736 71),Z5638,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6532,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u121 Z2952 121),Z4929⟩⟩,⟨⟨⟨Z247,(R Z5273 u117 117),Z247,Z247⟩,⟨(R u84 Z1013 84),(R Z5858 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2115 121),Z6905,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3415⟩,⟨⟨Z446,(R (R (R Z5419 u27 27) u91 91) u100 100),Z446,Z446⟩,⟨Z1182,Z6126,Z1182,Z1182⟩,⟨Z2403,(R Z7445 u28 28),Z2403,Z2403⟩,(R (R Z4315 u27 27) u91 91)⟩,⟨⟨Z583,(R Z5517 u117 117),Z583,Z583⟩,⟨Z1461,Z6356,Z1461,Z1461⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z4806 u27 27) u91 91) u112 112)⟩,⟨⟨Z787,(R Z5666 u100 100),Z787,Z787⟩,⟨Z1731,Z6592,Z1731,Z1731⟩,(R u63 (R u57 Z3019 57) 63),Z4971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5032 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z5705 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,Z6708,Z1834,Z1834⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z304 7),(R (R Z5319 u27 27) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5988,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z2185 u110 110),(R Z7051 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3505⟩,⟨⟨Z482,(R (R (R Z5446 u27 27) u91 91) u100 100),Z482,Z482⟩,⟨Z1224,Z6200,Z1224,Z1224⟩,⟨(R u121 Z2542 121),(R Z7594 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4543⟩,⟨⟨Z623,Z5578,Z623,Z623⟩,⟨(R (R Z1602 u91 91) u127 127),Z6428,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,Z2858,(R (R Z4845 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5212 u27 27) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z899,(R Z5769 u112 112),Z899,Z899⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z6783 u28 28),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z5356 u100 100) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,Z6030,Z1114,Z1114⟩,⟨Z2242,(R Z7177 u77 77),Z2242,Z2242⟩,Z3663⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z5467 u27 27) u91 91),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u121 Z1280 121),(R (R Z6254 u28 28) u77 77),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2612 u116 116),(R Z7737 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4745⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5615,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1650,(R Z6494 u28 28),Z1650,Z1650⟩,(R u104 Z2924 104),(R (R Z4885 u112 112) u117 117)⟩⟩,⟨⟨⟨Z141,Z5244,Z141,Z141⟩,⟨(R u84 Z947 84),(R Z5832 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1969,Z6888,Z1969,Z1969⟩,Z3372⟩,⟨⟨(R u1 Z395 1),Z5395,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1148 7),(R Z6064 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,(R Z7298 u77 77),Z2295,Z2295⟩,Z4115⟩,⟨⟨Z564,(R (R Z5494 u27 27) u91 91),Z564,Z564⟩,⟨(R u84 Z1431 84),Z6318,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2672,Z4789⟩,⟨⟨(R u71 Z749 71),(R Z5643 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6548 u28 28),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u121 Z2957 121),Z4947⟩⟩,⟨⟨⟨Z269,(R Z5288 u117 117),Z269,Z269⟩,⟨(R (R u84 Z1020 84) u116 116),Z5866,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6923 u77 77),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3427⟩,⟨⟨Z456,(R (R (R Z5424 u27 27) u91 91) u112 112),Z456,Z456⟩,⟨Z1198,Z6138,Z1198,Z1198⟩,⟨(R u63 Z2415 63),Z7457,(R u63 Z2415 63),(R u63 Z2415 63)⟩,(R (R Z4357 u27 27) u91 91)⟩,⟨⟨Z588,(R Z5524 u100 100),Z588,Z588⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6364 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u126 Z2809 126),(R (R Z4810 u27 27) u91 91)⟩,⟨⟨Z798,(R (R Z5680 u100 100) u112 112),Z798,Z798⟩,⟨Z1743,Z6608,Z1743,Z1743⟩,(R u121 (R u107 Z3047 107) 121),Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5038 u112 112) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z5733 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1874,Z6717,Z1874,Z1874⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u7 Z313 7),(R (R (R Z5323 u27 27) u91 91) u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1077,Z5996,Z1077,Z1077⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z7072 u28 28),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,Z3521⟩,⟨⟨Z486,(R (R (R (R Z5450 u27 27) u91 91) u100 100) u117 117),Z486,Z486⟩,⟨Z1228,Z6220,Z1228,Z1228⟩,⟨Z2560,(R Z7633 u28 28),Z2560,Z2560⟩,(R Z4633 u117 117)⟩,⟨⟨Z654,(R Z5590 u100 100),Z654,Z654⟩,⟨Z1606,(R Z6442 u116 116),Z1606,Z1606⟩,(R (R Z2876 u103 103) u127 127),Z4853⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),Z5777,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1931,Z6795,Z1931,Z1931⟩,Z3320⟩,⟨⟨(R u71 Z362 71),(R Z5366 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1126 u94 94),(R Z6038 u77 77),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2256,(R Z7200 u116 116),Z2256,Z2256⟩,Z3756⟩,⟨⟨(R u107 Z532 107),(R (R Z5471 u27 27) u91 91),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6272 u77 77),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u99 Z2651 99),(R Z7744 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z4749⟩,⟨⟨(R u7 Z713 7),(R Z5628 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u94 94),Z6504,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u57 Z2941 57),(R Z4890 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5250 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z998 84),(R Z5841 u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1997 7),Z6892,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3378⟩,⟨⟨(R u1 Z405 1),(R Z5401 u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1163 71),Z6090,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7349 u77 77),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4247⟩,⟨⟨Z575,(R (R (R Z5499 u27 27) u91 91) u117 117),Z575,Z575⟩,⟨(R u84 Z1435 84),Z6336,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2680,Z4794⟩,⟨⟨Z770,Z5650,Z770,Z770⟩,⟨Z1712,(R (R Z6562 u28 28) u116 116),Z1712,Z1712⟩,(R u121 Z2961 121),(R (R (R Z4954 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨Z289,(R Z5295 u112 112),Z289,Z289⟩,⟨Z1025,Z5962,Z1025,Z1025⟩,⟨Z2136,Z6937,Z2136,Z2136⟩,Z3445⟩,⟨⟨Z466,(R (R Z5428 u27 27) u91 91),Z466,Z466⟩,⟨(R Z1205 u20 20),Z6160,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),(R Z7502 u28 28),(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,(R Z4405 u117 117)⟩,⟨⟨Z592,Z5534,Z592,Z592⟩,⟨(R (R Z1496 u77 77) u94 94),Z6390,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,(R u126 Z2816 126),Z4827⟩,⟨⟨(R Z808 u112 112),(R (R (R Z5689 u100 100) u112 112) u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1756,(R Z6622 u116 116),Z1756,Z1756⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z4987 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5000 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z5695 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u100 100),(R Z6668 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z3119 u116 116)⟩,⟨⟨(R Z294 u69 69),Z5304,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1047,Z5974,Z1047,Z1047⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6990 u116 116),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3472⟩,⟨⟨Z473,(R (R (R Z5436 u27 27) u91 91) u112 112),Z473,Z473⟩,⟨(R u84 Z1213 84),Z6176,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z7568 u28 28),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4431⟩,⟨⟨Z605,(R Z5562 u117 117),Z605,Z605⟩,⟨(R u63 Z1557 63),Z6404,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u63 Z2827 63),Z4835⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5048,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z882,Z5744,Z882,Z882⟩,⟨Z1893,Z6744,Z1893,Z1893⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z321 71),Z5344,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6016,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u107 (R u99 Z2224 99) 107),Z7084,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,Z3547⟩,⟨⟨Z491,(R (R (R Z5457 u27 27) u91 91) u112 112),Z491,Z491⟩,⟨(R u57 Z1245 57),Z6232,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7652,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4687⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5600,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6456 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4863⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5231 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,(R Z5784 u117 117),Z910,Z910⟩,⟨(R u104 Z1951 104),(R Z6844 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3325⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5376,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u7 Z1135 7),Z6048,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2261,Z7229,Z2261,Z2261⟩,Z3823⟩,⟨⟨Z550,(R (R Z5485 u27 27) u91 91),Z550,Z550⟩,⟨Z1322,Z6296,Z1322,Z1322⟩,⟨(R u99 Z2658 99),(R Z7785 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,(R Z4777 u112 112)⟩,⟨⟨(R u7 Z722 7),(R (R Z5634 u112 112) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z6524,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2949 121),(R Z4898 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5266,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1007 84),Z5854,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u112 112),(R Z6899 u116 116),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u112 112),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u112 112)⟩,Z3388⟩,⟨⟨(R u65 Z428 65),(R Z5413 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R Z6108 u77 77),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2346 u77 77) u110 110),Z7425,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,(R Z4299 u117 117)⟩,⟨⟨Z580,(R (R Z5506 u27 27) u91 91),Z580,Z580⟩,⟨(R Z1443 u91 91),Z6348,(R Z1443 u91 91),(R Z1443 u91 91)⟩,Z2731,(R (R Z4802 u27 27) u91 91)⟩,⟨⟨Z780,(R Z5661 u100 100),Z780,Z780⟩,⟨Z1724,Z6580,Z1724,Z1724⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4962 u27 27) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5016,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5700 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103),Z6700,(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103),(R (R (R u99 (R Z1814 u67 67) 99) u100 100) u103 103)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R Z298 u69 69),(R (R Z5314 u27 27) u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1060,Z5982,Z1060,Z1060⟩,⟨Z2171,Z7042,Z2171,Z2171⟩,Z3500⟩,⟨⟨Z479,(R (R Z5441 u27 27) u91 91),Z479,Z479⟩,⟨(R u84 Z1221 84),Z6192,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2518 57),(R Z7589 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4463⟩,⟨⟨Z618,Z5574,Z618,Z618⟩,⟨Z1582,Z6416,Z1582,Z1582⟩,(R u63 Z2836 63),(R Z4841 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5206,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),Z5765,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1902,Z6760,Z1902,Z1902⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z335 7),(R Z5352 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,(R Z6024 u116 116),Z1105,Z1105⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z7128 u28 28),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3613⟩,⟨⟨(R Z515 u43 43),(R (R Z5462 u27 27) u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1270 121),(R Z6244 u77 77),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2608 u116 116),(R (R Z7695 u28 28) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4736 u27 27) u91 91)⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z5609,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨Z1640,Z6484,Z1640,Z1640⟩,Z2913,(R Z4879 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5239,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5821 u112 112),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u104 Z1962 104),(R Z6885 u77 77),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3353⟩,⟨⟨Z387,(R Z5390 u112 112),Z387,Z387⟩,⟨(R u7 Z1143 7),Z6058,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2278 107),(R (R Z7255 u28 28) u116 116),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3868⟩,⟨⟨Z557,(R (R (R (R Z5490 u27 27) u91 91) u112 112) u117 117),Z557,Z557⟩,⟨Z1338,(R Z6310 u28 28),Z1338,Z1338⟩,Z2668,Z4782⟩,⟨⟨(R u71 Z739 71),(R Z5639 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R Z6536 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2953 121),Z4935⟩⟩,⟨⟨⟨Z259,Z5275,Z259,Z259⟩,⟨(R u84 Z1017 84),Z5860,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2117 121),Z6906,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422⟩,⟨⟨Z450,(R (R Z5420 u27 27) u91 91),Z450,Z450⟩,⟨Z1184,(R Z6130 u28 28),Z1184,Z1184⟩,⟨(R u63 Z2404 63),(R Z7447 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R (R Z4319 u27 27) u91 91)⟩,⟨⟨Z585,Z5518,Z585,Z585⟩,⟨Z1464,Z6358,Z1464,Z1464⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4807 u27 27) u91 91)⟩,⟨⟨Z790,(R (R Z5668 u100 100) u117 117),Z790,Z790⟩,⟨Z1732,(R Z6594 u116 116),Z1732,Z1732⟩,(R u57 Z3020 57),(R Z4975 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5033,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z5712,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,(R Z6710 u116 116),Z1838,Z1838⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5320 u27 27) u91 91) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5990 u28 28),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2186,(R (R Z7058 u28 28) u77 77),Z2186,Z2186⟩,Z3506⟩,⟨⟨Z483,(R (R (R (R Z5447 u27 27) u91 91) u100 100) u112 112),Z483,Z483⟩,⟨(R u84 Z1225 84),Z6202,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2547 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4547⟩,⟨⟨Z625,Z5584,Z625,Z625⟩,⟨(R Z1603 u127 127),Z6434,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z4847 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5214 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),(R (R Z5770 u112 112) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6789,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3317⟩,⟨⟨(R u7 Z340 7),(R (R Z5359 u100 100) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1118,Z6032,Z1118,Z1118⟩,⟨Z2253,Z7191,Z2253,Z2253⟩,Z3666⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5468 u27 27) u91 91),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1282 u91 91),(R (R Z6256 u28 28) u77 77),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2613,(R (R Z7739 u28 28) u116 116),Z2613,Z2613⟩,Z4746⟩,⟨⟨Z705,(R Z5625 u112 112),Z705,Z705⟩,⟨Z1651,(R Z6496 u28 28),Z1651,Z1651⟩,(R Z2926 u116 116),(R Z4886 u112 112)⟩⟩,⟨⟨⟨Z159,Z5245,Z159,Z159⟩,⟨(R u84 Z950 84),(R Z5833 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1975 u110 110),Z6889,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3373⟩,⟨⟨(R u1 Z396 1),(R Z5398 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1149 7),Z6068,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,(R Z7303 u77 77),Z2310,Z2310⟩,Z4197⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R (R (R Z5495 u27 27) u91 91) u117 117),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨Z1432,Z6320,Z1432,Z1432⟩,Z2674,Z4791⟩,⟨⟨(R u71 Z751 71),Z5644,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6554 u28 28),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u121 Z2958 121),Z4950⟩⟩,⟨⟨⟨Z270,Z5289,Z270,Z270⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5869 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6926 u77 77),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3428⟩,⟨⟨Z459,(R (R Z5425 u27 27) u91 91),Z459,Z459⟩,⟨Z1202,Z6148,Z1202,Z1202⟩,⟨(R u63 Z2417 63),(R Z7459 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,(R (R Z4361 u27 27) u91 91)⟩,⟨⟨Z589,(R (R Z5525 u100 100) u112 112),Z589,Z589⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6368,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u126 Z2812 126),(R (R Z4811 u27 27) u91 91)⟩,⟨⟨Z805,(R (R Z5683 u100 100) u117 117),Z805,Z805⟩,⟨Z1744,Z6614,Z1744,Z1744⟩,(R u121 (R u107 Z3058 107) 121),Z4983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5039 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z5735 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z6719,Z1876,Z1876⟩,(R u63 Z3228 63)⟩,⟨⟨(R u7 Z315 7),(R (R Z5324 u27 27) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,Z5998,Z1079,Z1079⟩,⟨(R u107 (R u99 Z2220 99) 107),Z7073,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,Z3522⟩,⟨⟨Z487,(R (R (R Z5451 u27 27) u91 91) u100 100),Z487,Z487⟩,⟨Z1232,Z6222,Z1232,Z1232⟩,⟨Z2576,(R Z7641 u116 116),Z2576,Z2576⟩,Z4643⟩,⟨⟨Z657,(R (R Z5591 u100 100) u112 112),Z657,Z657⟩,⟨Z1614,(R Z6444 u116 116),Z1614,Z1614⟩,(R (R (R Z2877 u103 103) u117 117) u127 127),Z4857⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5219 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),(R Z5779 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6808 u28 28),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,Z3321⟩,⟨⟨(R u71 Z363 71),Z5370,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1127 u94 94),(R Z6040 u77 77),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2257,Z7203,Z2257,Z2257⟩,Z3795⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R (R Z5481 u27 27) u91 91) u112 112),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6280 u77 77),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2652,(R (R Z7746 u28 28) u116 116),Z2652,Z2652⟩,(R (R Z4769 u27 27) u91 91)⟩,⟨⟨(R u7 Z714 7),Z5629,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1655 u94 94),Z6512,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u57 Z2945 57),Z4891⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5251 u100 100) u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z999 84),(R Z5845 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2072 104),Z6893,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3382⟩,⟨⟨(R u65 Z415 65),Z5406,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z6092,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7352 u77 77),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4263⟩,⟨⟨Z576,(R (R Z5500 u27 27) u91 91),Z576,Z576⟩,⟨Z1436,Z6338,Z1436,Z1436⟩,Z2683,Z4797⟩,⟨⟨Z771,(R Z5653 u100 100),Z771,Z771⟩,⟨Z1717,(R (R Z6564 u28 28) u116 116),Z1717,Z1717⟩,(R u121 Z2962 121),(R (R Z4956 u27 27) u91 91)⟩⟩,⟨⟨⟨Z290,(R Z5296 u112 112),Z290,Z290⟩,⟨Z1032,Z5964,Z1032,Z1032⟩,⟨Z2145,(R Z6957 u116 116),Z2145,Z2145⟩,Z3446⟩,⟨⟨Z467,(R (R Z5429 u27 27) u91 91),Z467,Z467⟩,⟨Z1206,(R Z6162 u116 116),Z1206,Z1206⟩,⟨Z2461,(R Z7510 u116 116),Z2461,Z2461⟩,(R Z4407 u117 117)⟩,⟨⟨Z593,(R Z5538 u117 117),Z593,Z593⟩,⟨(R (R Z1497 u77 77) u94 94),Z6392,(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,(R u126 Z2818 126),Z4828⟩,⟨⟨(R Z809 u112 112),(R (R Z5690 u100 100) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1757,Z6626,Z1757,Z1757⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z4988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5006,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z5696 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u100 100),Z6672,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3120⟩,⟨⟨(R Z295 u69 69),(R Z5307 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1049,Z5976,Z1049,Z1049⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6993 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3488⟩,⟨⟨Z476,(R (R Z5437 u27 27) u91 91),Z476,Z476⟩,⟨(R u84 Z1215 84),Z6180,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2507,Z7569,Z2507,Z2507⟩,(R Z4455 u117 117)⟩,⟨⟨Z606,Z5563,Z606,Z606⟩,⟨(R u63 Z1562 63),Z6408,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u63 Z2830 63),Z4836⟩⟩,⟨⟨⟨Z35,(R Z5052 u117 117),Z35,Z35⟩,⟨(R Z887 u20 20),(R Z5748 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1894,(R Z6746 u116 116),Z1894,Z1894⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z330 71),(R Z5348 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6018,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2225 107),(R Z7097 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3550⟩,⟨⟨Z492,(R (R Z5458 u27 27) u91 91),Z492,Z492⟩,⟨(R u57 Z1253 57),(R Z6234 u77 77),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2596,(R Z7658 u116 116),Z2596,Z2596⟩,(R Z4709 u117 117)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5604 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1637,Z6460,Z1637,Z1637⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5233,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,Z5786,Z915,Z915⟩,⟨(R u104 Z1954 104),(R (R Z6846 u28 28) u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3326⟩,⟨⟨(R u71 Z368 71),Z5377,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),Z6052,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2262,(R Z7238 u28 28),Z2262,Z2262⟩,Z3825⟩,⟨⟨Z551,(R (R Z5486 u27 27) u91 91),Z551,Z551⟩,⟨Z1328,Z6300,Z1328,Z1328⟩,⟨(R u99 Z2659 99),(R Z7792 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z4778⟩,⟨⟨(R u7 Z723 7),(R Z5635 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1677 1),(R Z6526 u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 Z2950 121),(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5269,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),Z5855,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2089 57),Z6900,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3412⟩,⟨⟨(R Z436 u77 77),Z5415,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u71 Z1174 71),Z6114,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2347 u77 77),(R Z7434 u28 28),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z4307⟩,⟨⟨Z581,Z5513,Z581,Z581⟩,⟨Z1447,Z6352,Z1447,Z1447⟩,Z2735,(R (R Z4803 u27 27) u91 91)⟩,⟨⟨Z783,(R Z5664 u100 100),Z783,Z783⟩,⟨Z1726,Z6586,Z1726,Z1726⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4964 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5019,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R (R Z5702 u100 100) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1832,(R Z6702 u116 116),Z1832,Z1832⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5315 u27 27) u91 91) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1070 u69 69),Z5984,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2177,(R Z7043 u28 28),Z2177,Z2177⟩,Z3501⟩,⟨⟨Z480,(R (R (R Z5443 u27 27) u91 91) u100 100),Z480,Z480⟩,⟨Z1222,(R Z6194 u28 28),Z1222,Z1222⟩,⟨(R u121 Z2535 121),(R Z7591 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4531⟩,⟨⟨Z620,Z5575,Z620,Z620⟩,⟨(R Z1600 u91 91),Z6418,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u63 Z2839 63),(R (R Z4842 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5209 u27 27) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),Z5766,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6762 u116 116),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z336 7),(R Z5353 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,Z6026,Z1108,Z1108⟩,⟨(R u107 (R u99 Z2235 99) 107),(R Z7133 u28 28),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,Z3633⟩,⟨⟨(R (R Z516 u27 27) u43 43),(R (R Z5465 u27 27) u91 91),(R (R Z516 u27 27) u43 43),(R (R Z516 u27 27) u43 43)⟩,⟨(R u121 Z1271 121),(R Z6248 u77 77),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2610 u116 116),(R Z7703 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4738⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R Z5613 u117 117),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨Z1642,(R Z6488 u116 116),Z1642,Z1642⟩,(R u104 Z2914 104),Z4881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5241,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5828 u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u104 Z1963 104),Z6886,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3355⟩,⟨⟨(R u1 Z389 1),(R Z5393 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z6060,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2284,(R Z7292 u116 116),Z2284,Z2284⟩,(R (R Z4063 u27 27) u91 91)⟩,⟨⟨Z559,(R (R (R Z5491 u27 27) u91 91) u112 112),Z559,Z559⟩,⟨(R Z1339 u94 94),(R Z6312 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2669,(R (R Z4784 u27 27) u91 91)⟩,⟨⟨(R u71 Z740 71),Z5640,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z6538 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2954 121),(R (R Z4937 u27 27) u91 91)⟩⟩,⟨⟨⟨Z267,(R Z5285 u112 112),Z267,Z267⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5863 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2119 121),(R Z6920 u77 77),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3424⟩,⟨⟨Z452,(R (R Z5421 u27 27) u91 91),Z452,Z452⟩,⟨Z1196,(R Z6132 u28 28),Z1196,Z1196⟩,⟨(R u63 Z2409 63),(R Z7449 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,(R (R (R Z4321 u27 27) u91 91) u100 100)⟩,⟨⟨Z586,Z5519,Z586,Z586⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6360,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z4808 u27 27) u91 91)⟩,⟨⟨Z795,(R Z5669 u100 100),Z795,Z795⟩,⟨Z1734,(R Z6596 u116 116),Z1734,Z1734⟩,(R u63 (R u57 Z3029 57) 63),Z4977⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5034,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z5715,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z6712 u116 116),Z1871,Z1871⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z306 7),(R (R Z5321 u27 27) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5992 u28 28),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z2187 u110 110),(R Z7059 u77 77),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3517⟩,⟨⟨Z484,(R (R (R Z5448 u27 27) u91 91) u100 100),Z484,Z484⟩,⟨(R u84 Z1226 84),Z6212,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2548 121),(R Z7596 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4583⟩,⟨⟨Z652,(R Z5587 u100 100),Z652,Z652⟩,⟨(R (R Z1604 u91 91) u127 127),Z6436,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R (R Z2874 u103 103) u117 117),Z4849⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5215 u27 27) u91 91) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R Z5771 u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6791 u116 116),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3318⟩,⟨⟨(R u7 Z342 7),(R Z5361 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1123 u94 94),Z6034,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2254,(R Z7192 u28 28),Z2254,Z2254⟩,Z3668⟩,⟨⟨(R u107 Z523 107),(R (R (R Z5469 u27 27) u91 91) u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1288,(R Z6260 u77 77),Z1288,Z1288⟩,⟨Z2620,(R Z7740 u28 28),Z2620,Z2620⟩,(R Z4747 u117 117)⟩,⟨⟨(R u7 Z707 7),Z5626,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,Z6500,Z1652,Z1652⟩,(R u57 Z2939 57),(R Z4887 u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5247 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5838 u112 112),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u7 Z1992 7),Z6890,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3375⟩,⟨⟨(R u1 Z398 1),(R (R Z5399 u112 112) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z6080,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2313,(R (R Z7322 u28 28) u77 77),Z2313,Z2313⟩,Z4221⟩,⟨⟨Z573,(R (R Z5496 u27 27) u91 91),Z573,Z573⟩,⟨Z1433,Z6328,Z1433,Z1433⟩,Z2677,(R Z4792 u112 112)⟩,⟨⟨(R Z754 u77 77),(R Z5647 u117 117),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6558 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u121 Z2959 121),(R (R Z4952 u27 27) u91 91)⟩⟩,⟨⟨⟨Z287,Z5290,Z287,Z287⟩,⟨(R (R u84 Z1022 84) u116 116),Z5956,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 Z2126 121),(R Z6931 u77 77),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3441⟩,⟨⟨Z461,(R (R Z5426 u27 27) u91 91),Z461,Z461⟩,⟨(R Z1203 u20 20),Z6154,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2423 u43 43),(R Z7488 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,(R (R Z4363 u27 27) u91 91)⟩,⟨⟨Z590,(R (R Z5528 u100 100) u117 117),Z590,Z590⟩,⟨Z1484,Z6380,Z1484,Z1484⟩,(R u126 Z2813 126),Z4824⟩,⟨⟨(R Z806 u112 112),(R Z5685 u100 100),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1746,Z6618,Z1746,Z1746⟩,Z3071,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5040 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R Z5736 u112 112),Z859,Z859⟩,⟨Z1879,Z6720,Z1879,Z1879⟩,(R u63 Z3229 63)⟩,⟨⟨(R u7 Z316 7),(R (R Z5325 u27 27) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,Z6006,Z1082,Z1082⟩,⟨(R u107 Z2221 107),Z7078,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3524⟩,⟨⟨Z488,(R (R (R Z5452 u27 27) u91 91) u100 100),Z488,Z488⟩,⟨Z1235,Z6224,Z1235,Z1235⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7648 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4667 u112 112)⟩,⟨⟨Z663,(R Z5593 u100 100),Z663,Z663⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6448,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2878,Z4860⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5220 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),Z5780,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6818,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3322⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5371,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1128 u94 94),Z6042,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2258,Z7204,Z2258,Z2258⟩,Z3799⟩,⟨⟨Z546,(R (R Z5482 u27 27) u91 91),Z546,Z546⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6284 u77 77),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u99 Z2655 99),(R Z7755 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z4771⟩,⟨⟨(R u7 Z716 7),Z5630,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1656 u94 94),Z6518,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u57 Z2946 57),Z4892⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5255 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1001 84),(R (R Z5848 u112 112) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112),Z6895,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u112 112)⟩,Z3384⟩,⟨⟨(R u65 Z421 65),Z5409,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R Z6094 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z7354 u28 28) u77 77),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4271⟩,⟨⟨Z577,(R (R Z5501 u27 27) u91 91),Z577,Z577⟩,⟨(R u84 Z1437 84),Z6340,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R Z2688 u20 20),(R (R Z4799 u27 27) u91 91)⟩,⟨⟨Z774,(R (R Z5656 u100 100) u112 112),Z774,Z774⟩,⟨Z1718,(R Z6566 u28 28),Z1718,Z1718⟩,(R u121 Z2963 121),(R (R Z4958 u27 27) u91 91)⟩⟩,⟨⟨⟨Z291,(R Z5299 u117 117),Z291,Z291⟩,⟨Z1038,(R Z5968 u77 77),Z1038,Z1038⟩,⟨Z2151,(R Z6961 u28 28),Z2151,Z2151⟩,Z3447⟩,⟨⟨Z469,(R (R (R Z5431 u27 27) u91 91) u100 100),Z469,Z469⟩,⟨(R Z1207 u20 20),(R Z6164 u116 116),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z7520 u116 116),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4411⟩,⟨⟨Z594,Z5540,Z594,Z594⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z6394 u116 116),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,(R Z2821 u117 117),Z4830⟩,⟨⟨(R Z810 u112 112),(R (R Z5691 u100 100) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1758,Z6628,Z1758,Z1758⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z4989⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28658 ok28658)
