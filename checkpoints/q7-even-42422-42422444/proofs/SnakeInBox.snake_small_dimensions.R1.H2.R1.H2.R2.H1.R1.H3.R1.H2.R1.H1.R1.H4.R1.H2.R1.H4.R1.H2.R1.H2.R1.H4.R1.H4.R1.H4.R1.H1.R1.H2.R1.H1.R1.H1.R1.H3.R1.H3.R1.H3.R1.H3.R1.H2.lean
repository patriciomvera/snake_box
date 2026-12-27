import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s37934 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 8560226106682844512324) (lf 90117)) (node (lf 1351717) (lf 8043744272225569259548) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 1080987063388209224) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930564976683) (lf 8191020976244990836744) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112160656171140) (lf 1080962874132037643) (lf 112160656171140) (lf 112160656171140)) (node (lf 7449468967) (lf 8486457135990288580660) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1035951067651424352) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 6124985642184786214924) (lf 811091) (lf 811091))) (node (node (lf 10256632912558071889926) (lf 8043483061248158040088) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638576050203) (lf 8265096208204882935862) (lf 34638576050203) (lf 34638576050203)) (node (lf 103972048137830297584074776) (lf 1130494776001740822) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3227913) (lf 5903633724897170210836) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 963853891194765336) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758931139) (lf 954868679756546112) (lf 13758931139) (lf 13758931139)) (node (lf 123709890961617) (lf 138004682096682) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277113) (lf 7674566195271317061658) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597603) (lf 3252619) (lf 8191327260602071187536) (lf 1597603)) (node (lf 10847144912193109417990) (lf 819754093060210740) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707800064226900869260) (lf 981896877006602316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177933) (lf 7231844327605877866504) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436088337) (lf 7114014727) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 8855446060660679245876) (lf 12148170915) (lf 12148170915)) (node (lf 972894631594852500) (lf 1130480481410842632) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958517) (lf 7305586270103599759372) (lf 958517) (lf 958517))) (node (node (lf 18143619768341) (lf 810731503863889944) (lf 18143619768341) (lf 18143619768341)) (node (lf 499741) (lf 1008906379203444790) (lf 499741) (lf 499741)) (node (lf 1558297154224209946) (lf 1130500273828397082) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 7010483405318030360596) (lf 3227925) (lf 3227925))) (node (node (lf 990878240020267148) (lf 810733699665920028) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023044291) (lf 954868681233039424) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638225061) (lf 1071961172771455038) (lf 15638225061) (lf 15638225061)) (node (lf 3162439) (lf 8560262115688654241824) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3359103) (lf 10000375941) (lf 10000375941)) (node (lf 15637815433) (lf 1035926877187293236) (lf 15637815433) (lf 15637815433)) (node (lf 53331750412361) (lf 981901275053113428) (lf 53331750412361) (lf 53331750412361)) (node (lf 16108085478) (lf 7453232278088559411208) (lf 16108085478) (lf 16108085478))) (node (node (lf 46732801122323) (lf 131948912115723) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228309015) (lf 100062672142390) (lf 4228309015) (lf 4228309015)) (node (lf 122609976631495) (lf 1130531058946473992) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147497) (lf 7305631306099873546252) (lf 8121147497) (lf 8121147497))) (node (node (lf 5972893705) (lf 83570937249816) (lf 5972893705) (lf 5972893705)) (node (lf 35738356162593) (lf 105560230330426) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305037) (lf 1130512368859136032) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 7674755343157132083220) (lf 3522845) (lf 3522845))) (node (node (lf 53328528777233) (lf 819740901202378780) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933703852101) (lf 1008911877701107776) (lf 48933703852101) (lf 48933703852101)) (node (lf 108203214782563847118798918) (lf 1130534361910591562) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 8781587019075087368230) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205143286557491204) (lf 819740897712504843) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 2885984269) (lf 963869282075738164) (lf 2885984269) (lf 2885984269)) (node (lf 16107839692) (lf 8855446079352376918102) (lf 16107839692) (lf 16107839692)) (node (lf 13577312604388730732592) (lf 7969885227341442498568) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117108525703317) (lf 123153356161031) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362526745) (lf 981884780365283382) (lf 4362526745) (lf 4362526745)) (node (lf 53332287348809) (lf 1130525561656688652) (lf 53332287348809) (lf 53332287348809)) (node (lf 210014640652350) (lf 7674701295563557027852) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 972865490711117960) (lf 83569997840408) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13624713411) (lf 981902372551442490) (lf 13624713411) (lf 13624713411)) (node (lf 15101321431) (lf 1130511269750145062) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 8781505945485701529622) (lf 3391789) (lf 3391789))) (node (node (lf 106113677893785) (lf 8265006121918684200988) (lf 106113677893785) (lf 106113677893785)) (node (lf 58829979639883) (lf 116555346772040) (lf 58829979639883) (lf 58829979639883)) (node (lf 8781695141208057757862) (lf 7231754255613330292744) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539291) (lf 7305793463174249873470) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 7969930297422576746566) (lf 155659)) (node (lf 12148056227) (lf 981870488727535644) (lf 12148056227) (lf 12148056227)) (node (lf 12249124496039062568972) (lf 126451891093576) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13355938164705535475786) (lf 675614713715015688) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 385035) (lf 100060390408203) (lf 385035) (lf 385035)) (node (lf 7583834161) (lf 8043744285419708792884) (lf 7583834161) (lf 7583834161)) (node (lf 12544308436063486623764) (lf 1080990361923174502) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023651) (lf 7231790286609372577804) (lf 2023651) (lf 2023651))) (node (node (lf 10268893331) (lf 6715425574329711493144) (lf 10268893331) (lf 10268893331)) (node (lf 11584834534455803985946) (lf 954863184614424630) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709622493337) (lf 1130511268676403222) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178765) (lf 7969669061156398088212) (lf 3178765) (lf 3178765))) (node (node (lf 10477894764999764770828) (lf 8486511163792654336024) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13758931077) (lf 1035933474257174592) (lf 13758931077) (lf 13758931077)) (node (lf 1013431976714698912) (lf 1130517867491098672) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440955) (lf 6125057710773940551712) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 8781695128555888640080) (lf 1409359877)) (node (lf 15503646887) (lf 8043600170231632674868) (lf 15503646887) (lf 15503646887)) (node (lf 5436465227) (lf 1035940071595622476) (lf 5436465227) (lf 5436465227)) (node (lf 7584211051) (lf 7969714090555602108424) (lf 7584211051) (lf 7584211051))) (node (node (lf 1812111379) (lf 8053538827) (lf 1812111379) (lf 1812111379)) (node (lf 819754100241744018) (lf 1035926878395613236) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232775721031) (lf 1130488177992351752) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 6051225687487578062860) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797335) (lf 7527091320773662916632) (lf 2214797335) (lf 2214797335)) (node (lf 4362592315) (lf 8855473083357955145782) (lf 4362592315) (lf 4362592315)) (node (lf 122610245001371) (lf 1130514567479771162) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 7969714097152671875092) (lf 3277079) (lf 3277079))) (node (node (lf 1564833) (lf 8264952078723155656732) (lf 1564833) (lf 1564833)) (node (lf 15436792007) (lf 8265105220901695832128) (lf 15436792007) (lf 15436792007)) (node (lf 15906709669) (lf 1130525565414785092) (lf 15906709669) (lf 15906709669)) (node (lf 3293511) (lf 7969786163542802956324) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 127555161342088) (lf 864790089333997620) (lf 127555161342088) (lf 127555161342088)) (node (lf 62127843418185) (lf 1008922872817385556) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 1071931485487185928) (lf 1974385) (lf 1974385))) (node (node (lf 46732801187861) (lf 112158239719435) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 7527136373262611120182) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 1130488178260787212) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056411) (lf 6125057699778824273932) (lf 2056411) (lf 2056411))) (node (node (lf 88520954929289) (lf 7896071238244798824472) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115624206496) (lf 117653516124218) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832738461) (lf 1130525562998865952) (lf 14832738461) (lf 14832738461)) (node (lf 3277089) (lf 8560262109091584475156) (lf 3277089) (lf 3277089))) (node (node (lf 10625612834976674545680) (lf 85766739279900) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 48933166948361) (lf 1080969471202246720) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407277777095) (lf 1130534362313244752) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473749) (lf 936853181466918954) (lf 3473749) (lf 3473749)))) (node (node (node (lf 106507) (lf 85769960259595) (lf 106507) (lf 106507)) (node (lf 11068532865974057386020) (lf 98963160629300) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 6107603027) (lf 1080981565830152278) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856689) (lf 7969930263337716285448) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99516339626117) (lf 126451891093511) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120705077) (lf 1080963973643829302) (lf 8120705077) (lf 8120705077)) (node (lf 48934106505241) (lf 1130488178797658132) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 7674737324360576057356) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 8265060162915189489688) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 119853881704506) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 1130525563401519142) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 7674737329858134196246) (lf 3244337) (lf 3244337))) (node (node (lf 1008911880453062808) (lf 864776898415689756) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 99740291233317385855918090) (lf 1008923970718318664) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1908841) (lf 8559919828922833928200) (lf 1908841) (lf 1908841)) (node (lf 3375457) (lf 7969885257028256448574) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548883) (lf 3441009) (lf 8191327255104513048646) (lf 548883)) (node (lf 1482917) (lf 1008892086491807772) (lf 1482917) (lf 1482917)) (node (lf 114912724082829) (lf 954875278302806092) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 7453160220494521352200) (lf 1941613) (lf 1941613))) (node (node (lf 1140957193) (lf 100062672109579) (lf 1140957193) (lf 1140957193)) (node (lf 16174817457) (lf 8855401024664405458996) (lf 16174817457) (lf 16174817457)) (node (lf 119311307530389) (lf 137998105485324) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056403) (lf 7969660049559096819724) (lf 2056403) (lf 2056403))) (node (node (lf 14429659287) (lf 7527082313574408159256) (lf 14429659287) (lf 14429659287)) (node (lf 4094124085) (lf 8855401025763917086774) (lf 4094124085) (lf 4094124085)) (node (lf 123159866687640) (lf 1130522263792844822) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162383) (lf 7010456383720266088468) (lf 3162383) (lf 3162383))) (node (node (lf 10478020867438799912972) (lf 8855473066865280729112) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 47834058006599) (lf 7896125303430559924288) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181492323) (lf 1130511271360757822) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 7969786161343779700768) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 8781695136252470034526) (lf 2483134469)) (node (lf 11208532105) (lf 8855256909476329340980) (lf 11208532105) (lf 11208532105)) (node (lf 5302214727) (lf 112158239965260) (lf 5302214727) (lf 5302214727)) (node (lf 7584211023) (lf 7305649318299359805448) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 1008911876090232843) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 864791188308705334) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151174) (lf 1130500272620437512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974903) (lf 7305604284502109274124) (lf 974903) (lf 974903))) (node (node (lf 5972893719) (lf 8264961083723387158552) (lf 5972893719) (lf 5972893719)) (node (lf 4228341807) (lf 1080963974181027894) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029609626) (lf 1130531060154433562) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195163) (lf 7969849205141493235732) (lf 3195163) (lf 3195163))) (node (node (lf 1826971) (lf 810733702887145500) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 963875881427320896) (lf 57729259987013) (lf 57729259987013)) (node (lf 127558517031076) (lf 1130525565549002822) (lf 127558517031076) (lf 127558517031076)) (node (lf 3260747) (lf 7969930278730879074340) (lf 3260747) (lf 3260747)))) (node (node (node (lf 319495) (lf 819738698689216523) (lf 319495) (lf 319495)) (node (lf 7181033515) (lf 8043645206227906461748) (lf 7181033515) (lf 7181033515)) (node (lf 62127843385361) (lf 1080980466318524500) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913457) (lf 7969849198544423469064) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86321931657363) (lf 1008923970718318603) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107989974220161190) (lf 8265006136212335362102) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076770979996205891734) (lf 137998104870924) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056413) (lf 7674593209172499939340) (lf 2056413) (lf 2056413))) (node (node (lf 119307817394325) (lf 8855301930079440338968) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953452704) (lf 7114129466) (lf 12953452704) (lf 12953452704)) (node (lf 6510338135) (lf 1130500274499485732) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 693636808805924886) (lf 3162407) (lf 3162407))) (node (node (lf 10625756967207516176400) (lf 1008892084880883740) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 57729796874249) (lf 981896874993221704) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143526567) (lf 1130534363252768862) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424599) (lf 1044946171204288554) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155085) (lf 98960878764039) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 8265060178308352278580) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 1008926171352268890) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587504) (lf 8191327221019652587528) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6641530511650192507012) (lf 131949449314311) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1405189058732671028) (lf 8043699250522946633782) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 53332287332377) (lf 137998641741844) (lf 53332287332377) (lf 53332287332377)) (node (lf 3252619) (lf 8781541968785162420236) (lf 3252619) (lf 3252619))) (node (node (lf 10404369013426299748362) (lf 8265096191712208519192) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 8338874188302428700867) (lf 123153356161082) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315920) (lf 138001460477994) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391797) (lf 7969930271034297679894) (lf 3391797) (lf 3391797))) (node (node (lf 3422904355) (lf 1035913683047874588) (lf 3422904355) (lf 3422904355)) (node (lf 13691871426) (lf 117655797940296) (lf 13691871426) (lf 13691871426)) (node (lf 66528037642313) (lf 5903624711100845686792) (lf 66528037642313) (lf 66528037642313)) (node (lf 3514795) (lf 8560262132181328658494) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 8781650087062056714310) (lf 1335429)) (node (lf 56628540203047) (lf 85769960898588) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 8855401037858544992332) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 8781325793804024987656) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731785) (lf 105557411708939) (lf 2214731785) (lf 2214731785)) (node (lf 3959857203) (lf 8855419039062914973748) (lf 3959857203) (lf 3959857203)) (node (lf 119311307415701) (lf 16845283370) (lf 119311307415701) (lf 119311307415701)) (node (lf 1728691) (lf 5903633720499123699724) (lf 1728691) (lf 1728691))) (node (node (lf 118209782145171) (lf 8264952076524132401176) (lf 118209782145171) (lf 118209782145171)) (node (lf 532541) (lf 981884781439172662) (lf 532541) (lf 532541)) (node (lf 52232909840411) (lf 1130491477735243802) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 7969687075554907602964) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682645) (lf 1080947481506611224) (lf 121506840682645) (lf 121506840682645)) (node (lf 98530627489893313900199942) (lf 918839885153534016) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859779) (lf 972881980969123902) (lf 1859779) (lf 1859779)) (node (lf 3522881) (lf 7969885240535582031904) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (node (lf 15637733513) (lf 918833285130829876) (lf 15637733513) (lf 15637733513)) (node (lf 7449731143) (lf 963886875604074580) (lf 7449731143) (lf 7449731143)) (node (lf 7449927727) (lf 8781388844198808289288) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 105561169854475) (lf 14161207443) (lf 14161207443)) (node (lf 99517749035156) (lf 963870381587251254) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610110881991) (lf 1130514566271811592) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 6125039685380314759180) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972893717) (lf 819738703118647320) (lf 5972893717) (lf 5972893717)) (node (lf 1581121) (lf 963875879145439290) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 137999447048224) (lf 14832853205) (lf 14832853205)) (node (lf 3375389) (lf 7453376399873705295892) (lf 3375389) (lf 3375389))) (node (node (lf 999903581619568790) (lf 7527091322972686172188) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 44535120453641) (lf 981890279936835648) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029942616135) (lf 1130517869235929162) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457357) (lf 7305793449980110340134) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133852274697) (lf 83567715745803) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288686629) (lf 8855301945472603127860) (lf 3288686629) (lf 3288686629)) (node (lf 101553901350691461298454544) (lf 8855419057754612645974) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992464) (lf 7674728314962298044424) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117108525670547) (lf 1035947767908483083) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 864791192066850870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 891789699885613068) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986864191) (lf 936825693676060684) (lf 7986864191) (lf 7986864191))) (node (node (lf 7969714099905612644488) (lf 963853888912949272) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5033746499) (lf 1008918473160097850) (lf 5033746499) (lf 5033746499)) (node (lf 6376054863) (lf 1130534359360454692) (lf 6376054863) (lf 6376054863)) (node (lf 3326247) (lf 738672805079711766) (lf 3326247) (lf 3326247))) (node (node (lf 15100813469) (lf 85769960505372) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 112158239719496) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 5682227753418909384712) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 8191246178216592326704) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10470137988) (lf 981883680853491723) (lf 10470137988) (lf 10470137988)) (node (lf 3154468903) (lf 918833288083767348) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 1080983764853407834) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 5534689831825006821388) (lf 958563) (lf 958563))) (node (node (lf 7822230220957683957892) (lf 7084252369413516525592) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638710399003) (lf 8855355989767643299894) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769417) (lf 1130534358286712852) (lf 66526963769417) (lf 66526963769417)) (node (lf 3482023) (lf 8191327223218675843084) (lf 3482023) (lf 3482023))) (node (node (lf 14698111123) (lf 8043744270026546003992) (lf 14698111123) (lf 14698111123)) (node (lf 46734143692805) (lf 131948912394298) (lf 46734143692805) (lf 46734143692805)) (node (lf 123710025212121) (lf 138003205521450) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522869) (lf 6493974574551758274586) (lf 3522869) (lf 3522869))) (node (node (lf 15235063971) (lf 918820093944234012) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 1080983764853276744) (lf 1679437) (lf 1679437)) (node (lf 1908967) (lf 7305577260705321746440) (lf 1908967) (lf 1908967)) (node (lf 3457383) (lf 7969885260326791331908) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 8191327254005001420868) (lf 155653)) (node (lf 3557072931) (lf 8265105201110486532124) (lf 3557072931) (lf 3557072931)) (node (lf 44535388872717) (lf 123153356161096) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076801099) (lf 8559955857719852957704) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 139275) (lf 98964099989515) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 954862084163272756) (lf 7449600047) (lf 7449600047)) (node (lf 8043744303020015894674) (lf 1080987063388291168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 666609713483513868) (lf 679987) (lf 679987))) (node (node (lf 10256777027746147745798) (lf 8264843990133075312664) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 32439015923739) (lf 8486457137089800208438) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709622509781) (lf 137998775959574) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260681) (lf 7305586274501646270484) (lf 3260681) (lf 3260681))) (node (node (lf 15944730714125) (lf 8265123213309972791320) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295802051) (lf 963875879145504832) (lf 14295802051) (lf 14295802051)) (node (lf 123709622460577) (lf 1130507971886301232) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309881) (lf 7969714100451206758426) (lf 3309881) (lf 3309881)))) (node (node (node (lf 106663500726404) (lf 3375481) (lf 8560262142076933308496) (lf 106663500726404)) (node (lf 88859811120685952352403462) (lf 7527091336166825705524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132620) (lf 1008918473831350348) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941709) (lf 7305631303900850290696) (lf 1941709) (lf 1941709))) (node (node (lf 5436219409) (lf 7114014731) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 1008905280631341108) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 666607519493423112) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 7453160222693544607756) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 819738698957897752) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 8855446061760190873654) (lf 1564735) (lf 1564735)) (node (lf 1558295504352788506) (lf 1130507970409906202) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 7231844334202947633172) (lf 3162391) (lf 3162391))) (node (node (lf 990879889489035404) (lf 7527082315773431414812) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14362927298) (lf 8855392024062220468288) (lf 14362927298) (lf 14362927298)) (node (lf 15906660517) (lf 1130534361105285182) (lf 15906660517) (lf 15906660517)) (node (lf 3211591) (lf 7305658340891777351716) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 96768164659336) (lf 98963160514612) (lf 96768164659336) (lf 96768164659336)) (node (lf 62127843434569) (lf 8486511196778003169364) (lf 62127843434569) (lf 62127843434569)) (node (lf 1966319) (lf 7674593206973476683784) (lf 1966319) (lf 1966319))) (node (node (lf 29139004497941) (lf 1035940071326973963) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691307031) (lf 1080963973643714614) (lf 3691307031) (lf 3691307031)) (node (lf 118211661586583) (lf 1130534357481406472) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147481) (lf 7453205258689818394636) (lf 8121147481) (lf 8121147481))) (node (node (lf 88520954929301) (lf 864774696171208728) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362477601) (lf 1080969471201902650) (lf 4362477601) (lf 4362477601)) (node (lf 15101304989) (lf 1130514567882424352) (lf 15101304989) (lf 15101304989)) (node (lf 3178785) (lf 7969903248337021779988) (lf 3178785) (lf 3178785))) (node (node (lf 53330676293661) (lf 8855256896282189807644) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 1035933474525855808) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798886) (lf 1130525566220091472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 8191327237512327004198) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205143287027277830) (lf 85765799510027) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7315218469) (lf 981883680853655604) (lf 7315218469) (lf 7315218469)) (node (lf 16107962577) (lf 1008923972329013334) (lf 16107962577) (lf 16107962577)) (node (lf 132507192074449) (lf 8191246156226359771144) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 99516071190661) (lf 123153356161035) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120705079) (lf 1008906378532159542) (lf 8120705079) (lf 8120705079)) (node (lf 66526963769431) (lf 1130531059214909452) (lf 66526963769431) (lf 66526963769431)) (node (lf 210014640521278) (lf 8781505939988143390732) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1269787) (lf 1080947480969412632) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1008923970718318650) (lf 14161584323) (lf 14161584323)) (node (lf 14967070935) (lf 1130512369261789222) (lf 14967070935) (lf 14967070935)) (node (lf 3457325) (lf 7305793441184017317910) (lf 3457325) (lf 3457325))) (node (node (lf 123705863938201) (lf 8486367050803601473564) (lf 123705863938201) (lf 123705863938201)) (node (lf 58829979607107) (lf 1080980466318344264) (lf 58829979607107) (lf 58829979607107)) (node (lf 9076843046387410583718) (lf 7305541231908302716936) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277151) (lf 7674728344649111994430) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286731) (lf 3342703) (lf 8191291226307494019142) (lf 286731)) (node (lf 1351843) (lf 8486511165991677591580) (lf 1351843) (lf 1351843)) (node (lf 12249124497688531337228) (lf 131948912394312) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13355938164705535475754) (lf 7010438362724686807048) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 647179) (lf 954863182198259723) (lf 647179) (lf 647179)) (node (lf 7583703057) (lf 8265105214304626065460) (lf 7583703057) (lf 7583703057)) (node (lf 12544308434414017740820) (lf 126451891126374) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023635) (lf 7305577262904345001996) (lf 2023635) (lf 2023635))) (node (node (lf 100615582834835) (lf 810731499703140376) (lf 100615582834835) (lf 100615582834835)) (node (lf 11584825526706189451290) (lf 8265105215404137693238) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123159866687700) (lf 1130512368188047382) (lf 123159866687700) (lf 123159866687700)) (node (lf 3195149) (lf 8191029990041315360788) (lf 3195149) (lf 3195149))) (node (node (lf 10478020867438799962132) (lf 1008889886529028120) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14295801989) (lf 105560230395968) (lf 14295801989) (lf 14295801989)) (node (lf 1013431976446263456) (lf 1130525564072607792) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473723) (lf 747685501892608032) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 8560289168072744091736) (lf 2483101701)) (node (lf 127005875298467) (lf 8264961099116549947444) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 8855473095452583051340) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929871) (lf 8560009900915381501960) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812127763) (lf 105557948628999) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 1080962874132480052) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 1130491476527284232) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 6125012663782550487052) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233367) (lf 7822239225953552613400) (lf 48930482233367) (lf 48930482233367)) (node (lf 4362592311) (lf 1035927977907241014) (lf 4362592311) (lf 4362592311)) (node (lf 120410684874907) (lf 1130517866014703642) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 891794094777778196) (lf 3293463) (lf 3293463))) (node (node (lf 1826977) (lf 8486313007608072929308) (lf 1826977) (lf 1826977)) (node (lf 126458200121538) (lf 8486466149786613104704) (lf 126458200121538) (lf 126458200121538)) (node (lf 15637979301) (lf 1130534361507938372) (lf 15637979301) (lf 15637979301)) (node (lf 3342663) (lf 7674701308757696561188) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 127555161325704) (lf 7527136372163099492404) (lf 127555161325704) (lf 127555161325704)) (node (lf 62128917192781) (lf 1035944469642133588) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 7231979435594699227144) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46732801122309) (lf 1035944469373550603) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802505322663) (lf 7822284278442500816950) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 1130491476795719692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 892989) (lf 738667307521572876) (lf 892989) (lf 892989))) (node (node (lf 119307817394327) (lf 8265006119719660945432) (lf 119307817394327) (lf 119307817394327)) (node (lf 12953567408) (lf 119852807815226) (lf 12953567408) (lf 12953567408)) (node (lf 1826911) (lf 1130531060557086752) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 8781623037976501747732) (lf 3195173) (lf 3195173))) (node (node (lf 10625756950164750401552) (lf 918820090991296540) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 57729259970569) (lf 105561170198592) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407277777063) (lf 1130525566756962392) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 1071961172301299754) (lf 3490133) (lf 3490133)))) (node (node (node (lf 221195) (lf 819754091852234763) (lf 221195) (lf 221195)) (node (lf 11068532865974057385996) (lf 1080962874132201524) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 5704933395) (lf 117655798104150) (lf 5704933395) (lf 5704933395)) (node (lf 132507057660081) (lf 8191291192222633558024) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117108525670533) (lf 126451891093515) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120606745) (lf 100063611781174) (lf 8120606745) (lf 8120606745)) (node (lf 66526426882073) (lf 1130491477332590612) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 7969885229540465754124) (lf 3195139) (lf 3195139))) (node (node (lf 10404224881745549475850) (lf 8855355973274968883224) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 15235342531) (lf 1080983764853276730) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 1130531060959739942) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260721) (lf 7969885235038023893014) (lf 3260721) (lf 3260721))) (node (node (lf 2617548835) (lf 963856087936204828) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 1035945568885194824) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642343) (lf 8781280757807751200776) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408225) (lf 7969930293024530235454) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 8560262136579375169606) (lf 548899)) (node (lf 1351813) (lf 8855473069064303984668) (lf 1351813) (lf 1351813)) (node (lf 112713566560397) (lf 8855392030659290234956) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194667) (lf 7674521149379438624776) (lf 7584194667) (lf 7584194667))) (node (node (lf 2214731789) (lf 1080963973643681803) (lf 2214731789) (lf 2214731789)) (node (lf 16107700401) (lf 963869284357554228) (lf 16107700401) (lf 16107700401)) (node (lf 117112149942421) (lf 137998776573974) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056371) (lf 8191020978444014092300) (lf 2056371) (lf 2056371))) (node (node (lf 118209782161559) (lf 7822230218754297856024) (lf 118209782161559) (lf 118209782161559)) (node (lf 499771) (lf 963870383869182006) (lf 499771) (lf 499771)) (node (lf 123159866671256) (lf 1130525562327777302) (lf 123159866671256) (lf 123159866671256)) (node (lf 3211535) (lf 7231817312605183361044) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397517) (lf 1035911485232824344) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687899719) (lf 8486421113790339317824) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913024067) (lf 1130512370872401982) (lf 6913024067) (lf 6913024067)) (node (lf 3277119) (lf 7674701306558673305632) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 15637733541) (lf 819754096281436212) (lf 15637733541) (lf 15637733541)) (node (lf 6375989323) (lf 1080976068808933452) (lf 6375989323) (lf 6375989323)) (node (lf 7449960551) (lf 7453223270889304653832) (lf 7449960551) (lf 7449960551))) (node (node (lf 12013707411) (lf 1035933474257109003) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 100060390441014) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 1130507969201946632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 7674539165976971395084) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619751945) (lf 8486322012608304431128) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732417495893935570990) (lf 105557948629050) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 9224362949183415074970) (lf 1130534358689366042) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244315) (lf 8560145015501272629268) (lf 3244315) (lf 3244315))) (node (node (lf 1564823) (lf 819740897981153308) (lf 1564823) (lf 1564823)) (node (lf 40136939708425) (lf 8265123235300205346880) (lf 40136939708425) (lf 40136939708425)) (node (lf 129757540286628) (lf 1130531063107223622) (lf 129757540286628) (lf 129757540286628)) (node (lf 3375437) (lf 8781623046772594769956) (lf 3375437) (lf 3375437)))) (node (node (node (lf 581639) (lf 864774695634010119) (lf 581639) (lf 581639)) (node (lf 7181131819) (lf 8265006135112823734324) (lf 7181131819) (lf 7181131819)) (node (lf 62128917192721) (lf 116556286476372) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856716849) (lf 8781505937789120135176) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 99516071190675) (lf 1035945568885194763) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161174) (lf 8486367065097252634678) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061472918) (lf 792710508083281932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1941725) (lf 882782497342308364) (lf 1941725) (lf 1941725))) (node (node (lf 119307280490633) (lf 864774699392434200) (lf 119307280490633) (lf 119307280490633)) (node (lf 1597507) (lf 131948912115770) (lf 1597507) (lf 1597507)) (node (lf 6510338127) (lf 1130507971080994852) (lf 6510338127) (lf 6510338127)) (node (lf 3227943) (lf 7010483406417541988374) (lf 3227943) (lf 3227943))) (node (node (lf 87046201075363972785569808) (lf 1035913683047759900) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 57730333745161) (lf 1035940071326974024) (lf 57730333745161) (lf 57730333745161)) (node (lf 127008828350631) (lf 1130534363923857512) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490135) (lf 999917870841004074) (lf 3490135) (lf 3490135)))) (node (node (node (lf 5167620109) (lf 98960878764043) (lf 5167620109) (lf 5167620109)) (node (lf 3288719399) (lf 8486421107193269551156) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 1035947768177016922) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919390896) (lf 8560262102494514708488) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7822122132367603810436) (lf 131949449314315) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405189058732671000) (lf 8265060179407863906358) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 66526426865737) (lf 1130500273425743892) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293443) (lf 7674755338759085572108) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 954846691000483864) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 126450951569466) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315872) (lf 138001997414442) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424565) (lf 8560262110191096102934) (lf 3424565) (lf 3424565))) (node (node (lf 6644129827) (lf 1080949679992668188) (lf 6644129827) (lf 6644129827)) (node (lf 14631403723) (lf 1008926169741606984) (lf 14631403723) (lf 14631403723)) (node (lf 1621357445551800392) (lf 6124985639985762959368) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3539297) (lf 8781623061066245931070) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 7969930299621600002122) (lf 1597573)) (node (lf 10846928735012479320070) (lf 1080949680529866780) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323533) (lf 963882478497087564) (lf 130306155323533) (lf 130306155323533)) (node (lf 925805) (lf 5903651732698609958920) (lf 925805) (lf 925805))) (node (node (lf 3288473609) (lf 112155286781963) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 981883682867068980) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 138000521404464) (lf 121510330671253) (lf 121510330671253)) (node (lf 1126035161941164210) (lf 6051207673089068548108) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14429905047) (lf 8486313005409049673752) (lf 14429905047) (lf 14429905047)) (node (lf 4362575901) (lf 8855419040162426601526) (lf 4362575901) (lf 4362575901)) (node (lf 50033349713947) (lf 1130493676758532122) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 8191048004439824875540) (lf 3326223) (lf 3326223))) (node (node (lf 720662262378037388) (lf 6715425576528734748700) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217785703672605851654) (lf 7896161332227578953792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 1130522266477199422) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 8560181050895361425440) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (node (lf 11879620745) (lf 954862082686664756) (lf 11879620745) (lf 11879620745)) (node (lf 7449862223) (lf 8855401042256591503444) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 747672307753074696) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 126450682888203) (lf 12013756563) (lf 12013756563)) (node (lf 12148048020) (lf 981884780365168694) (lf 12148048020) (lf 12148048020)) (node (lf 122610110881943) (lf 1130517864806744072) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 6493974566855176880140) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214797321) (lf 864774695634288664) (lf 2214797321) (lf 2214797321)) (node (lf 4362592317) (lf 981890277923356730) (lf 4362592317) (lf 4362592317)) (node (lf 14832853197) (lf 1130500274231050272) (lf 14832853197) (lf 14832853197)) (node (lf 3391773) (lf 7969885233938512265236) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 7822239228152575868956) (lf 1318945) (lf 1318945)) (node (lf 57730333745223) (lf 8486511185782886891584) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616103) (lf 1130522267282505802) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490125) (lf 7674728331454972461094) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9739988966106397196292) (lf 1035911484024225803) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4094042155) (lf 864790092555223092) (lf 4094042155) (lf 4094042155)) (node (lf 132506252353741) (lf 981902374564741206) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 7969876220142187741192) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117110136283283) (lf 119854821228555) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362526773) (lf 918834384642572342) (lf 4362526773) (lf 4362526773)) (node (lf 48934106603593) (lf 1130512367516958732) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986733119) (lf 972854491231895564) (lf 7986733119) (lf 7986733119))) (node (node (lf 972865490711134356) (lf 981868287690866712) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 5570650179) (lf 112158239719482) (lf 5570650179) (lf 5570650179)) (node (lf 12913153249393756520526) (lf 137999849701414) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3195179) (lf 7453223278585886048278) (lf 3195179) (lf 3195179))) (node (node (lf 12953329817) (lf 864776895194464284) (lf 12953329817) (lf 12953329817)) (node (lf 50033081294923) (lf 963886874261880904) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805189808295) (lf 5903588682303826657288) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440987) (lf 8781541988576371720240) (lf 3440987) (lf 3440987)))) (node (node (node (lf 112160656171140) (lf 1035926877187244043) (lf 112160656171140) (lf 112160656171140)) (node (lf 4228243499) (lf 7896161325630509187124) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 119854821359706) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 5682263784414951669772) (lf 974947) (lf 974947))) (node (node (lf 7822230220957885309060) (lf 702645109585575960) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33539064422427) (lf 918834387595395126) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287234073) (lf 1130488178931875862) (lf 53332287234073) (lf 53332287234073)) (node (lf 3514795) (lf 8560262104693537964044) (lf 3514795) (lf 3514795))) (node (node (lf 119857237680274) (lf 8265105198911463276568) (lf 119857237680274) (lf 119857237680274)) (node (lf 11953832472922519257092) (lf 8053932090) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123710025212113) (lf 138003608223786) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178809) (lf 7010483408616565243930) (lf 3178809) (lf 3178809))) (node (node (lf 12013854883) (lf 8265096193911231774748) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 119854821228616) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145191) (lf 7453151213295266594824) (lf 16175145191) (lf 16175145191)) (node (lf 3309929) (lf 8560181070686570725444) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 8560262135479863541828) (lf 286725)) (node (lf 3557072901) (lf 963856090218020892) (lf 3557072901) (lf 3557072901)) (node (lf 12249124497688531386436) (lf 126450951569480) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 61030076604459) (lf 5682272789415183171592) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385041) (lf 100059450884107) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 8855392017465150701620) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 123153356243040) (lf 1744981) (lf 1744981)) (node (lf 13651122103079349665842) (lf 6493920523659648335884) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10256777044238889312262) (lf 8855139800492854706200) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11584834534455804051498) (lf 954863183674900534) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 119311441764505) (lf 1130500273559961622) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293449) (lf 7453160227091591118868) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 8855419023669752184856) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295867589) (lf 981890277923422272) (lf 14295867589) (lf 14295867589)) (node (lf 1013431976714764496) (lf 1130512369932877872) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359035) (lf 7969876230037792391194) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3408249) (lf 8781623070961850581072) (lf 1089541)) (node (lf 12282290339) (lf 7822239241346715402292) (lf 12282290339) (lf 12282290339)) (node (lf 8707854107422429315212) (lf 8855446073854818779212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 7453205256490795139080) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 131948912001035) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1035926877456089140) (lf 12282388643) (lf 12282388643)) (node (lf 990910679573102740) (lf 1130484879457419272) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 991351) (lf 7674521151578461880332) (lf 991351) (lf 991351))) (node (node (lf 1677910037) (lf 7084369463003828371480) (lf 1677910037) (lf 1677910037)) (node (lf 35738356244535) (lf 1008906380142968886) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765570287405265141786) (lf 1130511268944838682) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 7305631310497920057364) (lf 3211543) (lf 3211543))) (node (node (lf 1319067) (lf 7822230220953321111580) (lf 1319067) (lf 1319067)) (node (lf 15436669122) (lf 954868682172563520) (lf 15436669122) (lf 15436669122)) (node (lf 15235326117) (lf 1130512371275055172) (lf 15235326117) (lf 15235326117)) (node (lf 3227975) (lf 7674593222366639472676) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 127555161342116) (lf 1080962874132086836) (lf 127555161342116) (lf 127555161342116)) (node (lf 62128917192783) (lf 1008922871877861460) (lf 62128917192783) (lf 62128917192783)) (node (lf 16108085478) (lf 8781397851398063046664) (lf 16108085478) (lf 16108085478))) (node (node (lf 46731190542357) (lf 112157300195339) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 100063611666486) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 1130484879725854732) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121032793) (lf 7674566187574735667212) (lf 8121032793) (lf 8121032793))) (node (node (lf 84122774184073) (lf 7527136356769936703512) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806208975238779502624) (lf 105561169854522) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 14832804045) (lf 1130517866417356832) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 8560199058696801173524) (lf 3211553) (lf 3211553))) (node (node (lf 53330676293657) (lf 819740902141902876) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 8855473088855513284672) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118569510) (lf 1130531063778312272) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391829) (lf 8560262118987189125158) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10268778629) (lf 1035913683047514123) (lf 10268778629) (lf 10268778629)) (node (lf 3288637453) (lf 1008905279020531764) (lf 3288637453) (lf 3288637453)) (node (lf 1728595) (lf 8855473100950141190230) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 8560181037701221892104) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108257235077) (lf 126450951569419) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120623129) (lf 1035927976699035702) (lf 8120623129) (lf 8120623129)) (node (lf 53332287348761) (lf 1130534357749841932) (lf 53332287348761) (lf 53332287348761)) (node (lf 210014103650366) (lf 7674728317161321299980) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 32437539397651) (lf 83570937364504) (lf 32437539397651) (lf 32437539397651)) (node (lf 15235326147) (lf 117655797940282) (lf 15235326147) (lf 15235326147)) (node (lf 123160269373654) (lf 1130514568285077542) (lf 123160269373654) (lf 123160269373654)) (node (lf 3506477) (lf 7453367393773962166294) (lf 3506477) (lf 3506477))) (node (node (lf 123708011454621) (lf 864776897476165660) (lf 123708011454621) (lf 123708011454621)) (node (lf 99739700883462732043010058) (lf 116556286296136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266164902) (lf 7453115184498247565320) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 8781532989073698357310) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548875) (lf 3375473) (lf 8560226107782356140102) (lf 548875)) (node (lf 12148056227) (lf 1008892085552283676) (lf 12148056227) (lf 12148056227)) (node (lf 114912724082885) (lf 8053932104) (lf 114912724082885) (lf 114912724082885)) (node (lf 13355938164705535279146) (lf 7231799291609604079624) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 647215) (lf 981884780365135883) (lf 647215) (lf 647215)) (node (lf 62126769446929) (lf 8486466143189543338036) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544308436063486509076) (lf 1080990362460094566) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023603) (lf 7453151215494289850380) (lf 2023603) (lf 2023603))) (node (node (lf 118207768879251) (lf 7084360455804573614104) (lf 118207768879251) (lf 118207768879251)) (node (lf 11584834533905444192282) (lf 8486466144289054965814) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1008925627905638552) (lf 1130514567211335702) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244301) (lf 8559964871516177481748) (lf 3244301) (lf 3244301))) (node (node (lf 10478020867438799962124) (lf 8855446045267516456984) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 954875284410613892) (lf 1080969471201968192) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1013430876934635680) (lf 1130531061630828592) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3506491) (lf 8560036935707285307424) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 8781650096957661364312) (lf 4630585349)) (node (lf 126456052375714) (lf 8486322028001467220020) (lf 126456052375714) (lf 126456052375714)) (node (lf 6376005711) (lf 1035940072535146572) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929839) (lf 738665108498317320) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3422773267) (lf 105557948629003) (lf 3422773267) (lf 3422773267)) (node (lf 3557187605) (lf 98964100431924) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 1130494775062216712) (lf 48934106488855) (lf 48934106488855)) (node (lf 974951) (lf 7010456379322219577356) (lf 974951) (lf 974951))) (node (node (lf 1677910025) (lf 7896026202248525037592) (lf 1677910025) (lf 1677910025)) (node (lf 34638576148527) (lf 1080963973644107830) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675210) (lf 1130522264061280282) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326231) (lf 7969786154746709934100) (lf 3326231) (lf 3326231))) (node (node (lf 1269911) (lf 810733701947621404) (lf 1269911) (lf 1269911)) (node (lf 44535120453701) (lf 963875880487796800) (lf 44535120453701) (lf 44535120453701)) (node (lf 129757943185604) (lf 1130514570432561222) (lf 129757943185604) (lf 129757943185604)) (node (lf 3457353) (lf 8781505953182282924068) (lf 3457353) (lf 3457353)))) (node (node (node (lf 73735) (lf 3539327) (lf 73735) (lf 73735)) (node (lf 3154468899) (lf 7822284277342989189172) (lf 3154468899) (lf 3154468899)) (node (lf 62128917192777) (lf 8855473099850629562452) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946257) (lf 7305766411889671651336) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 83417800140907063963435012) (lf 116555346771979) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968320663) (lf 7896071254737473241142) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 1130493675819008012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 208914994790460) (lf 7969732107153134878732) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 119307280507017) (lf 8486367048604578218008) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953567392) (lf 123151745351738) (lf 12953567392) (lf 12953567392)) (node (lf 53332690034775) (lf 1130534359092019232) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260709) (lf 8560289130689348747284) (lf 3260709) (lf 3260709))) (node (node (lf 10625756967207516209176) (lf 954848888547131420) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 57730333810761) (lf 1080969471739166784) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608413863) (lf 1130534362850115672) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539285) (lf 999907975236206634) (lf 3539285) (lf 3539285)))) (node (node (node (lf 352267) (lf 98959939239947) (lf 352267) (lf 352267)) (node (lf 11068532865973654683660) (lf 98964100153396) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 6107619411) (lf 1080981566367072342) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 8560226073697495678984) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117110136348821) (lf 131948912394251) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705049) (lf 7822338321638029361206) (lf 8120705049) (lf 8120705049)) (node (lf 53332287332425) (lf 1130493676355878932) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 8191246158425383026700) (lf 3219847) (lf 3219847))) (node (node (lf 10404368996933625331722) (lf 918817894920978456) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14161633475) (lf 119854821228602) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 1130534359494672422) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309873) (lf 8560181045397803286550) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 981870486714122268) (lf 2885984291) (lf 2885984291)) (node (lf 120410282221763) (lf 117654858416200) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243913) (lf 5534689829625983565832) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440993) (lf 8781587032269226901566) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 8781623065464292442182) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 1035913684256079900) (lf 12148056197) (lf 12148056197)) (node (lf 121510062301381) (lf 954875279242330188) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742797) (lf 7969669054559328321544) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288473613) (lf 100063611633671) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 8265123228703135580212) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 137999045009434) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859795) (lf 8559955859918876213260) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 7896017195049270280216) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 8265123229802647207990) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 1130531059885998102) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 7305604288900155785236) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 1080947480969691160) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687883331) (lf 918839884214009920) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913024035) (lf 1130514569895690302) (lf 6913024035) (lf 6913024035)) (node (lf 3309887) (lf 7969849211738563002400) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 11879637129) (lf 864790088797077556) (lf 11879637129) (lf 11879637129)) (node (lf 7449731147) (lf 8043744303011894837332) (lf 7449731147) (lf 7449731147)) (node (lf 7449960527) (lf 7674584199774221926408) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161191059) (lf 105560230330379) (lf 14161191059) (lf 14161191059)) (node (lf 12148162724) (lf 918834384642457654) (lf 12148162724) (lf 12148162724)) (node (lf 103367511405016791359471638) (lf 1130511267736879112) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 7969687071156861091852) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214797333) (lf 819738702179123224) (lf 2214797333) (lf 2214797333)) (node (lf 12953575607) (lf 918839882200645690) (lf 12953575607) (lf 12953575607)) (node (lf 9224371956382669815962) (lf 1130493677161185312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277083) (lf 7453367392674450538516) (lf 3277083) (lf 3277083))) (node (node (lf 1826967) (lf 7084369465202851627036) (lf 1826967) (lf 1826967)) (node (lf 48933703852103) (lf 981890278997311552) (lf 48933703852103) (lf 48933703852103)) (node (lf 129757942939812) (lf 1130534361642156102) (lf 129757942939812) (lf 129757942939812)) (node (lf 3391821) (lf 8781695104366632828964) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 864774695634010123) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 8486367063997741006900) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553310987325458780586000) (lf 1080980466855444564) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129722695761) (lf 7305793433487435923464) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108257235091) (lf 117654858416139) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107986125593821334) (lf 864791191127326774) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798001593970114710) (lf 1130500272888872972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16779149532) (lf 891789696731267084) (lf 16779149532) (lf 16779149532))) (node (node (lf 119307817394313) (lf 918817891968155672) (lf 119307817394313) (lf 119307817394313)) (node (lf 4765294659) (lf 8053653562) (lf 4765294659) (lf 4765294659)) (node (lf 6376087639) (lf 1130514568150859812) (lf 6376087639) (lf 6376087639)) (node (lf 3260711) (lf 7969714098252183502870) (lf 3260711) (lf 3260711))) (node (node (lf 10805813401) (lf 85769020981276) (lf 10805813401) (lf 10805813401)) (node (lf 99135754527527676485877828) (lf 112157300195400) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 135805726941383) (lf 5460866824533992112136) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342681) (lf 1044953867785797674) (lf 3342681) (lf 3342681)))) (node (node (node (lf 81000833945388945089052676) (lf 918833285130780683) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 918833287144243252) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 8855473103149164445786) (lf 14295916739) (lf 14295916739)) (node (lf 1085497268139327664) (lf 8781623031379431981064) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 7822230220957885309074) (lf 6641530511643681980440) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405189058732654616) (lf 8486421108292781178934) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 48933972287513) (lf 1130507970007253012) (lf 48933972287513) (lf 48933972287513)) (node (lf 3318163) (lf 7969930265536739541004) (lf 3318163) (lf 3318163))) (node (node (lf 14698127515) (lf 8855392002071987912728) (lf 14698127515) (lf 14698127515)) (node (lf 46734143692867) (lf 1080990361923141690) (lf 46734143692867) (lf 46734143692867)) (node (lf 1585320401457250336) (lf 138002265882666) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473717) (lf 8781623039076013375510) (lf 3473717) (lf 3473717))) (node (node (lf 11208532131) (lf 85769960620060) (lf 11208532131) (lf 11208532131)) (node (lf 119860459299010) (lf 1035947767908483144) (lf 119860459299010) (lf 119860459299010)) (node (lf 1621361843598311496) (lf 6493920521460625080328) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3408231) (lf 7453376426261984362564) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335443) (lf 3473779) (lf 8191327257303536304202) (lf 1335443)) (node (lf 10847144907794593103878) (lf 819754092120686644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854109071898132676) (lf 981896876067078220) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893005) (lf 6125039683181291503624) (lf 893005) (lf 893005))) (node (node (lf 5435957257) (lf 119852807700491) (lf 5435957257) (lf 5435957257)) (node (lf 3959840787) (lf 8486511179185817124916) (lf 3959840787) (lf 3959840787)) (node (lf 990910679573217476) (lf 138001460928574) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 991349) (lf 675616912738271244) (lf 991349) (lf 991349))) (node (node (lf 963870386017198226) (lf 810731502924365848) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 499765) (lf 981884782378696758) (lf 499765) (lf 499765)) (node (lf 1558297154224275530) (lf 1130494776270176282) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 6125039689778361270292) (lf 3178773) (lf 3178773))) (node (node (lf 990879889489084564) (lf 810733698726395932) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821735768226848774) (lf 8265096213702441074752) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007363) (lf 1130525565012131902) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 8781541979780278698016) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (node (lf 15637815461) (lf 981883680853540916) (lf 15637815461) (lf 15637815461)) (node (lf 1712209) (lf 963886876543598676) (lf 1712209) (lf 1712209)) (node (lf 16108085478) (lf 7231871349203642138632) (lf 16108085478) (lf 16108085478))) (node (node (lf 7748434236364146507923) (lf 7114129419) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1008906378532044854) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1130522262853320712) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 7010483400919983849484) (lf 16577650871) (lf 16577650871))) (node (node (lf 48930482233353) (lf 83567716024344) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362592305) (lf 1008911876090232890) (lf 4362592305) (lf 4362592305)) (node (lf 14832853149) (lf 1130507970812559392) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 8191246162823429537812) (lf 3440925) (lf 3440925))) (node (node (lf 35736342732825) (lf 8264961085922410414108) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964745) (lf 1008911876761583680) (lf 48933166964745) (lf 48933166964745)) (node (lf 57731273252903) (lf 1130525565817438282) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 7674737338654227218470) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760533807327459983364) (lf 83569997447179) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288686605) (lf 918833285130944564) (lf 3288686605) (lf 3288686605)) (node (lf 131956429430988) (lf 8486511197877514797142) (lf 131956429430988) (lf 131956429430988)) (node (lf 13577312605488510795824) (lf 8560172030501967134728) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 86321931657349) (lf 1035951066443415563) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421721) (lf 954863182198407222) (lf 3691421721) (lf 3691421721)) (node (lf 66526426882133) (lf 1130514566540247052) (lf 66526426882133) (lf 66526426882133)) (node (lf 7449862207) (lf 1044912086343565324) (lf 7449862207) (lf 7449862207))) (node (node (lf 972861642219094152) (lf 1008889885857742872) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 6644392003) (lf 1008922871206674490) (lf 6644392003) (lf 6644392003)) (node (lf 123710025195735) (lf 1130500274633703462) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244331) (lf 8781388851895389683734) (lf 3244331) (lf 3244331))) (node (node (lf 15100813465) (lf 7527136358968959959068) (lf 15100813465) (lf 15100813465)) (node (lf 50032947060803) (lf 1008922871206674504) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076870068535266394310) (lf 6124949611188743929864) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473755) (lf 8781587024572645507120) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13691363460) (lf 98963160465415) (lf 13691363460) (lf 13691363460)) (node (lf 7449468971) (lf 8043735278220454035508) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 1080983765390327898) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 5903624713299868942348) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 7526974227183351070744) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 7896161326730020814902) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526963769369) (lf 1130491477466808342) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 8781623033578455236620) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 963853890255241240) (lf 1286173) (lf 1286173)) (node (lf 11953868503918561476612) (lf 131949449314362) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123710025179345) (lf 138004279394346) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211577) (lf 7231844337501482516506) (lf 3211577) (lf 3211577))) (node (node (lf 15235080355) (lf 8855392004271011168284) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 1035951066443415624) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974505) (lf 7674512142180183867400) (lf 1974505) (lf 1974505)) (node (lf 3359083) (lf 7969903274725300846660) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3211631) (lf 8781623064364780814404) (lf 548869)) (node (lf 1315079680977813508) (lf 8265123215508996046876) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12249124497688531386380) (lf 1080990361923141704) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 58830516477995) (lf 5903633718300100444168) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 647185) (lf 864791188308672523) (lf 647185) (lf 647185)) (node (lf 7583703087) (lf 954862085102796852) (lf 7583703087) (lf 7583703087)) (node (lf 12544308436063486623812) (lf 1080987063925211232) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056439) (lf 7010429357724455305228) (lf 2056439) (lf 2056439))) (node (node (lf 10256777044238822162438) (lf 702645112806801432) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11584834534455804051482) (lf 8855392018564662329398) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709622509721) (lf 1130507970141470742) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326217) (lf 7674521155976508391444) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477261) (lf 981868289704280088) (lf 33537319477261) (lf 33537319477261)) (node (lf 117111747289221) (lf 1008911876090298432) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976714764448) (lf 1130514568956166192) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391803) (lf 8191327230915257237530) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 3424633) (lf 8560289163674697580624) (lf 872488965)) (node (lf 15503515811) (lf 7896026217641687826484) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898083468) (lf 1008918474770874444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856929895) (lf 7674566185375712411656) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675923) (lf 8053538823) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 8855473082258443518004) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1130485978969063432) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 8559964867118130970636) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768329) (lf 819738699897421848) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244527) (lf 1035927976967716918) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245066955) (lf 1130512368456482842) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 7674566191972782178324) (lf 3227927) (lf 3227927))) (node (node (lf 1319063) (lf 8043591149838238384156) (lf 1319063) (lf 1319063)) (node (lf 126458200121538) (lf 8043744292016778559552) (lf 126458200121538) (lf 126458200121538)) (node (lf 15906709701) (lf 1130514570298343492) (lf 15906709701) (lf 15906709701)) (node (lf 3260743) (lf 972867685371428900) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 3441023) (lf 11074183301) (lf 11074183301)) (node (lf 127554490237064) (lf 98964100038708) (lf 127554490237064) (lf 127554490237064)) (node (lf 53331750395977) (lf 8855446078252865290324) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958118) (lf 891787497708011528) (lf 1958118) (lf 1958118))) (node (node (lf 46732801155093) (lf 1080976068271767563) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 864791188845625398) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 1130485979237498892) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164312) (lf 7969714092754625363980) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 119307280507029) (lf 7822284261949826400280) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115691323553) (lf 116553870278714) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832803997) (lf 1130522264463933472) (lf 14832803997) (lf 14832803997)) (node (lf 3244321) (lf 7969930269934786052116) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293649) (lf 864776894657544220) (lf 53330676293649) (lf 53330676293649)) (node (lf 57730333745221) (lf 1035933475465379904) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608643271) (lf 1071971068376105040) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424597) (lf 972874282441244714) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10201669764) (lf 85769020735499) (lf 10201669764) (lf 10201669764)) (node (lf 4094042125) (lf 1035926877187407924) (lf 4094042125) (lf 4094042125)) (node (lf 5839167571) (lf 1035945570093285462) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 7674755336560062316552) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136316053) (lf 1080990361923141643) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362510361) (lf 100062672257078) (lf 4362510361) (lf 4362510361)) (node (lf 66526426882121) (lf 1130485979774369812) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 7969876222341210996748) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 7896125281440327368728) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 1008926169741606970) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 1130517866820010022) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 7674728322658879438870) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454617) (lf 8855301932278463594524) (lf 123708011454617) (lf 123708011454617)) (node (lf 99740291179273090748661770) (lf 981902372551442504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 7674476113383164837896) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342687) (lf 7674737351848366751806) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286739) (lf 3408241) (lf 8781587036667273412678) (lf 286739)) (node (lf 12148056197) (lf 8855446047466539712540) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323595) (lf 131949449314376) (lf 130306155323595) (lf 130306155323595)) (node (lf 13355929156955920744490) (lf 7305586267904576503816) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 9961593105863934033926) (lf 1035927976698888203) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 11216124835161333678096) (lf 963869283418030132) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307530437) (lf 131949449314410) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056419) (lf 7674512144379207122956) (lf 2056419) (lf 2056419))) (node (node (lf 12282175639) (lf 810731500642664472) (lf 12282175639) (lf 12282175639)) (node (lf 4362575931) (lf 963870382929657910) (lf 4362575931) (lf 4362575931)) (node (lf 119311374647448) (lf 1130517865746268182) (lf 119311374647448) (lf 119311374647448)) (node (lf 3293453) (lf 6125012668180596998164) (lf 3293453) (lf 3293453))) (node (node (lf 10478020865789331144716) (lf 1008889887468552216) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630279) (lf 105561169920064) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 1130534360165761072) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 7305703374689027883040) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 8781695132953935151192) (lf 1409392645)) (node (lf 11879637157) (lf 819754095341912116) (lf 11879637157) (lf 11879637157)) (node (lf 7449747535) (lf 1080976068272013388) (lf 7449747535) (lf 7449747535)) (node (lf 7584211047) (lf 7231862342004387381256) (lf 7584211047) (lf 7584211047))) (node (node (lf 10134659219) (lf 1008911876090232839) (lf 10134659219) (lf 10134659219)) (node (lf 3557072917) (lf 1080962874669400116) (lf 3557072917) (lf 3557072917)) (node (lf 52232641372183) (lf 137997836435464) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 7231817308207136849932) (lf 974935) (lf 974935))) (node (node (lf 48929945346057) (lf 8043600154838469885976) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341815) (lf 100063612059702) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675162) (lf 1130525562596212762) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162395) (lf 7305766418486741418004) (lf 3162395) (lf 3162395))) (node (node (lf 1564827) (lf 8855247889082935050268) (lf 1564827) (lf 1564827)) (node (lf 48933166964805) (lf 8855401031261475225664) (lf 48933166964805) (lf 48933166964805)) (node (lf 129757943185572) (lf 1130517868967493702) (lf 129757943185572) (lf 129757943185572)) (node (lf 3195211) (lf 7969885242734605287460) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 819738698689216519) (lf 188423) (lf 188423)) (node (lf 3959808043) (lf 7896071253637961613364) (lf 3959808043) (lf 3959808043)) (node (lf 53331750363153) (lf 1035944470581657684) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856913489) (lf 7674701293364533772296) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83418980732527781374738436) (lf 116556286296075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855784546461073558) (lf 8043645207327418089526) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061571222) (lf 1130494775330652172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056429) (lf 7231871351402665394188) (lf 2056429) (lf 2056429))) (node (node (lf 88520954912905) (lf 864774698452910104) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115624206496) (lf 126450682888250) (lf 106115624206496) (lf 106115624206496)) (node (lf 6510338139) (lf 137999715483684) (lf 6510338139) (lf 6510338139)) (node (lf 3326245) (lf 8781695095570539806740) (lf 3326245) (lf 3326245))) (node (node (lf 10625756967207516209168) (lf 981870486714007580) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 48933703852041) (lf 963882476215304264) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143526599) (lf 1130531064717836382) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359063) (lf 1071965570347876394) (lf 3359063) (lf 3359063)))) (node (node (node (lf 614411) (lf 864790088797028363) (lf 614411) (lf 614411)) (node (lf 11068532865974057336844) (lf 8043699249423435006004) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 5839151123) (lf 8855446081551400173658) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367919587536) (lf 8781587002582412951560) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117110136283269) (lf 8053932043) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405158271735988248) (lf 7896125297933001785398) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 66526963769429) (lf 1130494775867523092) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 8560181039900245147660) (lf 3227907) (lf 3227907))) (node (node (lf 10404369013426366930954) (lf 7896161310237346398232) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 15235375299) (lf 1080987063388209210) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 138000520839210) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375413) (lf 7674755344256643710998) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 1008892084880998428) (lf 2886000675) (lf 2886000675)) (node (lf 119860459299010) (lf 1080981565829988424) (lf 119860459299010) (lf 119860459299010)) (node (lf 66527500755017) (lf 5682263782215928414216) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490145) (lf 8191327250706466537534) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 8560289158177139441734) (lf 1204357)) (node (lf 1368103) (lf 1080949679992946716) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 8265105227498765598796) (lf 130306155323589) (lf 130306155323589)) (node (lf 893035) (lf 8559964864919107715080) (lf 893035) (lf 893035))) (node (node (lf 5435957261) (lf 100063611633675) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 981883681927544884) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237781) (lf 137999716098084) (lf 121510599237781) (lf 121510599237781)) (node (lf 1859763) (lf 8781316788803793485836) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 8043591147639215128600) (lf 14429642899) (lf 14429642899)) (node (lf 4362575925) (lf 8486484158687564480566) (lf 4362575925) (lf 4362575925)) (node (lf 52232909905995) (lf 1130534358420930582) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260687) (lf 7674539170375017906196) (lf 3260687) (lf 3260687))) (node (node (lf 88521223348365) (lf 83570937643032) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687948871) (lf 8855355995265201438784) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892579) (lf 1130517868430622782) (lf 1892579) (lf 1892579)) (node (lf 3350935) (lf 8781505950983259668512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 4630814725) (lf 4630814725)) (node (lf 15637815463) (lf 98960878813236) (lf 15637815463) (lf 15637815463)) (node (lf 6375989319) (lf 8265105231896812109908) (lf 6375989319) (lf 6375989319)) (node (lf 7449927759) (lf 7969732104954111623176) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 105561169854471) (lf 12013723795) (lf 12013723795)) (node (lf 12148162708) (lf 954863182198292534) (lf 12148162708) (lf 12148162708)) (node (lf 103367511432038939215052822) (lf 1130512367248523272) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 6051252709085342334988) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677893641) (lf 8855256894083166552088) (lf 1677893641) (lf 1677893641)) (node (lf 12886466742) (lf 954868679756480570) (lf 12886466742) (lf 12886466742)) (node (lf 15101305051) (lf 1130494776672829472) (lf 15101305051) (lf 15101305051)) (node (lf 3293467) (lf 7674728321559367811092) (lf 3293467) (lf 3293467))) (node (node (lf 1827007) (lf 819740898920677404) (lf 1827007) (lf 1827007)) (node (lf 57729796874311) (lf 8855419045659984740416) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 936859781019861066) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 972868784883056678) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13745036271621) (lf 83567715745799) (lf 13745036271621) (lf 13745036271621)) (node (lf 90068884532267569981440010) (lf 864790091615698996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901283135817486237712) (lf 981902373625217110) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 7453367386077380771848) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626131) (lf 117655797940235) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220062870) (lf 8855301946572114755638) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 1130507969470382092) (lf 1777753) (lf 1777753)) (node (lf 7986864223) (lf 909804095509184524) (lf 7986864223) (lf 7986864223))) (node (node (lf 720660063086346376) (lf 954846689523990552) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5033730115) (lf 981896874993221690) (lf 5033730115) (lf 5033730115)) (node (lf 6376087631) (lf 1130525563267301412) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 8560009908611962896406) (lf 3309863) (lf 3309863))) (node (node (lf 12953329821) (lf 1080949679992553500) (lf 12953329821) (lf 12953329821)) (node (lf 99135754527523827993837576) (lf 1080976068271767624) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 135805726941351) (lf 5534653800828964536328) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359067) (lf 7969849220534656024624) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112710479093893) (lf 954862082686615563) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449485359) (lf 8855355988668131672116) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1035947769116541018) (lf 14295916691) (lf 14295916691)) (node (lf 974965) (lf 8560289124092278980616) (lf 974965) (lf 974965))) (node (node (lf 7822230218758660702340) (lf 6715317487938654404632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638710399019) (lf 918834386655871030) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526426865689) (lf 1130522263658627092) (lf 66526426865689) (lf 66526426865689)) (node (lf 3350935) (lf 8781587004781436207116) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 954846691940007960) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 126451891093562) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401054597152) (lf 138002668585002) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506485) (lf 6125039693076896153626) (lf 3506485) (lf 3506485))) (node (node (lf 12013838499) (lf 8265060165114212745244) (lf 12013838499) (lf 12013838499)) (node (lf 14631395522) (lf 119853881704520) (lf 14631395522) (lf 14631395522)) (node (lf 16175145191) (lf 7010429355525432049672) (lf 16175145191) (lf 16175145191)) (node (lf 3424615) (lf 7674737355146901635140) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597587) (lf 3506547) (lf 8560262138778398425162) (lf 1597587)) (node (lf 10847144912192639614982) (lf 7084369478396991160372) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8117504253868195217548) (lf 8855419052257054507084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974509) (lf 7010483398720960593928) (lf 1974509) (lf 1974509))) (node (node (lf 3288604689) (lf 126450682773515) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 1008905279691817012) (lf 12282405043) (lf 12282405043)) (node (lf 990910679573217428) (lf 138003608412254) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 958549) (lf 7231799293808627335180) (lf 958549) (lf 958549))) (node (node (lf 1253401) (lf 8855247886883911794712) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 8486511180285328752694) (lf 4094074909) (lf 4094074909)) (node (lf 1558297154224275482) (lf 137999044395034) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 6493974571253223391252) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489084556) (lf 7084360458003596869660) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768159698950) (lf 8486457142587358347328) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 1130531062570352702) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 7969930276531855818784) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (node (lf 15637717129) (lf 1008905279020417076) (lf 15637717129) (lf 15637717129)) (node (lf 53331750412365) (lf 8265123246295321624660) (lf 53331750412365) (lf 53331750412365)) (node (lf 16108085478) (lf 7305658325498614562824) (lf 16108085478) (lf 16108085478))) (node (node (lf 1220629) (lf 131948912115719) (lf 1220629) (lf 1220629)) (node (lf 4228309031) (lf 1035927976698921014) (lf 4228309031) (lf 4228309031)) (node (lf 119311441649815) (lf 1130525561388253192) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805122822326) (lf 7231844329804901122060) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 5972959257) (lf 83569997725720) (lf 5972959257) (lf 5972959257)) (node (lf 4362592289) (lf 1035933474257109050) (lf 4362592289) (lf 4362592289)) (node (lf 15101305045) (lf 1130511269347491872) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 8560181044298291658772) (lf 3490077) (lf 3490077))) (node (node (lf 53328528777241) (lf 8486322014807327686684) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259986953) (lf 8855446067257749012544) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029808136231) (lf 1130531063375659082) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 8560226090190170095654) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 83570936971275) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315267627) (lf 954862082686779444) (lf 7315267627) (lf 7315267627)) (node (lf 15034097868) (lf 1008923971389489238) (lf 15034097868) (lf 15034097868)) (node (lf 13577312605488242360368) (lf 7674737322161552801800) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 99516339658901) (lf 123152416636939) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120623157) (lf 963870381587365942) (lf 8120623157) (lf 8120623157)) (node (lf 48934106603545) (lf 936825696159399948) (lf 48934106603545) (lf 48934106603545)) (node (lf 210014640652382) (lf 7969786150348663422988) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 972865490711134344) (lf 1035911484024619032) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13356277955) (lf 116556286296122) (lf 13356277955) (lf 13356277955)) (node (lf 15101321435) (lf 1130507971215212582) (lf 15101321435) (lf 15101321435)) (node (lf 3309867) (lf 7674701301061115166742) (lf 3309867) (lf 3309867))) (node (node (lf 15101075617) (lf 8043645193033766928412) (lf 15101075617) (lf 15101075617)) (node (lf 58829979623499) (lf 1035944469373550664) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266394278) (lf 630578717441228808) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 8191327243009885143088) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13691486349) (lf 98963160465419) (lf 13691486349) (lf 13691486349)) (node (lf 4228243495) (lf 8265096207105371308084) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 8855473106447699329120) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899))) (node (node (lf 47832447000599) (lf 7895909108658213191704) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576115739) (lf 8043735279319965663286) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426767385) (lf 1130493676490096662) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211529) (lf 5682272796012252938260) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 8855401009271242670104) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 918839882200711232) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 130849736343594) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227961) (lf 7305631313796454940698) (lf 3227961) (lf 3227961))) (node (node (lf 1017911383462019235) (lf 954848890963263516) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 42336231399437) (lf 123152416637000) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030211084363) (lf 7969660047360073564168) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391851) (lf 7969930296323065118788) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p37934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36b28b1c8310e1545863648d1d1a5216fc8438d26a2bf027c0d58d36a0a71a143669053103145768ac86e2a2b71a7485f91598d9a414c420483990721b328abc04300f145568a3914aa23b44743a9515383ca0d428a8c0512279453e2fe8670a29b060404780750e2220bc384514b807201e28a4c62916e5451e368914700ce05240a2819ca28f1b4401c803b03411bde3d586f5811e1bdc38d46e98ea21d5c37486f50dfa1ea488b51458e2a023a378c08f0e221c5437486f10dfa1e9488bd11700bd450e047839b0e2a450641087a49af335f43628d78a27f1d5c3f287a8a27b07bc10e5139836644e2876c6c921d944ee08f8066a273441c0d491378d261a1c16a8351066d44be1ac84af073d44962df839aa2431b2421a84391b0e421c6c2510786ae448488381a9224941fe01d907ea24b0d4419b82bd059206dc0d7912f224a3352897c27d00da09748975135a10e36c2890d10706ae33440d49120a2671c9c08051219ade0254034827706a234e419b82c9036e06bc6818d7b2242347a898cd27210e34a2897cccb198e3384664809f009e04a421d80ab223544b6027809b025a023c38887150dd21bc437e87272253016c0018100a24b09f403683511a760cdc04982c9036e06bc6828d8b1a424486094843b030243ea883d10700860d5c36781b7036606bc0d48351066e0af41188233045219c48908cfd1a0a34541a19124a243448421d8351222a013c8948d3b1a4235bc6588129015609f404c911aa257447c0475129809e445413b912902520d0c891865100f235f40be9102a253013c68c8cab0156026c096911ba236023a893c8210e4d44861a88d8b1b9e4484892c65122472f243198bc4a2430d0c6a4511f8e4e44764108714a2371c5c83d8100a2331bd43b65117800e0e6a88ac06b00da347a0cbc19721ad443e4178722a20f0d5c0db81b3035e06a4883806d04fa443c6a88cff1a3634d46ab809f0876444409490faa22305f40bf8079008233b2887c357220e09f403681a9035e06cc0db86cf0d1e444469d8d211a0a362c21d9113196200e403e807902fa04a487d80a1221e362287dc04f21f5444e027802b0132049c86dc05b011e436c37e511186ae0964883c1a9035e06cc0db8d6f1a3e340c6bd8d3904ee01ac055804f0876027c04787150de21c9c1a89107066d443e20c85b2a21b0cdc885c1a906a144262db839ea20f0af409481008f6320bc3a8473590621cc21abc1a906ad1cbe41787a08ddb10ac029808f0e221c5437486f10f7a1e9422a854d07310f96418871286af36040368d4d036e06cc0d78dd11a2e34cc86a812921b202ac3768093013202846728cc31b9200e403e83f9082210646e08dab0a320d5c0b683e50e6a20243d846ed8156013c03686c90dda023c127825102d62da4397854f0dd244163a181ca8ddb02ac02786eca20701b413883432203027c0e4808f21ff436c3a150fd8dd21bf402d50fb8156023c376c7110e261c5437486ed0de21d0c3988727039605b42a68102a1f3086c87bc72921eb20243aa50f38202016c878c723105e1bf2877c74510621c7a876c41107e543ae39581ef043643a637a8756a1cf421c26a50e5908a1ffe41b87fea1c71d5c870c08f0dea1c6286fc1ef043543763b390db905e1c4286cc17d02fe060467c8ce521af010403c50d58d9210dc21990d39b6a421c6e048138cb61be637c8812a1a3152c2c450cf8d4a1b84824d0490d8d433621e841ca197084415a509589f211342f8909483fb151424e41fb83f607f434d46fb8df620b2864c2912171431e0df8572a18b044c16a50c38d4e17bc36350c182ce062a85fc6a50dc542f630886d4a17720943b8c8370ee142e60dd8350a16f1acc1c984b0a15f0a7c15b45758d9a15d48578834a16b07e401150b38d621b8a858c5710f8a42be41b87eaa15b11c428290ab8a8e038424f50a99082210c3b750a78a761b5240dc81b0d09429639e87c790521f1a3ebc7d710861ce2851c7df0fe21e32850c8430fad427e0f2858ca13b12c484dc7c30f9f210c3e7477390521dca84cc68f20b1425e36f86591082210c40650958d8e424e2b89091904e20a43f6508f8b5a4236369849ca1171a7c26d8467090d422600b801f0719421e1b383f68287050c05780f0a10b421473483b71cc142168408e6d0776397a841c751105e1d9a840c3cd076a399283fc14f00cd41f63d3907b90121ca20fcc1f703f21a6a266c6b9074a133283cc541084541de00f836306ca03e4159869aa0eb05540335073835641aa838c1510a2541be2a08426a0db20bc3de44d389a61a2c266506b9972146465f5069842216d2833c4cf099a1ae4832506386c2418a832c35f0749418e20683eea0c311ec23e869920bf0ad482ec21520b7083401150598a921b5282bc3df0c2a415628e86cd0fae414e4218832a0a31b343b188151075413e2a086d4a09b1a64345822905a914962ab8525086a1b7a825c3df0a454126411904790862102822d045188e1374630504589c613bc61d504388ea11dc01150418c2e0844555462d8c5618b4047503f8c360a24330432585360c941878304a07b1864202503ba076138c2738b86a0772e0c27c8ba8961740e456f84f9161540e627184e715c540de5d88bc109c22e3a81ac2890c3609a2363c69d0d8d40ce224844d184d) (ReplayFast.packedGroup 6 0x477613c8d70a3b705f40bd51d7835e069469e8127013206c46ce804d0d92475c67a80a7020612bc6c990871b2a01bc8ecc433011d475e0d781a51a7a02640d88d9d009a1b248cf80b119ae05ec034817d011e10cc2168437230a36528eacd83058a34128e9c0ab00da0c04162816b237e449c39951d183262d021f2c015011e0f9437551cf8cca18fa8e6cd33060236028e5c3f71b0d472638d839d0f571e5c3d551c78cca190a836c08f08b241b438851c58132069469b51c39ade0c046c151b5824646d26a3d17d039134466a38d10a38302640488d3522ae332a386d17b0e1946fe0558100a37b0c3c521470f8e321c3c047842d086610dc8c28d42a37721143c3c8370f0d46e60268099039204048dbd1270e8d46d60998cfca3671a4c34382d08f83079c2c646f58dea1f028d8c1bb06991d7e3af80150fca1bca8d7c1ad0362190c68991ad8dba345a8d5c6cd104a20dc41a51a9802e00e40d1817a9a8f351c67e813d194d351e097812b195534466888d47024e32f28c8c3230699462633386428df71bec3e5517f908a1f6641b87d8904f20a441351398e32023a696cd23035a341a674c7d30fe2212a3e2c8370f891e1616981938672064c3c24c9583262d0214ec05121be347a0c9c32f06522b520a5c6430bbd03360c981af0326052c066913b03660a72419c8210ea6437a14eccfb0d261a1c68e82d505862b020c9c14b019a0a740c9478586562b020c9cd230f0a2d0468f883323120afc68d81931a3920ce69187851a3e1a4c3438ac1235208bc16847858d261a1c1958ac105a208bc15a8a4305d22dea14ec6930d0e06b41698ac1053a2d041718b7a829703340a58785035a1a4c343834b05a62d04560832b22fe360a3c2c0cd0296348c690834b067a2d020a5c1af1a3e348412c825d1a36332402191390d261a1c0a58337232246520a5c07906a207843c2893e819b052c0d780cc8f0b065c6748137027232a483a8d2c84c744e41a8919083271a3c367820104b216bc11b8d20819b347c0c98785108620cc18980cd04c632528d2c6af0aa21b8a64acc950d9903360a58d1f049e44540668d1b036633ec36486930d0e06dc0d48d2f1a3204a48d28b1905aa08a411786472271469602785550aae041439488090e2e1d5404790df013234741188ca8829703340a58d23035a341c0278d71049e46946af90df0eae1f9439586c90d261a1c16c8b19036206946ce8d3d0aaa04a408251a5835a1a4c34382d32276360c1a58ad522ff0d0c8d2513b8d1e1b3c38ec22f234d03360a5871d22fe44ec066517f835e06b41618d068e3f365421a8da2819b06b40d78d07009e357c8bf8d53046208bc6598d83234204b46b8809b04ba016c66b86ff233e20c467a871f014e033416d82df179545fe0d681af1a0e1a4c10082b5034a34f46b8812904b209846c18cd7046a467c0ab8cf5055e247289dc1af05391c760a58d231a3e44540d9824f19f60b0c69182bd035234640db8d2f036633ec19b8d1d06a20a4411782350c86346c65483570876444a0a5c32f02960c8c38e41938626064c191814b06160a6c38ec71d1a3d052e191824f22760cbc19491a90d261a1c8d591ad047608bc11e8ca905a23474698804d15aa437c597834d0eae0bac36287e5126a34b4395814b02a245fc67d51ada3521a4c343834b15aa0b441148233178634c45e585ef171546ae8d5834b0422295a8d5c6930d0e08bc1688211145d46a6349868f0d0e1b3c68d825904c2348466482b523522b54517834d055e065c67451a985a2469e11b85aea3130c8c1a5822f057e347289dc32f06461c7619481ad0d261a1c1698ad5053b06941a6419386260c1c184829d05360a641279189032606bc654913b0e3a3324130825d1a3608ec690513b835244ea8d1c2591a3544ee68c81b319f6013c08087230e5220bc404877b0eaa0bbc86f83431a3a08d4690471d807244ea0c9cd23196606b468391a319ae452c8cf819319ea34f409081ad1a0e467c67a804f02021c8c394882f10121c743aa80cd21be00d46af82311aa5468e130825d1aa608ec6c15189a312348c8d191a5834a34f28d1c1ad1a0e026409391a1009a016c37e86ff105e20c43a8871f21be357c0668cd704c209746a9822f1b050336364919f19ea03340be817b002e01e28cfc6c9233d468636480270052335c67a919f816206540bd5189809a01b40d781b3036e06a467d8d2f1a32026409381010e461ca441788090dfa1c5c0478437086610b48c48d28a33b0a6c1978306a337106403e519990661b32420c843108242fa886cd1f0c0a34a2835d06b1951442e142910d2216465e3498687232b06cc16a51938d1e1a1c32386430bf6178a885c2852272442c8c8c337231f08a4323518d809e32bc6be8d73024e0efc0315179886e10cc8bc518b813e332a676cced024233fa8bfc1010156029c6745167a2fe459c66851898d92421c8b68d0b004e049c02d51878d9235d48438d72a30b1b241f9916d07f2460e0138074a30320843a9517f84ca09746a7517d8e8e45ee4108700a2e301ac8b851799aca421c6b15177809e023c88f8106a2eb210c3c251738b7616fc6d95171835e34728b7c2c3164d45b6364908707e6336c2088daea2d7027c04d8caaa2472f0c3179122a2d312ac62b516784b233328b2cd650b7e)) (q (ReplayFast.packedGroup 6 0x12e46c983b3077236446cb841908bd47162b3856f1b2e0f2422f84191b21468609380992267013403151178d921ccc398882110621c9c3a28103039643fe25385670ac943f619c8255057a0cdc5b1c2c11abd09560938123009a09543d08d1d237e1c8c41786fd16c543ce015805a96c70264026805b004a009c03c8cce91a316dc32348998c8e363a12ac2550f43013409387a1237e1c8c41786fd0e5220243aa8127013201348ed805b04f20a04002821f0b6e191c6c047a1824e026409191db04f2347a12ac6d10376048c0cf817d024e026407e804d0d92347403580ab237e1c8c3948727105e202441086fd0e2e1ccc0b5816d04aa359484383f321da104c6b18d671ac20ee4016805c84ab01ac34986870a3235a40db82d91abe064c19383e1011d048e0d8812304aa47146b44255a22e06940d881ad11321e848f682548f431b4436486870d2201b4034806f1a7233446ba9187210e43b425784d50b1235dc2b688d084ab22643d09117034a06c40d781ad009a09546b88d390132049c5b1808f0e2a43cc410800322652d8e69c86d10d0e1a4414182751b0235bc32386430cce17642c48d7709aa35cc2b684af06622d8a879d117034a34e40938099009a43f212ad117025a43fc3d09117035e013412a80032342040413d912a84ab43fc3d09117009a1b2412a817b014a43ca87fc1a500aa02648b5809123ae34ea12ac1a500aa095487f81af04aa47fc0be88990f42445c0d2804d011e1c4438a9205105e20843a1872704ba04149018d3aa3ff09ec1388d8284ab05f444c911702c603340d281b1035e06b402686d10d0e1a448ff91d7240a023c13d827d04aa34f46d186470c86199c2ec85891b2e13546c9856d095e2d8a902c7a1222e069402687110e2a20bc41087430e4e040408280a72402480e2a881caa403332c8cf8ceaa3af058c06681a5013202746a28ccb21da475c6a151ff82c60334026809104a2436a8fec5d9075122663d09117034a06c40d7804d1b3a35246bd809900da09ec8fe808f0e221c5441788210e861c9c19f8898a3fb06c46bd86c923f636f48438db1085610e46e18dd121da190c670866704ba362a3d0d117036206bc3d082c11b3947ee21884351b6237448fcc5d90c8d1e8609187a1238b356c09191f922f2445c0d28d37024e06bc6af91c5009a01b413d90daa3f3009c0148ccf233e33ba8fbc04d005a0f2c02e51798d9245e23d0c7a123db10cc21d842d086e43548c386470c8617646d68daf22da199c12e8d84a3c30a0c6c051d78c0a46246a647a1835e445c8f691e10f4e202439487a510421c543d0882f0e12058c06682c104a2475a8fac6cf0c9219c42ec8d731b0a35046c9827b013647ce1a0828ea3e30b046ca51e1857a445c0d7804d23c20b04884c6c91b2a421c1fb8d9300420d4c25791090459478688b8163019a06bc8f0860523db0b046b851e1857a445c0d7804d23c247b42db912f23de17641608d92a3df0b046d151ed845a191c0fa8d58a3c301bc88b81a5035e47b4323806f009a16dc89785d91b2635048f08d72a3db368c6a68d8123c309ec88951ad87660e6a88bc1ad0362344c8ef81af1a0e048c6808d0304f6069467e8099009a01b4047871510421e94388882f0dfa46b402686470bb21c2c2db8d0b1a2a0efc88b51b58ada1162385c5cb0c8d048e0d281b1035e06b4026870b024633f46838d13013209fc8ef91e1011e1c5441087530e1f437c6814123834a0154091870f21ff02648b58d3a8e1f1c2c0d281b1035a013436490ff04fe476c8da812719d635248cf80b1199605ec034817d23d61d5c3f2870ea3d7437c69c51db809a44a43f287570436003c00290f282471c2c0d281b1009a43fc13f812323b6352409391290fca1d5c86f8d7aa2530134382872b2251048e87f827f0e16069402680990122332c8cf8ceb1a72048c05390df23d343dc08051dba1fe09fc385804d23b6202438b87550436088400585b7011e191c21d90d4a3b743fc38591e923b647aa88ed11d044147ae38581ad035e1a4c343821705b206940d886d10dba153c6a686430cce479c6a2858907a22b8a8f4c7490e5243fc38581ad035e1a4c343821705b2069436491e50dba2b3c44c82910c86353287fc70b035e06940d8804d0d92468469e8d9d0132049c02d86fd0e0220bc41087230e8e040408280a50aa243fa8f3cd4b0cca35328f2c6c906522aea8f1cd43210e35028edc7490e520134364812702020414052854d21ff05ec0be81ca9133013436481270202072405291da8e171c2c44c4ce7811e43fc0e84899834a06bc0d6804d19fa341c04c827f19ce0d3c8ea8341235e0cbc44c51af835a069467e81af1a0e0d040d88d1323be023c388882f0ece0a3c32491ae99cf06b40d88d1323be06bc683827f034a33f404c8163019a013436491e1011e1c44417870923c6331c01391e5236a339c058817b02fa01d41fc83f31a1a340c1fe86051a1e462468b51e5835a478c66380270362344c8ef81af1a0e09fc0d28cfd013201348f090daa1fb43f438851e3835a06c468991df035e341c13f81a519fa026402691e1011e1c4441786fd233e339c014813300b547860368d02a3bf1b2421984371a1a421c685470b834a06bc02682c5234234f404c812700b61bf437f882f10621c44391870b23ae) (q (ReplayFast.packedGroup 6 0x48c36480990122027468c8d3d1a9235346658d4521da34e46a183010c0a14645b4455780ae155c681470fa1c608722abc05704aa344c8ef8d010aae048c67d806b009a09e43878d170c8e190c2db821d0eae1f9438c808f1927026c04e8d050cce343a387c0571a0209e412a8d1323be048c67d806b19260134364870f1a1a14643028b690dae1b7417d83031a0e06a467e8099011e1c4c41887af07d20fac3d0c61d06b60d74829470f8aae0134364908707ee342c1a983610b7e34241d9839b0f521f943ab821c84ab015c0da81b71a0e06ac67e833f04a91c16214808e84ab015c0da8d010aae048c67d806b036e341c13f81ab19fa026402686c904aa08742db86471a2e16fc68590871a1a10d4047871310621d6c68183010c0a095a2abc1ef1a0509560268057036a06dc683812319f634040d58cfd01320954035827f0d261a1c16c87570ea21f9441787190ece155c8ea834f051e3254324862d0c86345a2abc1b500ae06ac67e8099024633ec0358d01036e341c13f804d0eae1f9438c808f0ea620843ae86c90d1e1a1c68181ef0602095c31a8d170c8e190c33286670bc6343c84384291a19095613f870f0ea620843c8833303270c046814057809a1a4c34380fd04aa1e840c98057064609fc16282d90e0a155c0d591eb0ea6208469c879123d9155e162827f064603f4091804d0372155c09691bf21d635ea2abc0ab058a09fc02685570602460c11085b70c8e470636e8d80a3071b243ab87e50e56041c2a8855516c6077c58a50f5858a09fc09691daa1cf1b2421a843923c51ca632386430b6e192439482208e0b09fc09190fb053a1d5c3a887e5105e1c6438287670dba34cc321864921ce348404d828ea1cf190c091804d0cce19946958d31013a10b41e8808f0002017a2abc6c90aae2aea02bc12300ae348c12a8d3d0f4203f4349868705b245c487a8d10a10709cc32386430b6e192410e8729a1060a3a02bc25522e234443d081a90e52048c68c82c300ad064e12a8123032645c48738d23035234628b8c1ab036e34f2873c0fd04aa064c68883390f421a4c34390e705b234f487ac2c3238a02ac035804d0d92477410d87570fca1c6439591bf020e04bc2578d9b1b26421c6ca84330a32023c04e85511b2e160c58a50e78f4209540d48337057a015c394c2791a71015e02680ab0e52350c28c843300d647ac3ab87e50e321bcc3958737011e46fc083816d00ae129c257817d1a8247040f583a306a60052394c6c9210e350425781071a721ca413c90f521bd34466ce81a91a91064e3d0825501fa048c349868706460b1416c91e50326439c87d8d11058a09fc02691710fca1d5c11085b70c66191c6e85171809a1cac09691be9a230b1413f80fd009a01540d591711a22480c8df5171835602ac035804d0d92460c6a091711a8a15f42b284a7020e480e39488090eaa47aa8b8c1ab009a02742159170a30706ac035804d0d92421c25c8d430aca0f842be8d45013a45c6047871510421d4c8f550fb9a5e06ac68c50e7858a479413f832301fa048c34386910a9606e487386dd0652153c2aa8d33157a2ae432384cf09aa17242c18d3115660f4469550e7864603f4091854b037247941948557815601ac2ab854f0aaa45dc55e81dd1246016455947a184aa03f409186c90d261a1c3488d1d1a6e06a40d582d91abe35a43d08cef0a3235948438d6309aa12bc6ad830106562ae2677c32b23c91e863d08d5a96c71b24567832f16751e8612a8d37035635a407e81a91abe048c68e86c90d0e1a4418087a1167614642aa8d6521ce2ce23d0c1231a3a03f412a8d370352357c18086930d0e0b640ed82c1025a248a12ac1230132049c5b181b70f4234748b88d692306095415e83370e4635b48bc8d5b04fa43ec0be817f030233bc86b8cce8e470a443214255a30609545b187a1036e35a48bc9171024634740938099009a46fc3918729105e20243a1871703a2023c6ad856d04fa359c8c48d6ca3072d8c0dd80fd226d1e8616187a0a22f01348794b6384aa049c04c8123009a2d8c88b8d23015646fc8dc872302fa0604417918319ae1bf402e91570056354a88bcb63222e049c04c827f23b5445e5b181bb01fa048c0dc8255024e34746af80ab222e46e4667817d02fe435c67751ed86020cca5b1c2c316c546868bd8768a22f048c68e8127013201340c090fd0602356a87ec0ab00d6445c0b542558672095415e833721fa0b148d09183238a47b4013802b19ae455c6a951ed8246348c055806b024e026402686c900ba1bf441786e70e4600540818353094e0fdc6ca83590746364a8e2c1ef1ae1460e0dd80fd024606e436491c51b2e460c6c883b30792364c6cd84b90afa15928e2c3b9079e480c6c984b91b35460e0918d23015601ac0dd80fd0372049c04c804d238a040c391882f0e121d0c8f681cb0ace117c1fc84192306335a8f6c17f030233d466b8041083201ea8e2c6c9094e15942be8d9b095a475c6c951a182460af419b82c51a4602ac0dd80fd0372049c04c804d0d9205f48e281cb0e8e208438087272342040c25385652406365c2be8d9b095a0f248f6520387720f148f6cd931b22475e1af83a2a38b1b440dd8123033e0af419b82c51a4602ac07e81b9024e013436485670aca129c0818723105e1bf48d091c51b36) (ReplayFast.packedGroup 6 0x15c8838cfb04aa195c0919115009a023c38b88090f261b7487d8d7b1a260c0416083328caf048c88a804d1a9a47340d381ab1a2e374486a808f0e2e20243c991ef06650956026812300ae01548838cfb067a0952316c25f009a1b2436e86330c5a06ac6a1908707ee35041a9836107360ecc69f462d809a1b246de908707ee36c41a983610f41097e36490e7087610e40d58d6084ab44548b88d3d1a4632746d18d711b3a069c6d58d07011e02ac38988310e621ebc03186050a320fac1ad816d02e20d7418d86d7060605a612f905280c736ac047871510421e943648d952212421c15e8d93095e45da02ac05500ae190c88381bb069e018c321805702d2368c6b8865104b2367c1198d5282d30a243218057024605a45a08c95239a08a489141698512190c02b8123009a1b240b48b3b0c5234cc6c090d904b209746ac8ce50466374c32b813b1b92440c87683e11b8105a6321812300ae445402691cd04a618b432887111afa08cc4178d4f0dfa04ec87940638376015c02a8643220e0d3c09186c906862edc5a18bc904a6360468f8d710dba05a40b3832f1af606d468181272371015602b86cf04aa0154883867119f604ec03143e99b3a06d468340638c92015c380806307d2097409181b5009a347c6b88d0303020d0405590fd065e46e2380c04d0056016c38088210ed247cc12c8d7087d3015c091804d00c606d41f48cff1aa6346c66691111a9e0c0487e43e98466015a031c2331aad015612a812300ae445402686cf0c8e1c2c2ec867500aa09c412e813b07d206dc6e78ce100c643b437e8dbd105e47ec671c711011d0fa602a825d0d9e015c38586750c8e17643248123222a01346d280631b660fa4671843121da36fa6d2c05504ba09c436780570e1619d432386490376048c88a804d0dfa1c0441788210e221da404791f523e610c466b8d31a1da3652031c04d00c647dc02d83bf1b4a00948cd8cda80ab015c32385d90e16095432480551af606dc0da8cfb1ae2340c8f991a12319095602b8255085a10ec219843721aa461c32385d904c736b412e916c84ab19240919115009a098c12a8cfba3fe09d46b846f59ae2155e12c8d5284c7015c0dd826287d335f41388255811e1c44417876706860a3a02bc123009a09542ab81b3034e0fa4321864919f6015c68e8d371abe35a48bc806b0132023c388882f0ece1bd48f98d5c8deb155c0d380571a6e02640918d1d00d633ec02682551ad245e40478711105e1ef41f486430c92471c3338d6b1ace15b41e8845880af33ec1f486470b6e155c0d382550246013402b86f51a5e352403580991a6244946c58341210607bc6bd51258c86191c364868f0d0e471c33385e31b86421c2148dbc9a63023c38a88210ea644f46bd46f599f60fa432385b70aae069c091804d0dea346404c8d3121c7445468f81ef0e1d34c63648433086e44c237accfb07d2191c2db86430aae069c02686c900d61bd43a88d310e1e10cc21b91e29a63026c04e8d3b0cce35123a8c1ef1a711bd6035805719f60fa432385b70c860134364868f0d0e026437a85e90bc60e3c8438751001e07bc8c384330a32023c389871510622084398875302e20cbc11047518c921c3c10e842d08661d446dc882f0cce1d9c8f98d868deb0264035805719f60fa432186490aae069c12a804d21c634c437a90dd811e0d0486e828e9a63191c21984371a620d0484181ef230d34c66c685c91b091bd609183e91a6201ac2ab81a70c4a190c89a8cfb009a1bd48924d319a42471c6985135a3ce34ea892c3e90c8619243238557034e09548718d8d0b92198c6c28d890ada0ee422c50e38c86191c36886c90d1e1a1c8e386670bc616246e290870ada36fc6be851906022d9a02bccfb07d2191c2db8557034e06cc12a8057009a34b469e91c51b3a01ac04c870f1b571b2421984371b2a421c6c94cfb8aae06cc67d827f23b933ee2ab81b31abe09ec6ad43e98aae06cc1f486ed8dda0a041418d5e8ddb35b413f8da287d333ec2ab81a7036609541f48d4d1b4637443768d809a4b0a441a746ed824634cc035804d21aa023c38988310e621b2418090d902d605bc00880030a32370484383f307ee36d41fc8361229a36ac67283b321da1bb46e443e999f6155c0d9825502461b241f48d691b3a34bc6bd83011a4a10d421c8d61a26a36f2692cd7b03de048c697806b009a1b2404787130e2a20c4410875b0f4a095c3028dbd210e0fdc6d8835306c216fc3d0d1ad1b51115628c8d8687d310ec67d8123009a1b241f480cd222a347c886808f0c0a421c1fb871522c2349c1a98361104234943d291ac87d30fa42ab81b30dba35c21f4c43b19f60134035808f0e2a20843a987a50e2620c43d78711105e1c242ab81a703661b241f4908707e60fdc1fc835308aa0d8421e90ed0f4235848718cdb030246126b0c06b1ac2333c016818100e9438e02685bf22791e860268d371a8234fc2df91ac88ab1b242ab81b3034e10ec026806b011e1c4c41887af07d20fdc1a990870e2a20843d284551a6e35146a083b9224911562ab86c9036610ec026806b011e1c4c41887af07d20fcc1fc90870e2220bc3de86dd1b2e364c2b683b908a90fa6035843b0d921b7464e8d950a3218145b483e907d60bec18186d70f4134263028b6899f7155c0d381b304aa)))) (q (q (ReplayFast.packedGroup 6 0x2fde047911f02052dce04787110e2a20bc41086fd0f4a0174003839896c3365c2be8d9a96a3140c1c64b4b8c9218bc8a48b74927f0b143c2c60515811d6e34786870f0905a6398875b0f5e05a238ec93f0c850f9e1a08b4083e301ac38e4169860209ec035851b02d218141f3825707f2187400781ed03e607c436c816b02fa0c8403990531922325c5a4c043010124fe32385cb0ce91e1632186470cca178a3afc2c523b51cce13a827f1ab91c7605582c522ed1c2e2dc8b728def16fc5b944558c06414a1aec3571b4505c636e8dc082471ef422b405984ba337202bc6c907ed015609180550136024404e80571a42332469590ed23120d7202bc055013a024404d80570d921c740d481ab0e1645b422a875f0f0a01646ce8dbd1ba20c0468440598f0a115402a8091013a1c2c8b6871d03521b2449f8b6900b21b7437b405988aa1b2449f805700aa026c04e870b0ebe1c740d38d171b9201645b084ab0aa237342c18b6680b3048c02b911508aa1c740d381a90f0a015404d809d0e161d7c0b8873310421c9c68b80ab009a1b24253810300b22d2a49fc78500ae015404d809d0e161d7c22a809122da1c740d581a9034e1b2434386910602341c6d18d950c0a24fc26791691b3524fe38e81a900ae015404d809d0e161d7c3c283011b4602448b68d950c0a335c6cb91c308aa1b242c18bf708be118c20c866d1b220f2c6cf478580ae015404d809d0e161d7c38e81ab0352344a3afc64323f236143338dae88ab0154048809d0e1645b438e81ab0352026c02b87a108aa1bc464e870b0e3a06ac02b80550136024404e84550de21c040d487a10602069c5a486930d0e1464302875f1b9604bc49f81db0f0a2d023afc055013a06ac6e1809119c2026c6c5858316a2117c23184190cda36a41e58dce88ab190c8fc84551b5d1c2e38e81ab0352069c02a809d01221b243438691071e1354385875f1a26315c1808b6916c234543028ccd199534566e884af1a2d315e3488687071e13543648d9d1a0e368c6cb8cd7095e43b437b8c569a2735c4649d1c11af51d7e385871d035606a402a809d0122026c6498ccd199614643af8d8a999b333436e8ce121da370a666cce521da3722665cdc1193b1b746de475f80ae0154048809d0e3a06ac4e481a919260c040d38b4901561c2c0428123222a0d6428c8dd10c0a1d7c1178d56992736746cb8cd70a3234c25a4c899198e43b468749c99af633446bb851921da35d2385c6910e3a06ac34381a7071e13540d48055013a026c3648643192627243858c9d0cce470c5a48d8a993b1b246cb8dc306022d262578b608e17015404d809d0c86272438e81ab0352024422a8d9706021c2a22ac66719aa362c87684548e171c740d380550c86324c02b870b0d2206ac343838f09aa02746e18dc5095e0efc5a449c99ade199c6bb471d80aa026c04c80570d1e1b3c38e8d3a8ebf013401581ed0ebe095a0b8cd171b4602ac18081708e371c6c04748999a26146468646f19ba2146444c426384c61bc202ac0572276015244cc6c921a51e863648d931b3a421c28c8d948e03461c28c8d7a8def18146ca46f19ae209f46d146d78da21b24367807900fe006c02283f70839195e0478711105e1bf402f462d809a049c081435d82460d6e066910d1a650c0e17f82f920a5098e13d91e084ab0d842d640638ada41b202ac0570246013402a8d2100c6360c0d481b3036e441c69d8d051b16191c38591f9024e02ac2db8d8d1b0a0efc21b84af020641f41ce406380ae01546b781231a421b44367830100c644846c786430e1647e433a8d8d1b0a0efc21b84311b16361c0d590ed1a76067c66a81811391018e02b80551ade09ec0918d210602326c88a804d0d92023c38988310e621d6c3d780631b0a421c6c3816923f2363c3028b6904ae0f9c36c851b001e07cc0f8861d02d60c84829416984f60c04008801302e20f8c12b40638246445402a8d6f04f60134047871510421e9436480631b1a0efc0b4839b06a60d648e541698b6e16e444c40638e2a2084393812300aa348402b804d0e16363c0318d3b0dba362c0da8d05024e02ac160810080c706ac36e8d8a80ab048c02b9115009a1b2436780630c8e190c38585b70bb219d421e816904ea01540d381ab0606023c38a88210f4a098c12a8dcf1a2a44bc2578dbf073e0d4c1fb4255877e0952131c123222a09d4026808f0e2620c43988d271b6235cc6858301015605c428c826286071b3c33a843d060636c46b9843304c50c0e3678675086e10c46bd8dbd21da0bee12e8ce080ab05a413a80630c861b3c02b870b0cea191c2ec85b700aa048c88a8d391a9635041df82550862350c876825f84ba332a12ac04d0de105a603180570c8e17642db870b00aa048c88a804d22e205a469c8d3d1a9635046a4827103660efc21b8cfd011e12bc8e4416980aa45c403180570c8e17642db870b0246445402681a70352341c67d8d9f1b2636741df84af086e1bdc1ce406380aa048c02b9115009a441c67d825522e234f46918c9d1b4635c46ce81a704be341c04780ab0e26018c41886050a321cc43d7817107d60c0c17d86d706ba0d6c0b4425584aa015c8838cfb00aa048c88a804d0cae097c04787010e2a346469c834f10420c045a087a50c0a18b212fc43504bd1c060d581a700aa) (q (ReplayFast.packedGroup 6 0x425a59cc6c91676015465c86d11b7a15542a78b39167a1b5c2c340599aea01646c346ed832609743764c91835627224efc055139f097465047018e2e023a17dc05103260d3c399806b04be0bec18089c91a6214646a48341013e2d041f0808f0e2e20243c9870093931b646c542fb80e210f44e48d3084bf1b440cf89df0602273c12f851905f5097e3648b3b0682097a4e7c6c91a7633546c581810a32273a4efc6c91ade334469c8d7b03020d0428c89de8f4301543648caf196232ac83583011a651cc636c8d688e030afc8f646f18db235ea376cce10db3146469846d78a0e019a31ac05100d60bfc18086350e2620c4398914b22aa05f40b7816b0156226231ac6351b1235146e1809f23b118d6214808f0146028469d42ff8da216243648d6f1a7235ec6bb83410a3215b45d941938326348c1ad8d29231234ac21486470b6e347402a8ca905fe025c0508cc90dae346217fc27f00a2438a0c9c2ff1ae20bfc31a835d1abe365402a8cb303261a4c34786870c0a1b6416c8d070482177c6cf85bb22dd1b661ae8d5f00aa32cc1c786c90d1e1a1c0da87a10482177c6cf85bb18e518d617f8d952312365c21486470b6e357c8e2805100d6350431a81ab1b221c3a31acd4105fe18d432385b72312365c6af8d9500aa32cc0dc86d919ae1b5e01c86d703aa019a36bd1890dad1b6621491c500a201ac04b870e8c6b0bfc6ca91891b2e10a432385b700d6069c6c88d5f238a01446a0870e85ff1a4c34387010dda1b646b282ff05b234341628d751aca01446e0806b0d1e1a1c18081ef15821b7431a86290c6636f45618abf044606ac2ef87570cda1f946d1913885ff1c0417f86d98d261a1c37882d90e021b6455dc24104762aea5b3c60523a12aee34786cf0b5d1d6e0c089b28de31c040c9838f034e06d46d891470eb600e4378475b8d1e1a1c03381110482177c1d446f18d92324c18086f11a121b744e78ce51a991bc628c86f11a923384302818113a91cde28c86dd1b511c060c9806b0d261a1c8c491c70c8e190c2db86490e0235946df805104fe1d6c16c8d0d01560b146ba830103de24fc1118dbd0eae1d4c0d587e51042350c39587370f2204040b581bd23d924fe16280ab04fe0144364830103de2aec11185551ae61d5a3adcdb9071e069c0da8d431b4636f4648808f0e2220bc3de91b507860f346d38dbb06be12fc1d147018d261a1c49f82d90c8e16dc8c4806b1a821c040d5875b16ce0c0464e8d011ace34dc02780ab08520284047871310621cc40b5817d0dad32760d582bf03de014432385b7238e4624364868f0d9e2b0455d822307c21d5c3f28719011e363c11d85ae96cf06ac0358d771a72356c68184290142272e02882c519991d6e36886cf0846067c4e5830107d22d9c1628d671a6e1d6c6674b6799fa343c3ad8cc6939735dc69c8d5b19a2340c1fe8181058a26e2380c6930d0e24fc16c918903260e3c02a86d10d9e1a440dc89cb156a2d8c83587011a9600e418083e9083a0d7c83a84cf07452ad68c481d70dad272e36886cf1b56108c4e5830105820fa24e5c6c91aee356c668870107fa0b14578493f836a46240d38193071e01ac6a091b3127e2ad46b481ef13952ad60d38519069a2d8a4e5c051036a069c32385b7231244946a48da51b8524fe36885890d9235dc69c87011af615b458a832f16cd1d6e0c083fd13951c2e368858900aa1b248358cbf197632ac2b68b6687d31b245608abb07be2ad20c9c75b032636541ae870b07d2341c349868705b2357c3ad835d1b2616fc34785e722dd0fa63ad835d01fa0fa428c8d3f0e1718146b841938d0e1d6c34785e70d26064c6b28dc122ca344c3ad82ff9b8206d464e41938eb61a1c34982ff05b2345c343868f0bce1b6449f82410326358c6ad8d6b060218143854d178d0e1a3c2f38055198635b468b8db504820b146e985bd239a2afa17fc6870eb61a3c2f38693034e06d46d8824105a20d345b185191ad20afc17f4d1385b234341628abf0def0c046ba4193858a064c37b493f9a261e1618087848db301546578301127d0bfe28c851b1ba2327c8b98b27157e180c2ff82f985fe0be436c90529b6301546618daf8dba32fa6d5c6cf0da2108c36488991a1e331c1fe8b57065e2bc26b9c7e50e56041a685c2bf1a15352e28c8899058a35a2685c2c11a011bde1628d0b1a2e356437b493f80aa32b4653893f1985344e6c08c990d921a3c3438d730bce352c55f8b17164e0bfc17c851b0db2344a68dc6930d0e0b6402a86c9195a329c659906b1a3533960c08ce49b53374436885891b921b2418086dd16ce15b46a6483390661e426d2c0a10e1d368e6dc80a11a8536466cb80a11a79363e02a8cab014232ea6a0cd4104f609e46af4d419a8235c26c6c04d21b536161a081c89ab3356468b4d7d9b0e35bc3028d8e9ac315fc2684cfba3fe33ec6b74d598c0a340a6a5cd810b7e356a6a0c27f1ab51cbe39786fc9a7f357c1ae86c90d1e1a1c2f38d930b7e31ca699c341167534c68d9834b16c733bc5b14d2786822d8a68dc301058a2aea38ec6cf0e3934563648c790c6631d2689c6030bfe414a684c6c91b6235ec6e89087060234246de4cdda36e0742666d11d011d325e13c90de8f5f20c43d74c918d9210b42148d6098af01340478711105e1bf402f80050e1d) (ReplayFast.packedGroup 6 0x1b24658834b04be0cf459d425f80aa41ca12bc17102d2016402a8693195e35bc11c82310696353c15a833d22ce00e40cb8cf1055e296c83a8d7882d305c402c8169046a015466181ab060505a60b8805504ae05c402c8169046a0c0402a869304f608bc15a8ab504be0e7e3648b3b16da0ba451e42fb8b96473a13dc055231232ec36886c90d9e328421183fd16ae097e0d5906a82d305c402a8235195d01660b8816900b235c46c180551966064e118855680b305a41a7817100aa1b3c0c98cb91b0e350c6ba805906820c0401c8b411672097c6e086290c662d0c59f85fb0ce1097e01c91f90e3a097c3214263821602f20c9c17102d20d3c0c9868f0d9e08e411885ae84bf019c36886c90d0e1a448a5807d033a451c22d815304bd064e02a86c9195e32c465589df06020bec1a091f916822cec38e8643196e0f7c3318b351982106459983b1196905a60b88055051a05c402a825704f6064c0b89115046a05a212fc4d10ac905a613180550d921a3c3678cc3195e10d4302830116d222840b488310e261e8c403808f1b1e06d4653839f196e097c324866d0c7616dc83285ac84bf015465783010c0a2de45a58229069a097a1cfc43500aa0d641cf86490cda18ec2dc8cc0873f228402a8b790c5e0e7c25684630afa32f213dc17100aa0a340b881930c8e16dc32186650c9247e48c491150d920fa46ba8db91b4636b46df827b00a610ac1db808f0e221c5441788210f7a1e9422c90ff07390fa60b886470b6e190c33291f92312445411a829d80aa32bc6c78cbb196e330413d842900a60d641db9142832705c402a8193051b08d4659419382e2064c02a8257846a32e20c9c193069a095c6a48d7b06020cfc3764257a3820c0436e86ed067e35320c9c171231208d402a8caf06021c2a0b8c2570356095c0b88d2900de064c6978d211a3a348c34986870d220a341a582d11a620cf415f85550a9e2b345688583034e133a146cd2f1a46347402887331a4234ac663871510421d4c68e828d1a45095e0b88d290326348c3998d21069e34641ad809f1a460d0468e8051019a095c1f08d27057a1ca212bc06f04ae027c02890dc851b0afc14e4171832605c46ca851b03560a3402a8cb31abe1b2434986871b3a14642ff82d1069608fc83f8d53056a33d41578a2914a20b0c1708d070292245a146c1ab1b06357c6ce834b0db235c4349868705a214642198d5f00aa32cc03586c903de0a341f4809519ae00e483a8d9b0de2198c6cf86c5163a2ee416182e11a0e05244c346f196362edc1718c7c87d31464219827300a201ac3648693011e0fa438a825d1042335c3a9819721be0adc16d82e315350a366af827300a2015465986c90c9218f42db870f012a0a3466b8acf00720b0c03381491a0d1b666ce827300a201ac6cb8cc70e2a20843a981a71a0e0b0c8e2821a8c0700fc033451b82e2357c0c98d8304e601440358d3d013e146c1ae871f011e1c4441787430ece180c1a1828f0c92194c6cb84630ace2d8409f81d08c0734f40358d83013e357c02882730e3e023c388882f0ece0d741a78d9500aa32cc3648d9d0a3217fc11f8d5303d60d0c387828f0c4e2ed22ffc35d1b061a3c34386cf0ce2177c6cf86511a29146e6c18d3d1abe0d0c8e2809f00a2420a1f4c6c90a322cec5da82ff84a635c212bc6490c8505c60b881ab04ad0be619483e884bf0c045b3425784ae332c12f825703261a4c34382ff13921b646b48c9f05a20cf415f82f8860701546d7425f83260d2a0b8c25703261a4c343834f04be35946c38d43068205c46de81b505b2343416286f71561097e0c9825704be06d418142f996c6146c17c8c9486071a4c34382d9069e1ccc37883031a6e34e46a68cfd058a1e12181cb630a3601ac1a0809f192a0f846ac804f011e1c5c40487930e62181430185ff1932356c16281f115621abc18147319ada360416291ec8de335f48e191d08ddb1b2459d8b410a3218d63028dd085f3180c2ff82f915610f9e324846285ff1b646e842fb80aa330c6578cab0c0a0c041f3425f8326095c1a782ff05f6097c3d087330c6a1cdc6b4425783261a4c34386470b6e095c6b28d750dda069c0d582d91a1a24fc6de46ed9aea07bc0288d871a860d0404f908284af191c0c986930d0e1a4412b81a703560b6437686f10602346c01c9075099e019c0ed81dd16c614646a58dcb158a40e455c46f18356069c2db87331ab635ec68180510a3202ac1628cef23060882376c1930de21bb464842578c86192432385b703261ccc03586930d0e0d3c39881b505b22d8c3ad8cc90602333c01c8067023e334412b8d3722be34041a091f3009e2d043b683e121c1095e180806b00a207bc89e87570ea61f9441087190eba095c1f0808f2296027c0be91d319f933463998d5d1a0a4754028913d21ee46fa667c055195a32c46558ca706820b145584cc9836a33223adc193069e1a4c34386470c861cc40da82d916c616dc399806b0da2067c66483010eb6334412e8cce99a3014489e81ef00a21d5c3a987e510421c643ae825707c209748c5808e8eb71a4c34382d91aba34ec8ea875b19a933263998d6f1ab634e468180510682027c162872893bf015465789df19611cc60c986cf0bf619d417dc2fb0e610bfe0c9834f1ab60bec17f4cc7814610b40474c9d8bda))) (q (ReplayFast.packedGroup 6 0x1eb63aa86ed05dd1e96161853521ee14ca3d0c36506c61a6a3cfc05b21e214ca3ced1590dbd1e6e36c87998e6215c23cbc71f0db11e5601e806685af049c29942cf859e1a3416b4793844244fc1cd47918d8a0bca387c0510e1d1e3e0288ccc8f0b012483b47838076019a374c0530dd1133626684ce8f0309d48f941f184fe07c23bfc5e921091de681d903680ab0154835476d879e420202fc04d00bd016e026805a80c30134030405d809a01720b5c06b02d5086e028821a82db01ac0b6439b80a60e6a1ccc05307310e76029839c82df01ac0b7421f80a2087a111c05104450876028821c844301441104107809e041a081c04f02050416027810480eb01a403a4763889640f2158c6a10561123634f848c89171a7c24544898d3e12221f5c06f07d5121e34f84868ec30c6481a475d9052206a3adc8290fed1d5e41487d08d0b20dc3424753906e1ed23a8c8370ec11cee41b873a802b208400a474b90421dfa390c8210e411d264178ce28a9b20bc2a647418f361e6239fc79b0f1d1cde3cd87788e671e6c3a047318fe21fba394c7f10fbd1c9e3f887d28e471fc43e5471f8fe21eea38ec7f10e7d1c6640a88028e2f20543fc4715902a1ee2389c8150f59172e42185ca8e23210c3fe470b8f2e202a382c7970fcd1bde3cb87d48deb1e5c3cf46f38fca1fea378c7e50f051bbe40487e28ddb20243c046eb90121d222abc8310aad1b9e418879c8db720c43a546cd907e1b3236cc83d0d991a1641a86cc8c6b20ec3664601903e1a122ffc81d0d09172e40c8684802b1bbc00a45578dd600522a6c6e70029097e04c804d04bd14d60288c968a6702ac080c04f020114be364852e8a631b24298452d8d9214ca28dc6c90a59145e364853480b30f6402c445986ce0e8a1f4c03f20e90f8e02a8cc287c3015465e439f80aa32ea1adc05519710c0e02a8cb685ff015465842fd80aa329a17dc05519490be602a8ca085ef015465442d980aa32ca14ec05519810a3601c806684f7188c36a425f9a8e016a12bc8150ec505c615f81708393014416291be83271f943ca417184fe014441991ec82d30b0c8ed408f8ea620843c84059806a06bc01a817103660cdc364868f0d0e01640478b1903260a44120864318f2177c0b483568327015465382c31959023e02c80cd006a06cc0c981b70646226428c8d111ad235ec0948279058643ac8df4059806a05c40db81b3066e0c8c02c81c90e460d6a02cc035035205c40d98059066e1a3c343808e8393064c03783e10a3234446b48d7b053a09e40f791890c8e370c2db8da4811f0a441208643011d016602a8ca7195a0b0c02c4171a32e00d20b4c62f18e5023e2ef83570c52345202cc055195a32bc13c860502d2330a01ac03502e2361c1a586930d0e01640d682d31a1a47c46ca833d1562058c06682531ae900d602c81a500b21a4c34381ad05a605c41a582f9006a34f46c1808f1abe08c437a408f8686058c69680cd05860bfc558403580b205c417c806f02c61a4c34381ad05a603341a58b6307c200d411882fb0392023c69a82591a71023e67d81630d261a1c0d682d3019a0d2c1cf919f011d072669d8d6f0582097a047c04f0582023a01ac05902c61a4c34381ad05a603340b8834b16c60f8417c806f0326342c3998257006a08fc0d881c905b209ec0478d3719d647ac053812523d1023e04f8341011e2ac438a8253104233c4393828c84f71a1c02c81ad02e20d2c36886cf0d22467c212860302a609ec26791d723250b665b18c9b1a7635bc6c5833f0c02181c28b8ab105ee0bf436d9052839306b467e8d05013e46ba01ac34f035a064c349868705b20be40378163019a1ccc5b183e107c60bec0e48d3b1a6e34d4162875123d61d5c3f287190de6023c04a9201014e00d20e4c733035a064c1cf919f0606027c1a0808f0e2220bc8a5874302fa07221cfd16719aa35441308d6e839307240908ced04b233c2181c1931aba33cc6a891d503d643e414642fb835a341467f82591a050be602a8cb31962069413a834f00de06b402a8cb122d6329c655804f06820be465280a7024206c465f8433011e1c4438a882f10421d0c39381d10202040c15e854d16c50be602a8caf1962467c4e7428d814e0484080417180b2058c02a8171019a08d465981a502e2015465c8caf051a1814661429d8c6a35ea01ac03500290a3603791f923120bec468829c82e301640d28059035a064c0b180cd02e234b46ca8d5f058601bc6af8d411ae2437c302875706ba1f948c487191b2e3644382425784ae2d8a0b8c059157605c213dc68704f6058c06681ad0da21a440d8806702a6133c2c38c9305f218146a18dbf051a36ea17ccd4d1ba63734146c33f0d8a40da13dc03b0da21b248d4425f867e094c558425787be095c16082f91591095e6808cfd067e0afc5644193809e01446804171835a01546568cb9194e09fc1628169198606c46d7416980de014402a91891976363c214808f0e2a20843a988d1044607bc657405982e201640b48d211a3e01546548231234505a602c817100aa08d4654405982e2015402c8cb31ae205a40c98d8282d30154146405980b205c40b4825704be08c41a58303035609ea181cd8704b2355213dc693056a0c04181827b04b2355a181cd8b04f714641cf425f84ae0c040b4805900aa) (q (ReplayFast.packedGroup 6 0x13e436385e90be2239c30f808b1166191c4614ab58ea61faa295c61723321c44306408b811614aa46cc11311a71af426a48cb8d7a0b4a461c2910ce121ee23884a08fe7084415d46e78dce230c35288bb0fe61b1c2f485f111ce187c43d85370a7e2d2c46c88cb0fb611a41bb889f8f8e121a43dc8c310f6223e42d85ae90f71a74034806d0402084443d831d0c3a2196828826c90b71a3c36a43638d2a16bc2d6804b06c60e323f9c08b09ae13cc27388cb11a614fc3dfc471093d1b9e04585410dce135c45d84f311960e1425246e78d4a1b1c45d85e90c46022c2f888e708b619d414888b30a570ba4171887b215e223a200c29f05710c261c285b2811702fc035806f00d2022c46e86e711b214ac3658401031e219444f83090f1a1ca44e487f28e7b1af408982d288031ce48ba852b0d9601ac03686e711b201bc85084010a4514ae5b486e711b202fc34e806b00de01a48cc86d921421c744e4818f0a56232a373c6e7156a1cf434e806f00da2da48cc87110f7d1fce65688ca8f7f23943dac6290c191cf630886e7811623741bdc537061b1b2436a430980d601b41848323065222cc0c4c1e50699022e05f8189119613bc04587eb0f0e1f14244868306f61b2c186437b8312232c27780bf01161fac3e284890d021ffc037806d0dcd022e05f8189119613bc037806d01161efc412430d80d601b41bd408b8312232c277808b0ae21544469854b0aee06ec05f873d1936236435286c70bd21ed442d8b57091212343408373176a0c3407187f310f5328638e86d8861b0c3406980b1021a02cc43d852f05d20b7c36988b3111e16d41a886bd045e0b52186c6c90046166c2d685b10c3e07e418688e6976b0dcc5da851b0da632662cc85ac976b01bc034806d07da23944618615080e183c38887b28f6b1b240df82e505d62194447887b0a7a1af414f80e9056a146c34d836f0f692d5e3e687330312232c27786a50d8e022c2bb81bb017e01ac03487f310f6037c4328c99031d1fce17488b3117617c422b88e68e7b326c46c846508f2122446981958f8a15440ca4189811606242398471176a236446987d90a9e138c0cac7eb0ae1062604580bf00d601a40c48cad10ca06fc42d80e710f60c7c0c787330fe606542b882df0a96154444788d30e771af40898505099d062604580bf00d601a40c487330fe606542bb408b8116065627c88ba8117022c46586a5032a1b1c412882d0e761cc439e8b570a551cf604588cb0e7602fc03580690ada06260c4852b995a21920cac08b119601a46508cab11b21cf42a5856d0a5614e4239852f0a3612640ca81a51d8d06560248195082601ea295c5e9087a01ac0378069195214ac248852f0a3602c445d844d088e239c4618621084e0fb42d68041193f166c011473d8116232c05f806b00d232b4432873d16ae062464f87e88e7b1ce439990470fe61cf2656c0ed01c221ec175885a96af02fc0358069031e431c18f8b56995701ac037854f0a421ca43ec884b0fd61cf639e85728a573ff47738f85093a02c40ca852b02f532a603484970a8a151c7738ca7808201ea652c54f0a412ed6035806f08ca11cc5da408b817e01bc03684ef01161fac3dfc7c50ffe122434088e50c2e183a045c7bf011532861e188ba993f411c39e4c9b80d601bc4e484690fb6325e3e384888f7f02fc44f856d09de1efc422873c8f7f01ac037806d0f0e1f143ff84890d021a0c18586cb0dcd1cf60dd86a50dc60c8c19f834d11651b9e30788e4811713bc05f806b00da15cc2a788d916d2022c41287870f8a1224200c68306f70c2c44f408b89de02fc352869d01060034000808b00d601a4363837b031e219429e840088af0a441a844018d92325c55a86d486f71cf439987c70d9a123432a84010786115c1bd86e70f7d326618a889e992f1b2422588c30a7609ea64ac44b0c32101a649c0eb094520862cd882099231c448cc4c7388e6146a5dac52311b12da6189889e96cf187c36a4b63851209aa5b0c0c9031d2d5e42d80e710f52d2e035806f0a6e14fc46c89c911952cee59d91989683466414c8b3ba2ea0c2a59cd1ab0d8d2aee38a87dc95730a641854ab58c3e239a4e7c06f00d2273a4efc8271001273e2258406909b1fac8d885728d470dcc2d6430d8d7a223c351806b00da227c14d832f061a1cfc42686e10c5223924e4c4690a4524fe02887a9228243a48a2800b0439245e29d852c91431c5c2ff4899808a01ea421c3f307ee0d84837483f86b20efc41ec39b0e5e017a41dc02d01360f2c02f483784ea0d0489c8193066520d62a181a290671cbc02e4091906638940488ec2906702640498de4906300e403d482f88f2146a414c2c1020120862cc8022903f0b14080481d88f214dc2ae851a895712ac08345d58b9e175434d481b86d60da434d4819858a072487b821a902b1e841c6480b88e21272404c29f0569201e2a4827a8e1b009c1e2840300ba1c3403a4803858604023fec2c30a691fee88791048ff31bb43a647f78672097a335c66b0da91fc6048802700b51fbe2a286d48fcf03cc07d80b305691f961aa83988fc7012c1c647df802e019a3e8c7d10609072e8be81ca8f5b1eb429a47d5858614ca3e9c40300e91f468ba91988f970d7c3dec4b907451eee1af838c8f7312bc08341238e92048a3dac0d720b5) (ReplayFast.packedGroup 6 0x1c7c40b50fb80de01b43da4b7396e600040068832a1f30b0c87350f38d2e178a875c1270bc90176878805c907b1a6416a46e9907a1ba2873c1eb0435438e02380f89f070bb4174890a9d6b186c6284d219d6a34847c150e18a7e127a09cc1391bd9437e1dc9034a1bb18bc3148c04a1b72594761c5eb12bd1dfe761877e9d8f3b1c52482eb12853b1e17482ed121d1db67618e6d0eda39ca761cec71d85436687b8104a1ab07ac13f821aa1a714dc857c4730a5d429634d87a12137167c01150498d4a412436f50858b920e923fdc1270ff60b5a841c13b0132016a840c1f5045941de0228078a0e737fc0968f089b6b16fc6da506d8a92068a835c5450945416e23484869b7b07ac6de4cf399e615da81ec5810da93ad60c2817f1d6940e62578102a06f103483188e5071940d681a83c50796403281acff707a23fea818c185012601d280cc02f0306033a7fec5ad1c4f1a542514e239c42389c1d68e229f0b0eb47094ebd876e3af27bfcd010cb1072e09381cb00b53dee12983249e2318bc2e046fb8df61b1a5fbc09b04e61d245fb86fd0006016a780cf011ff20f4c7fd4f0187920f2c8094ee787660efc1de90049d8f0ef41dc83bf2045346e13c915086b71af468d405980b20d6a733ce6707fe379a761cec3079e0f448094ec3a0120f4c8064ebd87623962759c5970b5d1d7e34a868909a1179613f875e8bc3179434485e09d6315143df45298a523dfc0c18ec08a5306140bf8eb0882714a4209819a9d5b11c4373c5450dcd3a9635286de9be30b1413f8cd69bb7376c6f88dd5030237ba6edcea51bb6060c70d4ea5830a05fc6ec483d8026001441e4e778c3e16b2712c3b9076e39da70cc0c70919384623384869ba704c47034dd1825237b26e7ce07024a37c26e6c13b026e04b47804107844643dc0834dcb9b96405c2dd90189b9716f42df90309b931b8c6e2c7991095370e29e86d49b832d2c15a4dbf8b2e178a3d1c467216e15c43e787e88beb07ac3d187a90db643a43798207043e0b7c2fa40078e061e9c1dc8399000e01726dec2730e1d05a609681688dd31ba410e4dbb8a7a068a6dcc355075e0e626dac281043936ce48388f905d223d26d8c36107dd36be19e828e9b5b02ac0834759809e44e2385c36f0d350a2e2df806f0c0a07bc387821d0eb20a2c31dc70b0c7514c60b183d90a6136ae0ec8d969b531e34394851e8fbb1c643ee4da780e623da6bcc073064235e26d2c6a70d8d368e2388d9f8d7a1a6a6cec1130d7a36026cbc5430b11360623c851b1966135231fc6130a9e3604340867d0c12439436f43578c7e0d5a6c0c54f0c2633546c04d958d4a1b1a6c9c3211b1536463698d8f833e0674020807c96af16bc2d6804b16ad362e30e80731b1318d438a840a9b0f1af42654d838546036c15c4d818a9e14723b1c7970ec535f631385910c1135ee09d81410aed35e60c890a5091535de1a582850cb535d626b8373094135ce0f3834c9ae303146a4427b8a8a09ea6b7c6b50b22414a6b6c69f1ad70a6c6ac4d69889219626b3cd671d4a0fec74f4d6787fa0ffc7b3489f86e6227a6b2ccf30ae5358e0f3815a9abf0a446aec1e706a1356e82386e09ab30cbc69b46018c021c8c2434d5781ce1fca6aac697056934d669a86cc9aa714fc28187be9aa31b34399818e9a9f094c3054d4d87be14726a5c4690911352623384df0911351e35b80ff09be0314259909b0911351639b87cc9a8718d437c86589a831c643c54813902618d269fc291069534f638c860a907f10c441f4d3b9922182a69cd1590dc134de18987d09a4f18d437c865c9a47349c6918f2103063af2693cd271ef534d639f919c9a67153c28f4d3188f214b2697c1e1069934b637d84889a5706140bf8eb29a530a1432e4c97992e20e2475c8eb090d349e78881851d59348e0bf81811d0d34860c18ec69a3f47dc87881009a3b011403e4d1b822611c424e906509a1346630b86330d0a211468647d18c2e094c3e84d178fb21fac2b94d1581562fda689c06f08661d22688c27f2289343e07182ba9a1b1ab43704d0ba0c614bc24a85810a25210642088229a1317bc8178fc50b7e404a683c47b098a0dac34d4d0587fa0fec7444d038cb6340637c882a906720cc1cc412f9d2204bc73c4cffa2fe147a67ec04701ed33ee2ec822c82d702ac0b54cf588d2415a679c7310db133c605380ab1cf533be70c86051c212fde0278bf699db012c0114ceb8d761a6a672c5b30c460202671c4390b720e6a670c4b90751335e895810499ab1ca442587dd0e3218a4304867b0dbd334612986291f9506660cc86d4999f411c36f4ccd864646c2665c1e70a7e32c2426ccc109b2154466483230f8a2132664c46709b21222660c4671981331e2b98cc38e62212a660c4d9234a122465fc7c7108d32f629f86d4997714fc24e40fb88f214ba07ac0fb002e03d265cc6290dc132de34a85ac996b11cc24e4cb386ce0e92658c587195f06dc1a64cad8d3e18d2655c0bf19531a7c475848c9937187c33a4bb58c6a1be43304b698ea2203a5b1c04508262d5e1b0838c96971a5c2d948eb8e461b62045c08b11d5239e2a7857291cb14e4239849e8f6b184c3da48dd88e6128a45dc06900da2d8a045cb690116209434e86850c2e2392459c6250dbd1b9e1c284a2811722ec35286e711ba))))) (q (q (q (ReplayFast.packedGroup 6 0xd3a943c5551d494a1631785eb0cb14a0e8f482df05d22b42940c3a30bc549fe16f8afe8fa7154427190488a3b11b42aa87d30a3949f617589308cf718a4304867b0dc149ee27c85f1220549e62258073080d49de30d8c8ea4eb111c6c94c2f8c3618746175273837e3592667d1990d5a18bc2a88ccea4e31a9c59c526f8a9e4572936c2eb129d49ae27c8a689f3706f47cd526997720b9c4c3526781c21442932cb1d06562ee2931c6bb0b3e1a6a8f4d1e9178149862aa854f18c547268e48bb8a4bf0bb448d525d85da295292dc31914a9496618c8a52a4af0b8c585525585d20b7c1758924a4a7111c2b8525181c23ff259cc69d1671493e1e683c707763fda926c2dd15f5492e2848ccaa4930b7c57952478b36082c2d752458c3e165c2fb85aca48713e452e52418d721a6a91fc2e5143d48f615f88010eb6170a8f6c61f23d9439631991f521ca3432913c61f244d424e8498d94a47711a491cc46718b548de0f081a2a35746ac52b52358b1e16b2919c0bf056148c636c90530e460ab4244522f8c661ab436f522d88d223aa915c2ad20a548a618c86d8a40f15049035227a3da0fd2912c4af1d25488e26b9170a4431a0c158521f8aa21b7a90ec2e91389486e41587170b81172e14b86b50b9548662c886332279327e2da85af0712327a90bc4f914bd48562fe8674a28f1cc439387230d5e119c2a89146a4271aec16a521184761db2907c4791b0d23ae34f88ea9a931a7c6a486d8a41b031c47d5171a2e20ac2905c6bd0226133a6a4c7231a9119ce1488672a413116c2c4520788b61612902c45b0cdd480e0f38586a403119c244470b86da1c2a8ffc37714d147ee31a871923e947e62fe866ea3eb16443198608a3e701cc20451f180e621928f7c0730db21c7c20451ed86de0d848f5c5fd0b5947361c685b2a37346bc54391cd174946be8dc91aea3d30b6c59251e785b62bea8f2c8d31b0e044c28951e38b2e17dc2d751e185be2bda4dcc2df1371477e191834aa3bb13742798beca3b7111c67951d98d7217728eac5511ac9474e1b383f0a3a318cc68651cd85b62c228e5c2db1389472616d8b1ca38f139c36351c585d6252a8e1c0d90045470643389df232546ce357855522b942462b990910d8d437e8d98bcaa183437c8604c938a8a0e1c6494f019e02295a851d0a3061546fe17482eb128d46e617482df159546de17582e912a146d616f8acea3670b9c4cb51b185c629528d7ca4d05c628928b7d16f14a546b61718a28a3570bb448e51a989e61b1a8d1c6870da909561b78254a34326ac18d8a54a33f0b7c583519789de13cc5ff51938bd636928c6c2e91789462e27784f3180142a685486e0a31317c4363518789e629aa8c2c62f0bd6433a8c1c32b145d45fe54f854f225545e61748b9ea2e708042d951718d0612228b7c2e3145545b619186e0a2d7113467951698ffe203c32c51678d5a18bc36f4c4b989631428b2c44d14d1458618f831713cd312e3178c4aa2bf18a43198c06a2ab18a43198c7ea2a318a43198c4c986b153c2a88c34a29b153c63a514989c613e45ed5147890e12c41d685708eff11f434d476d8efe1db28a1c47d0232234a89fcc850a9e31ea55cc311157144f61c985c0a26b032466451318e4620b46ca512fa1ba302a895d09514d1449639186a9105a1b1a891c629219d448626d8c0ca23f13b426c8bec9a8f0ba46a34bad85d22eb288ec9af0636296288aca1b01923152888c75d1001443634e869f150d44263178d0ca20b0c4418f89d099af013c66b51038d0a20946ca50ff935e0c5452250df863e0c5c4f24d119a2228d418a899ea18326b418d8a569e43138461c4f1f9e3e0cf479050318192070c7945019816203e2788c4ed09de13645f84f0185c628ba773ca5914620b8c5574ebd8a760c326d7d1bb0dc135f6490890d05c624225a0c3111681354634f831f019235426a3c2df15a9344618d830f1339335627684ef14d93246521831513590a2e51082e314d9072e04c81ca84e309c414547fb81321fea4e7c6ad1e21001e04e800691db09d46d748df80a234421adc50506b5206613f881891ab10f486f48cd862a4302054c0a92031231e1df8ebc918b3b9c780463f8c5218fa3e9c61319a9025e04b87d29177119c6a348b58c32273a386c0970e191e0604f8780914700bc81848678c2635f2329c6c902f6007c1fb860f835e00d2136c31100d601b455c426b84d609b430f88ec84db1ecc35088c5063a184431a806f00d201b412b87150e3209b4204860f04020dcc2c785910b6217e4045426b8f6609ac45186528f6f112c2b8465384d601ac03788b5118a1a84369861100d2273c20388df087a194c2c681bb03ca1edc43386cd0e66063245ac8b504d6231c350861120a222ea45ac26b1169231e18b88b491471c5430888a3117b1a84188863490bb0a141a747b7863e219a329c26b118a184432988cd117a135c037806908920ddc20387b70f8e123484580c711aa141c42e465384d6142447782eb10b909ae462861104d514ae0f28d9684d71a84037806d063a14ac037806900da414413586530c6a1c5420348c58d421844037806d0c3e188c46288c7063a32443da4d49818e352243ac28506a11ece3d9862310e91ece03780690c2221cc30f88810892101c3d9871110fe187c87d8880a1fb) (ReplayFast.packedGroup 6 0x35c01153b985420a8c01153a987064ea29d7c2a5275d466e022919aa76f06d40af53b58d7a044c9d9c3a509a14ec62b08588a05f40bc7f886dd20554ebe1538022a75b191c3384bdda75a255c27e8bdca75b13dc277895ca7574ad45324bf780a22fda9d4c0ed273d4c9e5a2832f15b14b662238576986b154462d497b986a25ea966d2d9259a4c9c62453a7804607540b9819ca74b00d49d1c1a9274306bc0ce539f9b060ae41508022a73b2dec3198b76a737111c6c453998d7a11f4153869aa16f11b42aa90b6a72f151c821802301b2127a9caccd505d2485a61bcc3717814e4e0ea81a2a723044c90584d308f60e929c7c6e51a1a31dc2a78c80a71b249c273892ca717044c167538981be0aea9c3c69905a14e1628988d90a154df63508b40a6eb335490b82e905b64b5e96b8b08a42f3e445c78ba509da2f027c8d21709e613bc5c34c3f83c6162a61bd37d26e9260e19e833f1f2125ee61b8555187d25e64bc89830aaa25ea5b9c05316e54e0e195832915894e060ba852ca6ff046c469537d9772153c5e0537b963a2bec5848aeb21622c929bcc0b3016a1a6a9a7c6a5269d46568ca82d0a6ef2b1c5648acb21622b3a9bacb9917722e948588b8e94a3294c5248a51149629349b9c54f21614dc6240852ea6df158408d84d4a6db29442aa8a4ea6d3186459c53678c52425a9aaca9109ce29aa8eec4e714913d9e9aa8ba292fb25f49b34f639ece3d8c27a84df17e141e6421907892e7244c27f8a5e92c325cc27984f712c125ce5f084ff12e525be27984ff12dd30e68ee8be109ce30e25cdcb8109ce2e6a4bed36912fa136c4b0536b8d72177a9b4c4f509be2fb29b3cc3912e613a45f04f67987a25dc2748be49ec7259426d89809c1b3d9c70683b91ec54d9626881b509954d8e16f8adaa6c306b40ce52558aaa4a6291fc2ed14ad35f692a8d7d05da48fa9afc5430da94d763568c66a6b7078c2c6535986be0e9a9abc2490f2a091262cc46908ce316293fd27f14f9351e6a382e305d228ba6a3cd4714ad4d561748a849a0718a46818d94a6a72e8c1718b06a27b189c89e535185ce2a1a845d08b23314d3e35786b1162521d643a865a99ff1abc2aa846d19fe1b7a9a6c8450dc14d2e234846d1879412e2a3849e8fbb1f74825534985ca243a9a3c2e7131d426e35c869b0b3a426a9a2ca8b09ce29929a1c2ed12314d061bf84a299d333a425950a58d72429299fc6830a3d4cf60508122a57b0b9448f52a1a5424af2934d26915351d7614b86b10eb9479e8f38b98a6771af486251e988f616749204cc199822fc28dad1e9154546b68da82e9235946d68da8a50a3cf479c53c51c9a3922a6a55dc6250c15101655d84049ab7356c40646ef8e021bbc2ad52598d5e11b42aa8cff0dc541b618e925880ef01dc836498585ba261299cc2970d6e1d7299bc1630339331e66386e2a66b19f428f5333889633ca998c54f0aa23162997c46d0eb925e62a7855112f14a262a79288869f06ec1a7532d87be1012995c31d2459206e40d83aaa653112420252298c2e48a2993c4fb17c94c961718b22a64702e408e5321a62615c2866c3d92199349e14483191a4d4c7e1b9931d842216c298dc47b0d354c6635283191aca4c5e19f915ca62b0a24409508ba142147a0cac4ed032a422a858c377088e13b4858905aa6271cc440b531186ee23aa987c2890cb54c361919108a6170c8c69753098c521ac436f53078c521e72982c37721154c0e2a59298a6034a146809192a5ff0b6c5d852fd8b2e16c297dc1e108ad4be630f91e2a5ef187c2da52f58c4a17a446152f38e2a1f22978c61d0c2e2bda608c61d0c2e3042954c6172551068603e81a0a5df18a432c52ed803200841c652eb8cfa23aa675c59719d54ba62a5922e9a6711a46994c238c2e187461152e78bfa084c2da52e5863a0c6452d52d9a5b24b32971c4ef09e613dc4ae52e189f2310a75ac6171d694b7e30d8b38a5bb1aac3538b02a5b7166c10585b2a5b313c427a8c02a5af2c942768aeaa5ab0c7468c52d3834e419a90bd2d31739335666a8a6d154613b45434cd5a5aa335490b52d594ca13cc53f52d389f22e02968cb0109e62b8a967cec714da25941738b8ea59b263c4b284ed12ed35f69508d7ca2930a245da4f11a59e3c448a492cca59f4b4c96892cea5a730dc62484e717b94b4626e84f317d14b3e60184db18c54b3661e84e117c94b2e27c890ea593112c2268a5ca58f13fc53252c58d3a1a12961c4e314c14b062c886270c154afe35586a9144d4af64908a3305c2296a95dc3191491499e24e926709454ae62f885ed15514ade32185dca56b15442a78a888a3b0f7c28e52b38be2299a958caab0be229a2957ca650be22a82956c1ad02ad4aae3149048a553187453a52a789fa138c27c8958a54b4a9427584ff17d14a964ae84e712f54a8e2cd81fea5434a8419c925505b60b9c49c52a1a4aa2b6416e8952a53f0fdc21251eb8c3e47aa94ec38525370d841f852998c523a9293ec2df24f918fe1ef863e985f185c61747998db215442708798a52f111c27c85709eff3dfc6ca4c798c36185c63c52778c2e49da94ac6170c3a30c2949c5510d5e1e72948c55109c63714752528f8d4a18bc2f59096a46f038491b528d8d7608a42cb85f90bbd4a2e16f8b1aa51315445d3434f9a52)) (q (ReplayFast.packedGroup 6 0x30ca0b9c8411b29045e2a790b28213187c2fe810904223552084c1d50bfa045c0b98385021105ce30f845b0cde491432341098c3e17f40ea8549022e116c0ec9283248e0e040118109032a143a084c61f0bfa19d40ec866f01a2141c0b981092542191c8f18597045e4a020ecc1d90b1906560ec93b0822f075494185490c3e17f49238117070a1de42d686952386128a08bc30103aa444494185490c3e17f492381950b5a1a5c3448599022e008c9b881b5159e06dc16941178c3e07542a48195248a17f42d68599074a0c04289911125064a7c14681171e224b3c4628e5b27ae39ca08bd2470b5a166401183a50a26045c3af41958602075488892830a92187c2fe92470702008c0ca86950b2e1694165937102ee14b45b181ab27cd0b2e34486950046144c61b8f110aca0e9c96782cb0c0639c261bcc37045a500a0cac61f0bfa491c0ea928322220c041c080230a2615242d78195090205dc296840d259e2b3c9d78d9f205e0e9c3ca876c832b187c2fe924703aa4a0c88883010702008c2898acf275e40bc8018f11032940be63889798d7608a408c82d4832b187c2fe924703aa0c0488892830702008c567811503290b2e4bc8c3505d60bb49b641958702144c5679003074e159430f85fd259e16bc1b9902f0f2a0f843b6843d0c8e39c40ca897905964de48394e71a05640441df8e70a05f159456785fd0c3e0b3ca0382310eda1064323916f205e25e461a85ef05d64972801c47d1a131af461bc11927652cfe9d793bc860307542a485fd0c3e0c041c2925086030754941861f0bfa491c68485ad0d2a1a5c2cc93830c3e17f468485ad0b321a5c34a9245248e07548889283004603449c08173017a042c08683a70aca142c19b93731b9630dc8018fd31f0e3fbc815901106020ec4a098b3ea707008c0688177021202f29c0c0d10d2e1a54788810d02e602f29bbc10b05a94dd6089920b0d32232a9b9cc35278e4e0c7f74d0983aa4a0c30f85fd248e0e0401180d10a924e9a0cac5651e22142c61a8d0905d20652684cc371a124eaa950c68b0d1a02f2941c61f07124b9a888c5490bfa187c14890990daa19d42d68419081a50245ae50a58b2e31c635d8229250130de9f9928894a301f40d141d58c3e17f40ea8547248e50343bc93e5004603649d286d48ef316641c185ac83ab187c2fe924706c631c492291e30b2e1eec1098b5703aa1de419b803526bd1de60f2845683ab0e341af908927ea0cdc1548035214a46bc2859375159e0cdc61b81d5130629443bc4c378a162b3c11d822f00fa178433381d50eda502c05f8c3698e3503c30f93d918e13f5e14c91109307260c7eb83431f2931c630f85fd18e23304a079227275a4d7c11d822f00b145be77c8fd304ba3f7a6e5d28322dd34266848a9c832b372c6848b9f177606545d551af8a7a4e02660c5b50b5e16641c64c3794a230dc6604acf9afa4a82528d1af14a20b8c1748a2b145228849b98a2294a3294494182df159e4dda638c61f0bfa4b9c0228c71281d504e1748329146d50465c486331715503e30f85fd27e1503630f838b25cd502e956819aa81306a401a5407859e08bc2d794058d2e1a24169540380ce091a3bcc77917814d76352935ca803175c34d53ff83ca20d29f5c469091531c62a190890c3e1b549f5868f18e22d5c9d253fd8652248a3ddc5fd0c3e478c2cb822927ee084c3dd53fb8352055a9fcc1b10a594fde35d85e2a5af04440af5265a4ca4b5a9fac29127a14ea61c593a8a7e70ba495a4c71809203da61ad261186a31c29f8c45f27df191c33753ed989e18cc62953eb83c64d7c0cf86c9035e4c6e1f980349db7166c76d51db88f60dc28e6c6bd26351de69728a5b171e2e645d887790d42442e30e8447042b15443cd40d7842a035a868c43d21a1353e2c88d4e9683094c5a050ef84a609a25cdcb9b09ba13cc5c150e58aba03ea7e3c3df21c93ea687780ce85ff442c17f4fa7870611d42514edf8c3a185c5ca477f8d721dfa76dc61f23993b3630e91da9b3f1b246cf426584ca3f1c76f82611f510996766825904ca3b6a766cecd04ba3e9a6cfd3af1b3d4fa617f910b0069372e6e58b86a7cf187c64f8177033d4dc60bb93709b3f11e46cf53e5a3da0fc29f1c25306094f8602585aca7bf2b1c1728942812f00cc04b5073a0e604dc0928e149983300c6608be4a7a706bc1a64b5d833e068c9e980b1035e012401a8b4d86c2008a5a3cb47169a13cc5ae4b4789de2d1a8e6c019004247329eec61f0daa1a4c15a53d3804206bc02bc05700694dee1b683eea5a31a6415b519589461a2c34c904303ea4652932d2d109f24f4a61bcc3724ca0cac592854f26f54f6e0da8158a7b31b249af510d8d4244329aec6af26b92cfe59f85ef166546762578d1495a30c4c8ce4acf959e153c56853d7876239829a5c3f10a5948e69a592391881370e3648dc2a7ab05d429753d395ba2b8c2778aeaa7a3117c33a40d7a0ba4ee406b53cf8d764ebc34d5327a7064c9a9e3d3c717494f365b8855116c94f2e30e826e9b974a245c48dcb1f854f261af93b8a78f2b645a28d6d17954a9e14c8d36a54b4a9c95253c59a3232125a3c4f9168d4f0e5d2832916bd4f061948d18a77f185c4755027948e094c55640d781ae0ada80bd0171c4a409a9dec6bd0efd35566aa85aea777) (q (ReplayFast.packedGroup 6 0x159c8988d5303764ecc77f81cf0e8a458c39a8747224e01c49ff802700ea06dc869906302d606cc7858f1b1e0905ae30e83bf077a05ac05587fb024e0c4c31686b71672241a196c0530672024c0c385672262354c0dd93b31dfe073c3a287350e8601c49ff8069072228046f9857d11ca418c6fa83bd1e623d0c784843102d61fec19687489beb37fc6f6812b095a23fa500ca01015605b428a90631bea15f47868dff0776380a786c3bd077e3d22500cded077e3c321c8c0530672024c0c385672262354c0dd93b31dfe073c3a287350e86475c03893ff00d206d48698df320c63cbc6fa8a0102de0e4419887489beb37d41df8e011bef14646fd4df59e9a14647a24df38672024c0c38567039e1d1c8bd91311be649747004df380a60ce404981cf0e8601a421b874927b237dc13a827f1bea08dc6f953d98672024c0e7874722f6497601390829e37146409d89009dff475c03893ff037637bc78a83bd1e3215f478d8eff03660d3277fd25d1dfe12bc47f517d881a4a6a17bc53f22f9061e29f81bb02fa061c898818105ee105e20b8350a2fb06c42c34f33a2fa016a797cdf71e5e0efc79942f78ca60bda20bc6d5082e4f5e3358460a78f1aac3548adea76714240b04187a26206ec29f858d093214240c393c7070a4eca9e3c181030a4e9a9d9c07312d94eae14d8306a74f04ec6e881ad1bdd061e0dd853f0b1a12642c4854b030a061c89893a72322456a9d3c2fb21794b5609a8dd0a4bb3bfc0938dee9ba306ec6e68dd082430b241a440a7814e04827d4c021003e4972090c121030a00bc7d481d0a4bb0aa43d0514f8252337666e8100a26314fc0dd86030a1216341c2845708c11f7e3ef811c927f0d9c1d545f58b7a17d41cd4013927e0e6c00680130e1d441621d842f0ae13ed630f914e9e9f165c9d34d77815e0472564cd7715920ba45114d7785c60b7c5254d3f850a1982506c11302bd282e4fb93af2675281e1088a038c3e35524fdd3b90046034c15b49f78b3a0e842f149d188ce1374898848886cb187c108924720d216bc15c83650092034c01149bd8d4e18cc36f482f8d2a14b41b783f084b71a6434684ce842f0c8c4078d76829728440a58a0b042e1b4c30889e10d3a187c507862f0c4628344fb8591105e0a141a58323221221143ff860b04b63462417c5910bd618bc356865b1a06203c408880d0ffe1d6c82388670b82459c1ec83df0952152c503882f1405052e4f0814b04d3115c0d48d3e8297284434e821704d2165c2fc8a0d029626f416f89a9056a0a546ac89d092071a3415a47518e2632e22d1c3fb0cb1052e11486bb029509a610889a904d2284416f89bd04521aec30f85f90b46052a134c2690c3e283a134ca0b042226a4350826906464b5450642698c5e278410889a90c220d2c1428a110bd6274413482531419085e10b8751042226a23a8c21713c21d4450789031421228645085c092070b7c17589bd12060f5614883d48ea3441450886a505be0bac4de89030ea24eac10582130c363d3c19189fb045e0f524fdca1105d6240c16f89bd0d420b3c9c5810b1406008c3bc89fb1e220ab623382ac9e9f1a943508d388ea31d442fc8a0a8ea308fc4e88299220a08043a88845108e1dc441382b1232602fc26b815d13de044c2738a028ea308f49d943d7a0861272134c2010cb6203c3a8831d04d1085e10b89e087ab076c1abc3350691085e50886a5274a283c9d583d506ae491c2d785b50b1e1a5c2cb85992196282c31e89a90bd63ed416f82af137a3d3c0248023015e0b5416982170646170c686871710910d5e1ea93a5141e28442f485f914160d5c34a86970b32432c50689a90c260b7c17589bd12060f5c8c28d030e270c8c92e43d793de135c27393b514050d5e2fc8a0b13de17a450793ab0b661c4c9e389f70c32112498084f307ae27ec1ab803507060fc29e3c3730d4a0c241c0838913f613cc8c286c7104a20ac3e2871720b6273c2e18a0707260afc5018d9f13791c4e2fc8a0b0b2228322e2c44925090f5e27384f3140627ec238838b07061a6c9d793b9137a0b7c4d443d5a74a283c9d58a110d4a1a3434490cb0b5e16cc4d485e90bf20dcc16f82eb13de282c4de86bd1406139c1c991850d8e20ac41187130e2e1f3c1ea83d7139e171422885e50d0212d29d9d1df2211453e148914ea75718a450653a78bf216ba9d2c29125f217f49d648758c521a941a683231972212437c8874a2d345a4304464f8fd621142b8864f0dbd4e0e5958bc705b62aa232bc04d0cad4e0621b8db8a6e710c41ac8398a15f14e485747ef8c421fba3b1c6190ec511be053846f09654dc614c8311060d4db61d99000a6d3032424652e7853e432a950c4671a5b34b4363525d850a0d2a928c61f25cd344618e8d108613188c18450e58a6e439288dc53d26e132d629c8cb49be301446f84421809e446a20fc4210da6107a91ac2bf21a920ce13a9139223223b2008c7550e06016c002821c800f049c00383b920f618b400880031065478e0358d14a32f116c1f8516fa17a2ce2888c0490719414e15182b6a05f2b541768934986f187c2fe85ae96c7142487048c5862a1a12420c5eb26d10c0628492028597070c2b942ad90721f1c24488eb055a0dcc91a905283b3465c5f084f9188906560ca8c8f0c3230c20cac6130c2a) (ReplayFast.packedGroup 6 0x414749872b036e446437881ab1d0e39f419e878105e61e44352861b212d36e626b8db91d1200fc11c8e9507764dcc1cc8e8d06a640da671c13104e60b0c86c90e68e0f41ec08246f7801e086a2fac2411d0900de1aa913d085600dc1cc81a71cf206ac9124037806e1eac383913d19c637542fa86f71d09338e04e805e8def450421580530146338c0d4914504ea3a1a2fac5011d220fa47448355227a10ac11d8e7f006e17d411a8e808a0344f496a9241259a0e540d38e7903563a4c2b491630e5a1b1409886f70a014b3689e842b259a0e7296ad13d085649041cc92cd895a49760d38e78a4831e9c83d9163835606a40d38e931d0e069473c8cf105821ee28acc1ab1d2544f61dc83b5075a3754898ce9107d23a22671c06d1d0517ce2dc8e89076217cc67150f3847639fa379c1af1cf507be0f78e828be71ea437985f2a1df096474144c79d2e0e8c2638e9303661b747434f558dba3a4a6b0cd6109a92f765ee8e5b07723ffa5eec3ad076639a24b8d2cd17ba4b8c27f84f912e125164a28f5505d60b9c5cc4f5594960bb453c4e298dc21a949c747d186260a6c3e844c5863a0c4c18c8a348983130426281fa9ba7374c714812d1ea9374e0a08dd2a1a72e944f480c914b542869d788caa13b046c35e84cea0c714f49ea494592da244417489449e6f341479b5035a06a3d041ff8e8ea06b100c1fd8e8ca017049c0824f7d86aa338a7bcc43b0e913d3602480f89e8b07742c54f3d83ba161a79cd3fd124922ce45986709e670cbc6e44f318d42364a6e7c16719fd32fe65f905a9b9b373496a8dce9e5f0ee41d68e5c9e570f0c8044e6b9cd60efc8054f1d88e2490278dc1e706913c6622585769e2b0c7403980c90321348623384dd091102b669080ac9e1f185447548cd99422332786c68d0d2e1772785c07308153aee2f483bf20690f9675d81831ef105960b283e49e0b187c9d2452983063ae2053c529014d3bfe34690f29c1314dc2964cef99de382271dce3b0c0a39122f1c2290bc61a5c1684c9f8c46327a75fc021003e0aa2757c6230b59200630a86a108da0f7c99c88010c11389e2a283851c4e0c22755c6150d09385623f8ad9122d381619086849c070b0c66e4e018ada07426fdcb8f1bf30b6c5754df783d6087a6fac4f309ee243a6f9c1e50b0d37be12083509bdb08b41214ba995160ba45d44dd1807205826a6c2e914c134964ff80c71361342e0f0816099d3094c1854ca38d620cbc18a8d388b47189c2d18866967f11245da4527897211621b6c36d0a4e0fda56cc1b10a35280618990ee92970ba44a549ed8a8a0e1424e4901967e008a47ec61f23f11fee2f6913c8fef013402780531c1d1e4e369819e8e8b11c439dc6bd0226134239ac54f1d491c863578ce90dc51c6e28484a48cf7151c1eb4039807201f233bc05706c200d2247c4710e75105e6a9853f0a060f76024849c87b73844233909c872311b46a6435982260572196c6230b690c0e05880b50a5d0bf62a384a285ef0afc0e9424d830a05fc7554221857e2b620e9c27f0441073e3459386839716f413f8792830f028438d416f8c2605bc38c86090cf619e48ac416f909218d433b86e082db08a4122416b8a9e411c85093350dbd04ce34f8684819f033c0c1817f1d7d033e75781851ef9029e0538e8a805f00bc74040ad9d223c640c08f28814f3c940c08f14805f3c3c0c08f1c800744c40178499014e000c03ac129027604fc70a4003814e06ec0178187012644c419c856703a61d1c3a2912722c602b4067813302d6000c9f4816b1979000e29f84990b1a05b423083f900ea000c36a83e105fa0c0c256810282db163433686d507c20c0c1dd829c82d706ec29f802f093216343678416826706ec29f802f0932161c2b091d6819f029c0dd802f093244c40af8187037614fc01784990b0e01c447d81b1033d02b629f81bb005e12648be858c81534de407840a7837600bc29f84990b1a029c29f8499082e1632053c6c920c606cc01a402f815a04d40499131030e01c49ff80ad005e12142b38339014e04cc0dd853f03a61d1c3a2872122c6033c0548075014a0fe40b5848f02da16240b781b31a4a11820b7ce0502f64a6c28d416d836a06c4702416b8a7e161c17b81b51c0904ce2b38339012602b4017818702663ccc0e940ad830e02b4013813b0fed02b629f9131037602b42c481b51bda14fc898818703764ecc056807127fe05ac0b6838511f905b66fe858907f20ff46fd855f1b6105ae07e8dd0815b44c40c3807127fe06ec9d980ad02d604ec47d416b837605ac2be81b51bfe37b409588fa82d7354c29f85871c02123c8eb89eb1bf212bc6f681ad1bde434c6858df713d902b60dd9131276601c49ff8d53030e159c0568163035a0bdc2be816b27b237b470084af274e23fa0b5c1ad23ae37e47818027039502b66a991d70376024c89893b300e24ffc0c380690672159c77f81cf0e8e1d143a19163015a37e4013807502d6434c79e90631e363ce20b5c3f9009a14fc2be81b5093e239479d8f0326f604f40558f3912020f741ed80150e92093479540ad8672024c0c385672262354c0dd93b31dfe073c3a287af0e6a01c49ff832d064605ac056857d036a37d2056cca321a6380483184371bf60d6428c83eb02da05bc0568d3682d70cb419c8093030e)))) (q (q (ReplayFast.packedGroup 6 0xb5c11990811d2a16dc1dd8e93086e4514006872e890708c416b4435836606bc0db8e7919e240e474943978dfa01846ea823504623a1416bd0ef1cfd059613b84ac80c3018474a823704663a1473f809b222d01860b28e85045e39fc01583952106018473e83bf034e3a2c73c85d901063a5a0b2c121013620ec89991171d120f4c1df8e7f1d223a2c84085d923ae3a5c25f80831cf1048611481211baa059411782331d0a3a5404d83970dfa20ec16b9132872f04840b282331d2a0eec7498dd5045e3a1404d804d057a443c0cd82cd1d0e39f41ab833d015639e408d810f129221542ac903682cb04846ea8229057a39fc01590ef1d0a08dc74a83950dfa443c0cd8164872b01841e582d7877e3a248328e8a82cb3a1c0908e7f21de3a1411b8e951baa00ac15e910f059a39f404c833f0156420c73c87030236043c37586ed03a21e442b38164859b069c0d28e790a6639ea0cdc1a9036606bc73e82d71cf104860908e790106463c74b41658a223a42090c231080208a415e80371cfa08d47428343013e39fc66281b3035a048416382cd0236043c7438e7b0336214c486894911f2206c42a894d04ea3a2c1cb8395106e080c102816487d317d474a43bb836a06dc0d58e79015639f209ec1a7027e39f2097ce91025e04f40d38e7c873b14fc251436d827639f40d381cb825a39e20dcce79034e04ec73e4083810606a40d781b71cfa39ec749836d00d6049c1ce8dd481073a1c1418083006e08e411a8e7d1d2a3a1409483410ca2027c160828f0ed2449c2998e7b0dba072a041ce871baa06e403580010012020c73d81a51cfa049c02d86fd221e20a20dccdd5025a3a1c0dc8e7d03563d520dccdd51d0e0a0c07e81bb01563a5411b82331d0a055c1a48e7f0682444c0dc863712990db60d781b71cf63a4c035836d073b10ec11c82351d2a3a1413b8651013e0d0c3ac9119051d0db60db8e93087606bc73d806b1baa026413e919d073a3a2a0dccdd50156444c74a84390b9a3a2a055ce87058202ac74b8dd5013206e473f802b0f3e016c73d86fd0362443c749900b094e12bc8fe8e8a837302ac74b8dd501323a1c1b68e8b077e06e48998e930dfa06c488782d785ae39ea055cdd5013202ac73d81b107573d54743436d87d20af46ea8099037603f474385d9045e3a141a4815722520d044a691190de20bcc2f588ec837302641df84af086e2dcc13a822f1d0902ae743827d01563a2c21c83ba815706ec07e8163037201ac13e8dd5198a02ac01081f5098239fc1d585db222607ec21a836d1d1902ae0558e8704fa37541dd84351d1a120c73f802b05821e7a256c651051d120e1b38dd5198a0fa415e8d1f1d12012c8328b4d275e174c9de83a287d306ec07e8e87045e3a141a4815706820b0449243bb815601ac160842084fb09f4741439d80d6478c6c684a7005a475c744439b873a17641cd439d894e00841d5839b873a3a2a1ccc09d0276380205cc2c70d361e8405c904309050d5674483550be5088e01b8e7d014204a411185b70b7e16f474b8e95036e3a4c0d784af1cf601ac68a8273239e3a12111c1eb043e088c3aa425983d636d4873821f1d2e09cc3328e84844700dc73e812920f6041408084af039633c210ec2c103d609fc10d8755230241ec8a280090201052616080371cfa04a40a48e8103d609fc10d88190eaa39ec83d8105095e072e0d88e92829308d4280410786e608042d8404f846a0d2201bc6451d2a003c0278e8b046239fc01b8e8f0292041c7488583065a117a0aac2c11cf1041e0a48e89009e3a2c0d48e8724ba0b040834149801e08d474282311cfe013c74581a91d0e0fa43018e91029239e416084ad0731041e25681070e5a1eac9c09158809f069c8ac8e79009e1cac378800f03523a1c3228e95046a3a14160833d04463a440988790809f06a474381a51cf633c4160804e801f072c7488155001e3a2c83a87951d06006c73f83a504b218c4742400fa4ba3a043228e950b7a072c74883e91d120ec41aa81ab1d2610dc1cd87a921d21e9c83d82c3043e003c3dc41cb9d02191474a821d1d120f1c1dd8e8b06aa06a474381ab034e3a4c73c8437058a072a1ddd25d0c8a08741dd879500ce006c97e83a487773a04741811f0f4a069473d421d8c8a3a5430186c51d02052473c82c3043a3a2c2de83bb095a30245758bf11dfe4cea10ec603029239e408f8e8120ca475c74185b7094e436468d41ef83de0872322c23f1cfe0904280d0ef1d0900de01b8501226118c61f4823b04824bf2255ccb31d19088e13a833d0446375404d8169025a3a048949119051e1924741806d225a18c474b85d90c89088e142815503561e540338e9300361b741d28e970b9217641224107895a04c4082404f9b5a12ac2538e9120ea006c1d1400b809e0b14005914522ee4604007822280170024005810680c710b403150d98eaa41ec16181048ccb16dc2de86450cca3a5281bc2750e911cbe1df839b0e5e44ca676c7a119d936e6873823f1cfd338e2db88d18c921912383c34303a10e760db92248733338c74081310e0e0e64042808d04ee041474b907b0e06445c6ea8db91d1e0ed4468839c8e0f1c1c3d3439999c63a0409883991baa026c88b86fd221e04121ccc131206e10ac1da80a30732003466b503782623a3c6dc8439086e) (q (ReplayFast.packedGroup 6 0x34740879521aa39fa003c0051d1e004473e80a10856004c74381af1cf6001c09491e2800f003474082731d0a004c74380051d1e004473e842b0142001c6ea800d1d0208ec73f82c30445004e0028e8f002239f421580a1000e37540068e8104fe002c2de8e95047e052473f4011800a3a3c215800d1d02003c0d281ab0352375473d8e931d0e027425781f0800b004c0128e85000a37540068e81002239e40d98e87246a43ca008c021000a375401b8013004a3a140088e95001a3a0407e82c302b608ec73f81eb043e014c041c01b00cd008600980251d0a004474a80051baa0034740823b1cfe48d40f58e87036639e4161821b043e096414085b700a63a2c74b801b0752199c36b8462802700146ea80371cfa00347408cc50eaa41ec37680831cf204a400987d505863a4c73d8101020a06bc05284a7095e3a1c1678e8b067e0ea41d182ef00420da436e82ab0552175474b4083801a3a040d98e87035a39ec0028dd5006e39f419f81711d0500960028dd5006e39f404f80111d2a0034740808308c6159c043811f004a02340558e87068207443a3874b057e0bdc2f582f28157047c2b380371cfa027c0068e81036606bc73c8cf10686380a046c11f006e39f404f87550dd61c1a043c08308c200440028dd50c061e5419640538b6e16f402940838c920092029c3a51d15009600680051baa004401282850489009601b8e7d013e003474082730f2a047c1a1828f0ed21dac89391810dd607440098e930ad63a440a68e7905861bdc0804013836e0eac7434011800a375401b8e7d001a3a041208e8504e6027c0028dd5047e39fc01b8e7d001a3a0400881291cf206cc0d681b5004a3a1c73d8e93230201ac02688de8023003474080831d260134009806b001239ec0d681af1cf23a1c00882c500a5020e04181b51cf1020e0d88e7b036e3a1c0068e81058a0724029d0f700a5013621b804d1d15014e0068e81000a36e46ea4013800a375411f8e7f001a3a040288701227241ec8748025002639e2012c00d1d0206cc74382bf21cd004e0028dd5047e39fc0068e8100a2004467881af043a3a1a008c00d10063a02002c00d1d02004474381b3035e017c73c8e7b000a41ec3ea4005800a3a540088e87036e3a4c02f81af035239f404c80251d16013473d806b001a3a040288703222e39fc0098700809b10ec2198e97009a3a32009c00d1d0209cc009402580223a1c0d78e7b00d606a473e8099036e3a4c0d98e7919e2017c0028e95001a3a0421b84af20722fdc83d8e850e06445c11e8e7e8023001474a800d1d0209fc0128e79035a06d40d38e7b1d2639f4035809900a60044742866d067e020c3a181d10ace118a041c00d1d02014468987491d1a10ec21b8e971d1601361b390848023014c0128e79034e39f404c81ad1cf601ac0da8e93000a3a541a0801103a2159c231800d1d0209fc02886490cc61e0474b8f790ecd004602980251cf2069c73e8099035a39ec03581b51d260034740827f00a21d0c3758749002210dc2db804d1d15014e0dc802586da003474082c504fe00941668e7d013205a2012c72b21d2003474082c5000a3a542f290d5013639fc009c23d1d0900160068e810026026473e81a7034a06a473c8e7b1d0e0b141b682cd10321cac83d800521d21c0c1ca85b703a5004e012800d1d02014c74585bd077e004c13f8e8700be10d4030d0f12265014e1b6805280bf06a40d98e7d024e39e2029c0531d1a01bc0068e81004a017c8fb805b1d12001483285b70e1e09e4741405f80de003474086fd22f6443c46f8e87036606bc73c87d51cf5014e0068e81196616dc0298e89005a0f2c02f86fd0f62346c7414053881a474a012c08700c23a4c21b84331d163a341b3802507963a24206845f232e1182012c08700c23a4c21b8e8b00a61bf42198e8d06ce44cc02f812f004a00b47448459081a2d4422f4061801a3a040da81b7035639e40308e8680a71ec4046800d1d02014c2db81ee80a7443c043800d1d02014c743804d1d2606d40d58e7900c343ac73e4053835206cc0d781b71cfa39e46788e930c5a10cc253893f1d19013621984aa801b00340268e7d006e069c0e58dd4809b00340308dd5025239e411a8e8504723a5408f860300ce006c0268e970ca20d542638e8a809b01846ea82310472003408f86031d1204fc74881291cf206b473d806b036a3a4c11a81b31d0e3a1404f8e7f009a3a2c0298437020e20cc2e888d080c304ec006404d8bb212fc1d4400d872e443c0068e85046e08d474a8dd501060eec02680611d0e3a4c381917b0dd6048473e8099067e074405583990ace39e474781ad1cf601ac23186671d2e09f421d91448243069c0aa82cc801b003404f809b020739f401b8dd481070e5c8878121036606bc21a8e7919e23a2c04181031d2e0e6c67d400d801a0d0c19e8e7d03523a1a006c397221e00343b4876b22f61bac0308dd5006e08c473e8e7f03a20b5c0b28e8a85af159c01b8e7d050a10d4743834907563a4c2b682d707ce3a3a1d5c1b5036239e4678882885af014c01b8e7d086e15ac4198e9110aa05240a68e7882cb04840b285d91d2e020c73c81b3036a0eaa0b2c22d00420e92006c121001a3a2c16b81f5046633ec74a81651d2d00362418dd500c245ec0268397221e048421a8e8704ea) (ReplayFast.packedGroup 6 0x412442385e90eae19d49f7855f0ac206dc54b8a8f08da12c41c7829114ae0b8c51786bb0bc515a631285430a6e26b42b08a8f152e33fc0b38a428ab706ac2c6453389ce2ce2090c1212011149e1898a428a33184c68145019dce140456b82e91661140616d82df1799133616f8b28898f131c6468633191d131e314862f1915130635c84d0895f164431985c2895b158c83144ab864201cc828826e890702dc154443b8c3a381221bcd5b0cb110d621a84e712dd10d621a84eb09ee2f6a21ac95709ba2562219c4730a061574872881d06c210b60d684cc88574b4c2c340f78092126484480f688530a6418882b08843187c2d7440587be1f7430443fd8072055a1f4c3230a964dd21f3c53b1b390efe2b491668777094c55c43ab951e295c521825f86524692093c12704bd0e6e27c84410aa6424a1ccc47911b232cc1a681a50a2d0e5e85f8395908a1e1c3ec933f060d0e4618c8313138d0e1e56c817a86df39641fe8e5686db359c7b24033804e00c40198e2e86ab006400e80f286833e2475c82611f150bde0cf804103390b5e1298062809f013c16742d189ce0e4c90d90c2859b14fc073849f0d3211d423b905d05710b163058d4106090a3e56c8d3085030c54466427f96960ae213ed3b900ae1a6a13cc6b9045243149c581130d3206dc267427384521aec2fc8213141509666e591b48447153c68b851e843f2e3c57582db14d908762dc84b0843713bc59c4219904216c20fac44b0cb107c61b783f483df11c423a8c7083a716c434b82b883970e1c83541c98b3a0e842ee41b98d3a204a0cdc36107ed05c629f858c82d310f42c541658892350a0aac0c5192d052600f801b01e105060a080c5018e26ba0a0c9fd01862a1209fca1b01862aba09ec13d1e0e04dc709413d824a04b46fe4139a66231ba097c68b0d320b4a095c6a1168104865ee83c51cc1041e30a83df080a0e42082caa50bd62aaa081c0751ba502ae2fe8364811b11c44f640898a0a1efa043c3210c3a47ba041c3210c3a47c2031c61325810186100923280bf094c14d832f06260c1202ec54724cd014e1898a3e80a34d840ab404d986a1b7a01bc6970d120b42012d0730262050409c4021885a1d22006c09f0019004e79c832b065e24ea008c1f519d9003e3d887fc801b09dc8a2400b8b921902004c4610a82118a003c5d1280100162178283228900060068e81000a3a3c00980010016375401b8e7d00123a4c0da81b7036239e47438e7b19e209fc162806b000e1084220800e800f002474981b51cf2002c6ea80371cfa001c745811f0256019c748801b0f7900260058dd5000200147478013000e3a2c0068e81085a004408f879500ce39fc00d803f074a3a242db83c3001236f41f44011800a3a3c0058dd5006e39f42b6842d002600347408051002239e40d981ad1d0e39ec13f806b0e021bac19f81d080230014747842d0026001c745800d1d0200440d78e8704fe0b1401085b7075232cc2538e8d00de335a008c00d1d02002c6ea801104e63a1411d8e7f03d639ec0028e8f006e39f42b6842d000e3a2c16187d50e561cb48748705043e16dc1d48cb3094e3a3428c855a802339ec0358cf1000a3a3c2168013001a3a041618420801700040028e8f0026001c745800d1d020f3c1e283d11d223a2474a906523ae1f2c2db85c9094e12fc7498e971cf201341b682810016478c3798e8680030014747800108523a342168e93000e3a2c00885271d2100460068e81000a3a3c000842d1d2606dc74381b51cf20b140d58e7d036233c4009856f0256003e19f8cdc8003001474780130022003c73e80011baa009474381b31cf204a40db8e930ada06bc6788e7b001a3a0416187d519ba1cac1a190e91d0a08ec6fb8e7e804b00147478013002200046ea8009001e39f40038e8b001a3a04028827f0e021bac0108e79036a3a4c2b6833f03a2047c01284bf01060e8a012c13d1d2100860068e81000a3a3c009800904fe272a004c0051d1e004c0038e8b001a3a04037806b01123a3473d8367035a06bc73c8e870016129c1d14001801e39f40028e8f00260034740802100d600040048e7b035a06bc73c8e87024e017440f4021800a3a3c0098011001a3a0462b827f1d0e06cc0d7805f1cf239ec89986fd221e1f52007c0051d1e004c0068e81001e069c0d48dd51cf243d47434013813a028408140118b6e00446ea80071d160014747800d1d020e941d48cb300360d7c1b484a71d1a107c033806f1a0a047c0888e791be23a1c0d781b71cf6145c749851917a100462db80071d1600441d28cb306be3a34744806f005a195a008c00d1d0209fc10c8e8700be01840cd4007801a3a040038e7903663a1c13f80051d1e069c73e80a1002237541dc842b0dd216fc74b80051d1e001c73c81a71cfa02840d68e7b00d60034740805103663a1c13f81b51d2600446ea83b919c6018a008c00d1d0201440028e8f000e39e40d38e7d014210ac0d68e7b00d606cc743827f228a46048a08011029a004c03382bd007e1f7c74484a7075a1f92008c0051d1e001c73c81a71cfa06d4749856d1d22162c00883b5095225740888be880233a44003813d1cf1001e0028e8f085600347408051002239f40508007095e3a4c0db81b11d0e39ec678827f058a01ac8a284212302047c0938dd50027))) (q (ReplayFast.packedGroup 6 0x2a7c1cd8a5707562a0c2778da510561be4534844d207d18b6324862c8757192455692b1155a03f454f926b0cda247432480fd07362ab454f8a571b2a2094411904714860eac1878505011a18ea336caad073648fa332c5511b91198e31183850ef239dc34a859b05fa324c8e1439b94d209a45558aad01fa2a7c1cd8a8f0aa21abc84a45e586e6364a1cdc39b155a0b2c2f289ad04d22aac3318a9708f2418a331c6a501fa45fa186c623061918ee5558a750c321a1434e8aac8bcb09a455686a50d3a2aac2f288270bb917ce8b285768ad729a407e8a9f0a7614e453a8a83088e15aa2e7c4790d7a03ec28d81ad23da234c6c085cf248a4be402593ce8bc71544197915c87370e6c534457f8c3e4fba2b4c54f1b910e6e07e8a9f09f22ab21c7c62f086d0b2e2a581058d4a04120fac0fd22ca2a7a0c3c6251f69041607e8a9f155a49ac0c38a57020a178c07e8a9f217e212c39882cb0ad1061e0c3810501fa2a7c556869d0a4e432414885731aca1fa430890471165061e0828187155a29a455285e901fa2a7c27c90c3209205cc41686250e62494c53a909303ea178c52b41f5887a188433941878bd2192407e8a9f10fa21fc2db8a69155a13e46ca882d0e6205cc824828321260e6c2b9863b030d075630c81f4820b2ab455580fd22562a7a07ec04f1559033634f8c96809f013c48e80cd071e03f2066c1b5019903f6027891d05ca28bc0ea80fd020a09e6321928c81fb013c48e82e5145e03342a581d50cc62aaa027c6a5019a152c0ea8aab009e2a0c33284d70afe17cc2838823151e4ac436b904708ce05cc52b866d22ce0c8c8c180fd04f1199606686650ac22a3a365c1b7031119960278a8309ba1b2c33286d7819a152c0ea92b1232205ca332c6cb009e2a0c26e8467019a152c0ea8a570cda0b8c07e8a2f25621992365c04f150613740ea81e303ce430495881d515561a7430d91028cdb295c066854b0bc61c82027c04f03560332331c17320920c8c3178279859e08a4552404f8a1203349db8509009e28bc1718ccb14ad013e33181450a1214fc066854b03aa4ac413c8335009d09e65348a570cca139c54786bd08e2134413c9065093919960b98323067e260c16782371f41198e28480cd036a056a32bc0e102c1194628490aa8c8b059c84546418a86427a28fc4691a96147c05f93368b87165c184458b8b2e17e47a782290d7616b41398381250103360ea8aab0c362ab42c5891d03aa2aac2e180cd09ae4c0455286411b2a20ac37c86450cb1172619491b282ab1a7c0aa40cd955a170c2e48a570bea26b432080cd0b1624740ea8aab0d4a195c32890bd154a0e3c98046518b1624742e48a570bea26b42e186410ca1195e29f853715062a5c27b8469018a34b2328c32103aa2aac30d869d1a8619161728625251a28ba320c1d50c5917d62a18df28b93162c48e82ed1559162e2c585f5151e141c2c381e714ae19049c885c88c83295c55682e3145e482c089904c8c5b4ac455645f5955a17d478086af0b16170c0ea8aab03ce0c042c38a8309ae29a455685f12312209441588230df2411c35781d5155618c4320818906460d4437182850aaa198454b86c9217917d62c585c303aa2aac55685f5104a20ac37c862d14ae079c1808a83256218c419a81890c83033485e81328c631b2c69f83508c5b1abc55685f51046411c2f181d515561b848848aa50c17189494645f58d5e07545558a6909ce46222f9c1d51556135c2f2d18914d1175665a917d18e5162e2e181d515561b4c29f85430a822a0c4d68a750b16295c0f386190d3e0d4414283210956362c5da820106e617a42da458b83aa2aac2a08a750c3214fc541869f0a6e2a5c2a189ad0636466482385e3236644245478aa50b16172651782e31559162e29f8a830a8229d42c582788b87075455585c3087a17242e885d503ce430452b81d51556161426b850914d22ab488685f12206193486785e38652290a2eac43d03aa2aac2e185888ba3078c6cb45c9887a24742e88a830a7e162455685c90ba22a0c29f81d5155610f42c28a691922033426b8aad0be2140c54786af22dd174621e81d5155617442c285c38a82170c53a45d1923a10f40ea8aab09ae175453a85410b122ab453486a52312209c2e8869f0bbb0c8430d88388bab07542e18aaa8ba326b42e4c1e5247d170e2248a688b17135c0ea8aab0a0e29a45568a8f0be2449498241d583aa2ab2215c42b197515b63dd924483ab29a42b6853f150613cc0ea456d821203345b34219841608621c7c4ff14d10c0629f8300819b26b436480cd1486059c54b41d5871e15b454181d5240e156c28481df235507562b68a830a7e0e3c2c58589087a29d42e185c903aa26b22e4c69d1b25170e2b68a830a7e0e3c1b9858b0b0e14242818a69123a2a3c0849245135a2a9432383a90bde0e4c7da85fd1f36295a2b6c38f0ada47fc53a858b0ab515b6534856d0b17077c0ee91aa8adb15b4547838f0ab604244d692a927ca0c8440e922d152d15b62b6856f83be115a2b6ca570d3a0e3c176891d03ba156c53a93050e46042486092a90db1156e2a09208871f0e3c21e845b14ea156c541856b94d20ddc556869d1b2615a608489ac8ab70e3c22d861f0abe06dc1f9803519790e3e30f91f9155a187c2a586250ad2156c26b86a51d4a) (q (ReplayFast.packedGroup 6 0xd5415c4d1382c6245a682c2e90515340e06480c5121d340618b831b134133f66508b8a99f711846d54ced99da33c617582df124d33b69a48a2099c7107403c801b07ed3376355821a99af0ba45334ccb85be297a662c081113201042514ca185d203f2649cb8b01fa0ba460645df8a0a2392272c4e50bbd324698981d498e70dfc0fe4c6f81d24eea62bd1890be2340454b42e198ae25941708aea98af0b8c176892686df0dbc6f04c4787663eea3fdc5910ff52fde70b813b1ead0096287802497e704b40948e2a97cf119c0664bdd8c46413a5edc1e106a1200e18a88028a3f153c28f4bd18d32438246ec53911b92dce31386fc96c315746c04b5181da2a7a5a5c6171add2d0607692d105f92b660948e20957314fc2c24aad8c26189c32c4aab89ba384246ac9b705be2682374c6e91cda4db480646e991aa1ba473243fd835a0ff2552c623070a15147fe4755863e1d52315c62b0886196254fc54709492a5e30c8d6889274de42498326951f141c7a24183951e060c0c08f26951f00040bf8ec4950730d448282e9251108e616f8ae883f708c40fd823925f9241695a8905152929d6643918b188d176e039800083f70d7c1d28603046a00fc11c823106be29d42ed85d9074611c42828a8301aa2a3c0fd8022951f441c33b4a8394ea1efc3698eb294eb0e34534c6231d65295e1d88f2a9487401480983ad20451d569b480c90ea90f961f28d22945f404481083b720550b1e5cd8bb109b62e9205cc2c70226120405c49fd813e27f2500c16724b105be314816e93fb0d0c8a7475f8d7a13443af86910d3224024fbc06d00d201bc76b49df8a7e12924eed043094524068e6890089431c1425044818d921a6c23fc48108fe008a1b6cd6706da3a8c2018f6e820f155408349cb816a438a4e3d0e31e9a16ca4d9c9b3062e0c7c4ee49b394960c6c4d1498393062e324a8c4ff09ce25fa3a2c74512a20bac52c474585d21d124d6c999179a0b9c5574983981e0ba4535496fa08a321c63684d918a924fe1748a9c87cb0cfc191833d07ca3c7a48ed155190524162aa8a8a91db464c4ef806291bf05e42b180fa85930b2411648d188f2133a466c141120a032448f48b39166233449c84dd1259233626f84f7162522ce4958afd09d62c22272c4a7254a300c272896490ff1b4c9ad487d8a82116c20e48558d4232840c845dfa54a26045f884fb18c5108e34686970bbd107621190770839214e4f686950611211e153826290831ab42a786e28f7b1ef4412483f8896198241ec4710112141433d870506be127241dc3a526fd0e5e2a78396906f158484e48298c26185453b481f8c52184c6a1481b947613cc51b4819803e006c07c47ab9f061eaa409c3a50ebd200e0b384691b524eaa1cbc167072d1ff650e89b301922ada3f2d21d133507b60f681eb1f6d1f768448f4c8f9711c465d47bd8f8a352a3ddc7bb1a4a03140618a868f7725dc48380c912411ee68e589b08f57291c17389408f534d1c551413f827e26620c2c1330fd61a7c1bb844709da32a42bb81851b111e9e0e18d648f4302b43cfcdb30f3e26c4176899e8f3f36cc17582e713d11e465cf863317411e3e22d8674885b157421647818aba481a3b5c1c321211da656491e6885b11e421680fa8ecf461c542475d85d22efa3acc48d1a8a10a23a1d1750e851d566a282b08e8b0bb448f44bb897606b407d474386524dc2397d0ff06220c7c4eb472d945613e4510472b85be03f2390c3870a5905ee05d817a8e1f0cbc85947079a9a2e0a382c0d501ca008a37ec61b261d175629c85d4895f1ab425746f789b6451a379c61f24291bc6357921e8dd30edc79746df87da385236bc6171401072635c81c88d17054c3c1467f8a8a4d0233dc5050e8919ce35c89f68cdb14e4639441788e2105a31dc53f232918b635388408c031a7c30045f38c36349a2e7c69d2205162e350875c88730c7c5b04271887209c204dc09b107d15ae35e936e8a4f10d47b14453854a498a222c35f06d2128a1decbe70aa22fca1d5c69d0d422a6a1cdd1ad23910c9e02390b4859715042c64273808e008c0788cfd070619ea127c3b11ef907d6345883c824304845ee83bd076a0ebc72c4121824207d41e483c11cbd07d67fb83cf1ca904860908ff8838b1a2434b868f10350416073808881fb07d407e8a9f020a153c54b81c50ad62aaa0fac0fd153e0e6c52b8aad059604142a88a8f0a9e2a5c1718a2f0d92071455582ed123a36742e7928c820b041455641c7a5d6086a0e2c1c7038a09cc0dd824f03e909ce13985f2838b18b455680fd153e0eac54184ef0d3a0e6c52b844504e617cc88281c5123a46f46a186190b1629d20e3caad01fa2a7c1d58a8309de0e6c52b8453038e09cc2bb424f8c5a2ab407e8a9f07562a0c277869d0736295c293861b16721b34521867f0e7e0c9c127830484e718ec552862d155a03f454f83ab150613bc1cd8a570fd61fb43e2882705c61b1c517867d0d520bb42438a8f123a17e41b9827325f907d631d8aa5155a0e6c52b82e30bf207d22f9caad01fa2a7c1d58a8309de17ca0fac87f03ea18ec552862d145e1e3c1148f8c83eb03f454f839b14ae07140fa866d14ea18643168aad0d3a0e6c52b8527229119b648e858b8c4618ec5528aad0736295c171858b145d18ee556862d01fa) (ReplayFast.packedGroup 6 0x2eec5c98551063e111c39e879a843b0d9400880950c3e17a41b1881305a63c4410e42d382261cec0e482d2843b004404a84c302121d6410e83651a021a9408f82bd05d2297c52e8a650e0e2984127861519251c1e1b281130fc5087635283650d3a17a43fb89db17022e1c5c48a4902260874383490589e64b823acc75906cb17a414f83649027004404a84c30212142c08984d70fc71a9430f85e906c61a743ac8d010fee0ba452e8a6514ce1f8c73b878506be18748f2854b26311f8ea0280fd064618cc3f147f79a022dfc4ed8b81149203243f78e7706e6187465447efa80a50445c583230fc73aac9a647858c3e39dc3f185ae8eb317bc3ac82e906322a0453989ab153a061430a80fc8eb3278c5cf8a5517762e4c18f81850e7b18545e144c38c3e17a49fa44a188e24ed220cc5e90ef216b434a859b094102e62f485b50b5e0e2c41040958bd2187c9239283071204542f4861f0212025400880b9077a0fbc0f48419042203d421887951b9910c621885ef12360ba44a6443192860ba448743898bd20e2220cc5e90c3e355430f85e90b5e501404a86970d2a09c408480b9077a03d40d780bc87df191c7da43bd870a32dc4f64389804620841c08e7685a7419473b42718bd216d41c08c9e8173025430f85e90a260e142d6868f0fdd025630f85e90172098c28582d307020e249d792470046042c1f7809502ba056c11881a503ea02f204ac3ef0bd2025411d8c9b05a60e241c085e90c3e491c011810b07de025411882cf0476042413193af06ca40644e580bf0172142c1ea820100224d641b98f11081a245c0db864704e23c441de4271a02240747e18fdf1fa609c481643bd920a25ec54182e90eb22cf204ac2d30712187c13185e9070202e428592470046042c0af80951936187c0d49406812b0fbc05c861f04c6142c1698389070217a492380230216057c0cb801126b21fdc08493af06ca40644e583d51e22192420681ab122e06a4a038419081a245c788850b077a3e1c8088ef9203a3f7c7f7806b0862025441944198bd217bc738890505d24a245dd43ef85a60e241c085e90c3e491c011810b0172098c28585af0d12501432a83ef046a187c2f4826319363c44285841904c90fbe0d4815e85a702e430f82630a1617a419685ad0d2e1a2492888210caa042c118815f03520b4a131c5e90ef20e1455285ad0b361c1205cc0b90457141404640b98022044c30f85e90172072473b83810712491c1d2875e8393166440940b98022187c2f481c907020e249d7924700461cf423e80b88393044c35e80110c3e17a42d686950d2e166416980b9874a06dc9c240118212187c2f486bb248a4be42cb804b0022072405c8511254a098c3bc9281045608c41f0846e84c707242b640b98096165c35d85e901721de494093af045611bc01190430e0a194c13140b98096165c35d85e925da0e342858f1106be36fc11883e10f0a02e40ae41c99bee004692292f90096165c30f85e9002237c40e4877908e2367c1f793cf27a2019c11480588023491497c804b070a0e049d78df10a2625c426180109bef49142cb85e9070231c20e4c38d06c6144c3398df70391130e3ca83e08023165c2f486bb19d64e6400884c305a93a064a682eb14a9335e66b8b889cff18541ef91fa9cfb191c6fe4e7b863e0324066421d8aa2087273cc48f0cf6341c1d24e6785d2497a72bc2e9151938ae19f85729c430c6c6b2439186420e4270bc6a51a71385623884d49c07075c29e81751b1d12b623c84ac82e314240f381709c03075c1a6466f88e614e4058c721016214b2259c4790ac64dfa022c045034512c602c82fe88df410c9e7424f8aa21a748cc86d9208e1f3c39186f11a42119c708846f096212cc080907d049d15ee369857b0cdd1b0607786c09bfb18849024df78bb2046c26043dd87ba127a6f9d20703560b2a261c69509864fda193c327094537c611486bb0bd2044c505938b00ca091c6f2c1a9008e055a3d3c31b0f4d37561ec866c9ba7043c167465783c6195a6e5c2eb13211d763ae8aa09b7b15749074cc98c3a12aa360c0db0045195615393768c97154434e864a8c9f1864999421d8d821b14064846719921f0c82387cf043a3a92325c64f0d0a195432592909a0334044ed831f149136e618e92ba9b67335416f926482d3152c0b44dad88f6426a6d5c32113e133364f8831f14cd1f2e31481d4872b112c6c94117862a0cbc08b854f02ce0e52001cd530a061f2c05f8002844735b4606418b88d2059c0c58ccd04450b3628482cc9b53152c1cb478f8c421e3a1cbc4710a7e0e5a215c5030f950e5e281842a83170c541cb40038316000c0c74d978aba23426c6c6211d790b2e22d82ca9b172b8c58584fd215a249a6b7c3d910390ef61de854f0aaa2fa26b4c1630a7a03ea665cccb15b9359e0b38d349a9b1b2c2fa4d3f84a634fa6a2c31d062628da69fc3df08da059c85185229a0b0bac4b142e185c24f7c5c743fb88c2162210fcd05043d0dbe1b6812d06de399c1fd84031bc934b62518d2d153d34c6070854703c614240d1858d23362a7a696c4710a212f3e2758bce9a4f08a433993ce9a0b341456382df1491349630182469a3f2ff42718bea9a370c4c18c8b329a2f03b496841ef8d2a07ba3c9c1af035233ec6d5841b0f253456681920c86ab)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x494a05ec6a30416084c82185e90ef216b49d787ef0e0a042c05e81af28091a8e2f485b10b6a1a542cc859b0da61c142514653814600442f484a10a631d644c844a18a0a0d6c25086d30ef1028e05188131066004432980a385d6028a127c253077614c430640a381461a8c2f885eb10262f7a051c6a3014617c41558d4481471a8c40980a3049d0d3e225834f2665093e2f586a50be20af486e8beb180a13742338613049e2ff434e82e90d0a39ec5c4884513e245b40c448d38c3a2e5a351c31d0022204c0518901002225342f786a309ba2fba351c94d0bde00443528bef1816119c2c886a317ae185446946a38c4617a430b86a2929b00443528c6508ce13740088c89180e253461583771e1d253600885e90c4610fc351c46709ba234c475858f0d45240662685ef17c5234e34e92309087466438890470c6648bc8fa8d0d0a960f6419185170a3606b436994070695204e00882788147004413c80a3102620ce2f885eb25ce299a417caa70bde29aa409c0110146194e13c86530bde4b9c53547598bde258a329d2e7154d028e175801104f2194c2f880a31d85194e00880a304f2372c2f78d048c7f185c4ca44018626290210ec6130c3230a20c5c3211951034e53b80fd07be2a62051c0a30416084c1088113002209e435e869d0bd2034c2838d9703921d7c83285ad1d5e1b3c3ac890104b6152c23785eb0be230145fa8bdf17a6346c67a40d381460844008827903161844311821d0c7e0c8c9c5822f0696034a10ec401031700440518211022609e42f4818b043a0dcc2d694050646194c41985eb0be22ff42a78bf4843b204c2f585f114ce2ff45fa8bdf043a13bc9954813905e2fe46008be314d6302c23484ef102520be2f78c7f154e313463a8c8909f211a4409c31d277d062e00880a3042209e4089847903161664a0283230ca6152c1d291e48ca7194c2f585f114ce087418e915a8ca71a74421869d154e3224352831d0c2e45720c5c0a3042617a46cf85ad06be12ca051c113002209e435e85e901461b3c31188090316141c0e485b125da194c0328815275e1fde1af875e8317028c31186110226004413c818b280a0c8c409863f8c7e1fdc6038bf918163f1c5eb48138316004413c80a30c461b4c41781b11b39062e05188090bd2062c2d847f78bde1fdc8a68c7e83171b3c31186d3002209e4200818b0c7f17ac2f88bfd17a6301431f8bf483171b14008811304f21af434e846f031620549d7869906be47942a587f7180e29ac5fc8c0b17ae0c7473f47f78bde31fc6268c2b216231d20c5cd1d00ca01240ab939303761cbc3fb8c0117c62fe45a9818b13e51fde34e85ef18fe3b3461544018da6004413c85631b39034e23785eb0be2335a051c7f70146100406982708fef17a42d7801104f2044ca0281c909ae141c3fb85b50d1e1af434b881506460dcc40988330bd617c486e8bdf17ea32fc7144833802209e434e8833108717bc6a28d19181520ce5538c89254e2dd2409c5e90b5e1a3c85347f78bd216d4032804927f511be4c185ef08dd1fbe109820b00451f8e2f48f4f248e084c01147a1a08600923acc6d30e7b079c6584707836e161a329c507022628340ae81e30fb915b62d885b50d2a42322b5c5e90b62074c261c5990b361b02237d18d154d10fe30b8c8886cb165c1c5846e864f13e453a42b9a37e0ae2012c70516c50046012801106ca17a430f93ef0c3e17a43bc83268353157c2c440b9802e0e2c0d480b886cb0044012861f06ca17a43bc940d248e410c1938023275e10fc08a8647017a19c40d79406887f17a422d83f10e0a1e0c3238671045e016465e443180ae32f21b2c5e90c3e16bc3478cbc864f17a42cb811b18e10b5652e8d931341087630b8c04835317a43bc85ad0d2a1a3c3448326823711c42818836804b00442b5801102120d9421f85e90c3e06a41098081275a084c30f80a304d217a4117823b0236087473b87dd0ada130c0128430843b1a5c3448821022a0b5208dc11b043915fe30b86848ad704241b285e90afd06a62f4861f0b6a00440848365087e330401f85af01461f7444c836304d241942b5856d280a130c0d48dcd086115b60d3810f035a149c28787a086cb17a435d92450b2e08a42b6838106ca4a02261c1dd02ad10fe2f48e7c843b1af430f845b06c608742be88d3074a419464c4365a5f217a430f836522ae491402585970f0a367c421887c86cb17a42cb861f08b60d8c3c283a10ad50ae648982ed14990a7e19a8dd2812b0cd470040118c3e025400880a38bd2491c14f821120d216bc15c85990d824442008c0a3012a130c0088ec6843b187c1b181c909a239dc1af87848023028c0088095098617bc73385ef1d01028e2f4861f248e08743bc940d20861c149d78023021602f40d284d701450b4e0e192d8834b06940ad40a380220254261810906ca17a430f9247043a1de4a0680230216410c38293af017a34443298e790d4a1a7416980a305d2268452e8a6514c2070c2a8861d1c41028e30f86490d3a17a45bf89db115a2e1c4558b830fde154473b85af06e6080430e8d930956456c051843f10650b4e008861f0bd208743bc940d275e02542618109248e410c011810b0e0a02f43298e790d4a0d9434e85ef05a60ba45398a9d151a111c332832914810b4e5d589e314aa) (ReplayFast.packedGroup 6 0x4fd2083c4730a724fe428d404f820e013c4ce4107820e28d40088cca946b013c4ce8107009e17c40088b0705be2a124e5cc0b0d3a0c84043894d07b20f7c26e918b17f220745f749bb86320c4c5a14107809e041c4cec2110bd2240e97e8597056a0aec481804927924ada4a6ccab05751ff61088a688f0b078c43f919b10691a0e2a5843d187d041e0838829020e013c00885f10a0112ae9928bbe882b03d400041078d8a041a095c61b0c2e302a083c1071a8a041c02785f11201041e083804f0b2e004409584150d0603f453586170d4a1a743428845095633b2341c01105be2b9c574861705be1a94573869d0d0a0bac422892709574c2c65c44158022080434e85e909560dcc20a80fd1442268453586290c2e328c51b441585be105457386130d0512ae34e8eaf185e1a14422868301fa268452e8a6b0d4a1d4425546838d3a1b3439b82df136e03249108e7a8257013c2f88011020e165c2f48683129a04ac07e904114621a743c2412b85d60b7c596893703c2185c9168b1b0a7a32a405f819d1586058c0954683809e17c4100859700221a742f4894d082a03f482087fc882b105416f8683165a270c30b8e7a929b0dcc1bb8eaf05ab2be416f8a76820f041c6a282d48e430c8418e89a085ab013c2f492fd1d66184408383730d3a0b5407e8a6b0c52210c51b42d58bd24bf41b98eb30c2248b40278623020e0b540088ca905be33b405f8ae103c234746dd42d586e6004434e922d107223ac46a87c708ce4da45308a6314ba0b54535808708960f6440e92ae820f17a497e8eb30c46184402785f1020e1c84480c31d105f0c4c52247218bd2004475986230c224bf41b9869d0e4203f43feca310f0b1b3439f875580be2912390c611245a0b7c7018b1a820f17c41b9872f0be2004434e922d11d61a0c2338107082a29dc4d78a91030a1c84550441585be1d544e141078be2041c34e922d11d610542338a910e4329dc4d78a991ade021a20ac2af1951041e2f8869d19520abc53b89af24ea4aba027d2f9009e041c00882112371041e97c8211020d0e2617492a885ff1f944da4179959a0ba451341078022013c10f8109009e004497c8201248a0dcc30f85e909e6041c0bc8625129a1a7417182df01fa28d430b884282f319c41178178820f042419b92f9040249141b985970d3a1ae433b8b671f521e1429d841511fa18944ce87fc809f4be40088107009e0844665404f8d8a041c97c8211248a17a41488c9b22fa10f47da862504020dcc084861f0022272c0278011129a0b7c530929114c905e68eb85e0820f49142f4801125f224041488c9b22fa10f47da86250422187c923837302120bfc0bc83890f1e041c608869d05be26946518a3a820f2bfc5768b05020e2bf21c4c97b05be29ec9488a7e82f34be42f4861f248e4914025810908fe05e4844872107110bfe92285e9193645f408492f90096165c00886b905fe20bc4bd82df14fe269451d811714f925ee57f8ab7144a26ec5828167122f185c095490189e64be4100924506e6042430f80110bd208447da82910c4a326c8be8901009f1e3c84483630e42253448b897b05be013a48bc2df25511c8629b8720920349142f48291193645f47da862525f20844279820106e60424008869d0ffa26741c4c5e905224be4922804b0c3e4f440bcc5e90c3e491c0bc83888ffb1ff4480417988fe05e448b49cb8d724be4100924500960dcc084861f0b2e00442f4924704223ed41488625193645f4417894d133b1cac30b897b8d3a210c4bd898386420c744ce497b85be48b451e494d929a240217fc5e90d724be4922804b0f1e0e343398fa904620bfc33b494d8d3a1ff2480cac101fa24044e047fd8c2e210c3fe490185321d52421c31304a623ac3408d3a8ffb28743fe831d195120be2f486c908f212047d482a90f0a02ec48b48298022087a409cb750bde2d4a3acd0db12c51a8e01c81a28bab0e04757456ba6f203ca298c82901f912862cb8dbf06be4a0221fc61b087d09c6311827086cb0e0c1b240a3870a3aba008c0a300224b9c13c83d7905e17ac959421d842215aa051c2eb014502f62f4856d0a621272051c4a1017a17c42f580a30bd208741c28383214a2fac4af8bd307ae0c445a743d78c321a748cc90470c3217ac2f8869d180a437494c9293250e152c5fe8bf50a12175455c421d894202f42f885eb0556028c008869d0eb20874409895f0d4614c4419421d84f22fac4af90dd199a087494986a317fa084c105853f0a120f5a3acc5e90c46098c757859721b5128605e85f10bd6028c00882790bd20bac250895e817b0bac05e4653863e3aaa298c47508df11dc3f740bd9026194c00885310022204c15580a30eb217bc6058bef017a0e145eb846f0c2a00442f7863301461a749258c010de22114342831116a502f600887590bde302c40982ab01461a7418e846f0d46185c109820b208617a405e862317ae39fc4218bf88eb3204c00880a3191231943ac838526b230ac30a890106222dd2480cc0709ce0aac34e846f070a30ac1b9890101c2151c0f0924b034631fc038939a92030e145098c2b06e622646c98073076e111c775850918fd1d66008881318ca301c27380a30d3a1a8c109820b208620cc3ac918c9067194402e4759942602f4311924b185631fc21d85510fd6)) (q (ReplayFast.packedGroup 6 0x1a0634c93648ca30ad415d80e9277113360db81b309a5124e18c831315610d5617182e5129e24ec6b6894683ff0ba456641a983be06a20c3c94f00be24ea05ccb3700be2e82038cb3500be2e52027c2a106a9009602784cd0ca2061c0128071141e1d62038c4cd0ca204ac027807103fe17ac2668651004a02e45eb8651004a013c26682110bd2432c4cf869709264c7c4e541ff809e194426680710256061c012869d0bd2301c6028dab0d022f4c36686d90e7e1c7c3c281ff0eb30b943ac41ff830e1a740ff829b1ef634dc5c483231ae51e16108869d17fa112c93c8d9307b20f7c1b98bf520d24c740e986d30d2a02c2340c0b900491946266804f0be217bc012865100222ca450782e5132119462f884cd0bde013c0128651133e3132328c5f1099a17bc0278a13004a10fc05c8c2b064208442798377129902e610880b904e1133601285e9140d0d3e35486ab1619015e02b8af481730a8c8654025809e009405c834e843b15741cb40b98d02009602786510bde17c40278011099a0424012405785c62e4a012c04f00ae087416f861f0a7e02e42f487790bde00449239043004a0bac49943d78c3e116c1c2906f22ae4bda10ec5ef00ae013c10e82df0bd2187c3bc85ef00221a744df8b1f164e503492386170db20bac011871f126603541318af5088e01cc6c9840706e60f7c46e8b16869f0d3c1eb46c5821a0722340c01104d2087a328c3d70bde004451682e304d22952038c9f10bd627ca02bc0571a8a004402785e900e203f41eb8a67144228dc30b82530b220b8c30f829b1492230c312856f865e0b12038c05700e20d3e02782df030d07fe40985eb169d061e0088ae50bd62ba2038c0571a8a0b7c008804f0d3a2b9c5598ae50c2e094c1748591030e2b1a02bc6c500e20c7402b40718bde01c402780110d3a17a407e83d715022904516861705c629541488fb50f1e189453983771085015e0ff805680e301c46a28011009e1a741a780fd07ae299c5108a370b22185c17182531492061e0c38d3a89272f7c2f58be2869f01c46a282df0022013c34e8ae715662b942c8861705d2094c2f58d3b158e061c5744071809e17bc10e890500e1087618e840080e317bc027801100e207fc51683d705c6295497d82e5123507fe2f785f1009e004416f8b2905d624cc97d82e915a501c62f7804f0022015c51680fd150235b45204057809e17bc2f880110bd20b7c34e8abf16062ca44df8b2704a6187c06482e90c2e22f464b8ad30e321a0455d88c2809f015c0ff804e80af124c027899f00e219440278057002234c4676407180ae15bc095869d1a8a18d437c9199208e01c402785e907fa0d3a038c6510bd2013c02b80110ade0ff40958ae915b62884038821d19d901c634e831d0db21cc438f8ae70a8e2b8c6c58ab326661edc129937d0376152c0b190af033e2b8403883df19291946027899f0ca10c2e14d825302ce0c2a328c69d00ae15bc09587212332411c3c2804f0ca2004416f8ced01fa29ac98183008f0b015c2f4804f0ade0ff434e8721025618d437c9199208e19441a7c6ab0d3a1b1416f80fd255e29ac52e862919720c8c1a746518bd2013c02b80110ade0ff4095869d15ce2ba44db8adb064215fc36c88450e3a1c7c4cf865115c64a642a5830119d919460398321089632546c983d907be0dcc57088dd08e614e429680bf02c6063a2b7c04f248a0e2c97c856f041a17a430f877914e915be02b8011043e15bc51a44ab8c2e18745ea449380ae20a217fc319063a296202bc04f03fe015a10ec5e90f0a19443bc84770fc507fe2cb8211043a0e2c1c1939f27721b0411381fe80af015c249804f002217c402b84ab05fe0b3428047858a1203843c28a9e8957015c02782ff2496267c24943fd8b2e028a17fc5e9009e165c05180570be21a7417f83c709ce13fc1e684f918c20ff44c642ff80ae0bfc2f8801109560bfc2f4804f0b2e028c02b85f1137628ec4f382112752087251dc5f100ae0bfc0088500941f08449c449e78be2004434e8a0f05c62e5c4f3821d088e1792507cad715f2270c0e18ecc85ff013c17f899f843a1fcc463d0cb0eab0e0c15086c085ff0bfc3aa44938be2124a3aac5f100ae124e008843188620b7c95e443194620bac49b42ff80ae17c42f4804f0b2e028c34e82ff078e139c1e684f918c20ff661290ad1b26283a17fc04f1aae015c2f4804f0b2e028c2f8801105fe0e8e2a380e103c2068c1fe819c85ff30bc34e872f0d0a46643f5917507460bfc59143a38d3a46648ba82df0eaa03f217fcb2d1462270c57c8ac30776494c0b181670a9642bc58d41079d76231c72a83c31cbd015e0278057020e17a430f877900220cdc21841078ade015a05bc25300e63b5a056c561072d015e362804f248a0e2c2f4861f0ef24be45418a3500ae00446be4057a5f2084451a8109248a0dcc2f4804f0b2e028c008869d00ae0b7c12c82e3159249d44cf4057946a04240278057002228d42f4804f0b2e028c92283370c3e1de40568db1006a4be41d18b67092a117c9088c9a815b491494e810680af004419b92450bd2165c051889925f2187c3bc86b908e2141494e805714763c7424981f9055202dc12d817b035602b417f4a83841a29d69dc8a698d820ada51dc4710a720a3a51ac04f0bd2165c051899d8c3e) (q (ReplayFast.packedGroup 6 0x46e20acc5070a82116c3c08ce320f101c617189e1185e1a740ac86cd0e7e01c401289d313c21aac61781590d3a466482386350df21c5c41a8903137e24cc65c82bf095e2e220acc0d10616274c0c38159072120d6068830b030e141c26941598a0e078c2a180df106a067401c81ad02b127860c380ab13a70b8c4e98d11158600944f049d385c62b0c01289e1030e03441858ac3215a30bc28386ab004a274c17f86830d8e13cc6dc4ac38212009456186171a221aac52cca5916712b0e0c3855f061521f62158db110f9134e29b855d09a51a0e411904710561be431493090d06196252cd1b9149713cc10f49e1972e1a7416f86851496292452c88ed901e24ca43eccbd0bbf0cdc01a430b85c623b490b86171586061c06888ed072221f44f0869d0d9a096439f80e70bbe0c2a43ec61709ae1a7427c82df0c6a1c5452480e70bbe21ec1b9887d13b52b0e17188ed030e03448568f9094ab13e410f4a3b84b213bc8dc48ed8d56009430b88ed07222ce2476c187141e185c35580250df7131459c40d185c603422adc55b09e6139c53d455b94c2137452f447f9876139c5f1417789f2139c62e40d18d56034423f88ed0ab61bec5cd8903004a1b1c412861702ee0e4409949338c522a5a299c533043d0b462c882d091db061c055855a90fb2e145bf83df23e5157e30f85fd248e50343bc87a08ab70344355802505be293c688861723ba2ce21fbc61f0bfa175443e83f703ba157c2ad46fb859a061a23fc0d10d56009430b8391147502ae05582110d2e30da209c38511b90bb65c0882481a3061c50780d082ef2ecc9a988ed173d034616f818705da078c3558025149e292427386fb1a6224cc31181090a024624412882b0f8a1c5c52a85970bf23d3c75785d5248e084c3f7837301a2416c8d6817708fe446c2098e088df70b7c52786ab1492139c5648d3112661bec982494f8baa41745ae49258fde3d3a47cc62918ad0bb63558187004a0bb449288f9174624ce50791b891f323e40c34925830e283c12c48f9941e1312176d03b004a061c35582ed0a8e038436388251f4e23e41c28e2708de20ca47cc69d0d0a04245cb435588e64d2a176c9470989061e0c3902f129e061e1aa818705da23e449584f3124d23e60c382ed124a0d5426b869d11f202344948ac311ee0c6c6be8903124e24cc27c8931085610cc73f892e91f3061c176938d06a90bb61aa84ff030e0bb4563418785c6061c4a18354830f0b8c5b182e511f2185c0c34ac389ae2acc6be4ab194e6258a4b3c96709ce255247fc8ff09ce23ea520ca41056d170e10085c2953f0e84541c51326c914662238a7681d703ac06c882086ab0d5428c902e91bf187c2fe92470a824a0c43e85d50046237c1fb48cd86360c5c4cd45198a320d540128d7d12062a0c18c88cc95072a44569861724e114661aa80251afa240c0848d951046411c54f8a8305121462541ca8315852a7e56b8ad3167a2ac2541cb2906524742466c61716720bb4353893286ab253c17186ab06aa2a7c30b8a82828323340a0897486ab35f44a38354978b352c63c4ba38c2e086a59bcba3173e0b5c59b4bc3889a2ab25dfc6231e9d2e5e3098615172d2ece1298b36967b094c476430b97660c2c59e4bbb8c4e07525dbcae516e62ba2588cd031a2a2682586cb1116e62c325c9c5fd25ed2e0630b8e0496c7251c6be4a55949e29543fd8a588cc730bc261c3090986389a0e5c69903950f5e33183d6835314dc0d441c98b2e0722329c6a10ca5195e284865696bb175464f49838626260a131c62304c52a3e2b08a8e8dbf14ec36f4b4f8da22d722eac5990ba919fe23a867e838f13bc0e34a0b8d7a282a168c5ef05a12d0e3099168966b1a7493d44058c2a1012147c479051d172e35085ca962f20a49c14aff8c3a49e23fdc6b30ff52bd62fc83fc958317e42cb8211263a2afe3f980490fcd2736190831313992aee6bb905302392756190831313a92ae62cb8f1c928f03b468b82fd04224ea24a1c94709ee13cc4a14947928e13fc5c04ab78bf24bf2559c0ed1a2e412a54fc2e511f30c8447c4a9195620c544da494989fe25223fec5f90ff929a631185ae93cb0c6419089e487e30fc433749038bf2084497c8902947728ec59c494989ce25222cfc59f14d12a3601285ce80133d140048f3c9507009459c4a7389e613fc4ba4a4d89ae4a94870852694831a6433f81ca9477495c81d4a358d82417415d4a138a6e150460e41cb85421b040e593b8940f3f543d68fc4929f0b8c172894e8ea318a440788450ea2196a0c3c69d233245d417182e5030d00769dc801c93e31a6423b89e788ea417a4f1c31d24b5274e18e831914990146028854913a5275e190831313ad01460f08050841b083402749d383c2272e03e940a803b27ec00e905e937f2f245cb8bb71cfe2f12322c46d0aaa19124ddc1e71ae6267e0d9815e841f083c68748bd917a13bc27e892a877b188c1de4991817e23724a6c0c91a4124ee18a8d66920b06fc2bb48c398b2121a294d1a1063e0c5c4f1424d82c202bc0af402f805e09342948f76869f1a9c1a748bd926213dc580484386420c4c4e9482990520b7c8d8482995a60ba4516481385221f8e12590810491134e23c80fb0a3606b48e984d28f0b0c4c18e8a1c8eb334740d14187830e249206bc0d70ca1) (ReplayFast.packedGroup 6 0x17a410882b510120aec14a805b0fce143c2938abb00762b040a8863d098e3dd40968e7482a325944cc898112ee264c359846707261a7c2c886271141016e1088809056a0a8415d85f900b60d440a78dec80b70ce4155811f05ea1df436d820f0576090411b807900b605440f38f1103d9016e19c82ab023e0bd437687030e961d1c3be86db109a159c6b981af0366127c02d87f100563aa47648ecb0f4a3a6a426cf110a1607b6263863d1f6639d40f6802b040d1fe6285899f06991e061908d3e80632fc45f2884d1805003e00787f906c21ba441a81eb05ea1df43bd86db221e081c0188780906b38cc71c86051c591fe64da89e50066009c0f582070ff20bd2013ce311c6a0eb4717400f906a0bd4013802b0ef63a6c765800f1d9127964f28e4293e33e8c1dc8fa48abf30042af89f293cb38f41d68e3e93c306cc0ab49d393a60f141dc8fb893a7311c7de49bf9da20f1476740298052009c00049b59bc2379c1d68de291bf118c1d481208dd338ec7204131857600ec3f341079cd204c4709409981320742042c1070dd1016e17a877b0dda1ec4381908300b61fc40428eb71d3243e475c487d825a21f470648cd95b2383204ec2f50dda1c0c02d87f1013a3ba41d98ee490fb0f141d98f68906b0bd437687031053420c341c7f10d05127e17a877b221e127c3c0809303a11f56024804b05751e066eb8ddd0faa3762341cec507723b0224fce071c3a1f5470d44378f2a019c07782ba881f18a421b437f8b4e160c2be8351069a08f46c182b50d321a5c15081af146a42bc1b8840f07e507f60fe84fb09c226020fec98f09d2318a0e5c54513e207f424f837f01b6072c82f459f93e21fcc1088487093a1b4c6e04139a66204e22cec6970b3a167a329c9071272328c4a0462d84a634ea2e0c377265915fe2238c32827331842aa81388abf2d4c574811717f114ce990866089b3355c0668c5289a7134c5f68be109b22ffa269c4d3223e136c62f44d39e423112249c44906ee3c2a243c5ab0eaa0ad2219ca1918a6265c062869f24ee27545bd8ca91ace0ddc63d8a13061a30c2193d18b064d0d5635e85070226365a193c32717c50c6e41093af1b450b4671383850a8a188c7d39157253d09fe2c88633245e12a42e041d588e60d541b0852c830f1b7c9d740ab8d4e1aa45d540718d520b4202bc1d500ae01c413f8ad5043e270418d8187004a1a740558af707ee240c5968b270c360c2e317931481570754038827f00ae2b5410f89c10636061c16680ab12062c145968ae7164e13cc316427f80e2015c56a821f13820c6c0c380250d3a2c840ea80ab15ce2cb4144844d0c362ed213bc6a909c62ce210fc057030e283c6a341d580ae351a082c33d0cb5015e13b821f00e2009434e81050afe203c4128d9500ae07540388025120609fc18584f3176e2b1a185cacb16e62c0a13fcb0709e62ba213bc781043f01c40ea80250866185c8dc821f02f313cc2e74057830e02ac02b40b986e6021a02bc18700ae05e4084850703aa009405c84d3244e46e43b491ad0bfa0f7c525901e82f305e40ea8071004a1a74243830b020a185c29986851672203c13b827f092514ce0c380ab02f1124e57e84e715b9121e3c0817983aa46e4038817909ba1aa4012815908670c6418e8a1e83ab015c0c382cd030e01c402b8d31004a1a74243822b085610cc24981d5101e1da410f89330abe1402249c61110f9121e038818700ae185c6988105004a05e4354853284ff13744818b0c84ef2b2c26e8acc83ab194c34241c79c4e0c2406a80e51041015e02b8071030e075413b9265090e015c0ea80710926009430b8b39038e1a9c4818b1e838f188c0e38b3906e619f406680bf042209fa243c18700ae0754038849304ee00949328617106a2ce20eac057004a075412c8a3b2372131430b8b39038e1a9c1b988290b2e17e475741d580ae01c40c380250456131412c81790d52138c0acc6171671015e03881d524ca05640ea8071004a1a7434186170db22ce4391867d00ae2c0457988df090d015e01281d502b21a0c30b8b390d4e233446f890300ad237e0128b39106a1a9c1bb807112062b92466c0251672071c41ac90325b91a0e12c8ac9237218540e38377043d194e46689b3143e194c4da41d5830e00940ac8d5703a90c2e481834e83ab0964564861514aa173a0acc0710925041618c8a9080e30b8c082815900e21aac0c3802503aa2794185827717420fdc5c58bc909e64b7a185c07103aa279408281590d56061c0128edf059a2e843418b8a82b30b8c0ac807103aa279408286ab030e00945de82771742086c30d80ab179109de0738a4082b30b8c03881d513ca1aac0128bbd1dbe05620eac187141e04120accb3909f22e2a082c0711a8d0346225861903aa3c64330910504ee4402038c2e300e102e6310815880e30344185818700e2041441a88df0c2e02e41c889030d56009434e8b3909e62e3486e89db19462cca46fc18701560c2a41ac30b0f03283c0c340b9920602e46a08b36820b1514082430b80e203443558187004a185c1858d1104562962341c4f316710c2e18580d10d56061c01290ad0f02141c28091b90d0646a410f4781830e034485686170d5600942628259043646e2341c6130d050c2e03880d1030e0094115810911be344435582591746)))) (q (q (ReplayFast.packedGroup 6 0x1cc9e5402b80560dfc1e983c7079a3962013c0cf004e0ecc1e28fe6819f3f8c72583b91fc1029e0538ddb0766033c00080e903023c4a081c77f1b5a008a076d0351e6e3cd2074cf2307663c92015c37f00560f241e08e6c805739741e79000801303a40158009057608ec1a881e10f2903a6015800901be03a40334033836e1e4a015c02b001200cc0f285430312053c28780ed274100ce019850a805700240e9802b0702035a015c21103a6002455992ed078600ac4048903045a3492015c1d3001200ac2d583810ca100ae00483c31a9a024c0e987d50bd207b422e8ab30b4e16ac844838d10120aec08e835f017e040c015896512ae12344ac402b87c205f419c8151013239a47b8802b024e06647cf410383a6002455983c31012422408e82bb1a9a024c1f081990205074e1e58009042216c40e9859b0b3231ba1e5c00907864b9c0048b510796190478883e1100e002406b801b15762d441e586411e2207b40be84030bf201f431e809d1cea401c8128f751dfa04b4386440380120f2c32081ed0bf2237a1e5c0091a9a00245a88f1107c207b4403845c8787037c685437f88460dfc1e183c51ce50dfe73483cb20450d4e6078bd90896300a0f6c109001107ae01289d0829f078406f814e8353258c4aa844b12b9009e72683ad1c9d00260048d57086e009a04cc099131a11244b440278012084415a82bb0eaa07ac004853f04220ad434986d50806091c12186690c8607ac108880900120aec07782b5054229d4201824306fe13640d484590a7e1a4c36a82470cd217a403c86991976135c1a986110d2e1a346ab8abb090a0aac2f384c308b20ce401381ed084d009e263802716aa27d45f88dcf17f51366201821100120ad412382bb01de1a641508a750d2e0dc42fc83a8883f107c57d836f12710dfe201821103d6002429f82b50d261b54123869919760dfc55b83a8880707ac10882b50d2e100c212c1df06a1100e11b85b086fb0bd409682c3120e25b403989be85eb0db44fc8b5b1842094c0b38f5085e3265c1b78c30840f165c67586cf0b5907ae0048211056a0aec3aa8211056a1a5c34c800903d607f624e86d30b6507ae00480339aae1442016ce2303fa2332013c4d9005a009c4da81eb0066081c3a6874f0dda1bd417882c31c1a384c201837c83fb04a47c28e0e805b136443e802c8127024c272409da2be44ba04cc447089a25aa049d2a503f9013e2a28424805b0bd43768703012602743f8802d05863a7a004c0090422013c22b907f0575013e04c8211009e20240048291049617ec6f64423a00a3ffc1e88e5a85df01242b541519c6e3ec41dc8fae8263185c2e7409980120264098823b03b60d4204cc0990012280c0a882b3219505460ed814f93c20d32098c2bb029e115a090c2b5054237b204cc5fd0011024e3d682ef0dda1c0c3f88ed3078a3b62018c09319cd00260908131024200c419c82ab023e026415f8d5d1ae608ec15a82bb046a0a8c0d980bf02a609040a8800904e23034286818a8133048408f803106720aac269850b0846084415a82bb028a053c1a88235001202640a88c8f181a17b46454423824208fc211450d98a60ddc618443397e62fda15fcc3918d6448462941218242084440482b5048e0a84481822c824300c42f4821110120ad434982bf12fa04845ee8c2f0866109c60644d993a62792090c21105760afc3f3801b157e00c44be80bf101217a42868ac11b820e9c311845d02422fb45f08c0d091b4f1c95042bf84220aec05f85e90062083c00e848d1376135c15f449f869e2ce2246c211041e007415d80bf0bd200c426982bf8162275415f4433884e10cc597442793aa173a1a0c61b13290afe61785cf18d6314c23384d88317286462992770315083618a864480b7109c1f9403180b600c4098c795026103ce00f801b01e500c6018805b0a4e083448182110fe64b9c3f380491b82188c6f6802503db1a746ca882510561be40f64245904a1f14413848d139a20e202dc03100b60d0415f82b510120a844818009045a0912004c2bf0576054c0a2811f004a0ce4155823502a23c440048d72857f047c0128339055608ec1188d5d1e22142c7e2849f1fe20afc503449f9f8a06cc50382c31ee50d0602d834108470aec0a78dee868308fc02dc211056a2024150805b12060246116824680b7084415d80e30062009434e805b03ce3c440488903003a3654412882b0df202c41a581ed850a30bc342884313ae189c32d40b18c460e046e0409180b6084415a82a110120d1c4818dec80b700c410882bb01c60ad434982ab0ff235746b989bb17ba06cc26b807b120608dc23083230ace047c19c864303520ea41f9809100b61ba441a81eb19de0b0c17787ad0ef6392472387b11b690246012915f219d016e02d82ef01220b0c058802b03d6081c36d86ff105102c67ae8f590c0a3d6a048c9f1005602443f890831d71024638186eb01220d0202dc74b0dda1d1c38180910d0500c602d8211056a0aec34b80310fce01242d8403184220aec05f82b505420a8c34b869900b6038c2d88d55169a4f243698623016207b40a9814f069a1c1c22e8f110aca00c461a8a2e83db0ad41508809048e08b40e8c6431e1900260db800882a33dcc7e282c3140d026632184228123074404c8093012237ac3028dde80b7) (q (ReplayFast.packedGroup 6 0x4c2fc8009043e0cdc00ed327098e251c507851312e23fca005c01301ae004c084801300160d7c5a0836900b6002419b821f0c7a4c9c1d091af0039016e1b380d68017002419b805b006a004c403800a80b7004c50780130012002c06b821f06c22d0499386430c420cdc28989711b364162005c013141e004c084800900260484559897108ba0b840058009066e016c0a8c057264d048600989470a2503ce73583d11c4a398a077c0f3249e03bc80083b51ff503ce5218a571ffe0edc7fc40ef87820ebc80640e39ca63f941e28fec806718a462a401d8a163c442b28c351fdd004e00982110bfa280a009c013041e007401940b18a0e10b2019c01300660b340048337041e020410882bb056a1a3434b8057264e02c431e84c71dc63f2c1308fac81632adc2fc911106be4ada019c211056a1a5c61b82b50542004c15d80e301de002419b80f3264e00cc0a88121016227ea0a8caeb17ca088c5aa412188ba02048198120829f40cc1a941219f563b841308fc881e7002402b40ef9aae004a074c997128233444cc40db837e06f45e0402799021544633401380161fcc009802700120cdc0798211056a2afc5c986990d1a2adc1d280570c7a4d9499384c70a4e3fca016cc531a6e2d7a009c7f3005a009c009850f0422418415a87e7157e1a3400d8ab7074a003a016c7f3004e002419b8211056a1f9c55f869724a22adc2d9863d0c22015c99384c71b423e5c729813b0ca5009e0098027005a2f4415b402d804e004c29f80db005a231c24e405b9fd639441dc8fe8805b1a644f340278fe6004c29f8009066e12640138583032e016c5b38211156e0a4c0904027802614fc0048337004e015c99382d916cd009e00985031aee126424880ef01b614fc004821109862adc41082b5277203a4337836708c2015c013802d12c903a61d4814e804f009c6708588802703a40a8800b00120cdc02b897100260cdc0f493271ca204ec7ca4013802625c44a08939132e36643e8415181d2144a016c02d05c103a63f9821101d2054415a40e9842203a415d84991725054e7af81291f2503a610882bb056a03a40a8c6970d321d540fe40e980160aec24b8499056a1a641508d83146a1a5c077800900ae0c246728ab708ba18f428884c702a60b8419b805703d2009c1b380e9070e0bc420f82f502a2004c04c8fec82a30b040a84153897612fc0a7415182a204ec0948e0a82a33d4c0968e1e804f0cdc013802d0025053e1f98370828b32142a88c6a824f1b7c01140df831207942a1935f035e06dc0cf8d910836162202cc6ad071d00ee1ef89868067323c5be8b311ada3152005c79500ce00ec15d40098016002486582110fe64184346869720fe1e0c0a9814509a205446f785b080174b9c005800901be07946a6915300661a4c15a8561045e14ac0a780588067002c00480df0312454c9af8127006506062268af881bf037c0eb800a81bf0d4400580d70036007c00490610316253c0c080df139506060058947001206041bf418b8fe6002c06b85990012251c06f8513047a432c058868d0d0205442d993d31b21060635c8a9e82f70c4c69a400b82f6002a007c1a71ac1002e973800b084a0a44007402d90fa00b2007c211001600240c082b50d1a1a6415d83510242069c0078d608303002c0048181068e062c28392d68317002c0c0834703160aec15a86970d1a00241778bdd0b661b4c23093b08317002428181cb0a0614fc08e41818016077c1a6405b8da21b2436780350cee016a005c00b02f71a4c865414b86260c844ec400f801e011c15982090206171c2e98248801f092c2e682428017002c0a5800f042202c41d2414b8296002c86580090d321a34541820f003b007410880b08297002c10884c2801f1ff4005d2e704d2060414281ed001e002c1088cb300120ce415d82b5045a05442f48dc1185e1b4c147817b0222076c1a6815f0646135c0a5855f013a196c40690471c51052e617814b098e38a442486f90cb630cc62a89d714360614643417b8fce006c1d2400b842200242388d5703da003c659818100fe0a14134845d06720aec15a822d0cde1a5c0a885e9046e002c0bd81fd09ae12fc331818b0abe027432d8811102e209c3988d9506a6300c4b28d7b1cdd062e0a5841f05e2131c17a837d058639120a5c69d0d4a3654412882b0df2052c4eb8b38829719842268449029623145ac400f83da0dfc151818100fe0a1413480090bd208f411b82bb056a418405f868d150630bc0cc854b07660dcc00781d309ae062a0e9c24506a6303c2998c02801f002415a868d15060aec0cc8643036230bc15080e313f6074c22e83390556003c0c5c11109a1003e08f80bf09ae051c122800f0315091634e82451b290ece15d9061056a1a340cc82a101c627ec34b83b323b506660cc84d48767158c1f942a383da0604151837f842208b615a8247054208b2151c009047a0aec15a859f090e03bc3468697092e4ee48ed83f30976158c70a41ed801207b41d082a304220aec8888ab68547167478e82a3054228d20f6c2690bf208440e882b483a741c40d384d08333051c26541818fe6432c15082b3048608b486582b30bf2092a0a8c7d52791053e36490870da21a1c348857d21da13540d6819e824f150c33585610a5504769eb858c81d312e48e9866c819f) (ReplayFast.packedGroup 6 0x2c1a980d3059a0fc41428025080607642028291064d100e1a982cd07e2135c05c800b004a079c2018c39052221d409044058c5206e2201c1e707820ecc50687dd048216c21cbc0e103c237441cb43f181720cd41a54357855e06420efc1df06ad0f7661184f909550e5e2a3923686a70d4c08480b904f20d4c0848c2f001600941cb8109185e1a941ee85ce87c307942a18d8e87bb062419181e50d8e05cc415854b0df214ac21e863112010f4e85d8d94879305c4148846086a7002c4c1802506a60e8661785ce86a70a4405c835302db17e40b641038206008c34c83a109a90d4e1a9810922a630bc1e44353801600943528f05185e0d4c59c43cb88e21efc1ee83ca879f354c20b84710a060f2e0a48d0901e10f260058025072f1a746ca882510561be4342839712010f1e1258cc1007e16d21e2d0650e750f0e30f85fd27a10d4e1a9872e8783044c28381c8877314dc5b043b383ce141c089815a843f1a7470b416991fe13fc27589ea81bf259c27f8bce817302e4005802501be05a410f83b90f0a4bc42e7421f81be05a4932800b02d21e149788a8c82d302e406f800b004a0b9416f816902120e1c16f86ab0d3a1b1c41283b32552240434241698016037c05c82df25521aac10f80251e0a05a466a83b3a5522ce4363882b0df20eca1dcc72d16160bac856927d09f2249a1c3c2f5215a4b2c48c40df8172087c1c3821f0d9e037a116c61b04590ed65ba8b6b16de18cc39a4397863a03f40298397177610021d9c0fd00a61f2c1cb43af86e62ada1cbc313147105a64178168870f07949af868f0b6634745a743718642269a069c72109e6034a1b5c449259229921b3c3870e410d4e1a9834b0646448a1b0c14907e10d065428d4b153102e602b8f05017105a65428aa119ba28c2069c31d06c102e605c800b01a636cc06980b9001605a43b3919f09e608e20b4c0d3185e02e40128341063a135c34e836705be1a143668ae7136e2b6c56e88450e6618a478a92991a8606ec0b443678d3a13cc16f868515da23b4582434181a630bc05c80570016009407e86a506821c842798361864226921a0c69d0d0a1d42069cc2f00160094069836084cf4bcc8f940d3985e002c5468721063a1a9406983211345034e47c83528173015c782826706ce02e416a800b05be034a16acb2309f22ba2069caa109f229aa05cc00b06ce099c26b8057072e0b543978c2f01721a7431a82df0e2a2cb44e18ae916360d0403983df0782101a05cc69d26aa26bc06980b908550d9e1338c2f00ae002c012837106d6002c13384d7004a015c617837106d20d9c1c7c8e5196a0e0c1f8437189ae0e3c1cb8371075e478416f83b309ce2b6a1d9c69d0d0a0b7c4228aef1b524a621d7c69d01fa1a143528750872f239465a929d0cdd0e3e390924b070f13fc1bfc31d06fb0c8447a43718d3a0df41b882df0d0a21141bf8ae1253249542a5839715bd0dfe224869d0c52350a1b8c2df15ce139c224869d05be18d458789c10e2a0dc21bec69d01fa1a1440788451266298c94c92550a960e5c530437188560dcc785436b86d6492427c936286d7490c53843698e4213e4190831d13510d9e005836700161a7431a87150e320da41ef886706d62adc1b987632652102403989ee86d70dac16f8b1f09f22b921b5ca6709f22a721b4c36905be2c5427c8ae086d32a5427c8a6286cf03f416f8b2109f22b9a1b0c72f0b9d0d4e18e80fc84cf009400582670d4a1cbc1a6cc2f16710d068f98f0b07be10f458d81711309099e617800b004a0d0455b83731b2a209441587530df24b14390826706420c744d14341804a002c6178340868f152c18043419b2a20ac37c88250ffe1a9459c8347069a0d04190831d01fa168c4d5434d864226e44d14347864223521a0c6c710561be4412875304cf1124330826708150c6658582df05eb4d1427c92c285e325445f784eb12c50b86119861b1c220b82177cb9b05d2156a170c61d18310b666268c3b07262f8a168cab114e613dc5f142cd895613cc60842c38a6e14ba160c07318290aee31f861306810ade30b8bbc8547208424042a18a0a21ea147c617179509965cc8bcb07be2ee2122c29b062633a2021c04300f9090e31383df168508ce30d861d182508b630e8af88447059c236840483a7189c0df81d28423084458986b31655084635a86b718cd083e20982d0841314fc7d341ed80e6306a0ebc0731841074e6488f1881af186c06b41d1a476122a0e5cc3d189e0e4c5f2400ba5ce002a0d4c231046a099204cc099035106f611782330ce106660d781b70a5d062e0db88ca824311fc26e84f317dd03a655690cd2381038e659866d074a341c1d440db92a6036c4f440d786324c52016c5fd1981004e26b880b0125003e0d681b5215d002e10880130016150c9ee801301ae048431e80130012087c00584c7128e084450782bb056a1a6414a868d066e087c99380e905c23684016800f09ea143c7f9400f843e4c9c19b82e11b42150c01680e909ea3fcc0c58f97001e41fc2c1835f01c5062e094813b1ec2394c14681ad034e067a090d0cb0026035c2fc869702420d7c98e41218bf20742005c01301ae004c084800a80b7314c1298b5e803b4544625400b80160dac1af805b2639002e02d8009066e004c10f800b003a3c34865405b8016))) (q (ReplayFast.packedGroup 6 0x314a2e2cc4f0192285218bc31f24e50c2e18b830a8b63052422245a7829219fa1e7c62918190a9e00583cf1aa6105c15380f0879f140c6a683ce83eb203c4228104833308a416781f50331168e16781ad036a0b0a2cfc7ab16891676549898105ce2ec22c6c993178e0b9c554457f8f522f022bed0df01f915b64bb935117490a9e15380af097515ae00585071a9a03e214fc229053d158e1ec816e8ac3136c26e455f971e3024194862f0a67356c37e4529863a0c4c523452588ce39ea123c113045217ec5058673271601946f282468a1b1fac42284d889d7119c9158be689cb18bc6a144dd88ce1acc30044d98aa238ac8d241058c5e0412268c6af0aa24c5c8ea43e7991a1ab442086e318fa152c1f344c3880a305a082c1052211053e0a78c870afe303a027c079009d097e5518a5b1526097c5234335866a06221c3c38709fa4b1a25dc229242512ae26b85410e790a9635e81130ac62342112c2a504490cc629f81e301c21a8c32b417782ee347a123d33b0662091a254c1b7107512362478505036e06ac9c58231141912062838113209a20da0c5c1190316450a198c065275d046e3fa88450901037608d848c80ef037403b430786221a12068c82d0e6220ac37c88250ea622d40684281836233ea018c6d90e521b3439f87330d0a21140b38281060e14940c78331006110b636f853b08590dc618e8370844b089499d44918f7a3652246d1c514a507fe24682df03fd123652782e3144d0efe422880f077e4a12245c54b0f39121e05f8167031d12068b384a9139d0ece6fa897281a7207465980d281f3079c28383b3141a11d403280f888ff0b9417584eb144d014e18e805283ab14e40ea4475803e400a10cd0ad1065006600c821888b311d46394453866e08a4323913b220d10de357864a849f185c1274427863e2152212c6af0bc5108e3098874883f165c36244138c2618aa207c6af0cc910260d7819e880b18bc54b43cb9d7e1c2a1b2c50724050cf63648473196a114c1b242cd8172004c04e816da5f20a4c0b6427f81fa0ba493680fc82370ba49a1409d8172027416683cb0026002c08480251d8e09fc19e811b0591100e3fd80fc84ff0574353827f0df50f2e166809d215a004c00583cb1a620fc21e5c00b00260b3404e90ad015600941c486fa859b100c009800b025e101420182cd013a004c05c800b05de0f2c9ca44078d12195441044038016004c0128389098a173a1e5c3c10a0e16cc230887e859b002c009838906e6027405c8025080a0f2c262939516721a9c166917915010f2e1e582ef025e078c20343cb898a0e241b983cb03c6100c203d2ed0a0e044c506815b007e1fdc888412f825e0ae2202c1090139100e0558b3887970ae413f82cc808b0374022415d9cce3a0204ec01302ba027419e800b004a1a9419d433d80163b1c27f84f91296246204ec00b0026057405c809d06b63b1c16480ab004a0cee1c481ce8593139c27f894905d2245213fc9450a6218648db415d813a004c05c800b079605741a9800b004a0bc405583f1039d057600983cb001602e404e835b004a100c13f8353015643044d9852902ba340422486330b22139c207928f16860cec2a583d907be19b45d3427f86a602ac34e863523321c5c37c904704fe0ba407e9355080a0cf465c427f85922e0c5c5827f1711100e00983cb0172002c1a9809d06b602ac1eec025039d0f2e04e80130172002c01282f107ba34441e583f1a0760ba417a43dd813a14fc30f85fd111d0f2e05583b996720e261c48ede872f32d446e87050a210bc628282f086b714fc1ad83ce8593139c5d78bab17220b242e243698156009417781ce86cf2eb407e43538a620ba446986190c262e52166c69d0d0a209497586c685932ebc30c8b9082bb458488e40d38d7a14dc1dc84bb1b79027604e80130016344401282b9128a034c097c4f31d8d034e352861d167102ae35486a71cae02aa04ec01300163444012809d272a0e84069861f1db600b42fe8b93007e091c164800b0fba187c016803f27f5027606983230026002c6888025025e30bc2e7809d0d8630bc34e8d38813b0074279809c825f004c00580b9025e0bbc5c9800b0fba034c30f8edb0646009401685fd007e091c164815d02ae160c47e8625219d04be1e08c3681a7004c00580b9004a034c170812f272a0b3217ecd110b9d0b8617782cd8d4a30bc0e7cd11167104be0898507025e20da069cb930026002c68880b9004a0dcc0e78c2f01a6044c09783c509ae173a0e7c0b9186e043ca0240eb8226141c0ae40d385de1a9436388250f8a34441708b38806f1a5407582fc80270d4c26b83f1006e042406980b9004a30bc0e78547072e4a9400987bf07160e0c06c93af272e08dc41092a30d9e469a0e7c32703b225c40f0887481a71184320403787e20d4c26b80b90016034c166836907ba073c952836704f20f2c36883c9006e0c8c10f809d09f213fc8aa898a879311c41c18d09046d0d9e14883f0846f0e2c1c1831a839f0d4c1f884d701720a7c08781db046a057a01bc56d046e073c01b81fc85e311c433d8113074a07241c181fc859b034c1f8828506a6135c05c800b004a1a7429f83c906ce0a4413c8c2f0796037c17881b9176a112404e40d387e20a141a9800b004a0b34069840312c2101414882d08807) (q (ReplayFast.packedGroup 6 0x5ae00281c10d4200840b585fd0c3e04243bc9247063a0e5c1b9834504be154460d92751409097e0849295067a111c3cd41c38bfa4fd20b5c6a118da0c740b541c188e6188c15783850a224b6c46e8219072e03941cc416b829e065410a4005804200145578a9b02d6070426b8cd509f6042c49041c1821226c452d81c311ce1fac0e0910d170203f20e0c1091362296c0e188e70fd2411c2a7861f0bfa491ca06877900464ebc12f811901fa12ec9178aa882d704244d88a9b0a9e17f41488f051f6a326c5238625087a059c0b58cff0fd22a4c2b88cd509f6123449040db8ada07a43cf87bb01ea40c406d8f28834b123497c82f0800b008400292e503820a3c26b84ed09c20b4c2fe810b1e22044c0cc81c908ea30dc73b87ef08f60f12085c61f0bfa491ca0687790046410c382810b034a211a169cc5518da0664152428f85ce0b4c147861718f50a3e94a854f07aa187c2fe924702124a0c2ea93af0046042c25d83c921420c8c14786171432322c0e183e78d5a331a1e4c61f0bfa159428581f326ba0f24738843d1b920c8ca0282cf046230da1eac61f0bfa491c1e1929481e703cc80b42d38bfa042435086850fd60f545dc8a0909a20b4c62d8c210226066494185d518ee42841918d1918f50f563508685108a1fac30f85fd248e04242a7879b24a610f419e92830baa4ebc011810b09760f0c1e490a10646457437288410cfa4fb473d8a148793159428581f3145d0f0e2ea870515490cf65cc87a713f10b9e3508c7d0a9e49dc5e686850f3635942688845029e0cfc636819907cd070697286a1004226b4934854f02121e7c0e084d709f625c4157895312da070c30e84470ae90706084879f24d2153c0e086170af9070635083170f4e254a002c02105ce001427684e107aa09e462a82a518d9001601082e706720af408f82f30e961a8418e81c125f623c44798c7d04f2323435692770a9e1e6c3ce926f089e00120e0c02105ce0ce415e811f05e60c743bd833d0d420f5434288450fd623c44798c7d04f2286c2a788e7191a1e6c0e086ad108211043a482830f390b9e01082e709ae13ec4b88999055e0d1614883c285cf0b9c19ec61718f6153c93b82911f6a1bcc312843d0ae21fa482391df0dc90b9e18e86a105ce042463e82790a9e1a146468845245e323a173c6a110721dcc1738c7d130e282478280c306890b9e34287eb0a9e239c0dd8351052226648638a1a846f1b2465a833d079107660e382cc828f186c59a404d9b2a20943ff8787009903ee1d284b2809b4aac314854b049d008607d80210c92013413c81470c3608dc66a81d8846f0a9448c84ff03b3014c0c9c0110b9d051e02682eb0c36192413c8147063a004434e85cf09e62d1c62186350e320b5c0ec417780a6173a0a3c64904f200441528989063a026634e86490b9e139426b82af013101363248279009a2a2c54e82f5218620ac38b8402809b186c008831d009a3c442e7404d8c9209e400886a50d3a1a1459c880f09ae139c0bb82af0985008607d8aa30d420c7430d8193178215fc144804d044a051c0cc8021190106662fc816d0452084c505402195460c7430d8bc105ce0af40104147822619241158505107a053c0e486d30da24e6411b8419176901366318bc105ce186c18e86a111c6238415e80970d0a3124422804d0a72100464086bb0bf2165c114833d033236fc63881470889100635085ed0615013663186af186a01348b38625251a32020c9c31d0d420ce430d88e311c2192415e82790d0a4664640880f108a1c442f684e50c5e196c884845108860a1c89c819306660b5c64243b18bf2165c2ea8c7087330fb402740fb81f60ec41cc43bb9942178a1d8c61b09f2004422683b1251a18947bf43b1802213e422685cf2602278a1ccc0fb0c9209e4972844d07620e643508a5b25722aa402c8329148d0ec632492768733113432484b7178e131c2f94345840210a45b640fb8c9209e407d861b068a13e42268b35260210021a2d2b9089a2aa431780590d5a19641919097102e152c2a785510e622a6c5498399124213ec2bb81bf095a26c207dc44d01f6004427c83450c92365441687310aee06ec21f83799b2a20ac37c83b123090d1618e8b3481f7192493b83450d42113432480fb09da13ec1bc85ed0a520eea1bcc993189e0a9624682f081f70d14350844d06f2152c07d854f091e0c7425b86cd18ee2ddc39f82a508f20e649c2832319664dc40b185168777131c6a140fb8a96153c29486a1089a33cc366873f096e264c63b81bf142a14f45bb80fb02c60eec64544b7889a174a1bcc6a1063a1e6a1a2c345002213e435286c7104a186c1bc43b18c5e0c8c42e865e86f31a8418e8684868b186c350844d068a1384633831d0ba50d16350844d063a1e6c2e98026855f1164429846f13d909be1298fce804318bc35685ed04de1a7c272879d1a7218d434284510df207d432d88af11620bcc13a80210ef509be53f8b9d0d420c2a0f9c1c526b216b204bc4db08ce39ec3578289262223ac36c86350d9a13ac5f3837906ea1c9c12b874101820abc3b0826f03e6155c2a687250e12228c04b83450be62ed408086dd076212da23ec62f1939007e00b801f023211f425490a08bc7185c30d8bc88ba717b427241418c3605022e6cc0d0dae2d522e3ca190192) (ReplayFast.packedGroup 6 0x186c008869d0b9e1a1408d859117fd020601080810132061c09c8011000a04249678cd7034a1a9c9ca81cf0c2e33f204cc081004200140df8099002204241f88a611492268435285510ed5026601082e9010206fc00286a50c92004434e810907e2038c5c188ad11562e244ed8d950aa21f4c4129091212618dc31c843b2679020604082790042001404c8a6b0c36028427e8cd5054a243a050c0111a8a173a04cc08104f2008400282eb0132258c152831d064e028204cc69d0132351405084ef168e2f7c30d8307077d0286008812b0b9d026600882a512be0c7430d80988103008400282790d4a00446a2869d01022fbc5f5861b0b9e1a141df408189c6154413b817320924244849861b0c3a0a0c050842f117e23040914021800a0084601402d85ae018c1288332804302040108187000a29b41f78c09181a0c7435092cf0d5a185c31981a50f3a00b42a78bfa810300145368021000a06fc9678b8f0bfa0c745f886a1021227d404084d10a1a18743e28bd9026a44d45f2408189ae042c7884021800a29b413c8005181e30246068b550b2218bc18e861b0d4218b200fc61b199e2fc2002c081000a062c010875d046e03740d29395033241b4008801f01f6173a11bc18b00420014040875d0c3e17f4836801107e2038c0f98ba9046e142c80985cf072624fc15b4237831600141f880111b2a209404080210eba17f483680dd0d3a046461186848317062c10ac139037f038c1f7418b810200140108aa105d6263413c8c7f0022062c1528b6f064e369441287ff1906247430b8d4e831709e463f86a7002231842738da510561c5c90c8c8281f706a41c440818102062c0c380050d4a02040c5810901f6001427c8011003e0cec0d4c61f0bfa491c94185d50045062e00280110d4a020407d80210e8a0bfc0bf821b031642b47b3418b800a05fc35284f907b905fe30b83ba81f7020407d81399e0a17f41f781278426049a07dc005002213e46ca882501f61a740108139120205fc29e830c8273001400884f91b2a209434e8021027224040bfcc2f0d0904e6002801109f2365441287d90f8a03ec13c8081004215244808139054a07842e78c790a3e3ad209cc901027103ee010872f0102001427c801102fe0e8413c86df01f505fe010872f000a13e400885cf0102365441687311046411c41287d904f2062c1528c79087e3ad447387350c661244699817f142d062e010872f000a13e400881398b9e36544119047057631e421f82eb0e6a18cc07e40818102001427c801101c6042435286c7104620b482383ef1a2204e459c84f90316185c1b3418b8e621bc437b84d90f2104e600280810bfa04d408480e307de344400884f90d4a0ee209ac1190a220aba08cc3c30b36028a040c2790042001400884f90102046448084f90d4a1b1c41681a90b9d046600886a5038224041a640818042001400884f90d4a1b1c416873110461f3c82388250f8a1dc42b28139252e020408c81350a1615c40c583a9202106a630b8c510dee31a20c5c2d9075a230a09ac139026a03f44de8aa68233046461541358c4615141c281c725b6080410989dd017e10a41da8b788233306485b8c1e810313e435286c7105a1cc409c9297104a1f142888081055e424408c82eb026a0d0208cc97f0dee25d2040ca7705d625aa002c0050042321c0408119030f49142fb92f90096049e1148673275e25e43f7411987de2a8c5e08c81063a1a845b88329278902060028021190e038c0408c630d5e2a8c18e86a10c3e17f41348bc10afe04646248f11055a185c64241198c3e17f4923831d0d4211cca06877903821c140118c27108e18740b18b710e864662071c6bb248a17dc0d44081800a318c0108c8719020e4c2b28c350212187c2fe81f301c615fc040850b1e224042040c61f0bfa491c508940d0786020461380731dd9038e1488f051fb2084c03c8fcd04ba3bb2049c5911a750016010800501262abc30f85fd248e1b2408489b10642049c35e847901fa185c071910d150e33540c5810f14b629e43d3853b250617540c3854b004633ac08c8d8081c71af430f85fd248e1b2429c940d0ef220f411b831b1b3e4ebc49084d70232165c07181bf1c2a232c554854b06460f9a093c32115261544093910d150e1bdc36c816b8c2e03f2093ca9309c2491c3bc81c1072e29e41b9861d088e494c55a8f0a821f18740c240db89c2442a049c0050126043c0b581090316036c123802d863a1a8400f8127252a466441c90470ee600b206dc9710a26036a016c01f021211e401681130c3e17f400d8213078e12a4a03402d8c3e17f492384790d7a00b415188210046080414a8e7706be0ac446c85c525d2171a093c61f0bfa491c9418126831717f423c86c91e0a3ed410986470b2e349a0b5c6a100420c740b5410f8042062c2fe810f0d7649140d4c2290941043e010818b021209a42858f1101b60c7435085fd0c3e07cc0848215021e06a210acc6716ca31ac9e08bb08353142c7888551042a10f4517876d036e452c0d482ce842b154420782152786185c3d18c8a83171a846368c55063a1bdc93b86d88127001435086c908e6024c12f85fd0c3e50343bc9247275e008c67580e30315097e010890102d709e46469277191e131c2c8862d16f9024e010816b09ae1384049810b18d9))))) (q (q (q (ReplayFast.packedGroup 6 0x25c293898325bd025e3118541070a169c94f90d7041d020630e930506ee099a032c081012e0194060c5f9024e05b2032c0c10bfa187c9238097000a0204084835b1cfa04e428383c108ea0192060c0050102025c97280c1044a141c1e080d308ea4434066819502460d5426380d70be610f454740d7991a31f46198e7f191d019606981130a0e271c075806500461d7c1af85b3047e16b2066c22501a6141c31180cd06b228340f189c6819b188c03280230baa0e0411f85b281830014040809725ca26b42c692cf0c3617b435680c1128a112423e854b0196443427240cb8a0610ac23890651b0d03064d6858d094e4b942b380bd221a15b431786ad0bda186c31a86d909ca1e7406b86f90e4611442218a5b116e22e44a9865b018e13d4143811a817b140c0464097812e038c04b80bd000a443404092e5021203041fb80cb019a2a4c5368a7908ce136c30e9310819b4b9488680cb0212187c2fe8363019a2fc460d8a050c3a0ddc03980c90db2021c6a8872307b2058c70481d0819b17f430f810925ca44340659295019a03746048b8f181a0cfc68c40dd8d5e443406e40cda52a443497286af08ce033406e8bd913ea303478a871d2451037626d82ac819b2e3c86989e917320ddc6bc40cb821217f403f861f06c607cc5d28c3d0396313c4ff8c1505821acc30e86cd0e66032c760833f27da34e2065c9ff037606ac0c68eed02c615541618c40818304e42878df2812f09e404b8081017a2a1c5578a5b155200849728a6d257204cc0fa40998726136c35980cd09d620e406580c10b2a164c3ab8557096a1c94080409781ba02f40028081012e303c04c81e3181e31b46468393179a0ea431e84c71f3a0d0c1498fda813331b462a84db08ce055450d4097823e443497282bd013230246338bc7189e022c474861b012d026604c8bf11762186c20040998d5e44340b28be508ce062c606859116aa3f5c04c418b8abe2d520b2c56725ca44340b281e30752062c35783930bda0a243178533067e0a4c7c7418b82fa047c15e8b8f05e60e4c3a5862f0e8e073431e8f9c82cb186c3578165031618bc69c832916a9062e2f684c701ad05965c78ba5058e14944f44155a4ee39ea09cc9450f3e03d43dd80fa81bb020405e859d135a163431792cf0a1e149c1c983a90c7a405205ec081000a14fc05e80e30bfa187ca0683d7248e07cc3bc87a10b3a4b3c2c68945072604243cf807f00e6336c5b340bd800a020405e8a6d155e296c010828901ba1aec11485f9251a05b42cb84a1014607bc312820114f232ec07e84490a12167c32e8b690dad037600280bd155e020452d8a9314da2aa495c80dd0a120abc53c8449207e20443ad840281bb02f45498aa914da2abc95c808114b61acc31785330652167a05ec081000a4b9405e86bb045217e4946816d0b2e128405181ef0c4a080410982070c76065465d8295017e14242cf82b1135a15f43ba876f04a6095c38c9175060a1d8430683230b46099205ec081000a4b9429f80dd0a120abc19881950d42048c0ca86a102aa02f409c8bf1080231b205ec1950c6a1c546048c8d185a0a242248b3f1e160dcc05e41398d4206548cc90470d9a1ccc0aa807f0272303c5ec8289221201cc664833f06ad04e635081950c6a1c5c1c98401186601cc09c80bd06e64d646c983cd1dd504e69ae9219191d048e5c78bc7179a04e45cc40dd81024b9415e859d259e26b42c686af0bda186c31786a1061634e431a87170e3200b45e540d38a7e20f2040c0050102042c04a852904f20d6c2b5910d0f7603d4091819502aa034c06e415593ea285450d89f9027317b4317816481bb0374160813908d2075a09cc19500e62f644b684f502a9048e04a827906b615ac07a87bb0a82188c263863d19f21b5208dcd4b0ddd0206002808102170a440ef40fb80e6037603f800081432d241254081800a0ce415e8081023e0bcc294877d0f5e09e492580dd0a86028206ed24b221a09e429480dd032a03ec6078c6d155e286c6468c3318aa2df4357839306ee136c982829907b613743e485550ab216442c9871507d647ca07dc1e70db24664391904701f6464488440fb9812319c6279305185903762a080a1898e49dc886935d011e31b45578c8d191e31545be859104a6119c14c8d3d0bfd023e0f386350f3a34e437c854b0646162478d843d1a51020600282790102143c2938d4d01ea1eec263863d1e9502060029277066a00142948279010201fc0478a6d155e2a4c55489b114f24ae41c9844900e613941d48cd8811f023c002408184f20204263863d0d42409c6bf408f8d42020403f852904f2023c6078c6d143604fc6468c33072601cc0008149074e131c31e8ef0811f4d74350853f06720af436686350e7e1c5c38c86f9098e1e7469c854b011e02646338b77191615541278c76813317b45aa82d71819023e0478c09152e30b2047c02d181a101461840818a7e14a413c83850b4e0e9c10784c70c7a023c9ae8080811f303c6368c8d16fa323c1c9826e8103188c3ce854b21ae41bc94f843d0606350c3f782708043186c557400581320204010800514ca0ba410a8b86805b12bc031802d011e14d204cc081004200146008a65063a186c175895d04f22ff435380990c5e1a74050821f0f3a135c1f4409984f22ff4600831d17d2) (ReplayFast.packedGroup 6 0x32e4606401f803e1a9403b8005012e007c16f8add00c626dc18f8121015602c40028097003e0b7c08d861315cd02c616f8005004a086c59c84ab15c5018e0028097003e0b7c09080ab02360784031842315cd018e012801f8242025c05586a1000a046c57580630a92186c18e86350d0a1ac412b884501622f6c6018623050a007c6048f4f04021732058c3cf011d007e8b3801f0a9e12b45fd406380ee2f944fa809701920c7c0028aeb052e188c350811b0bba1dcc15882011e9e30246068297063e032435085dd0ee60ac430d86350e322d2c031886708ca11a413083d917f6344c6a840778242002404b80ab0d42001408d82630456044c03b8af5055e02540e084d702561c840588aeb042230345fd89f518120a5c2ee8591265d02c6002849e80ef071c1c2854503c201dc070820b13b902ae0028cf1000a2bac16e8964812f048400480050236288453682e50d5602ac53385eb012e268405886230a9204bc53280d1024e0e141c380e901f904be0908009012e268408d800514da288417280ab14ce02c40c48bdd0646437431e835c81a3002452f861b14da17ac09c8a648163002453689a10bd6243c51086ab10e20ce452e80130746297c0588a6519aa03448c940b183c2150c6a680430346135c28380bf2542044a04bc1210012046c53680ab14ce17ac190861b012d02ae0028121001229b451082e5121e046c34e810b0b2e17e410082130416186c0558a650182297c09789a10e4220e43e381410a8217547578373146e2aac08980b11ace298a0a0c00914ba33241428d5c825f002408582130416030452f91531a9a08ec283811300a202fc0f540ab82420024536800514420b9408d80ab004a002430d890f14421aac34e86c7104a38144d0812f14be04e66a2821a825f17e42cb80a3074502ae2b38121001229b40028a210bf2165c172890f0d3a135c66a82f5055e11c4855908f14ba02ac2f289a0824f159c30d8a6d0d3a203c4088e05104e26843638125870e3352090c00b0242048e002812305d237e2091c005158e0b7c5c7412194920014145411b800a04845748a6b023600245c64121981e001411c411b80160b6c535411580be0cbc6d74113801629840028adf05be2fc2085c5970bf229a416640dd81ba22f458484f1164904160fb848282030cbc4a040ed81da04941b640f9801603ce0028ace81d7001402b40df81c21c6a06ec8bd1271035e2d883a6813b02741c2832c81a71aa48e3400580160012066cbe5187a31042aa80f280b727fc0e5805b05823b52040cb8f174a2e644f48bb104ca0202065cbe5014e27fa055d2c914d501960c18f81030634ac78b402d84ee1f4c271864d21250076184868f04f5004660484db189d00160168005003a00442838065059a120423a87ef08f620da016c00500220074240850708ea0f040664011800a0044016801d00ca17f430f80e30212491c1fb82cd042603041c48368814b0e4c7774011805a0194065835300ca00b4002801d014a34c4177801104f202aa065c02d00ca05fc0168065000a00740528d3105de0ec400880ab81561bea052c02d003a01940088005014a0b34109820b05c2030629f85090f42410c1c1849c814b00b400e80650022001404a817f05de0bf204ac509055d00b600e8005005a0254112829f01a603e2016c005003a357c04a8005003a019492581e7002200b40528121084630e2052c98300220e82016c005003a12ac002801d04f2150403286a52496079c00886c7104a208c3e29047005a3ad421f80a50c2e31a407e894d142d02961bc90d122cd00b64c18192803b035c0848065003a1d1400e806501ba03040ae802d128a18bc30d86a500220014967844918ae425c279854b01960ae2016c065003a00440528d951046411c41586f90e2e20943ff861b057a00b206ec0d70212019400e80df128a004406e8d9510561be43a28ec70022101454b860b02b9037e06b810900ca007406e83b100ca00743a2861b00223654411904710561be438b88250ffe0af40ae802d820a4614016827e81af019400e80110d3a34443cf80d7128a0b3430e82010b9e332414280dd01be1d142fe861f030e4eb206fc00500ca007406b89450c3a3444008879f0b9e037434e8685101e0b341008cc9051200449678943152e182c1ad40dd85923b1a06bc065003a00440028623014a035c3a285fd03521e3c6fe8625219e0454191940681af007405280651a221a9400892de814b019426b82af025d025e34e8685108a18bc884871303710076002810b012a025c4c18065000a0a9c00e82cd0402004434e80a50d860b4430d86850ea2258204bc065003a260c04b82cd0402004429380a58d4a1b1c59c8825046614c40a087710f8a45c204bc00500ca007416689830416084c5a4820100221a742b382bd20861a946178b3909ae293406f816919761b3405f8273199201cc2d58733014a02bc75389fd032100760028541061a001419a801d090a019400289830672004434e856701ae1b0c27984f707662c4442c895b10ae04ac47d893d08d2025a06bc4850d3a365441287c50d0a05045e24097853200c200ec09500ca001400e809712ea0bac542401d800a15044c1806500221a7406b82a704f2007475a8d430d0a10f44128d9509ae1b0c245858481af001403280110d4a)) (q (ReplayFast.packedGroup 6 0x4002890912160a6c34e8017865e05fa000c0ad00ce005c08d8001037e02743c18d53032a0a3407d81a500e603fa085c0ab14d902c60588a86815b027400081bf032a02b45ee80bd0f7603d417d40ad834a01fc07f8073015903fe002924d14f102b605680fb8f76105204ec1bf032a069400282eb05ca288427f809d01f601fc5118073004a06fc00081951bd23bec09b8503082903ee5ee8025053902760338795002e046c05c400181f20024000810b05ba2a4c07f8195034a001404e8a870f7603d426f88bb025203ec53c4129952615042aa8a9b02ce143c784409d813a0ff4000810b05ba2a4c07f8195034a291c14d807f0251028641880a0825329e45498a4700e603f481387811d3a003c54d4001821602740ca81a5000a2c4c51980c302520ff457d807300fe06a400041c184020eba0d4c3fd14662b1414c8afb165e0d843c08b1c83330a443c74129800a042c5198005021602742cb8195034a2c4c5848d710f9a1cdc18f80c30252080461b92771a9104a600284291589042e04e8195034a001417582e5025222cc0df92bf144e03d451280c5021635c4391882d0332288428791891be610c20ccca231692176a094c1bf05ca0bac0ca8005013a069423f83fd14460c84079c61d151902760ca81a5000a06640058129069e0bac23f8a2d0352289404e8a210bde0c8407992df086103ce3ca80f28353002c0cc800502520bac5138a2d032a11fc0d280f9090a35c4391882d232610c407982910c3e1e3c3ca83c68253002c0cc8195034a001451980c3025203d400288b31626000c575850f072606a2094c195034a002c00281991466030c589800301f214fc57580d7072604a479f85ed1662204ca0680668253000c0cc800516262bac1c984e9032a14fc00580d701f235dc09484990f06204c0428b310b0617b421941299ed604b40948e6120fe3e620dfc00901f106e6100812a83330b9416e800b14da0b74172800b152603fc0018195034a03e400284e9072606e429f80d7037e066409b81c1027e4ae47b687df1cc9070600580050522204c3c7828d0fbe29e40398ea0837f0654002800b00062a4c1c981b90a7e035c6bb8f6d1ed64ae424c8aaf17261e5440941998006002c5498393000a066479f881325722aba0dcc50f0f7603d40d4c3a91e7506960d282dd05ca002c4d841a5800a2714175800b1335031606280c3144906661d487df1e0506560ca80f88283067c17b8140832b06240f28543036e06bc295819f07c2466c20d90990b59064e522869d000a28c4197829b02fd063603c929e831700142804187a31200143558908830b184c3148f7e83070a44379417f9a6e03f2079c005102603ca0b6ca05072627d20b4cc49000a2c0416f800b14fd059e0d681b5264614ba0b2c61704a60a6c2b7415d9f7e40a42df900c82ab3f042de900e8283106c03e4139813e3612097c5130a8e34b205ac0f501e202d424e4121800a002c8dc411b8baa1fbc5ae411389e6044a048c0050121023e00985ed0a01022e88a8aae8007000c002800b162d009e98d86d4802b42a415840118c261ac42a79366801b1ac4197926e800700340088c2d16ee000c640812f142a00145958d8d022e31da008c3f9001a000c1a2400d800a2cac097800319020034646861b002230b4225800915520a5c3508a15185a01cc1908d8910720dcc3b982dd1326302406d8c6708e21414150849d017e039406a86d3056220848b94011800a2cac3588c8d0c36000c006812f142a0c84263800b055e2aa4350879d05ba009c2828992801b048409785c5000a2cac14b8c4f0d3e28540018c81064223a40458c8b0c2e00443118e051072203c3b982b10402080c1028c0909da32a473d837306ea11ac5c985b5002a32342f4844d22d6104c330800d1a8500466458617025e000c6408a15185a313c19081851811000e645800318ce023c63b8005165600245548297025e28545bb81670f02091461687890f8e0b744c980950022313c2e28d4a8007023c63b811b027230b45bb812f142a01cc0048aa9000a2cac0b380030a7e313c21c873922ea2b42001c12f142a059c190800516560d942a5832f15a2200c3c68c4f0e3a000a09cc11b0a0e079c0478c7700122aa4350812f142a001459582cb191a2ddc30d893a82370024554800502362caa047cc8b0c2e14dc364800915521a840978a15064200145958b67191a131c35882dd011e264a097c0051656002455486a1052e322c5bb8d3705ba0c8c6978992822b1ac408a412b80e618743668cc90e66049e14290b9032104860048aa882370b744c940e98d420c1a068c5b30d9e1a6a058c00505ba2c2204bc005237101de4e280c91611018e2a88dc50de1015600281ff15264bfc5894043836e34ba00fd0ed00a9004e08d80050242025c35080ab003e018c16f801315b6080430c831d00ee0a140218cc9136e0e8c56e8cad10721be43b987c701622b8c9ff8d4d017e488a058c619004a20fa03bc01315b6082c109807717b626da03bc3510c320c7435086d90e3a01cc0dd81e7084e3c5457180bf15ba112c32790431aea364a031c06302420d2c04b831d0d42046c00f8bd90c3201dc31a86f9029e0a1432e83cf023501de0318121012e35cc0554063803e2f6408d83230c32025c0028aeb0d420c7434288450d62) (q (ReplayFast.packedGroup 6 0xec00b80370c3e01242fe80270b5e4bdc34786970d1200fc40a853f0a12161a013c23b002e00e4024800b046200dc0848d5d004e00f40ad81ad000a015c0d9802f0f7227a2017c005005e348c1f28220807b00f430f85fd0476002c024803b006e009c2c3853f221a04246ae8d11002e00e41f989f70ce21894118811f21c620643ee924523d60e942c7841f080e015c001923900b64a54040806507361da402a807505b62254033407581fa088c523406782460b6c04c4065943228144d88a0913f220044e240278c3e17f411d86750462012400b80370b02053481e9137004d01262fe87950c064bda01dc109002e0fcc01d80490bfa187c00b8037036e191c01a86710af60472024c0170c3e17f401d800b07e600dc92281b7036a00d465e87dd02b6001a01dc579002e187c0db8026802f042422d85410c3e00ec1bd86d523461a44347869301a2066c00b404180ee28ca01dc45b0c3e0dec8ab9078806f17f40ee8006806323ac066402b8b3216ca014c005165d008600287688033187441c40178c421072000c11f0016042c0028a330d6203e4523832f000217f414881090de63ed400c81a5087a189427d890519861b82000c005001628cc523829b0002047c010802900062bd488680168043002c0108aaf000a28cc2f485f9000600ac07e4001823e002c0858005146603fc30e8a47065e00c45578449000217a42fc80590005000608f800b021603fc0028a330d6214a4523832f00622abc2248001003200a422e84fb081e000c2b48dc91526165c35c8a9b0a961b2423c869b006e1b4c28d856301f900de00580051d7e165c08f8f4f0b5a249408280b30c0604f2018c11f01f217f4148861f00024f42015c31304a60a6c35a85910c4e0b5c91e82c48053006400782dd05ca002c55780292212212437c802b02162f0c07e402b801e0b74172800b155e17b453640298016003c16e82e5065e291a00cc00f000e006416e82e500162a8a00cc005131e49f40058918801f001c0028031001e2c9400282eb001628aa007c0f9001200a407c8007133a00c4014809d000e001422e801309f600ec00c800f005600dc7a3809b009204ec0338e68806f04dc3018e68805706b4003851301ee12541c58d1d034206b401b400f800e003c020828d0056021425f8510808301047ff8ef507fe406a020c0070a2212fc0428783035a04bc01bc1a5034e0192007d1d301de144c00783f28033004c003845d0062027400c828d0c061e0c07691d301de1444289847111ba128c07686d304aa0fd200cc00708ba00c404e839f027a02fc00c80f700ea026a00cc013000e11740188005005602142888513097212f48e9836f194e01040cb80d9006e10cc00c8103014902760028a2305d62bea04dcf9f1e8e069c83f8f71025a041a01dc447030100a607c8031000e00142ea803b005202742a280f50026144c93281a5018a026c7a48463074a3d1c1db8f3a813b001c07c803b0052046c018801309f617543118005034a026c04e8aa5014611dc09a80af0d120e9426a854b014a431c3f688271b2a28cc93b86a1062d029601280030bda2cc204ec031034a001c00280f5018a144c67b86d48137188c1fe8eb301ea03142898f490f2a118c6ff83d11e8d00a63118031000e00140d28fb505224a0c33a807900ce4d5c40985d90b6e0ff492280f501ba0314289840d1e7637fc7a48f2d1e8600a404d403b8212001401d811b146602743528431212a288204ec54b0a9e446c514403b806200ec17580b1023600c41758005013a152c2a7911b1639027601884f101f20bac002809d0ae615c40dd845716621134085409d8a92188c3f587c51c320dcc42d85ac809b002c07e403b81460e1401b4031800a24e40188927000e24c401d84f9151900ee0028617126900c6002800b063a2422003c005000200c449c8001032a00c448380f900120004018800712da03e40cc8921052e0c7c4a089990d620cbc4cb93e3237632e2003c031000201344cc80f905220654005807300620fe403f80fb0002001430f8c9b1f6a503492387792086008c4a0806726ae0be44098007248a465c05d899703aa00ec05b404d832a002c039803107f201fc07d853f000202741008965089202941b9842b156e013400140a59e62248204ec001001600c44908297032a01cc07d809d000200c407c800b1242259422480a5017e18740398321041202ac14280cf0eca1c7c2058373073a11bc55b40ab800200c44b284490a7e002c49086a10c3a4d5c1138d8906e627741098ab6814b01cc19082b10eea1ddc12b871d024e033a04ec195001601cc018800112420a5c07c83210006027405f82b10eea1dbc3bb8257208e1c740678191050a06ec9868348813b002c07d853f1aa601364c080fb12ca035c2f680a4806303e4004809d05be0004002803112520654166861d1b4e080447b804d125e02ac49690e5043a058c6a8892a815700040028195013a0b7c47b80311252187418f80ab09ce2a32026c31f0d3a0b7c002804d125a11b42aa90571269013618f869d05be03e4002812b017e03246a9892a806302740008005032a0b7c47b831f10a2213c07c83390d3a159c0cc89371246186c14c86a5009a24bc106892d017a24ac23480c9006101362a08923126e24d4012804d09ae10b41de8526813b) (ReplayFast.packedGroup 6 0x462427984f910ee030403a40a18016006c01281d90d8e21cc279887680df1a9400d406b8036001403780cb0d3a01ac03680a101321ecc435886d0536370c4c1861b16750286002806f003601ac03682df112602e4442406f800a0274065806f00d201b4000829101a221442fe8183019e2f6c76e8fd108220282068c0cb0036006435582df10e6005c067807509f21b1a067c0250035032e004809c803302740658018819b220416f88928033209441380050fb21e1c00d869d00d601bc06688a50c3e005c0258ca5113a370c43180191b1a226a066c00904da01ac568886a817701ac03780ba8197001441280cb0ffe43ea065c01b1122002c39540bb90ee272443c409d813a006c00282df110d02de1558000812301ac03780690175006e05b809100360b6c45c40c58016000205cc61b26f90276005886e80e30004011401b817201c4035806f06f6236c0628729013a148c29088cf08da152c29f800911ae468c00d40c580e2005c47988ef00de01b440287b4817727243eb8438813b01c4035806f0e5227241bd88da8123002c4414071915201bc035807111b6024446789c90fc21cfc136809c812301c447180bb10be355c44188db00d601bc65287e10e7e024205dc009000102e6004826a80e31b24037806d00e221a429e8009110623bc454826d0f161c643da8b6711e502de002889680e301c404ec009110501c603580690d420c7c04e86cd0db23544399871f119e063c0388990813b185c477409184da22a2038c37300de02741c288c880030244038800105d6047c00785f9000501c6002800105d6047c00785fd16621ab407c861b063a1a842f4862f016d000608f800f000a17e45168a21000a01c44cd811f001e000434e84ff0bfa026430d9193104a231450e4071823e03e4002811f001e00042fe85f914420264516861b09fe46149808323089a0624038403f807e05241d2403f807e03d205bcd390d0a085a053c4db2401020e05b808301d6492c05340838106044c04180b9001629ea041c4e7010602da05cc2df000a2bf205bc00b000a0c6205ac54508b2083c1c2862301ca32d40c640a7a54a10d426b80a5814a14fc05980f9000e16ac00480a713bd02ce0028d4d00ad01961898064807f11c49b2402d862a00b432480b3065e0014009844d09c200fc59740b38c9202cc207844d002502ce32484e10025021e2268798805b1544043802c8163076c96b40a7808e029a056c941000a248c055c2df0016008a053c0b50949029642982cc814700143f2409d8c3a47ca04dc54701bd02660c98aae812f047c007809185ca0b74000408d800a0e6a043c4e3086d021630a932c8107005c0094081802609a4091401b88e2354c281801b082e17d40a184ce80ef001412c4075954601c602980fd0c2e01c401286a50d3a2ce426b812519aa0bd40028259135221ec04680b9017e06e4538407181fa009430b8071070a33540bb4071804a03f4538807102120494550836b030901c6166820114e203f430b802506e61a9434e89a90642021c0418b3907be18143038a9519aa46643ce87110a96375430440678d420c74032c61b0db1016e005818a80330c8400c404b96e2002c0028a3f05be2af2024c1ed140900fe3148062807b001458e403781862842013c2df0047243c0138037123e248401e802315ea02f448d89150c5e01c407e403d9242243c01b891f0be2246427c803c804f009c1d989208063186424940279242243c0138911006e247c22485f10075009e4898037123e2484352890f004e4624412882b0df203f4309862900620df4099403d889a00ee0c280fc806f042447a80fd1242243c01b869d004a0bb46ca403789f2005c48c4023806e008c1664037806e243c48886190be22454069869d11ea2094462890a806f243c166803b10561be401b403b8be2034c0c3891507660494011c023085500de48885f1126603f201ac62901f900c630d85f10dfa1964486844d12320794017c42301f9009e48784d709ce0ecc0468914802f187c1bd8016804716ac00340178bfa005a00dc53f0a06161a00bc007000a187c01186890b5e009c00b822f037a175c3f140178036141c28480170c3e008c34485ad007a0e346af8057252a002c972923906be0dcc26b80270076092401785e10cce00c2017c0230036141c35f40239abe187c0118017003614245ab8027005e00d422984b0805f006c00b861f0a120d8c01185ad001600f41c6869b000a3afa011c61f0d1e4d7c0138037005e4ab4011402f9abe006c34780170d2e142401788150b2e141c0e2859b0b32163c075801b017e142400b850709ae009c0019239007e0aac0918085087a025c15584890f921f0c38a85cb000a0e6c3b48b2f0c2e170201fc04b0036009c30f903d0109008e00d8509002e187c0178cc10d1e1a5c40a85970a0e07140f8859b0b32163c1b18027006e00fc011884700ae000c024804b1692029c0658a19141227e40b683df06ee3fd2025c9fb14d901266fd8b49014e032c4fc89c5140a0ddc14b8560807f187c2cb859b0b320d8c0118847102500be92885970096166c0138090803700bc01d801b006e161c29f8027002e00fc97b911102c100fe0178037004e011c0b0403da7c216ba017c03b006e161c2a180170a7e187c6608027049a058400590e2804f)))) (q (q (ReplayFast.packedGroup 6 0xa411580a08053000450c8b7b062630c494a807301b6111c3668c6b1b261ccc2828373071e0a84243803c801f00040678a19001603f43508b7b191e003c618807300f23214016806518d60f64043866f0051003e0008a19045602d4284800e816300042ee8c8e80a3000435886a11a720c8c02840ab821e002204ec001165e0a5c3508c8f24ee20e403387730e3e0ac410080311862188c7a780bd0011021e000850505423ac41b98395186101be043800880a335cc05540298002321401e8a19022e00a2007c001191e32140168c6a800f0004148803300a2002c01a831d098e49dc06c8001052200cc02884c70c4a17e4007800b006a1a8493b8839000e1f1c0378009057e029c3148c6c80df165c2fc809d26d600f411783af27d5003e00082910066002c01a84c70c4a49dc29485f90b2e014406c800f09ae01bc9b591d903f602c2037c96f0c52134a028c0010522131c0058035017e0324063806f00d2078406e82130476014206ec5f91d662adc36986230eb1036635088390f8e1dcc65481c122e100d601a809881a7186c0c540cf80020372060d11b0079027e239803c8033027c00c40bb8d7e0f2a000c005000102ce46e803c815b146c01e40a5a15e00f200fc1891a9a150c0db81af003e050429540978a960d92041d05508aa1e72036c4db001101ae0b1891680af14144054053888e002201dcb2f065e2dea017c00b00a9008e08684c92169000600580090002005c01184d709f202ec1578077004b187c00b81c280470004012800b004603f4000802f0c4a3ed402b402f8002009416f800b004636544168731219e0c8c02b8183087a005c1488349037615dc5904023802e015c0c1843d00460c74098402380ae01d435286c7105a1cc486485768003000401780090016009401181310075007e9af818903ca370c20481b7035e00f49d185890d16007a01dc0fd0d4a0b7c96f8b2c805f0004005800909ae13e42798083055e05a40598097085a25ea011c0230076135c15780ba8047015c3c2898305be079401780988003014c166820b0426080402b802500160004821806d019e03040358023015a029405f829909ae0f4c15840cf8016015c029806d004a1a7400480cf09f201d416f82d516422bcc224881e819f015c1d0806d80021e144c182df0746008a029cc2f004a002c004806d0176173c01dc90100a61e1422682df007501b61668057001601b406c86d30b52037c069406d80ae0b34109802500160024368807d00da033c06fc1e71ae606dc1fd40d9985e4d7c004800b004a033c352898301b2118454740cf8002008c1bf82df045a05e44954097801213cc09080010d3a0b7c01180990ab6269440d809d0c3624ec01e408d860206d42848d6280e317b4004403d807a01c4002808d0016000404b892f25f6078458d802508462c6204bc00b000201c416f802325f6078454c80fd004a108a01ecb6d18f600f40058096807b033c63e8c7b0c522db4189867902ca00f206ec0c500d1033e0848070812f2a6c14c8096817b12dc00140ab85ba01a204bcd5900790246224800880e301c4046c00b011901c6002807100162a6c58e83ab16da0a5c6ac8c7a806300c4004407987f202aa038c0710c3601e4352800b0756025c34288250012002c8c484f324fd01e6038807900121a9404b85f101220b7c58a84f925bd02460058097028e01d203cc00900e2002c1d58079145202441758095125d024630d85f1012e2bc43428449101e4bbc58c407980e217c400583ab012e0b7c03c8a6f0892207c07e4079817a2a2451e84e705ca0cbc011834702e501c60388c7d163a3ed43128c7b022a2db2038c07100f21a94038801700120b7c0128097162a2c6427c815880e3002c04b8a2915322a6c355801700ea01c453e802502d6086a038c00b019e2a2400b8075012e01c4537809101e501c61158070819f002c00b80750c3e138c2a880cf0e6215c421e8182819f20b44258d9525ea3a9204bc00b06e1024627c8008801f025c00740338066314a040cb7d0c522dea009c45d0d42371c04880748013037400980050102015c0048fb5019e03f43128115146d0376040800b14d902ee27980ba806f00dc03a40d181a2057206cc02501062ce206bc2410691034e000800e81a305542dd85b91f79033e0408a20803309d409c86eb003103361c1802a8197187c2d7801704764f4205dc4f902d1006600c8700817337340ab8068815711840b840a1855e005c2fe81190a21027629b855d06c9024600992c90a3101e6002928a801f003c055806880df286c3148a1880d3265c0df80230d4202b414c8d37020201a2032c0650e3e3252036c1e50a860a040cf406b800e16ac1ce4069800a24e200dca7900e626c200cc00500d2006400d82e9001621aa034c01b05c60062013c6130d09006600280190036002c013806b019a084c04e801b00d201b42fe92fb00f2009476e40278002001400d802710a101ae00d800b000a006403581d900de0b7c04c887910e602ec43b8b930fb611a4279889e80df002c00c806b013a224c446886b11164bec04888608033006400d806f000a0284005800110a202e401281d90d8e2224279888a8173002c435801b0d3a01a403682010c360c7443240a180360b9416f801900de192400580230142084c10580130036) (q (ReplayFast.packedGroup 6 0x16bc20f88208047007406782a1070614143f7810d02b6007406782a10a0a11c40d59066802300740088089019d004600e80110b5600aa008c1450da617a400e8d531d5a008c094845d019a00dc01d8011001e053c1ef80731de5004600e8d531d5a05140118129000a0044007403b803a05142a386d30bd2354c7568023025203b4074803b06e604f40074037828a151c369801d1aa63ab40118129006e03b4074803b071601ea01dc5b31e9e163c0078243000500de00e8ead0a8e002c36980cd028a008c6a9803b10f60a8426b80691e9e003c0a78003007e048401b81d3018500fe00e81451aa63ab4011812908ba00140468f40807700742a38ead1131008e2fe801d004600ae15080ce8047008c28280ce80470e2c00e8ead019e00ac2d280cb00761ae401181ab27b5008e00e861f0ef21efc01586d108e2133c01184ca807700746a9861f1d5a4fc2015c4210222072200ec0cf0056015c1c180d50fde00fc00e80cf0a0a072461b401d803a011c01f802b0126016407c850501ce015c12d8d1102c200840c58373012201fc007929d007605241ef808508c236dc3cb403b8042062c04881611a22117409b81591b1201cc01d40598126016404780e7004202440c5408f812603e202cc09301f20014054803f0126140c04780470722039c02c40a9807e024c002804708ba04a407c8505011e02a46888059800630bc02c408f800a11c42608115157101660c5808f09ca016435080f28153039c03481e9066e05440a94093818a01a4282803f0126096c054907f195d02a601f80c500d214140544093807e03140348505012602a60ed815e81270314034802b20fe1414049812908ba015c1c1850501523d3c3678ab88153000c1d280a90c7a0d4411a80d08153133406b409388c21f02023d0ad019d00fe01f8047056a0e14015838b0222069c05781ad1b1e03c2023c03f070a00ac1c58383015e20843468693034e11c40d981ad0222363c054403f8056015c067402b88e21b4c2a3849b092e011c0fe802b0d12166c2cb87050d8200fa023c125015e126c3698047012620842d640938da216840b385470a8a329c00585fd0125049624b849b0a8a151c36886d3039216cc2d68165194e059c0058093847a151429f845d0252151c09b8125185e18f408f80931dee09747ee4167800a11c435c8ab926f207e415982a882cb126c8f540938006024c007415982b2037a0b1cd9301dd028e01680c9010d00ee051803a82c3062c30c802082bb1a7c0aa854f0f35024e08f8092824703141d1806881e7036c19580de809b4a6c026408d87be004607980ef002203f2045c3df001d01b6085806d17cd0106087805f021500e6005808d0072048c6ae8d7306460014020808b1306443435880071a71022e30d8017011504f604290fd027902e60a48364807302fc9ff854303ca1b2c2c4819d007243b43074039817e4ffc2a181e50d9616249af841b007206740d680b88187030c07d408d817e023406740c3818603b208ad1d30bbd02a613e80a880c700240314035806a04520acc0dd130604e4366873f000a036c096c12d0649055e0a2809f0a961edc26b81b1093a4a6c01e400989c200220aac4ed0011053e28a83f4807b14b401e414d82ea00f20a5c3ed007905262ae803c828f14f401e41458a7200f20a1c5370079050623c803c827f1b2401e413d8c264bba047c005011d04ee22680088273185c0074115801e037408a8138824f2efc00140e3802e0aac09586a101c604bc093935d0f3904e600280da826f1a8400d8cde826b00ec01480a385b6028a099c0c7056104c605a832f010d031e14c8297012d02f604b82db0205013610c80f880671e64004400f800a02f400780c705b60132000c001006502060008080806f000401b401b8002006a097c001279902e600080b8808300040204069800201a2024c0010091022e000808a80070004001412d8002409a095c0010a5104a6000814e824f00049ce41258002052a091c0010f750486000813e823f0004263411d800249da08dc0012529045e000926082270004636410f80022c4a085c00116c9041e0008c62820b0004549410380022d12080c001178103fe0008bcc81fb000457d40fb800229e207bc001183503d60008b9881e7000461940ef8002309a076c00113f103ae0008a1081d3000450d40df8002296a06ec001148d036e0008a32818f00045e540bd80022cba05ac001161102c60008c868157000459240a780022d6a04ec00116f9025e0008ac4810f00045af40798002229a032c001166100ee00089e8805b00044ec4029800226c200fc001138900560008c54801f003c00a81e5003d0056000800b01fa1a845bd8313002a31ac0a286af0052001493b803b22b900a6084800e802b00140078001165e1ac401d800b01fa1a845bd8313018a01a497d927722ba05ec2a58d69227d003e0008b7b062628640078c53002a30c401480ab190900a60008a19002a30c40078c53001603f400b8c8f00ce1c7c01840158002002c07e800f0b8e314c0678a1916f61a8400a80170a8249dc058800901d21f1c0538005108a31ac59780970e1d0056000800b01fa003c2e38c5314322dec14c8313190a0014597803b013a1ac47828fb50402189400a400f8002033c00580fd0d42003c00b8c850012) (ReplayFast.packedGroup 5 0x4ac0038035018e0e14000811d0d421b3439b80b3017e170c1584007804e002c0958001013e05140028269000630bc22e8129198a04dc36680130e6e001c063801f06e602cc0308ab6803f009400f40278002027c008805d070a048c00040258002004401980491b11007e0b180ea8027000400880f701de03f421280a6800f000400880070209000e00980250005004e00080150007033c00580030002151408f863d00220e1408c81c70c464b6c11f821313ba0f8c0708705000a02ec02740038002007c08f863d0006002c008811b002604ac01d8113252602c200fc0010033492c067401580220282003c07501b6109406e40018016015c18e80010032001c05186a1027220e43b980050265000600c800100960054003802d063a1a8415581390c6a1c5400f80a7006e00aa00fc0190002012c3508015063a0804311813b1e9e017a000c0050556001c4c18047002a192409c801f016a0004028401f82720aac00389830d4218d438a801510721f1c3b98027008e00e400c80cf0082007c063809708d24fac158858b06e608042c780310b66188c0534041808e04e41558007130600e400c806c804f001c00c802c803f050c05c40198d420a6400c8005026201ea00cc005000e0064350801f001d006635081390622005436687370c6a1c6438a829901920ac4002800f0c52328c02c803101f9001e02080470032033c6ae80430ba2003c1428007087a1a8400a81390cba009c4074041855604aa00cc6a10032003c0228041000a35ac05a4045801e006414c80150d4204ec6ac80050155010600c800f0d4201040028d6b0155010635082ab0256017c2fc859702720314034800f233245d436c87310e46011c0aa85710a96036405f80450426082c00280650b5a0dcc82d8e11027e030402087ef055247a2032c1e10da6188c528404583c23d3c55b86d30c46068c022807c80bf005409c800300e2139200cc0150d4204e4155812b0db21cc40be8087009601e40aa813b19e615c40ae854b0aa604bc0a38141015a0f6400786a10d0a203c314816f0cba02dc00c4015802a09a40234057801e037488680051ad6036a00fc01f1ad600b200ac015001604aa00ac00f002a1a7c09c86cd0e7e0014032805f0139011e0028047018e015c0a886a100f734dc00740678c52003a02cc20105ae049a02bc0bd008f011c00580dc808f002c06f80db098a443409c919922ea04b201fc30f0b9100ee09480711a8500de0458afe8057029c06e80670e3e00b457f83d90e6200c40438145013e055c0564023801e185c041401d80ea04ec04c4011803a0044067850501120a84369838b0046))) (q (ReplayFast.packedGroup 4 0x131407f8001002200bc357861d01be1a84983851d0a9602940358102800b000c00280170012004c048805a8027000c00980208013004c0018021002a01cc0044015802a000c09a4009800a005c00180090512016a004c013000a005c0008009013e051400a8cc50006006c00c805a80370a4c669401980ce17ca002c009002600540008145013e331400184c50022006409c810501f601d400d8053000a117c66f40198d42004c00184c50002004408d80550042001403b40158012053400480130002051404f8003009a00f2009c0010012027c0018011070a004c02e809b01f1004e0008009013e1b9c1c28623000603e40e380d501ca1fbc0a5804e80130004004811b00220284004800301a5003600a80008013000c26280010022002408580dd0d5e1554350879d22ba054407180808013000c000801100aa0ca400186af140200fc3508029021200340c58009027615a2006c003000203e46988076800f0404002c0530065000e0008019001600040088269000a000c0038013020a041c089810f0d420c4430d800c8027001c00080110006045c002934f04d2002c009807501b600740048f3280270014005812b0006031c350846d0002004408b934f0045001e000801104d20274025810b027602040314003800a09a4001800b0002) (q (ReplayFast.packedGroup 1 0x25407c400d80060004008802f00de0402004c003000a001c00680f4800f000c00280df0d420004008802f098a18740048017000d002600780050006) (ReplayFast.packedGroup 0 0x16000c002800701ea002407f861b0002037c35084c5001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37934 : (runProg 6 (evenMask 217) (s37934,get4 s37934 0) p37934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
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
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h22 h28 h46 h63 h64 h79 h84 h93 h94 h100 h114 h117 h124 h127 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u85 := (R (R (R (R (R Z1073 u69 69) u86 86) u87 87) u93 93) u117 117)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37934 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,Z7810,(R u1 Z4 1)⟩,⟨Z864,Z5021,Z864,Z864⟩,⟨Z1936,(R Z5690 u100 100),Z1936,Z1936⟩,⟨Z2729,Z6745,Z2729,Z2729⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4303,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u7 Z1148 7),Z5377,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z5845 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),Z6888,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4743,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1461,Z5466,Z1461,Z1461⟩,⟨Z2267,Z6184,Z2267,Z2267⟩,⟨Z3353,Z7038,Z3353,Z3353⟩⟩,⟨⟨Z654,(R Z4874 u124 124),Z654,Z654⟩,⟨(R u114 Z1744 114),(R Z5588 u100 100),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2491,(R Z6492 u85 85),Z2491,Z2491⟩,⟨Z3585,Z7302,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,Z7843,(R u65 Z33 65)⟩,⟨(R Z942 u20 20),(R Z5315 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1973,(R Z5730 u124 124),Z1973,Z1973⟩,⟨(R u126 Z2812 126),Z6785,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4405 u93 93) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),Z5400,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2186 u122 122),Z5956,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6910,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z547,(R Z4797 u124 124),Z547,Z547⟩,⟨(R u62 (R u22 Z1520 22) 62),(R Z5490 u117 117),(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6252,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,Z7073,Z3415,Z3415⟩⟩,⟨⟨(R Z703 u94 94),(R Z4940 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1805,(R Z5613 u117 117),Z1805,Z1805⟩,⟨(R u114 Z2590 114),Z6597,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3642,Z7484,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1015 84),(R Z5335 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2035,(R Z5766 u124 124),Z2035,Z2035⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6812,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩⟩,⟨⟨Z450,(R Z4503 u100 100),Z450,Z450⟩,⟨(R u28 Z1347 28),(R (R Z5427 u93 93) u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2226,Z6024,Z2226,Z2226⟩,⟨(R u28 Z3080 28),Z6939,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4824 u93 93) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1614,(R (R Z5517 u93 93) u117 117),Z1614,Z1614⟩,⟨(R u126 Z2388 126),Z6324,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3458,Z7158,Z3458,Z3458⟩⟩,⟨⟨Z773,(R Z4962 u117 117),Z773,Z773⟩,⟨Z1829,(R Z5636 u124 124),Z1829,Z1829⟩,⟨Z2634,Z6672,Z2634,Z2634⟩,⟨Z3696,Z7626,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4063,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u22 Z1082 22),(R Z5354 u100 100),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z5799,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R Z2904 u64 64),Z6865,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z479,(R Z4665 u124 124),Z479,Z479⟩,⟨(R u28 Z1400 28),(R Z5446 u100 100),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2247,Z6092,Z2247,Z2247⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7004,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4845 u100 100) u117 117),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1692 65),(R Z5551 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u79 Z2434 79),Z6420,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3528,Z7264,Z3528,Z3528⟩⟩,⟨⟨Z796,Z4984,Z796,Z796⟩,⟨Z1885,(R (R Z5668 u100 100) u117 117),Z1885,Z1885⟩,⟨Z2662,Z6723,Z2662,Z2662⟩,⟨Z3741,Z7769,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,Z7823,(R u1 Z12 1)⟩,⟨(R u84 Z892 84),(R Z5034 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1949 u46 46),(R (R Z5700 u100 100) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2740 u61 61),(R Z6752 u85 85),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4323 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u22 Z1197 22),Z5382,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R Z2159 u46 46),(R Z5863 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2955 121),Z6893,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u79 Z520 79),Z4784,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R Z1471 u61 61),(R Z5471 u124 124),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2281,Z6204,Z2281,Z2281⟩,⟨Z3372,Z7049,Z3372,Z3372⟩⟩,⟨⟨(R Z674 u46 46),Z4884,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u114 Z1757 114),(R Z5593 u100 100),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2504 u128 128),Z6516,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3593,Z7398,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z7848,(R u1 Z37 1)⟩,⟨(R u84 Z952 84),Z5319,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1981 7),(R Z5743 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2827 63),Z6789,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4415 u93 93) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u93 93),(R Z5410 u124 124),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2194,Z5968,Z2194,Z2194⟩,⟨(R u57 Z3021 57),Z6918,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u28 Z552 28),Z4802,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u63 Z1557 63),Z5500,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2336,Z6272,Z2336,Z2336⟩,⟨Z3427,Z7078,Z3427,Z3427⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4945,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5618,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u114 Z2599 114),Z6620,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3649,Z7518,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5340 u100 100),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2042,(R Z5772 u124 124),Z2042,Z2042⟩,⟨Z2878,(R Z6828 u85 85),Z2878,Z2878⟩⟩,⟨⟨Z459,(R Z4547 u124 124),Z459,Z459⟩,⟨Z1384,Z5432,Z1384,Z1384⟩,⟨Z2235,Z6040,Z2235,Z2235⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6946,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z577,Z4829,Z577,Z577⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z5523 u93 93) u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u126 Z2394 126),Z6340,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3472,Z7168,Z3472,Z3472⟩⟩,⟨⟨(R Z779 u15 15),(R (R Z4967 u93 93) u100 100),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1833,(R Z5647 u117 117),Z1833,Z1833⟩,⟨Z2645,Z6688,Z2645,Z2645⟩,⟨Z3712,(R Z7655 u85 85),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4115 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u22 Z1098 22),(R (R Z5359 u100 100) u117 117),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u57 Z2089 57),(R Z5811 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2917,Z6874,Z2917,Z2917⟩⟩,⟨⟨Z483,(R Z4701 u124 124),Z483,Z483⟩,⟨(R u28 Z1407 28),(R Z5451 u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2251,Z6108,Z2251,Z2251⟩,⟨Z3318,Z7017,Z3318,Z3318⟩⟩,⟨⟨Z618,Z4852,Z618,Z618⟩,⟨(R u65 Z1700 65),(R (R Z5562 u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,Z6440,Z2459,Z2459⟩,⟨Z3547,Z7273,Z3547,Z3547⟩⟩,⟨⟨(R Z810 u72 72),(R Z4989 u124 124),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1895,(R Z5673 u100 100),Z1895,Z1895⟩,⟨Z2666,Z6729,Z2666,Z2666⟩,⟨Z3758,Z7778,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3828,Z7827,(R u1 Z16 1)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z5040 u124 124),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1954,(R Z5713 u117 117),Z1954,Z1954⟩,⟨Z2772,Z6758,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z335 7),(R Z4355 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1226 84),Z5387,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2166,Z5878,Z2166,Z2166⟩,⟨(R u121 Z2959 121),Z6897,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4788,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u62 Z1507 62),Z5478,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2293 u100 100) u124 124),Z6220,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3382,Z7059,Z3382,Z3382⟩⟩,⟨⟨(R Z678 u46 46),Z4895,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1770,Z5599,Z1770,Z1770⟩,⟨(R u57 Z2518 57),Z6572,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,Z7440,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,Z7852,(R u1 Z41 1)⟩,⟨(R u84 Z999 84),Z5324,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),(R (R Z5748 u117 117) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2833 63),Z6799,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4443,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1313,(R Z5418 u93 93),Z1313,Z1313⟩,⟨Z2210,Z5988,Z2210,Z2210⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6925,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u28 Z556 28),Z4806,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u63 Z1568 63),(R Z5506 u124 124),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2345,Z6288,Z2345,Z2345⟩,⟨Z3443,Z7141,Z3443,Z3443⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4950 u124 124),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1821,(R Z5623 u124 124),Z1821,Z1821⟩,⟨(R (R u114 Z2610 114) u122 122),Z6644,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3666,Z7557,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3991,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u22 Z1027 22),Z5344,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2049,(R Z5783 u117 117),Z2049,Z2049⟩,⟨Z2885,Z6852,Z2885,Z2885⟩⟩,⟨⟨Z467,Z4595,Z467,Z467⟩,⟨(R Z1389 u92 92),Z5436,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2239,(R Z6056 u85 85),Z2239,Z2239⟩,⟨(R u126 Z3198 126),Z6966,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z585,Z4835,Z585,Z585⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z5528 u93 93) u100 100) u117 117),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u63 Z2407 63),Z6360,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3498,(R Z7176 u85 85),Z3498,Z3498⟩⟩,⟨⟨(R Z783 u15 15),(R Z4972 u93 93),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1837,(R Z5655 u100 100),Z1837,Z1837⟩,⟨Z2652,Z6708,Z2652,Z2652⟩,⟨Z3719,(R Z7676 u85 85),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z247,(R Z4265 u100 100),Z247,Z247⟩,⟨(R u7 Z1132 7),Z5366,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),(R Z5821 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2926 u128 128),Z6878,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z487,(R Z4721 u124 124),Z487,Z487⟩,⟨(R u28 (R Z1416 u20 20) 28),Z5456,(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2255,(R Z6124 u85 85),Z2255,Z2255⟩,⟨Z3322,Z7021,Z3322,Z3322⟩⟩,⟨⟨(R Z625 u15 15),Z4861,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1706,(R (R Z5570 u93 93) u124 124),Z1706,Z1706⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6460 u85 85),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3564,Z7283,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z828 1),(R Z4997 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R Z5678 u100 100) u124 124),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨Z2683,Z6733,Z2683,Z2683⟩,⟨Z3763,Z7792,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,Z7831,(R u65 Z22 65)⟩,⟨Z935,(R (R Z5052 u117 117) u124 124),Z935,Z935⟩,⟨Z1963,Z5722,Z1963,Z1963⟩,⟨(R u62 Z2786 62),Z6763,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4371 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),Z5394,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2177,(R Z5906 u85 85),Z2177,Z2177⟩,⟨(R u121 Z2963 121),Z6902,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z535,Z4792,Z535,Z535⟩,⟨(R u62 (R u22 Z1515 22) 62),(R Z5484 u117 117),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨Z2310,Z6236,Z2310,Z2310⟩,⟨Z3388,Z7064,Z3388,Z3388⟩⟩,⟨⟨Z691,(R Z4901 u124 124),Z691,Z691⟩,⟨Z1787,(R Z5606 u124 124),Z1787,Z1787⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6585,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3619,Z7470,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1006 84),(R Z5329 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1996 7),(R Z5757 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2843 63),Z6805,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4463 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5422 u93 93),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2220,Z6008,Z2220,Z2220⟩,⟨(R u121 Z3058 121),Z6933,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4811 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1606,(R Z5512 u93 93),Z1606,Z1606⟩,⟨(R u126 Z2380 126),(R Z6304 u85 85),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3451,Z7152,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z754 79),Z4955,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1825,(R Z5630 u124 124),Z1825,Z1825⟩,⟨Z2619,Z6656,Z2619,Z2619⟩,⟨Z3675,Z7605,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z159,(R Z4003 u100 100),Z159,Z159⟩,⟨(R u22 Z1077 22),Z5349,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2055,Z5793,Z2055,Z2055⟩,⟨(R Z2899 u64 64),Z6858,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z473,Z4631,Z473,Z473⟩,⟨Z1393,(R Z5441 u124 124),Z1393,Z1393⟩,⟨Z2243,Z6073,Z2243,Z2243⟩,⟨(R u63 Z3229 63),(R Z6977 u85 85),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z594,(R Z4840 u100 100),Z594,Z594⟩,⟨(R u1 Z1672 1),(R Z5535 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2418 63),Z6400,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3506,(R Z7203 u85 85),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4977 u93 93) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,(R (R Z5661 u100 100) u124 124),Z1871,Z1871⟩,⟨Z2658,Z6715,Z2658,Z2658⟩,⟨Z3735,Z7715,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),Z4283,(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨(R u7 Z1141 7),(R Z5371 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),(R Z5832 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2935 57),Z6884,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z491,Z4738,Z491,Z491⟩,⟨Z1450,Z5461,Z1450,Z1450⟩,⟨Z2259,Z6168,Z2259,Z2259⟩,⟨Z3335,Z7031,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z638 79),Z4868,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1727,(R (R Z5581 u93 93) u117 117),Z1727,Z1727⟩,⟨Z2481,(R Z6480 u85 85),Z2481,Z2481⟩,⟨Z3570,Z7296,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z847 65),(R Z5010 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,(R Z5684 u100 100),Z1924,Z1924⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6741,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩,⟨Z3789,Z7799,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,Z7812,(R u1 Z5 1)⟩,⟨(R u22 Z869 22),Z5022,(R u22 Z869 22),(R u22 Z869 22)⟩,⟨Z1937,(R (R Z5691 u100 100) u124 124),Z1937,Z1937⟩,⟨Z2731,Z6746,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z302 7),(R Z4307 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R Z5378 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2131,(R Z5847 u117 117),Z2131,Z2131⟩,⟨(R u57 Z2947 57),(R Z6889 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4744,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1464,Z5468,Z1464,Z1464⟩,⟨Z2269,(R Z6188 u85 85),Z2269,Z2269⟩,⟨Z3355,Z7046,Z3355,Z3355⟩⟩,⟨⟨Z657,Z4876,Z657,Z657⟩,⟨(R u114 Z1746 114),(R Z5589 u100 100),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2498,Z6500,Z2498,Z2498⟩,⟨Z3586,Z7303,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3858,Z7844,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z943,Z5316,Z943,Z943⟩,⟨Z1974,(R Z5734 u117 117),Z1974,Z1974⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6786,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4407 u93 93) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R Z5401 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2187 u122 122),Z5957,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3018,Z6911,Z3018,Z3018⟩⟩,⟨⟨Z548,(R Z4799 u93 93),Z548,Z548⟩,⟨Z1553,Z5491,Z1553,Z1553⟩,⟨(R (R Z2320 u46 46) u61 61),Z6260,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,Z7074,Z3422,Z3422⟩⟩,⟨⟨(R Z704 u94 94),Z4941,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5614,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R u114 Z2593 114),Z6600,(R u114 Z2593 114),(R u114 Z2593 114)⟩,⟨Z3644,Z7494,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5336 u93 93) u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2036,Z5769,Z2036,Z2036⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6813,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z452,Z4535,Z452,Z452⟩,⟨(R u28 Z1349 28),(R Z5428 u93 93),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2230,Z6028,Z2230,Z2230⟩,⟨(R u28 Z3081 28),Z6940,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z573,(R Z4826 u100 100),Z573,Z573⟩,⟨(R u28 Z1623 28),(R Z5518 u93 93),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u126 Z2390 126),Z6328,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3469,Z7159,Z3469,Z3469⟩⟩,⟨⟨Z774,Z4963,Z774,Z774⟩,⟨Z1830,(R Z5643 u117 117),Z1830,Z1830⟩,⟨Z2635,Z6680,Z2635,Z2635⟩,⟨Z3707,Z7627,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4067 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u22 Z1083 22),(R Z5355 u100 100),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5800 u124 124),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2910,Z6866,Z2910,Z2910⟩⟩,⟨⟨Z480,(R Z4667 u124 124),Z480,Z480⟩,⟨(R u28 Z1401 28),(R Z5447 u100 100),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2248,Z6096,Z2248,Z2248⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7008,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R Z4846 u100 100),Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5552 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2440 79),Z6424,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3531,Z7265,Z3531,Z3531⟩⟩,⟨⟨Z797,Z4986,Z797,Z797⟩,⟨Z1888,(R Z5669 u100 100),Z1888,Z1888⟩,⟨Z2663,Z6724,Z2663,Z2663⟩,⟨Z3754,Z7771,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3825,Z7824,(R u1 Z13 1)⟩,⟨(R u114 (R u84 Z894 84) 114),Z5037,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R Z1950 u46 46),(R (R Z5702 u100 100) u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2741 u61 61),Z6755,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z310 7),Z4331,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u22 Z1198 22),Z5383,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2161 u46 46),(R (R Z5864 u117 117) u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2956 121),Z6894,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z522,(R Z4785 u93 93),Z522,Z522⟩,⟨(R Z1472 u61 61),Z5474,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6208,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3373,Z7050,Z3373,Z3373⟩⟩,⟨⟨(R Z675 u46 46),(R Z4885 u117 117),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u114 Z1758 114),(R (R Z5594 u100 100) u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2505 u128 128),Z6524,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3594,(R Z7411 u85 85),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,Z7849,(R u1 Z38 1)⟩,⟨Z958,Z5320,Z958,Z958⟩,⟨(R u7 Z1984 7),Z5744,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2828,Z6791,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z398 1),(R Z4421 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z5412 u117 117),Z1288,Z1288⟩,⟨Z2196,Z5972,Z2196,Z2196⟩,⟨(R u57 Z3022 57),Z6919,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z553,Z4803,Z553,Z553⟩,⟨(R u63 Z1560 63),(R Z5501 u124 124),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2339,Z6276,Z2339,Z2339⟩,⟨Z3428,(R Z7111 u85 85),Z3428,Z3428⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4947,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5620,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u114 Z2602 114),Z6628,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3651,Z7534,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5341,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2044,(R Z5779 u117 117),Z2044,Z2044⟩,⟨Z2879,Z6848,Z2879,Z2879⟩⟩,⟨⟨Z460,Z4571,Z460,Z460⟩,⟨Z1385,Z5433,Z1385,Z1385⟩,⟨Z2236,Z6044,Z2236,Z2236⟩,⟨(R u62 Z3192 62),(R Z6947 u85 85),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z579,Z4831,Z579,Z579⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5524 u93 93) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2401,Z6344,Z2401,Z2401⟩,⟨Z3489,Z7169,Z3489,Z3489⟩⟩,⟨⟨(R Z780 u15 15),(R Z4968 u93 93),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1834,(R (R Z5648 u117 117) u124 124),Z1834,Z1834⟩,⟨Z2646,Z6692,Z2646,Z2646⟩,⟨Z3713,(R Z7659 u85 85),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4255,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u22 Z1100 22),(R Z5360 u100 100),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u57 Z2093 57),(R (R Z5812 u117 117) u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2920,Z6875,Z2920,Z2920⟩⟩,⟨⟨Z484,(R Z4703 u124 124),Z484,Z484⟩,⟨(R u28 Z1410 28),(R (R Z5452 u100 100) u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2252,Z6112,Z2252,Z2252⟩,⟨Z3319,Z7018,Z3319,Z3319⟩⟩,⟨⟨(R Z620 u15 15),Z4856,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1701 65),(R Z5563 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,Z6444,Z2461,Z2461⟩,⟨Z3548,Z7274,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z814 1),(R Z4993 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R Z5675 u100 100),Z1897,Z1897⟩,⟨Z2671,Z6730,Z2671,Z2671⟩,⟨Z3759,Z7787,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,Z7828,(R u1 Z17 1)⟩,⟨(R u114 (R u84 Z906 84) 114),Z5048,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1957,Z5714,Z1957,Z1957⟩,⟨(R u62 Z2774 62),Z6759,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4359,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1232 u72 72) u86 86) u87 87),(R Z5388 u124 124),(R (R (R Z1232 u72 72) u86 86) u87 87),(R (R (R Z1232 u72 72) u86 86) u87 87)⟩,⟨Z2171,Z5886,Z2171,Z2171⟩,⟨(R u121 Z2960 121),Z6898,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z529,Z4789,Z529,Z529⟩,⟨(R u62 (R u22 Z1509 22) 62),(R Z5479 u124 124),(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨(R (R Z2294 u100 100) u124 124),Z6224,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3384,Z7060,Z3384,Z3384⟩⟩,⟨⟨Z680,(R Z4896 u124 124),Z680,Z680⟩,⟨Z1773,Z5603,Z1773,Z1773⟩,⟨(R u57 Z2521 57),Z6576,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3610,Z7456,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1000 84),(R Z5325 u124 124),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1992 7),(R Z5750 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2836 63),Z6800,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4451,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1322,(R (R Z5419 u93 93) u100 100),Z1322,Z1322⟩,⟨Z2212,Z5996,Z2212,Z2212⟩,⟨(R u57 Z3032 57),Z6927,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z557,Z4808,Z557,Z557⟩,⟨(R Z1574 u15 15),(R (R Z5509 u93 93) u100 100),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2346,Z6292,Z2346,Z2346⟩,⟨Z3445,Z7143,Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z4952 u93 93),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1822,Z5625,Z1822,Z1822⟩,⟨(R (R u114 Z2611 114) u122 122),Z6648,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3671,Z7563,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3997,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u22 Z1032 22),Z5345,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2050,(R (R Z5784 u117 117) u124 124),Z2050,Z2050⟩,⟨Z2888,Z6855,Z2888,Z2888⟩⟩,⟨⟨Z469,Z4603,Z469,Z469⟩,⟨(R Z1390 u92 92),Z5438,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2240,Z6057,Z2240,Z2240⟩,⟨(R u126 Z3207 126),(R Z6974 u85 85),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z587,(R Z4836 u124 124),Z587,Z587⟩,⟨Z1659,(R (R Z5529 u93 93) u100 100),Z1659,Z1659⟩,⟨(R u63 Z2409 63),Z6368,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3501,Z7193,Z3501,Z3501⟩⟩,⟨⟨Z784,(R Z4974 u93 93),Z784,Z784⟩,⟨Z1838,(R Z5658 u100 100),Z1838,Z1838⟩,⟨Z2655,Z6712,Z2655,Z2655⟩,⟨Z3722,(R Z7682 u85 85),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u22 Z267 22),(R Z4267 u100 100),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u7 Z1135 7),Z5368,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z5828 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2928 u128 128),Z6879,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z488,(R Z4723 u124 124),Z488,Z488⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5457,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2256,Z6128,Z2256,Z2256⟩,⟨Z3325,Z7022,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z626 79),(R Z4864 u117 117),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1712,(R (R Z5577 u93 93) u117 117),Z1712,Z1712⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6468 u85 85),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3566,Z7288,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z830 1),(R Z4999 u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5680 u100 100),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R (R Z2689 u20 20) u50 50),Z6735,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩,⟨Z3764,Z7793,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,Z7833,(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R Z5054 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1966,(R Z5723 u124 124),Z1966,Z1966⟩,⟨(R u62 (R u22 Z2787 22) 62),Z6764,(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4379 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5395 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z5910,Z2180,Z2180⟩,⟨(R (R u121 Z2964 121) u122 122),Z6903,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u79 Z538 79),Z4794,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u62 Z1516 62),Z5485,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2313,Z6240,Z2313,Z2313⟩,⟨Z3390,Z7065,Z3390,Z3390⟩⟩,⟨⟨(R Z699 u94 94),Z4937,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1788,Z5608,Z1788,Z1788⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6588,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3620,Z7472,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),(R Z5330 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1997 7),Z5758,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2848,(R Z6806 u85 85),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z430 65),(R Z4495 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5423 u93 93),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2222,Z6012,Z2222,Z2222⟩,⟨(R u121 Z3059 121),Z6935,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4813 u93 93),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1607 28),(R Z5513 u93 93),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u126 Z2382 126),Z6308,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3452,Z7154,Z3452,Z3452⟩⟩,⟨⟨Z758,Z4956,Z758,Z758⟩,⟨Z1826,Z5633,Z1826,Z1826⟩,⟨Z2620,Z6660,Z2620,Z2620⟩,⟨Z3677,Z7607,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4031,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u22 Z1078 22),(R Z5350 u124 124),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2070,(R Z5794 u124 124),Z2070,Z2070⟩,⟨(R Z2900 u64 64),Z6859,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z476,(R Z4643 u124 124),Z476,Z476⟩,⟨(R u28 Z1395 28),(R Z5443 u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2244,Z6076,Z2244,Z2244⟩,⟨(R u63 Z3230 63),(R Z6978 u85 85),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4841 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u1 Z1677 1),(R (R Z5540 u93 93) u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2423 u15 15),(R Z6404 u85 85),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3519,Z7209,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z790 79),(R Z4979 u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1873,(R Z5663 u100 100),Z1873,Z1873⟩,⟨Z2659,Z6716,Z2659,Z2659⟩,⟨Z3737,Z7717,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z4295,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u7 Z1143 7),Z5373,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),(R (R Z5833 u117 117) u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2939 57),Z6885,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z492,(R Z4739 u100 100),Z492,Z492⟩,⟨Z1455,(R Z5462 u124 124),Z1455,Z1455⟩,⟨Z2260,Z6172,Z2260,Z2260⟩,⟨Z3337,Z7032,Z3337,Z3337⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4869,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1735 u50 50),(R (R (R Z5582 u93 93) u117 117) u124 124),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2482,(R Z6484 u85 85),Z2482,Z2482⟩,⟨Z3581,Z7298,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z851 65),Z5014,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,(R (R Z5685 u100 100) u124 124),Z1925,Z1925⟩,⟨(R u84 Z2699 84),Z6742,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3799,Z7801,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,Z7813,(R u1 Z6 1)⟩,⟨(R u22 Z881 22),(R Z5027 u124 124),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R Z1945 u46 46),(R (R Z5698 u100 100) u117 117),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2735,Z6748,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z305 7),(R Z4315 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,Z5379,Z1182,Z1182⟩,⟨Z2136,(R (R Z5848 u117 117) u124 124),Z2136,Z2136⟩,⟨(R (R u57 Z2948 57) u61 61),Z6890,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z518 u15 15),Z4748,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1469 u61 61),(R Z5469 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2272,Z6192,Z2272,Z2272⟩,⟨Z3357,Z7047,Z3357,Z3357⟩⟩,⟨⟨Z663,Z4880,Z663,Z663⟩,⟨(R u114 Z1755 114),(R Z5590 u100 100),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2501 u128 128),Z6508,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3589,Z7373,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z7845,Z35⟩,⟨(R u84 Z945 84),Z5317,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1975,Z5735,Z1975,Z1975⟩,⟨Z2825,Z6787,Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4411 u93 93),Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5408 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2188 u122 122),Z5960,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6912,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u28 Z549 28),Z4800,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1554,(R Z5492 u124 124),Z1554,Z1554⟩,⟨(R Z2321 u61 61),Z6264,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,Z7075,Z3424,Z3424⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4942,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5615 u124 124),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u114 Z2596 114),Z6604,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3645,Z7496,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5337 u93 93),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2038,(R Z5770 u117 117),Z2038,Z2038⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6817,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z453,(R Z4539 u117 117),Z453,Z453⟩,⟨Z1358,(R (R Z5429 u93 93) u124 124),Z1358,Z1358⟩,⟨Z2232,Z6032,Z2232,Z2232⟩,⟨(R u28 Z3091 28),Z6941,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z574,Z4827,Z574,Z574⟩,⟨(R Z1630 u64 64),(R (R Z5519 u93 93) u124 124),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u126 Z2391 126),Z6332,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3470,Z7161,Z3470,Z3470⟩⟩,⟨⟨Z777,(R Z4964 u124 124),Z777,Z777⟩,⟨Z1831,Z5644,Z1831,Z1831⟩,⟨Z2638,Z6684,Z2638,Z2638⟩,⟨Z3708,Z7628,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4103,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u22 Z1088 22),(R Z5356 u100 100),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2083,Z5808,Z2083,Z2083⟩,⟨Z2911,Z6867,Z2911,Z2911⟩⟩,⟨⟨Z481,(R Z4695 u117 117),Z481,Z481⟩,⟨(R u28 Z1404 28),(R Z5449 u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2249,Z6100,Z2249,Z2249⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7011,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z605,(R (R Z4847 u100 100) u124 124),Z605,Z605⟩,⟨(R u65 Z1695 65),(R (R Z5557 u93 93) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6428,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3533,Z7266,Z3533,Z3533⟩⟩,⟨⟨Z800,(R Z4987 u117 117),Z800,Z800⟩,⟨Z1893,(R (R Z5670 u100 100) u124 124),Z1893,Z1893⟩,⟨Z2664,Z6725,Z2664,Z2664⟩,⟨Z3756,Z7775,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,Z7825,(R u1 Z14 1)⟩,⟨(R u114 Z899 114),(R Z5038 u117 117),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1951,(R (R (R Z5703 u100 100) u117 117) u124 124),Z1951,Z1951⟩,⟨(R Z2743 u61 61),Z6756,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4339,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1202,Z5385,Z1202,Z1202⟩,⟨(R Z2162 u46 46),(R Z5866 u124 124),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2957 121),Z6895,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z523,Z4786,Z523,Z523⟩,⟨(R Z1473 u61 61),Z5476,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2290 u100 100),Z6212,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3375,Z7051,Z3375,Z3375⟩⟩,⟨⟨(R Z676 u46 46),Z4886,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1760 u100 100),(R Z5595 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2506 u128 128),Z6528,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3595,Z7421,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,Z7850,(R u1 Z39 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5322,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1986 7),(R Z5745 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2829,(R Z6794 u85 85),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z404 1),(R Z4423 u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1291 28),(R (R Z5413 u117 117) u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2198,Z5980,Z2198,Z2198⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6923,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u28 Z554 28),Z4804,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1564,(R Z5503 u117 117),Z1564,Z1564⟩,⟨Z2342,Z6280,Z2342,Z2342⟩,⟨Z3430,Z7124,Z3430,Z3430⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z4948 u117 117),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1819,(R Z5621 u117 117),Z1819,Z1819⟩,⟨(R (R u114 Z2607 114) u122 122),Z6632,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3656,Z7538,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u22 Z1024 22),Z5342,(R u22 Z1024 22),(R u22 Z1024 22)⟩,⟨Z2047,Z5780,Z2047,Z2047⟩,⟨Z2881,Z6849,Z2881,Z2881⟩⟩,⟨⟨Z461,(R Z4575 u117 117),Z461,Z461⟩,⟨Z1387,Z5434,Z1387,Z1387⟩,⟨Z2237,Z6048,Z2237,Z2237⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z6955,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z581,Z4833,Z581,Z581⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5525 u93 93) u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2402,Z6348,Z2402,Z2402⟩,⟨Z3493,Z7170,Z3493,Z3493⟩⟩,⟨⟨(R Z781 u15 15),(R Z4969 u93 93),(R Z781 u15 15),(R Z781 u15 15)⟩,⟨Z1835,(R Z5650 u124 124),Z1835,Z1835⟩,⟨Z2649,Z6700,Z2649,Z2649⟩,⟨Z3715,(R Z7670 u85 85),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4259 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u22 Z1101 22),(R (R Z5361 u100 100) u124 124),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u57 Z2095 57),(R Z5814 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2923,Z6876,Z2923,Z2923⟩⟩,⟨⟨Z485,(R Z4711 u117 117),Z485,Z485⟩,⟨(R u28 Z1413 28),Z5454,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2253,Z6116,Z2253,Z2253⟩,⟨Z3320,Z7019,Z3320,Z3320⟩⟩,⟨⟨(R Z621 u15 15),(R Z4857 u124 124),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1703 65),(R (R Z5564 u93 93) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,Z6448,Z2463,Z2463⟩,⟨Z3550,Z7276,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R Z4994 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1902,(R (R Z5676 u100 100) u117 117),Z1902,Z1902⟩,⟨Z2672,Z6731,Z2672,Z2672⟩,⟨Z3760,Z7790,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,Z7829,(R u1 Z18 1)⟩,⟨(R u114 Z910 114),(R Z5049 u124 124),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1961,(R Z5715 u124 124),Z1961,Z1961⟩,⟨(R u62 Z2780 62),Z6760,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4361 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,Z5390,Z1235,Z1235⟩,⟨Z2173,Z5890,Z2173,Z2173⟩,⟨(R u121 Z2961 121),Z6899,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4790,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u62 Z1510 62),Z5481,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2295,Z6228,Z2295,Z2295⟩,⟨Z3385,Z7061,Z3385,Z3385⟩⟩,⟨⟨Z683,(R Z4898 u117 117),Z683,Z683⟩,⟨Z1779,(R Z5604 u117 117),Z1779,Z1779⟩,⟨(R u57 Z2522 57),Z6580,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3611,Z7457,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),(R Z5327 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1993 7),Z5753,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2839 63),Z6801,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4455 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5420 u93 93),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2213,Z6000,Z2213,Z2213⟩,⟨(R u57 Z3033 57),Z6928,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4809 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u79 Z1585 79),(R Z5510 u93 93),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2347,Z6296,Z2347,Z2347⟩,⟨Z3446,Z7146,Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4953,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1823,(R Z5628 u117 117),Z1823,Z1823⟩,⟨(R (R u114 Z2612 114) u122 122),Z6652,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3672,Z7566,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,Z3999,Z141,Z141⟩,⟨Z1038,Z5347,Z1038,Z1038⟩,⟨Z2052,(R Z5786 u124 124),Z2052,Z2052⟩,⟨Z2890,Z6856,Z2890,Z2890⟩⟩,⟨⟨Z470,(R Z4607 u117 117),Z470,Z470⟩,⟨(R Z1391 u92 92),(R Z5439 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2241,Z6060,Z2241,Z2241⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z6975 u85 85),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z590,(R Z4838 u100 100),Z590,Z590⟩,⟨(R u1 Z1663 1),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2413 63),Z6380,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3503,Z7198,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z785 79),(R (R Z4975 u93 93) u117 117),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1839,(R (R Z5659 u100 100) u117 117),Z1839,Z1839⟩,⟨Z2656,Z6713,Z2656,Z2656⟩,⟨Z3732,(R Z7683 u85 85),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z269,Z4271,Z269,Z269⟩,⟨(R u7 Z1137 7),(R Z5369 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z5829,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2930 u128 128),Z6880,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z489,Z4735,Z489,Z489⟩,⟨(R u28 (R Z1420 u20 20) 28),Z5459,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2257,Z6136,Z2257,Z2257⟩,⟨Z3326,Z7027,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z629 79),Z4865,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1714,(R Z5578 u93 93),Z1714,Z1714⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6472 u85 85),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3568,Z7289,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5000 u100 100) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5682 u100 100),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2690 u20 20) u50 50),Z6737,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩,⟨Z3786,Z7797,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3839,Z7837,(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R Z5313 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1971,(R Z5728 u117 117),Z1971,Z1971⟩,⟨(R u62 (R u22 Z2792 22) 62),Z6780,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4391 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1254 57),Z5398,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2183 u122 122),Z5918,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6905 u85 85),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4795 u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u62 (R u22 Z1518 22) 62),(R Z5486 u124 124),(R u62 (R u22 Z1518 22) 62),(R u62 (R u22 Z1518 22) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6244,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,Z7069,Z3412,Z3412⟩⟩,⟨⟨(R Z701 u94 94),(R Z4938 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1790,Z5610,Z1790,Z1790⟩,⟨(R u121 Z2547 121),Z6592,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,Z7473,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1009 84),(R Z5332 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2030,(R Z5759 u124 124),Z2030,Z2030⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6810,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z436,(R (R Z4499 u100 100) u117 117),Z436,Z436⟩,⟨Z1341,(R Z5424 u93 93),Z1341,Z1341⟩,⟨Z2223,Z6016,Z2223,Z2223⟩,⟨(R u121 Z3060 121),Z6937,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z564,(R (R Z4814 u93 93) u100 100),Z564,Z564⟩,⟨(R u28 Z1611 28),(R Z5514 u93 93),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u126 Z2384 126),Z6316,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3454,Z7155,Z3454,Z3454⟩⟩,⟨⟨Z770,Z4959,Z770,Z770⟩,⟨Z1827,(R Z5634 u117 117),Z1827,Z1827⟩,⟨Z2623,Z6664,Z2623,Z2623⟩,⟨Z3689,Z7613,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z163,(R Z4035 u117 117),Z163,Z163⟩,⟨(R u22 Z1079 22),(R Z5352 u100 100),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5797,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R Z2902 u64 64),Z6861,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z477,Z4655,Z477,Z477⟩,⟨(R u28 Z1397 28),(R Z5444 u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2245,Z6080,Z2245,Z2245⟩,⟨(R u63 Z3231 63),(R Z6980 u85 85),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4842 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1678 1),(R Z5544 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2428,Z6408,Z2428,Z2428⟩,⟨Z3521,Z7214,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z791 79),Z4980,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1876,(R Z5665 u100 100),Z1876,Z1876⟩,⟨Z2660,Z6718,Z2660,Z2660⟩,⟨Z3738,Z7726,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R Z4297 u117 117),(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R u7 Z1145 7),Z5374,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),(R Z5835 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2940 57),Z6886,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,Z4740,Z493,Z493⟩,⟨Z1458,Z5464,Z1458,Z1458⟩,⟨Z2261,Z6176,Z2261,Z2261⟩,⟨Z3351,Z7033,Z3351,Z3351⟩⟩,⟨⟨Z652,(R Z4872 u117 117),Z652,Z652⟩,⟨(R Z1737 u50 50),(R (R Z5584 u93 93) u124 124),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2485,(R Z6488 u85 85),Z2485,Z2485⟩,⟨Z3582,Z7299,Z3582,Z3582⟩⟩,⟨⟨(R u65 Z853 65),Z5018,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,(R Z5688 u100 100),Z1928,Z1928⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6743,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩,⟨Z3801,Z7804,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3820,Z7814,(R u1 Z7 1)⟩,⟨(R (R Z888 u20 20) u50 50),Z5029,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R Z1948 u46 46),(R Z5699 u100 100),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2738,Z6749,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z306 7),Z4319,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u22 Z1186 22),(R Z5380 u124 124),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2157 u46 46),(R Z5850 u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2954 121),Z6892,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4749 u124 124),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1470 u61 61),Z5470,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2275,Z6200,Z2275,Z2275⟩,⟨Z3359,Z7048,Z3359,Z3359⟩⟩,⟨⟨Z666,(R Z4881 u124 124),Z666,Z666⟩,⟨Z1756,(R Z5591 u100 100),Z1756,Z1756⟩,⟨(R Z2503 u128 128),Z6512,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3591,Z7392,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,Z7846,(R u1 Z36 1)⟩,⟨(R u84 Z947 84),Z5318,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1976,(R Z5736 u124 124),Z1976,Z1976⟩,⟨Z2826,Z6788,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4413 u93 93) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5409,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z5964,Z2189,Z2189⟩,⟨(R u57 Z3020 57),Z6915,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z551,(R Z4801 u100 100),Z551,Z551⟩,⟨Z1555,(R Z5499 u117 117),Z1555,Z1555⟩,⟨Z2332,Z6268,Z2332,Z2332⟩,⟨Z3425,Z7077,Z3425,Z3425⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4944,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5617,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u114 Z2598 114),Z6608,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3647,(R Z7508 u85 85),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3883,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5338 u93 93) u124 124),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2041,Z5771,Z2041,Z2041⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z6822 u85 85),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z456,Z4543,Z456,Z456⟩,⟨Z1381,(R Z5431 u100 100),Z1381,Z1381⟩,⟨Z2233,Z6036,Z2233,Z2233⟩,⟨(R Z3092 u64 64),Z6942,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z576,Z4828,Z576,Z576⟩,⟨Z1640,(R (R Z5522 u93 93) u100 100),Z1640,Z1640⟩,⟨(R u126 Z2393 126),Z6336,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3471,Z7163,Z3471,Z3471⟩⟩,⟨⟨Z778,(R Z4966 u93 93),Z778,Z778⟩,⟨Z1832,(R Z5645 u124 124),Z1832,Z1832⟩,⟨Z2642,Z6685,Z2642,Z2642⟩,⟨Z3710,(R Z7639 u85 85),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z4107 u117 117),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u22 Z1090 22),(R Z5358 u100 100),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u57 Z2086 57),(R Z5809 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2914,Z6869,Z2914,Z2914⟩⟩,⟨⟨Z482,Z4699,Z482,Z482⟩,⟨(R u28 Z1406 28),(R (R Z5450 u100 100) u117 117),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2250,Z6104,Z2250,Z2250⟩,⟨Z3317,Z7012,Z3317,Z3317⟩⟩,⟨⟨Z609,Z4850,Z609,Z609⟩,⟨(R u65 Z1698 65),(R Z5559 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z6432,Z2454,Z2454⟩,⟨Z3545,Z7267,Z3545,Z3545⟩⟩,⟨⟨Z803,Z4988,Z803,Z803⟩,⟨Z1894,(R Z5672 u100 100),Z1894,Z1894⟩,⟨Z2665,Z6726,Z2665,Z2665⟩,⟨Z3757,Z7777,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,Z7826,(R u1 Z15 1)⟩,⟨(R u84 Z904 84),Z5039,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1953,(R (R Z5705 u100 100) u124 124),Z1953,Z1953⟩,⟨(R Z2744 u61 61),Z6757,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4351,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1207 u20 20),(R Z5386 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2164,(R (R Z5869 u117 117) u124 124),Z2164,Z2164⟩,⟨(R u121 Z2958 121),Z6896,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4787 u100 100),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u62 Z1504 62),(R Z5477 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6216,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3378,Z7055,Z3378,Z3378⟩⟩,⟨⟨(R Z677 u46 46),(R Z4887 u124 124),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1765,(R (R Z5596 u100 100) u124 124),Z1765,Z1765⟩,⟨Z2507,Z6532,Z2507,Z2507⟩,⟨Z3596,Z7437,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,Z7851,(R u1 Z40 1)⟩,⟨(R u84 Z997 84),(R Z5323 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1987 7),(R Z5747 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2830 63),Z6798,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z415 65),Z4441,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1302 28),(R Z5415 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2207,(R Z5984 u85 85),Z2207,Z2207⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6924,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z555,Z4805,Z555,Z555⟩,⟨(R u63 Z1566 63),(R (R Z5504 u117 117) u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2344,Z6284,Z2344,Z2344⟩,⟨Z3441,Z7138,Z3441,Z3441⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4949,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1820,Z5622,Z1820,Z1820⟩,⟨(R (R u114 Z2608 114) u122 122),Z6636,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3663,Z7548,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3989,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u22 Z1025 22),Z5343,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2048,(R Z5781 u124 124),Z2048,Z2048⟩,⟨Z2884,Z6851,Z2884,Z2884⟩⟩,⟨⟨Z462,(R Z4583 u124 124),Z462,Z462⟩,⟨(R Z1388 u92 92),Z5435,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2238,Z6052,Z2238,Z2238⟩,⟨(R u126 Z3197 126),Z6963,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z583,(R Z4834 u117 117),Z583,Z583⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5527 u93 93) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u63 Z2404 63),(R Z6356 u85 85),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3496,Z7172,Z3496,Z3496⟩⟩,⟨⟨(R Z782 u15 15),(R Z4971 u93 93),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1836,(R Z5654 u100 100),Z1836,Z1836⟩,⟨Z2651,Z6704,Z2651,Z2651⟩,⟨Z3716,(R Z7672 u85 85),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4263,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u22 Z1102 22),Z5365,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u57 Z2099 57),Z5820,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2925 u128 128),Z6877,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z486,(R (R Z4715 u117 117) u124 124),Z486,Z486⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5455,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2254,Z6120,Z2254,Z2254⟩,⟨Z3321,Z7020,Z3321,Z3321⟩⟩,⟨⟨(R Z623 u15 15),Z4859,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u65 Z1704 65),(R Z5569 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,(R Z6452 u85 85),Z2472,Z2472⟩,⟨Z3563,Z7278,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),(R Z4995 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5677 u100 100),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2674,Z6732,Z2674,Z2674⟩,⟨Z3762,Z7791,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,Z7830,(R u65 Z21 65)⟩,⟨Z917,(R Z5051 u117 117),Z917,Z917⟩,⟨Z1962,Z5718,Z1962,Z1962⟩,⟨(R u62 (R u22 Z2781 22) 62),Z6762,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4363 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R Z5393 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2175,Z5898,Z2175,Z2175⟩,⟨(R u121 Z2962 121),Z6900,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4791,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u62 Z1513 62),Z5483,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2306,Z6232,Z2306,Z2306⟩,⟨Z3386,Z7063,Z3386,Z3386⟩⟩,⟨⟨Z689,(R (R Z4899 u117 117) u124 124),Z689,Z689⟩,⟨Z1782,Z5605,Z1782,Z1782⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6584,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3613,Z7460,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1003 84),(R (R Z5328 u93 93) u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1995 7),Z5754,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2842 63),Z6802,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4461 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5421 u93 93),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2214,Z6004,Z2214,Z2214⟩,⟨(R u57 Z3034 57),Z6932,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u28 Z560 28),Z4810,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5511 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2377 126),Z6300,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3447,Z7147,Z3447,Z3447⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z4954 u100 100),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1824,Z5629,Z1824,Z1824⟩,⟨Z2613,Z6653,Z2613,Z2613⟩,⟨Z3674,(R Z7574 u85 85),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z152,(R Z4001 u100 100),Z152,Z152⟩,⟨Z1049,(R Z5348 u117 117),Z1049,Z1049⟩,⟨Z2053,(R Z5792 u117 117),Z2053,Z2053⟩,⟨Z2897,Z6857,Z2897,Z2897⟩⟩,⟨⟨Z472,(R Z4615 u124 124),Z472,Z472⟩,⟨(R Z1392 u92 92),Z5440,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2242,Z6068,Z2242,Z2242⟩,⟨(R u63 Z3228 63),(R Z6976 u85 85),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4839 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u1 Z1666 1),(R Z5534 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2415 63),Z6392,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3505,Z7200,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z787 79),(R Z4976 u93 93),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1842,(R Z5660 u100 100),Z1842,Z1842⟩,⟨Z2657,Z6714,Z2657,Z2657⟩,⟨Z3733,Z7701,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z291,Z4275,Z291,Z291⟩,⟨(R u7 Z1139 7),Z5370,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R Z5830 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2933 57),Z6881,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z490,Z4736,Z490,Z490⟩,⟨Z1449,(R Z5460 u117 117),Z1449,Z1449⟩,⟨Z2258,Z6156,Z2258,Z2258⟩,⟨Z3328,Z7030,Z3328,Z3328⟩⟩,⟨⟨Z632,(R Z4866 u124 124),Z632,Z632⟩,⟨Z1723,(R (R Z5579 u93 93) u124 124),Z1723,Z1723⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6476 u85 85),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3569,Z7294,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z845 65),Z5005,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5683 u100 100) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u114 Z2693 114),Z6739,(R u114 Z2693 114),(R u114 Z2693 114)⟩,⟨Z3787,Z7798,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3840,Z7838,(R u65 Z32 65)⟩,⟨(R Z941 u20 20),Z5314,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1972,Z5729,Z1972,Z1972⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6784,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4403 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),(R Z5399 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2185 u122 122),Z5942,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6909,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z546,Z4796,Z546,Z546⟩,⟨(R u62 Z1519 62),Z5489,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6248 u85 85),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,Z7071,Z3413,Z3413⟩⟩,⟨⟨(R Z702 u94 94),Z4939,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1791,Z5612,Z1791,Z1791⟩,⟨(R u121 Z2548 121),Z6596,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,Z7479,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1012 84),(R Z5333 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2032,Z5761,Z2032,Z2032⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6811,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z440,(R Z4501 u100 100),Z440,Z440⟩,⟨(R u28 Z1346 28),(R Z5426 u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2224,Z6020,Z2224,Z2224⟩,⟨(R (R Z3069 u124 124) u127 127),Z6938,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4822 u93 93) u117 117),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1612 28),(R Z5516 u93 93),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u126 Z2386 126),Z6320,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,Z7156,Z3456,Z3456⟩⟩,⟨⟨Z771,Z4961,Z771,Z771⟩,⟨Z1828,Z5635,Z1828,Z1828⟩,⟨Z2632,Z6668,Z2632,Z2632⟩,⟨Z3690,Z7625,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4043 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u22 Z1080 22),(R Z5353 u100 100),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z5798 u117 117),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R Z2903 u64 64),Z6864,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z478,(R Z4659 u117 117),Z478,Z478⟩,⟨(R u28 Z1398 28),(R Z5445 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2246,Z6081,Z2246,Z2246⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6988,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4844 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1689 65),(R (R Z5549 u93 93) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2431 79),Z6416,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3524,Z7260,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z794 79),Z4983,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1879,(R Z5667 u100 100),Z1879,Z1879⟩,⟨Z2661,(R Z6719 u85 85),Z2661,Z2661⟩,⟨Z3739,Z7727,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),(R Z4299 u117 117),(R (R (R Z297 u69 69) u72 72) u86 86),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨(R u7 Z1146 7),Z5375,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z5844,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2941 57),Z6887,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z503,Z4742,Z503,Z503⟩,⟨Z1459,Z5465,Z1459,Z1459⟩,⟨Z2262,Z6180,Z2262,Z2262⟩,⟨Z3352,Z7037,Z3352,Z3352⟩⟩,⟨⟨Z653,Z4873,Z653,Z653⟩,⟨Z1743,(R Z5587 u100 100),Z1743,Z1743⟩,⟨Z2487,(R Z6489 u85 85),Z2487,Z2487⟩,⟨Z3583,Z7300,Z3583,Z3583⟩⟩,⟨⟨(R Z859 u85 85),(R Z5019 u124 124),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1931,(R (R Z5689 u100 100) u117 117),Z1931,Z1931⟩,⟨Z2722,Z6744,Z2722,Z2722⟩,⟨Z3803,Z7808,Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37934 ok37934)
