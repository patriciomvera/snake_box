import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s14008 : Store4 := (node (node (node (node (node (lf 90117) (lf 12550758563) (lf 130857723248842) (lf 13690994764)) (node (lf 112711552966797) (lf 3557179428) (lf 3244303) (lf 1103478675795738646)) (node (lf 810733704834072708) (lf 35738356162593) (lf 12080021515) (lf 792721498568917000)) (node (lf 10805829783) (lf 62128917192781) (lf 112160655638556) (lf 855785095008075808))) (node (node (lf 1204359) (lf 1062946280693858444) (lf 62129789599792) (lf 835680)) (node (lf 1433739) (lf 105015777091751) (lf 3260711) (lf 1103492970118201376)) (node (lf 18143619768329) (lf 4765294659) (lf 786443) (lf 828743704692031500)) (node (lf 106113677893777) (lf 5704810516) (lf 112161729380396) (lf 122058139484228))) (node (node (lf 11074117765) (lf 16040452267) (lf 1108019663920054450) (lf 16443179016)) (node (lf 3288604689) (lf 1531963) (lf 3227975) (lf 1103486373450989606)) (node (lf 6862900449933387776138) (lf 13893214411) (lf 837769590141796376) (lf 6272586620770541846548)) (node (lf 12148056227) (lf 122060489244826) (lf 12080382004) (lf 12148056227))) (node (node (lf 614411) (lf 12953460881) (lf 3162371) (lf 1103486371706159116)) (node (lf 10403111059) (lf 69823350956087) (lf 85771235328024) (lf 134702926594110)) (node (lf 88521223348365) (lf 129756131049612) (lf 835608) (lf 828752501456273430)) (node (lf 1368229) (lf 6913024067) (lf 12482936890) (lf 1368229)))) (node (node (node (lf 155659) (lf 26941055131661) (lf 130857051963562) (lf 13691240524)) (node (lf 7527046286980976582794) (lf 99517816152213) (lf 3227927) (lf 1103512760656707606)) (node (lf 810733704834072708) (lf 106115691389105) (lf 12482723851) (lf 101166210138120)) (node (lf 12819095707) (lf 12396716473473078771728) (lf 85768618639388) (lf 828753601907441700))) (node (node (lf 1597587) (lf 4228259887) (lf 679987) (lf 1032292)) (node (lf 1695879) (lf 135802505322647) (lf 3195179) (lf 1103473179177041956)) (node (lf 85231410240267290920763402) (lf 15235375299) (lf 1106022) (lf 7453151215494289850380)) (node (lf 105563922088080) (lf 2023575) (lf 11543543852) (lf 105563922088080))) (node (node (lf 188423) (lf 1450033) (lf 8523800631) (lf 134703730999304)) (node (lf 11879456909) (lf 32438948806682) (lf 3342667) (lf 1103503965637296166)) (node (lf 1286173) (lf 13893198019) (lf 864793387331960856) (lf 6493974571253223391252)) (node (lf 810742502000967812) (lf 69825498701915) (lf 12080627764) (lf 810742502000967812))) (node (node (lf 1663115) (lf 3959857203) (lf 3318163) (lf 1103472078591655956)) (node (lf 14161240211) (lf 106115691405487) (lf 1105944) (lf 16443179088)) (node (lf 87971467526284) (lf 5436465223) (lf 8043591149838238384156) (lf 101165136642070)) (node (lf 12416589989) (lf 6778798116) (lf 12483166266) (lf 12416589989)))) (node (node (node (lf 548883) (lf 26391299309580) (lf 1957999) (lf 835668)) (node (lf 647215) (lf 1098977826827436180) (lf 3195163) (lf 134702523695130)) (node (lf 84022336846697872777953286) (lf 141300197744817) (lf 13690830859) (lf 130854232637448)) (node (lf 1318945) (lf 1794259) (lf 10469900316) (lf 101166210383910))) (node (node (lf 1409359877) (lf 4228243495) (lf 2007251) (lf 134699569741832)) (node (lf 7600842271574581133446) (lf 9076626847213796245654) (lf 3244337) (lf 1103486373316771876)) (node (lf 120407194837147) (lf 55531042021381) (lf 1138800) (lf 828744804203675660)) (node (lf 2886000675) (lf 52232909840411) (lf 100067638165556) (lf 2886000675))) (node (node (lf 1368199) (lf 11216124826914795126800) (lf 2105581) (lf 1103463281961631756)) (node (lf 1543675923) (lf 104466155389082) (lf 3342673) (lf 1103486373719425066)) (node (lf 18143888187405) (lf 1679437) (lf 12885426200) (lf 720657309608706068)) (node (lf 10846928735012479320070) (lf 122610177917086) (lf 12214501430) (lf 10846928735012479320070))) (node (node (lf 81000833945388945089052676) (lf 12148170915) (lf 3260681) (lf 134702523645972)) (node (lf 46730922074131) (lf 105015911309471) (lf 10470088732) (lf 1103512763341062206)) (node (lf 6375612447) (lf 6375989323) (lf 100066027552796) (lf 8191075029336124031002)) (node (lf 101166882275492) (lf 61029808136231) (lf 105559827939392) (lf 101166882275492)))) (node (node (node (lf 1138821) (lf 792728653582860428) (lf 16040706222) (lf 14630568026)) (node (lf 1302673) (lf 34638307581975) (lf 3227941) (lf 1103473178908606496)) (node (lf 12282159251) (lf 1153027620231119024) (lf 1138772) (lf 6051198665889813790732)) (node (lf 53330676293657) (lf 14698569875) (lf 819749698637578284) (lf 104465953226814))) (node (node (lf 2483134469) (lf 12819243183) (lf 2023603) (lf 134701180551176)) (node (lf 5435957261) (lf 12416639157) (lf 3350935) (lf 1103503965503078436)) (node (lf 102815008776339) (lf 1468229558850871302) (lf 10469212184) (lf 101164465651724)) (node (lf 1351717) (lf 50033282596890) (lf 112162266251316) (lf 1351717))) (node (node (lf 1188963496839159814) (lf 106114751783085) (lf 69826908110910) (lf 1103473177566429196)) (node (lf 10134659219) (lf 35738356244535) (lf 3252619) (lf 134701986119728)) (node (lf 17594132365324) (lf 44535388872717) (lf 688152) (lf 7010483406417541988374)) (node (lf 12282355879) (lf 53332622835744) (lf 12214730806) (lf 12282355879))) (node (node (lf 112711552868493) (lf 12282388627) (lf 3244301) (lf 1103469879702585366)) (node (lf 46732801155093) (lf 864796144299262110) (lf 11543863340) (lf 101165002031112)) (node (lf 4228112407) (lf 14966972619) (lf 837755301054070812) (lf 828752502127362080)) (node (lf 10994520702000933650442) (lf 16040878283) (lf 12885819456) (lf 10994520702000933650442))))) (node (node (node (node (lf 155653) (lf 6862972516324592599178) (lf 130857723248810) (lf 13691027532)) (node (lf 6346382602072256233604) (lf 3557179412) (lf 3293455) (lf 134702523662358)) (node (lf 85771907383428) (lf 4362584112) (lf 12080734260) (lf 101165807435784)) (node (lf 12819112095) (lf 62128917192721) (lf 981870486714220572) (lf 101165807730720))) (node (node (lf 1335431) (lf 1433647) (lf 7583957040) (lf 917600)) (node (lf 1695883) (lf 105015777091735) (lf 3309863) (lf 134700912476192)) (node (lf 18143619751945) (lf 5033730115) (lf 1138784) (lf 7010429357724455305228)) (node (lf 864779649745649808) (lf 1728663) (lf 11543412780) (lf 999910180299456586))) (node (node (lf 11074183301) (lf 12819226791) (lf 2007221) (lf 134702925594632)) (node (lf 5436088337) (lf 34638576050203) (lf 3260743) (lf 134701315031078)) (node (lf 8043492070650799079562) (lf 120410282221763) (lf 864791188308672536) (lf 6493947549655459119124)) (node (lf 12148121765) (lf 122060489179290) (lf 12080414772) (lf 12148121765))) (node (node (lf 1155211) (lf 864788446912544912) (lf 3187075) (lf 134699570298892)) (node (lf 12013723795) (lf 69823216705591) (lf 98965375057944) (lf 16443179076)) (node (lf 87971467575444) (lf 15839371404) (lf 917528) (lf 828753600967917590)) (node (lf 12416589991) (lf 1859779) (lf 12483035194) (lf 12416589991)))) (node (node (node (lf 286731) (lf 24741897609229) (lf 1941709) (lf 14630469716)) (node (lf 385041) (lf 101716973625493) (lf 3277079) (lf 1103472078994309146)) (node (lf 98966516703364) (lf 106115691389089) (lf 12483387450) (lf 104465953177608)) (node (lf 14966579355) (lf 1728595) (lf 10469769244) (lf 828755800930730020))) (node (node (lf 1597603) (lf 7449485359) (lf 64877763379250) (lf 917606)) (node (lf 1433759) (lf 7010591510958326464662) (lf 3244331) (lf 1103475378200330276)) (node (lf 85232590831888008332066826) (lf 124258908455107) (lf 1138790) (lf 666609716033650700)) (node (lf 105563922071696) (lf 16577716375) (lf 11543560236) (lf 105563922071696))) (node (node (lf 319495) (lf 62126769446957) (lf 7986798647) (lf 16442327048)) (node (lf 11879587985) (lf 105015911211163) (lf 3178833) (lf 1103512761730449446)) (node (lf 18143888236565) (lf 14698537163) (lf 12482723864) (lf 828750302298767380)) (node (lf 1368103) (lf 12913153249393756454942) (lf 102266795671606) (lf 1368103))) (node (node (lf 1155085) (lf 3959873587) (lf 3178761) (lf 1103473178103300116)) (node (lf 7748434236364146507923) (lf 106115691405471) (lf 1138712) (lf 134705074077790)) (node (lf 2214846491) (lf 6376005711) (lf 98966515908636) (lf 101165136658454)) (node (lf 1450149) (lf 55531914428452) (lf 12483280954) (lf 1450149)))) (node (node (node (lf 548899) (lf 24741830492172) (lf 69826572574823) (lf 917588)) (node (lf 81605370723245044590002182) (lf 1098979476296204436) (lf 3326235) (lf 134700509823002)) (node (lf 10256524826167014998022) (lf 141300197744801) (lf 13691347020) (lf 5534689831825006821388)) (node (lf 35736342732825) (lf 1728707) (lf 10470015004) (lf 101166210400294))) (node (node (lf 2483101701) (lf 7449468967) (lf 2007219) (lf 134700106678280)) (node (lf 1187857) (lf 9076653869361651826838) (lf 3309873) (lf 134701180813348)) (node (lf 102814874558611) (lf 11953868503918561476612) (lf 1032203) (lf 6051225687487578062860)) (node (lf 11476967587) (lf 51683154083914) (lf 102266661453876) (lf 11476967587))) (node (node (lf 9739988966106397196292) (lf 11216124835161333678096) (lf 2007277) (lf 1103464381473275916)) (node (lf 1812111379) (lf 102816283967642) (lf 3318163) (lf 1103503965905731626)) (node (lf 17594132414484) (lf 44535388921925) (lf 105561572507672) (lf 855785094202769428)) (node (lf 10847144907794593103878) (lf 53332689952801) (lf 12214599734) (lf 10847144907794593103878))) (node (node (lf 95117487743109) (lf 12148170899) (lf 3293449) (lf 134700107169812)) (node (lf 29139004497941) (lf 7084410014100092207262) (lf 10469212171) (lf 1103512765488545886)) (node (lf 2080595991) (lf 6375989319) (lf 819740902544556060) (lf 6272631660065350516762)) (node (lf 1400875) (lf 531485236082262054) (lf 12885688384) (lf 1400875)))) (node (node (node (lf 1204357) (lf 1062946280693907620) (lf 62129856716849) (lf 14630649946)) (node (lf 1433745) (lf 531458844581576742) (lf 3162407) (lf 1103475377931894816)) (node (lf 819742003734659206) (lf 1153027620231119008) (lf 14630469643) (lf 6124985642184786214924)) (node (lf 87045020344130017658339344) (lf 5704925252) (lf 102266124582956) (lf 104465953243198))) (node (node (lf 4630618117) (lf 16040468655) (lf 1859795) (lf 134701314785288)) (node (lf 2214731785) (lf 12953526455) (lf 3178821) (lf 1103512761596231716)) (node (lf 120407194820755) (lf 12027736546106338197510) (lf 11543085080) (lf 999900281742016524)) (node (lf 55528894341157) (lf 122610245001371) (lf 981883680853753908) (lf 55528894341157))) (node (node (lf 106507) (lf 12953460911) (lf 69826907979838) (lf 1103475376589717516)) (node (lf 10403094675) (lf 69823350956091) (lf 3187075) (lf 134701986136112)) (node (lf 88521223397525) (lf 43985633099844) (lf 14630469656) (lf 720658408315027478)) (node (lf 819750800901554310) (lf 6510215200) (lf 12214845494) (lf 819750800901554310))) (node (node (lf 95118293049477) (lf 12550824099) (lf 3326221) (lf 1103472078725873686)) (node (lf 46732801187861) (lf 864796144030826654) (lf 98965375320116) (lf 720658405899026440)) (node (lf 6375596055) (lf 16040714443) (lf 864776897073512476) (lf 828753601639006240)) (node (lf 11745468587) (lf 16040878251) (lf 12885934144) (lf 11745468587))))) (node (node (node (node (lf 286725) (lf 1417261) (lf 130857723052202) (lf 13691043916)) (node (lf 7526974222789667537028) (lf 29140413874196) (lf 3326223) (lf 134700241387542)) (node (lf 98966516703378) (lf 4362584096) (lf 12214919222) (lf 855771894291628040)) (node (lf 14966595743) (lf 12396644407632502292496) (lf 10469670940) (lf 101165807747104))) (node (node (lf 1204363) (lf 3288719403) (lf 811091) (lf 1032288)) (node (lf 1302663) (lf 135802505339063) (lf 3326247) (lf 1103503965234642976)) (node (lf 1269787) (lf 5033746499) (lf 1106020) (lf 666609715228344332)) (node (lf 88521290514576) (lf 2023647) (lf 119858310889516) (lf 88521290514576))) (node (node (lf 1105927) (lf 16040452263) (lf 2023543) (lf 16442228744)) (node (lf 5436219409) (lf 34088820293674) (lf 3293511) (lf 1103492970520854566)) (node (lf 8043618172539944263818) (lf 13758980291) (lf 12214255640) (lf 828747003763834900)) (node (lf 11611185285) (lf 120410617757850) (lf 12080431156) (lf 11611185285))) (node (node (lf 1269899) (lf 1466419) (lf 3195139) (lf 1103503963892465676)) (node (lf 14161207443) (lf 96111964126363120197550110) (lf 9328820248) (lf 16443179078)) (node (lf 87971467575436) (lf 1695823) (lf 1032216) (lf 828755799991205910)) (node (lf 1450151) (lf 1859747) (lf 12483067962) (lf 1450151)))) (node (node (node (lf 548875) (lf 26941055082509) (lf 1941677) (lf 786516)) (node (lf 253963) (lf 1098979476296319140) (lf 3293463) (lf 1103473178505953306)) (node (lf 1237015) (lf 141300197744825) (lf 12886007872) (lf 12348588040)) (node (lf 12819095703) (lf 6107603027) (lf 10469802012) (lf 855785095276511268))) (node (node (lf 7158066364012550996100) (lf 3154468903) (lf 2023669) (lf 1032294)) (node (lf 1695903) (lf 9076653869361651925158) (lf 3178801) (lf 1103478676735262756)) (node (lf 85232590957989897410068490) (lf 55531042021443) (lf 1106032) (lf 8191020978444014092300)) (node (lf 2617548835) (lf 135254830104726) (lf 11543642156) (lf 2617548835))) (node (node (lf 581639) (lf 62126769446929) (lf 2023607) (lf 134705073340424)) (node (lf 96767761850508) (lf 104466155454634) (lf 3244369) (lf 1103478677137915946)) (node (lf 18143888236557) (lf 14698504387) (lf 102263037575192) (lf 720657308803399700)) (node (lf 56628540137507) (lf 14967070927) (lf 105565330604086) (lf 56628540137507))) (node (node (lf 42334217805837) (lf 12282405043) (lf 3211529) (lf 1103475377126588436)) (node (lf 1220629) (lf 106115691372719) (lf 810733704162213916) (lf 134706147819630)) (node (lf 2214846487) (lf 7449747535) (lf 6863008536317934354460) (lf 1071957876451164182)) (node (lf 1515685) (lf 6778552356) (lf 112163071557696) (lf 1515685)))) (node (node (node (lf 77978150488493595035746308) (lf 26391299260428) (lf 69826438291535) (lf 1032276)) (node (lf 1187979) (lf 1499191) (lf 3244321) (lf 1103503964831989786)) (node (lf 10256632915856673923078) (lf 106115288670369) (lf 1106004) (lf 5682263784414951669772)) (node (lf 53328528777241) (lf 1728659) (lf 98967589650476) (lf 101166210482214))) (node (node (lf 4630585349) (lf 11879702699) (lf 2023651) (lf 134700509380616)) (node (lf 1140957193) (lf 9076653868811560468630) (lf 3326257) (lf 1103492970386636836)) (node (lf 120407060603027) (lf 1468216364241534982) (lf 1138814) (lf 828747003226963980)) (node (lf 11476983971) (lf 51683154083866) (lf 105565196386356) (lf 11476983971))) (node (node (lf 9739988966106397196292) (lf 11216124835161333661712) (lf 17181868268) (lf 1103469879031496716)) (node (lf 5570207763) (lf 855786745484361882) (lf 3342687) (lf 134702523875376)) (node (lf 17594132414476) (lf 44535388921869) (lf 13690830872) (lf 6125039690877872898070)) (node (lf 10847144912193109417990) (lf 6510329936) (lf 12214632502) (lf 10847144912193109417990))) (node (node (lf 95118293082253) (lf 12550856883) (lf 3326217) (lf 1103503964429336596)) (node (lf 46731190542357) (lf 864796144299327662) (lf 10470121500) (lf 666609712007053320)) (node (lf 4228112411) (lf 7449731143) (lf 7084387479601361141788) (lf 6493992588950267789338)) (node (lf 90067113590792198824411146) (lf 16040960171) (lf 12885721152) (lf 90067113590792198824411146)))) (node (node (node (lf 1335429) (lf 1062946280693907596) (lf 7584202832) (lf 14630764634)) (node (lf 1695889) (lf 531458844581576726) (lf 3211559) (lf 1103478676466827296)) (node (lf 18143619768341) (lf 1153027620231053472) (lf 14630871130) (lf 6272559594774731063308)) (node (lf 87046201075363972919787536) (lf 5704925204) (lf 837764097147093036) (lf 104465953325118))) (node (node (lf 4630814725) (lf 11745452199) (lf 1859763) (lf 134701583253512)) (node (lf 3288473609) (lf 12953526453) (lf 3162439) (lf 1103475378334548006)) (node (lf 120409073901723) (lf 1663051) (lf 981883680853491736) (lf 828744804740546580)) (node (lf 10773132750418740527108) (lf 120410684874907) (lf 12080283700) (lf 10773132750418740527108))) (node (node (lf 221195) (lf 12953460909) (lf 69826371108926) (lf 1103478675124649996)) (node (lf 12013707411) (lf 35738356211759) (lf 3219847) (lf 134701986218032)) (node (lf 88521223397517) (lf 43985633099788) (lf 6711672856) (lf 720658408449245206)) (node (lf 11879637157) (lf 1859683) (lf 105565599039546) (lf 11879637157))) (node (node (lf 112710479093893) (lf 12550824083) (lf 3162383) (lf 1103473178237517846)) (node (lf 99516339626131) (lf 860289795624386718) (lf 12080021511) (lf 101165136265224)) (node (lf 6375858207) (lf 16040845519) (lf 105563585773596) (lf 747685503771656224)) (node (lf 12550774955) (lf 16040681643) (lf 13690896460) (lf 12550774955))))) (node (node (node (node (lf 548869) (lf 26941055131685) (lf 129757540335786) (lf 13691125836)) (node (lf 7527046280383705464964) (lf 3557064724) (lf 3162391) (lf 1103503964563554326)) (node (lf 98966046916740) (lf 4362469408) (lf 12214951990) (lf 101166075904008)) (node (lf 10671579287) (lf 12396716465226540220432) (lf 119857237147676) (lf 1071957877122252832))) (node (node (lf 1335443) (lf 3288719399) (lf 811059) (lf 917604)) (node (lf 1433735) (lf 101717107859607) (lf 3162411) (lf 1103512761327796256)) (node (lf 50031738724379) (lf 14161633475) (lf 1138788) (lf 666609715362562060)) (node (lf 105563922088092) (lf 1826967) (lf 11543511084) (lf 105563922088092))) (node (node (lf 73735) (lf 16040583343) (lf 8523800679) (lf 16442245128)) (node (lf 10805715085) (lf 34088820293658) (lf 3342663) (lf 134701315129382)) (node (lf 8043618172539877081226) (lf 14698520779) (lf 100064014286872) (lf 6125039689778361270292)) (node (lf 12148056197) (lf 1826911) (lf 12080513076) (lf 12148056197))) (node (node (lf 1400971) (lf 3691421747) (lf 3252619) (lf 1103469879568367636)) (node (lf 12013756563) (lf 106115691405495) (lf 196615) (lf 134703731900490)) (node (lf 86321998758028) (lf 5436465227) (lf 94568469331996) (lf 855785094336987158)) (node (lf 1515687) (lf 6778798148) (lf 12483084346) (lf 1515687)))) (node (node (node (lf 286739) (lf 26391299309604) (lf 15906480301) (lf 819284)) (node (lf 385055) (lf 1098979476296319124) (lf 3162395) (lf 1103478676064174106)) (node (lf 30238650343447) (lf 106115691323553) (lf 13691314252) (lf 12348604424)) (node (lf 14966841503) (lf 6107586627) (lf 10469818396) (lf 101166076264484))) (node (node (lf 872488965) (lf 4228243499) (lf 2007267) (lf 1032304)) (node (lf 1695919) (lf 9076653869361651925142) (lf 3211569) (lf 134702523777060)) (node (lf 102815008792731) (lf 55531042086981) (lf 917515) (lf 8781316788803793485836)) (node (lf 2885984291) (lf 1794139) (lf 11543756844) (lf 2885984291))) (node (node (lf 1237127) (lf 11215908654132681342992) (lf 2105589) (lf 134706147213320)) (node (lf 1204243) (lf 104466155454618) (lf 3293521) (lf 134702523826218)) (node (lf 15944730714125) (lf 8043708269824413548682) (lf 105559827677208) (lf 720657308937617428)) (node (lf 56628540203047) (lf 14967070879) (lf 112162400469046) (lf 56628540203047))) (node (node (lf 80999653353768227677749252) (lf 12550840499) (lf 3227913) (lf 1103478675661520916)) (node (lf 29138736029715) (lf 105015911309487) (lf 85771235786780) (lf 134702925742142)) (node (lf 4228128799) (lf 5302214727) (lf 7084369465202851627036) (lf 828750302701420570)) (node (lf 1515697) (lf 56631493189671) (lf 12885590080) (lf 1515697)))) (node (node (node (lf 1106053) (lf 97318390292621) (lf 69826438291503) (lf 14630551642)) (node (lf 1187975) (lf 34638307680295) (lf 3277089) (lf 1103472079396962336)) (node (lf 10256632915856606773254) (lf 869299194036617376) (lf 688139) (lf 5903624713299868942348)) (node (lf 53330676293661) (lf 14698569923) (lf 6863008545114027376684) (lf 101166881570864))) (node (node (lf 1409392645) (lf 11879702695) (lf 2023635) (lf 134700912082952)) (node (lf 3288473613) (lf 106115288719541) (lf 3244351) (lf 134701180911652)) (node (lf 120409073885339) (lf 12027736546106338197510) (lf 85768618082328) (lf 828750301761896460)) (node (lf 12013854883) (lf 51683154018330) (lf 918833286741590068) (lf 12013854883))) (node (node (lf 1188959098322862084) (lf 11879702701) (lf 69826908110942) (lf 1103472078054785036)) (node (lf 1812127763) (lf 1564735) (lf 3285391) (lf 1103486374122078256)) (node (lf 15944663597068) (lf 42336231399437) (lf 119852807913496) (lf 828750302432985110)) (node (lf 12282290339) (lf 6510329888) (lf 12214648886) (lf 12282290339))) (node (node (lf 112710479126669) (lf 12282388643) (lf 3195149) (lf 1103512760522489876)) (node (lf 46730922074117) (lf 864796144299327646) (lf 11543830572) (lf 720657306387382280)) (node (lf 6375596059) (lf 7449862223) (lf 102265050841116) (lf 828752501724708890)) (node (lf 10994466657705893576714) (lf 15906463915) (lf 12885737536) (lf 10994466657705893576714)))) (node (node (node (lf 1597573) (lf 1062944631225090188) (lf 7584202800) (lf 819296)) (node (lf 1302667) (lf 101717107957911) (lf 3227943) (lf 134702523744288)) (node (lf 13745439023113) (lf 1153027619828400288) (lf 1106016) (lf 6493920523659648335884)) (node (lf 106113677910173) (lf 46734747664404) (lf 105564659515436) (lf 12348686404))) (node (node (lf 10000375941) (lf 12819226795) (lf 1728691) (lf 134701985955848)) (node (lf 5435957257) (lf 105565532897460) (lf 3211591) (lf 1103478676869480486)) (node (lf 120409073868947) (lf 12175256455500754599946) (lf 12080021528) (lf 6051225691885624573972)) (node (lf 11611185315) (lf 122060489244874) (lf 119858847760436) (lf 11611185315))) (node (node (lf 352267) (lf 106114751766673) (lf 2105536) (lf 134702523580428)) (node (lf 14161191059) (lf 35738356211743) (lf 1105931) (lf 1103503966308384816)) (node (lf 86322065875085) (lf 15839371466) (lf 819224) (lf 8191075027137100775446)) (node (lf 12416508069) (lf 6913040483) (lf 112162668904506) (lf 12416508069))) (node (node (lf 112711552835717) (lf 1482805) (lf 3211535) (lf 1103475377260806166)) (node (lf 99516339626117) (lf 1581121) (lf 12080701492) (lf 747685501624123400)) (node (lf 10805829787) (lf 130856783569098) (lf 864776898818342940) (lf 792721500716531744)) (node (lf 12550791339) (lf 15235375275) (lf 119860458373196) (lf 12550791339))))))
set_option maxRecDepth 524288 in
private def p14008 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x32c0c180b090f7032c0c280b0836706cc10148798c5e16bc43b85fa90eb0afc43a818303460bd40f6829102b62174169487784960c0a43ac26f05e920ee41d833490e71024205834e90e3031c395486f805e0d54038486d8086041a435c18310d1201e403806e90d308e417d4015802a11b23edc0490fb512a6112824f095207d2433c225035e081c0fb48658836094a11fc189059608fc179486385ce09d41664861810205a242fc23905f9042e1ef83e8820b042c00d810490bb08fc17d485b84ce0a0242cc26f05a5215e137829090ab11341d64853889a0aba14ec26705c20a72428c1fd05a5213e1a383be876f0f241db484d826e212e1c883c0909303ec0ab484783fa100a422c1fd0599210e030805b06bb0e041ae4155832e05521dcc38d0771210602584c50fe61f4c3fa800b03a520fe03180c7016120f623b84be892b0cec24a80569077125402a4839879a0e441df483782f20a64088483581b605fc0ad8140828b05040a280e9077d20ce2358056902700cc02b47e187ca204a23fc4c7066908be02f822f0fc1118e02f822f058611fa0fcc46303f120c6136828c905f0b0417e482d86d61342415c04f031a02c2414c40b080d15d60278574904f0f7c1f54129858605d4094482584ea0b4a411c2eb01611eae0c787aa9043040c08580dd0519207e1be88188f57091c3d5481d86b201c2162c26905890c3618684549037009c0e44819848e1062405c443057d1fc6206821a899706343ec438589960e123f6c40b08a91f5e16082ff05e5129e02f8207035e129a255c4ab00ad1f460bb84d089bb091c17d4039816e00e410684dc895f058425742b3889a0ab2155c2ab08720aca3e5c7f10675129e11284a689bb016c3f644db80961f4219bc04d066d13660b687ca87130dac1c4448d8452123226bc0611015035e11880d6822705b408944a382da128a02bc04700ad015602380548253017409441d1809607420fbc05f03ed04ae02e812a825b0174096406f80b601ba19ac04d06690cee026833a8673013419c41d58096075208bc049022d0446024811080e3016c03844d587020d6a0fcc05f03f10cfe030833e8933136424c44d189b61f5a230c4db08c112e625c84d4892f12e4268446589ae125a00ac4dd08ca0052230c4610029120602584808977019c25d434f80d20d3a043c063010d0a46221829083b701440ed420380ce080a08dc04f0235021603180848107018c041408980c60222147c443051d0a4e2218292851b110c146414380ca050a0a0c06502811ebe22187ae836b01440da44a7894e07da40bc04f0302046a40ac1810fb3013c3ec481387c600b2257c0c7034912a625784a8902306140d247cf87a212de1c883c4893f103410e42e58462012c0ba82e50f9e127c26c84b6899312e4264448f89b6123a407c05b016e083401c806e8aeb0604058447f88fe07e20e9c04b03a515b62b682e10ae9203612d80b0892b12f4235419d892a0672405c325067d13061be83ac890308b43e7447d81960692049c09308fa120426d84d908d6130402a800706691fbe049847d0902136c26c846b09821fbc19a40d782ea017406b47ef800e015a06bc0d70532119a255c46f0955121624280928227011c09081128f530f4c3d447d788fa024a3e8c7d103a5014e023805285cb0b0c17244d388de12c202cc1210176011c02c40538066014a251c1210176089c007448d8602094a1c4c3d30711003e023848d09a6128c0e8800f000a1f5a246c04708e612343f74115808e048408a480981b21ffa263c4b9098d1f8616180930fc204a23d4c09307121ea423e480788de11e20fac05f03e91fae16d8302892b1fac24a447b89a212e423d44838906024a3dac2690505129e25387b5049d0b2613482c8900b0f241eb47e9818e1fa2401c2fd03060c7a400c37d07a11f2604c809f0f911ffe027818d0546046a3fec269050111fe049847f09511fee26d84a68ff3136424f47f7892a11be26c846e893704840cd44678092119a244c0ad05f9119e049848108ce122408b447789ba11da234c49d08c7137425443378936128c231846908d6131419b47f58902024a19bc33700ad1fce26c84c08fe3128c26984c48fdf014c00181108fdb01bc1278477095f137425747eb89b21222259c46909650cde00383368fd3018c0b087c8890f136c24347dd80921f723e5c049006602ec090805301261f2c23547d58faa126a3f3c4db0935124626e8490897b136c25e47e58126120423384c106691f8e09580930fc3124423fc4dd08fd1f7e18782f8828b01940a247dd81ae1f6e049848108ce122408947d981b2046a3ebc11100a6121c3eac4db08d51f4e23484a28fa3128c049846909051f3e0d881d08f9b093c04984ad0f97136c23e47c9807e020a3e3c09b05f90bde2238458828f01940a342f585ee02ac17a47c583220c7a3e0c4430f811f0e12483028f8309b414747bf871a0ed23dec44908b51eee0768282897708fc10143338666005425d84db08c11ee6205834706bd0a6e22482e105351ede22182bd05191ed626d84ac8f67026404e83d08f63027405681a48917135c24547af84de0a323d6c0a3015200b23d5c37d01610f661e483d88357036408141a7835602640d347a989b6132a3d3c23b08311e9613582d9058906d60da823d03b5) (ReplayFast.packedGroup 6 0x113448845318a621c0c37e86f892ab081c181495380ca019c16949518e720f4c39b4823831e0b3a2cbc2e105b6165a09ac135104513e61c884f8903b00ec40e494f84de0a3a4a6c18701c2046a4a5c31b0312051a4a4c327069d0a76224829c928f17ac16c85da928b0b6c18242b384da0aca49bc26d09f104c609883c08b9b24dc2e649438bde0b6c2f049418562039422048d1889a234249fc0fd005924ee1388273005909de13b893a853f0a7c220493d87520e8c220493b84f200b2499c9330e7517362ee82e30b9924e6226839504f211022a6c2d90a991d4e385875302461e02049c04d012524de17082db0b9524d606e80df088124ce0c2816288c706c4231482387320f02174c2e9104524c603a825f043924be09b83c4925b026c04c82fa925716f4494c8ef0ba1249e2d681bb0b8d24960f082b092470b8443b484d826e21341e7885c924307040e3802c8f6f06e43db491f824a058a40dc043103524761c083da923703e445f442783760a06140842707d1246607c8314922f058c0b28915807e041a489c33d06bd24461c98440876b04941da490f83320f5a42ec2d310ba0b3a486c0f90505242e07c82869213058c0b380c7010d22be17388ae920f0c6c0f4831c920b0b3c16880670f41240e032806705a1221e04a809f0352221a3d1c19106091e8613d827d00591e0e3c184f68e77058c0b380c703510d5e3d187a106ae1cea457c44d115d0c1e125830692030e0421148ff8826092c20f445b8792116a0a9c19502a523f621e82cc82ab01b40aa48fb84ea0bbc16648f985c20c0a47bc2fb05990e6e1c6832f07350c1e18388f704291f0e16b87c291ef054414343bd877a110247ac0ab034523ce0dd88c091e3064418348ef8376216a1c5c38b073910c609b845508620f02476c27505ce0b3a109c06d04250106020808491d7092410d48e981f6212619783a08abb0b340c4814280b7017402d88488327065c0c9855c8a9f153c2bd48e7815a0bea472c2bb0555238e07687b491c3049416448df8052007c083428584ce0a1246ec3930059236e22482e108b1236607d87b491af0abc46ac18701c2050a469c02d04fa23461ca844089df0e3427743b5871a0ed2467c25f0441233612e8220919703ec18a48c981f60e72463c59101f6184a17bc41305ed23160bf80b0918703ec14148c181f60a1a2a7c1950a9d22fe1ce8429050508be0ba822e88c705d423144c3817e130a432c0c510c921fe025887e91431034450412d82ee04b219cc3750671207605c881c90fb08e443e438981860e22246c0c109191f760c587dc917b09bc16648bb87e20cda45cc137078522de09b83c1087e0b4a45ac05d00be0b22459c37d048202c2458c0ed050d22be13a82ac8127024c000800d107522b6268800d066921ce4398402892b09bc1674337892a0cda455c18f07a104260218108915306b411881d0914f0b4c17e47dd86f21f72452c0e10ffd228e20583e3068a1002450c1fd0435227e133842a89f70fc427d489d82ba021223cc16d08f1126614a823e88f303043ed41bd841a06b41138039113a0bfc23c84990ff206f40e8827f052a0afa44ec20d00dd226e0f682909133092c18348758532128a25cc30b10e90f2e25c83ca912f06b40e84895809e10ec449c4350759224620982e105ed223e21f84390759223626887db08d6000c02a488b83760a1a3c1c52d04961432281c1370a051da63b481210f0520f61a384008fbb0eec1e847bd881e02041b14507835a141a3ddc1730fb91e7e1c6839a8f0b13dc27f81bb0a490fb60dd83ec8eeb029404b81a90e651256009800509291cce02787328ee711ac25e83348e9720f4038474581f20e823a1c05308d6073c268474189a6094239ec4470826115a399c5310e661be402786fd823a1bf2399c04f0e0614c6298812102461cf2298c74b023e1d5a295c2e10f79148e027876b0e1e142e0908784898711c42618335000e0152283c22709b50cde19b81d28a0709d416744fb8466074a096c3b102590ca61c983290881045e0bc811689f311342204425884a0faa27ac16502c600fc04343e787be0f9a277c3c9076513b62078081043913ae124841e80330064285426b8376083a00cc50704d6146400c84eb00d2019c205840707ba10ac225852a89d701a4032838b071a0f1428e40198032148c29885130a320e04293832f0f3d13961c083d489c70cbc1f344e1883210220a6c74b0e8a0534390431584ce0a0a093c127062a138c07d84e4862b03d407984fa824f138427680f909dd00662858019062a13d409384b70a390c56283826b00c6019415e85030f76059a00cc06300ca006427a82bd0a061d0427584f9062a1ccc0dd85268e67018c03380650e661dcc10487748e830af4281873f83721ff2275c06300ce019410c8315862a059200cc88b0e86052403180250032019c03282bd09d6040428180f30e2a1cfc10587408e87052403180250032019c03281e9057a13ac080850301e61c543a182090e81222e27c806300ce222c27c806300ce07a424f488b84ba08621dac3c9076912de0348065096d22262218454910f018c0328164910b018c0328166910709242104881871a0e72230c04b035a118219cc3f106710dc6030837109a121fe118817d0fe906f60d681bc82830624165814090fb)) (q (ReplayFast.packedGroup 6 0x4b439782450e36038438a82470e46090438e82c30362022c088412d82d61274047812d0e3e08dc38d82350e3a06c40a8416b81c21c54047812d0e3e08e439182350e3a0b0c11b871b0362022c0fc412d8e4e04b438d86f5008e038438a808f04861c8c11e871d0586264404d80cf00060dd4117814902d60bfc18081a30e2d05ae4c8819d03bd04b64c883a70e5a0ddc0b5804b01c21c5402e808b025908ce12f84fa82d70384072c71502ee08aa047c72702d61cbc012802100060394058808f0e36022c119425f80260cea119c0b3044b1cdc37a416b8832039611180e50e46089439082a302d508961b2808f0e36012c070871500ba022c24187f5090a1f4c3f984c9044a1cbc39383f112fa0d9419d422b874e1cb2112c36506fa0dec393872d0e520ec426b411183f21272072c1110466088c0708715011e1c6c07180e5044a012c32883ab08820fec11542338222088c070871500ba022c0ba808f0e36012c07180e5044a1214264872d04661ca41d8833f064a1c9a119c71500960ff4115c4630e39089611582250e5908ae328872704560dbc394422b87f20eac220422586e61c9a088c1110447060439541118e5e038438a8175011e1c6c025805d01160444096c7f50fe61c9c1f884db067504461ba8726811f260c04740eb83ca2412047c02703b5022e11180270116076c045898f0e3e08a4150408b8e3608b438e82310e4604441658029004a008400d87a104661cbc013865107f6022c396839511a60eac075408b8e3608b438e82330e5e0ff439482310e46044416587150582089c38f80250116008443e87170e56024404780cf07a60ec409683cb0925044638d82270e3e000c0128223011608c43918021016208b438e82330e5e009c32884bb07f6097c49c82f281171c6c395822d0e3a089c38f82310e4608cc397808b0446033c001865106fa1cb411282fd096a0be414a82790e2e0bfc18483fb07a6250415481110e250896119872f06f61ca4393832506fa1cb4116871d04621c8c04880cf05820b2c38a83b1025a124c264833e83c7088c0018651114a0a8c3ff8715019e038c1ca83a90e4e11040f18729108e12fc248882f0259078e112871f07f21cbc11981e30e35089611582250e5e0ff438e433782e21ea20c0c0bf0de9000e39385990e36000c389818d0e4608c439581810e2e030c37a8369066e0fc439780ad132b02ac20c40038e56265438b83690186000c37a49958e560da42cc871b02fe060c37a87150e4602fc06b4993853222a24c8c0bd0de90a861508722931f078c390498d8e3e07bc390498b8e560da439347d58faa015a3ebc12103eb046c3894053844a081c02987d703e9262601382430542076a3d4c36b0f51077e39081df0e31261e0b7822909a107563ea81d4854f1c841538712930b02fc02b4983854e1c82150c2a10e41260638e823f0e2925fe4bd86f492fb004c27d497b818a08cc39b497782d61c82496c1df0e41241638f822b018a1cdc2cec71b0b33079c3904597848e25da0b5c16b0e2e205c070871502ea1c8c2a9c30b125a12e20b5c16b129a1c520a8c4fb0e4d05360a8814c8a9b165c2cc82d90b39151e2a0854d0aa515062a085468b9b1734482449b8d6e1acc1ac8656817702ec24d49798c7e0c0432147698bde15f407d85b48e1b232c2ed45438ed21c3223dc47b070d06261698189059915062a0854292ef10f41fd88a692eb06e4450497387a212dc058401990b200624b8c41908091d9e3c081210ecd209603380651049138605180a100d2019c270485980ce019442c4217842e08e41698189016125be123840292d325a42de48238886171c411861292db0f1c427496b8866254c00c4969865e16e24b3c0bf017a1b724b2c13711d9258e0dd810a92c307f4431495f835a089c0e9474b83da19021aac0b9108e0d543a5495d83b607c2475c53f0376157a442c58501f215aa093c0ed08862214093482381f2158a23ec17f08f91dfe16c87a5060607cc475427784ee00b23b7c3471171062e0c588228ebf05cc0b581770ebd1cd60b9816b0df506be05f80bb0efd00e6114803880a706bc02943bd877a0b4a0a8c1510ede1cd245dc0db01be0f02418c2b9106105460a887348e6f0dd445d40b5816a015a39ac73702961cd23b7c14f0edd134e017806e828b06241658144833705b4090819a89530ebc0a141af89a6093a0cec1af040e12a2088c16d12ba0674088495d823a1c823cdc79305321e6a39dc73b0302058a006c00d09b7004c26d495b868e0f123a0c0bd0e82015a468c379069d0b160f982c4919f09744504865869a0efa15bc2b70f811f7e15b88308f9b03141b587cc896b060c3ef4251818a09441c384970969211e1b7883b864a0cd23fbc0bd00ad00461ba81ad00210b1e13482c6833702ec0cd87f700a920ce21e843505611c3e38483f10e1d118601984611065005600a80568f971d0c0fe88fc8e87103442344c3845621920dec0b50379044e025874280230fc43e584fa80070484261848b02260044001883a84b3097c12c80b0873b0e3407a839c80eb01d4467427784ee234221bc437087203aa4acc099010d0abe21e8435055d150616d854092af0efc1e28839031602c24a3c17f028d24460b4816501b621b2482c9470bf51c0e016813312091bf61c9832a8df3) (q (ReplayFast.packedGroup 6 0x5b408a40bb82da02ea0fcc40f111106be05e81ae816b00bc05a40d782c2035a072c15b01c907d6221893683c7031c44e41df862211520e9c0ed123d07463b3870a83971e1c3b681210e2104c64ab834b01620f3c098419d880e100412084188303104c20e41798ef61d8c090870882e7090c0ed416f87be138a0b5c391109d05463c4878d05321d8200ec01d004e040a0a1c09b11e904b6145886c822f031c0444113930a0da43b940eb82ca00fc0b140e781be2372072c0db02fe050a06bc0c7007e0212065c6050c1222442e740b3881620f2049c40d03fa087a047c40f04410236046858301e616ea046c0f501f215a202fc5ad0b4e0e042d0405588a20c62029c853055609d413c814702fe079418b404991aa214a009c17d0f99003e20681fd080d00361a3882880170dac0be84d0801315042a382e105c61522003c0c31059001620c837b080d000e031807d0e0500062ce87210002089c0f7871e8003262c2ce8001000e1c4c00280b301361bd4006800300261c640d6805508d611c43fd87e708ca074414a87210016002438f80530e3a003c17f830b0e2e05b405d84d902920174024400f8dea000c0098719035a0014059809b0002015423587e703a20a5400587fb00121c7c029871d03a6001c389800f047e044c0b987148017001c38980130e3206b402a846b0fce07443908001000a02cc37a80470242039438b84d10616002a02ac0130e321bd401980050166015a009c1ed0e41002e02f805d00161c7438a849903a1003e0038713000a02cc37a805f00ba023438e87150932003a004c001000e1c4c00280b30dea032c38b816d001e1c8414a83090012017c02e89808013001c389800501961c5c0b680b30dea011c44640018026001c389872302f21bd4023800501660004268846b0e4a1bd401a80548003004c39180070e26000400580090e321c9402a846b0fce0444496871a80ab001405986f5001a000c0a0805510e2039a004c009000e1c4c39185990e360a6445484a10916045a009c59d000a001c38981cb0e4605e4059800d0006113406b82b50e2a10fc13a81470dea001400380b30e4e21540c083bb011d001e00280b30dea011c0068003000e032c38b8013097a262c04987d701d61c8438d82a30e461c9c0b782311159024e003812d0e4e004c25e8005000e032c38b872b01661bd41b48339108e1cbc39483fd0e3a08b404981710455004e003812d08d6001400380cb0e2e1cac1d387270e5a0da40b8816b04621c840f18722800f1c9c003846b097a1c7c0ce871b044e00143f3800d0e5603341b483350026074414a8816800f0034001811b0e3e067438d82950456089c37a800506e605ac0b8871710e226140a8800708fe12920b5c00501661bd4023816b0e55067600680031306046a0b5c7ef000226120a0c03513090016002872681cb0a540068003021e07d2002c72b131a166438d82270dea2644001897b000a0da439780e50e3a019c12080b1009e1c4c0a0818100c205aa0a0c17903be1c8a072c5990e361bd44c6897b0e5e00140a08723048e06740ef87131056019407241df82f6207c396419d8b321c6c02f83690dea263411389910303011c3f741418b321c6c0d8805f06d21bd44c682271322011c3f783690dea26342cc871b044e05040e884a50fce11ac3fb800708fd05060bc8713052a25da073c7d70e2d013601987d4800b1c9c38d8227009a06041b2897f0e5e0dec1be87290e5a018419287e5001a000c0bd87130dea211c26284c70fa611d4073800481d7048415340e7852a046a047c0610e51022e08d83a307520a7a024c1410e2900960b88370801b1c9c0fc8727004a1cbc006872d0dea023c389808b0092088c0ce87ef02f2207c39140258e4e009438d822301160892012c6f5004a08dc122872f0e4e24143954025811e1c4c04580cf004e088c012872f033a076c14a846702f2262439140258e561bd40758726801b16741118727004a1cbc1f8808f0e2605ec045800c804b039c38f808f0e2605ec01287150116033c001823b0446067423381df052a0a6438b8723061e032c17981330345077e111808f0e2605ec04580cf0fb6048437a40e78dea2644047871302f61c9c045800d07e21cbc073819d80be018438e816b87fa1ca2073c08f0e26022c0bd8721004a1c5407380cf0fb6119c090829505321c5c391830b11360afa006c841001a0cea012c16b03be1cbc047871300ba1c9c0458021004a000c11d8223033a02c406586f50e2e1cac09083690f7506760ef872f011e1c4c0b9805d0e4e0124045836506f6121439484c7107505ae04787130ca2000c092843703be1cbc38f8219033a0a542cc871b05321c8c01280210052006c013859702d5067638f82190b321c6c393808f0e2600840128003033a0d941b480b110e21bd42518716833b1c7c4c8819c843326440ef872f0b321c6c04787130e4e091c3918299033a07e61b4872a83bf088c39383750b321c6c1f8808f0e2605cc02e80490116120c24287d3098e08ca0cec08f0e2601740b980cf0116119a0b5c8d305f90016002805682a31fdc002c00503a104b64c7871a82230a640e8408f811e04b439782450e360444120871d04761c7c123872309021c8414a80e10e2a0b0c4c880e305aa07b438c8219040e15340ce4111811e) (ReplayFast.packedGroup 6 0x1144081813b07a200a41d6843503660b7418b8819097621ca0d9c1b305fa09c43f48316827700a405587c9027606cc138c41906c60d3c202424583d603fa0d7c619110218420b9c2f30c4d03fe15e828d0fbe09c414981af03e205cc0da833103b6015407f824504e60c42171c3810c4906be15e87df04b60a4c146801904e61ebc138825d040606bc17180ff04c210f421f832b026200141a4834508a202c4043819f129605920d7c2bd051a096c3ef801905260cb43d88815035e223a196c25d057a096c3d7828d04e2080c21e8439087e0a4c3ef83550636132c196818f07590d56228800486871034110433f803e10f421c843f0dfa0eb43ee83d10686242219dc34510510ce60bd8924866b1ec40d58316866305cc19081da865b1f7c3d782fc81cb039424a43258366101c228880300a90c8616e8316863f10344664005800a100a188c403080a01a402742fb90420a4a16ec09b01560692150c31f05420c6210cc85f05fa0b7418f41ab815e12220bdc28d051e010c0d5414b8432052c3da4143828605ea0c9c2fb0326153c2f841bd805e06f210bc063042d04c61c88130861303044c3400782e2001a17dc57b0a6e06642c442f9831223da11fc0a1047d0bce1ee843d0f6e0fa2178c2270e810ba624a88bd025e07fc05842e5827a0b941e1843f03150b9609e83c485bf0b8c0e381c105bd0b8e146829301fe074a16fc01503a60a3a16ec09b03490076138801c8083010410d42d9926a040a020c04104390b5617782f101610b2e13a82e711ae23b2163c24b0fd50aae06d8102855309bc42642a183061f1c0d241a3813a02b40d1421f825e087a01bc03706a9005e00b8166852306341d64259929a1cea00ec01d052108ee1308258811303240444011802208ea13bc01104ed08b6008822c837f00440df4131802204c2073c01101cd000e0088002842f004410b4299802225ca12cc0111019087e008825883eb004417441d3802224ea0e7c0111241073600887a0835f004443d417b802220fa0bcc0110f5502c600880b0805b0044016416d809e1d0a0a8c1d3058d05162078081043d038e07187fe82270fd422a410f83fa23f400740a981520b2c4ad40f786fa1f3a054c40b068e207c20240a7909e1dbc21d8347001a05141e140a5802205b4432802c812f22e421883f7116d0146220804f80221f82011c011038224841f1817a8043103422a4017928e05a200ac01101fe24fa008c0f703de03dc00b801109d207ac00a809701ee097417f80a700a2013c01182930f5e1d843c48707040604843c58779061e056c3c6815105ca1dda008c017002a06e414980a50046029c07b825d0f5e080c00884af061e01443ef850501521e6c01082990e121e5405f8790815303dc00a825d009e1d94398820b09ed00863858799017e1e72008c05109d2013c150802102f2004429140218042013c0e5402181ee02a43d3401789d203dc0f5801504ba1e140278051002a03dc00b8021020e1ccc18782ab02a2141204bc4e9002a043c15e8021002e040c04b410f802e0084080801509d213fc28a8097057624642824097814a025c0d2873280230c8400840f7802a03dc27f810f0576141429281130f0a14a41ef851509c6143c3de88cb09e1044e07b8015021e0aec282885b09fd043e02881f103721494085852881ef14942948015057a01440f881b9021503d6206840281e31f9c23587f6817f00d41174045875e0d3a00ac1f50a5213a428680a7014a025c02880bf0a2a03b407c80f701e213fc15c850501ea06a400a811f0dfe0a6438281ed10ae0bca00ac4df00a2013c02287550df607340f781af0a4a1d6c1968014817f02fc28684e901eb066428f40bf8a3e14541ed80a5012e06a428681f500a2013c0228021002e13a426f80f50efa1d543a386ff06d2041c05f82b90a0a043c3f782dd060903d60528097035214340fa804f0042005c07a875d0e9e041c15c850505320c1207ac0a5012e06a40fa8021002e0fbc089812d020e0ae428281cf05520da426f80a5012e06a407a81f5008a07bc292852d09c60e0c28787ef011e1e0c38042a98a0a13a4052809703521434053804f05be043c17d8758822703d40fa81ef03da1d24292878309c60aa207ac50d014a025c01080170346040c28f84f1032e13a428a80f50dee1d3c29287510e9a0cb41988112858707b442b42c185b225543d242a98a1e023e040808e854f06e442b41f589d2008400b81f5020e1dd20fac2a70e6603b4027805102f2143405380a50a2a147c0cc8757121e0f1c44a838b03ea141417d829903a10a9e052809703510a860278542853f0804169427983fa2144168843d04ea063c26e874284ef0194462425f889e0c7a012c3d3004908fe04f885905f108b637c827682f711040b6c399072e00b2086c10d02da1d7c0bd877083ef003c1bd8742836306c411681f6847b07f424f423b80ce22ca11cc05d0fa108ae02e87e2804b0d9c06180250709089611582250af104ee09d83cf109508de2d685af05ee16aa11ac3e3069a1022119c44708b508be1908112845708942b641bf837e07140164225844a15fc171856e811b02342ab80fb0a7903ce115888501ea03cc2de422b8ab214e407d853e844b0b6c16c8572844709a4486414b8296251210cc2db058d04461188110822b)))) (q (q (ReplayFast.packedGroup 6 0x1b6004808312a206fc036856b04d616320dfc609079213e42ff40838b16020c30041b3887610d41df82ca80a706fc47682750366113c43183ff05760b9c4b2893d00a506fe13a82bb05ce214c0d9844f10c60ffc13a88ed09f223520d9c2bb05ce0c640d8c1e5115d06be0d080b08357089c44b41a990a210f400741a78376209a0c9c8eb0a75063e013801b039105ee1c68913076505ce19e840682a3168c07d8566829b09d4422885105de02ac099c3e30266013c0df807b0125051e13a8844802708c4009413b80fa0d8a09cc13305a504c61a2802c81ef08f40f58092816703dc21d80b28237102c1a0835e815f02bc11e400387ca0f8c21e840b059a000c1ff836081ef0d1c49740b3868e02cc3b7813705ca03da08cc93103e9044e0a887b481ff253408d827d059d039640488a502c5033613281b90199029e1a3800f021e10ec05340df865e0e7a066c8450f862282065c38107b1030e1f1833a8153030c19b40a78152029a046c149011903260648216815f07f408782d10f960dec10f40ab881a07f400240a5890211a40d8409b8876100200ec01d0ac500560b9860680130294004809b0156071c0e0826d002a110c226813b05620ab41f18119047e073a055c1e1014b20c4004409b85720022015c39112d9002600480150056070c206809b014a17ac2fd877f0bb502962e6840d05ee17e42ec877f0bd1026e20685f70bae1dfc2f3402b801200542e688790b9a00ac05282f70b5a17e42ec85e90582042a004c0090c5a185431483df07d2026c15340a58bee18ac2eb89230b55002600a8009014a02ac161809b802a0294015844301da04e404d40ab8b46184c2e889230bdd02961378015038607f4450825705f1026e04d862b02de181a04dc09b1092032a04dc5f702de17b2041c06d042100ae2d4802b0bea175417086288057189c43b85f4804701fc016401d8ac2104c2b24017815e239a004c0170f5e2164004894f05be007445181eb002a037c221826f07c60e4c2208445055203b41a4802305ae02940418232804709bc42c82cf05d2057c0ad80cc803b005c13780150886117c00e81130599007640c824711cd005e0048015029a005c00e88a2802f007c014802b003a002400a83e3002e1004011840d0406026c055808701ca0e5c19540e5828e03fa041c1af08b6186a00bc01508be020c00a8017069a0f8c221893d03260644138401780120d241a6801f00520054072828904b20cfc4ac801681cb00a4015813101ca046c447414d910e0b7a09cc45f0fd903fe0d4816481fb026c04e8418803b0054004888705be007406fc3e30df9020e2068888803b110c004806905be0074194801507520dec20c809b015606a40c9401d803a002403482df06f61064055834d1001007621c800900d20b7c193802906f60eb44ca811a801300740e381c303720054004826f129e03f4081813901be0b3c16982d703e606ca004c1b9010600241f483df0ac1002600480fe81070bd40d3817b051e14c4139894d023602640418753034e0534112417b834e0a240bd818e803b0a4c17d803f003a06ac1a18249002a117c0fc82330426108c1c080cb0bd906be17b81ae81ff0bd40d380fe83571ebc00a81310fb2069c0c9c18f0ac215142a885651122158a072c13107a21ecc05780e4831f0bd42e681d0826302ac04c80e481ff064c3c040fd84de253c155885c81cb098c4ae40198406001200ac2bd002a0a3c13980ff03860adc00c81c703a6253c0e080e501fa06ac0988439087e063c14840fd857a03fc0e081c3038e005415b828f129e00640e9827301ca10f407e80ab015e04c608d833e81fb080c19d800508a20154483890904c2067c098814681cb10e421e843f01ca12ec0d58819035608d418888ab08a20a4410c40e581ca096c19040e5840600142288055120e09843d888110aea0eb2052c61d0c1218a41cd8614802b005407f82bd014a03f4173850301ca0774159413b89c208b207ec0ff0382071c00a80a501fa08dc17681c3089a0a2415e89250976110c49e804f096e04ec20585190a2614741cd8526846f005422680ff05120af40f082ac82770f8c18887ad0831029600a80ff05120af4226833880a30de4202402387c6102200ac0ff0032070409d8015038e039c0118051069a24ba028c13b004603fc00c82450382005415e80e507c61bf419e8345069207d40d08213019a08cc035835d046d008e07f813b00a2006407e8289038e07042218023074a0292028c0ff038e070c00c81c10276005407e824505120af42218051097606ac40c83e30806102422887c504e101460738055062e0644028843504e210042038241064909c619e834504e2188c309861b09de18ba138c233123a08de30485ff09de17f2119c60d0c02187c0b7862081cb039418b413b803203fc14481c10386071c073813b0206036c169849503e60b5c06d81b9036708dc11981b312b609c430e85930aca0e7430a41b3836618b4314861502de1822119c21312b608ca146c34b107109c617b858f0ac218441ce8618846718ac30d862f0466188a0d9c2f70365084e30386270c5605bc30941b38c0a084c2c74173865e184a09dc245057a03fc0e08019051205ec0e381030386110c09d88bb078e0e9416c87b905e605cc30184e50c3d04ee07383350542) (q (ReplayFast.packedGroup 6 0x110c46f8105029200ec32680a50c9e0db4038835106a60d64324863111a200e448a8161075e18d406780d90e6a08aa052c64b003218ec0258083044e1914012803d0c66110c082803b0c9a052432383690362207c318864302c206cc31b40718c8200f431980250106006431d82270c9603141288387040a1334267808b0ff212cc31c825303560bfc14a880a807705241b580a90c6e05843188359007601c201ec823004b192c32280a50c920d4c191845306be020c20d864f003218ec113804b03d6113c32081ed007a18e4077863301ae18dc012864d103e0c744bc85ec81df06b4025844301de25a42db40ef802603e407781f881af18e432586450c920d4c229835f010607ac06b82210c6208342d040a58242020c325841b0c9e0ff431e874b0c72081c0f5801903e218ec4058295014904863a586390106192c20d864f07fa18f406282ff094d02460b08104810707ac36e863f00321afc4b38013012211b423b846f08d6011c0f586d5024219bc091811f0d3a1a04041814f018e068c36b823100160e9c36f414f83d61a3c337865d029e05ba041c1eb085e229404183a70dae0da40c386de824307ac22181050292048432e816f903a1b62090c443020a07ac48a816101b21a740908680812307ac0a086d8809b00640f5864b0d8e1b7435b8967009a257a00cc01903ce1ba200cc1e703c207ac1088967003206d436a86af017a1b3a00cc6af102611d424b846b097a00cc0f586d503ae076421784530112001400c809108361bb41fe86e7108e1b92048c6130122189a00cc42f08a6110c1028019006e05bc12581c282df110c10785f481231d04048816f070d085e0dd8626842707ac07e865d0cae081c32d421183ce1902107c1bb0b6900f61058645007a18e20eac22703aa1fda105c03500661aca104c00708d5064e2278453088604140c942038242004a0f5c1ef03d61abc3208033039f1b94374822f0dc506de22185af12c617220c9c0f30315047616d81ce81ab111c1ef889f11b60c54170829d060a23e406a8417082a04740c9405b9122016a05bc0b7041a093a0b8c27b053d057e2f281bb0b65030646d852b06ee0b841338303060a216c14d80c102e206da02dc05b02bd06ce02d81b283f3016c199400780b6001a005c05b001502a602d80a883cb016c3e641db80b611820dbc05b0a0d064e02d8478830f016c43f417380b613420b3c531002505160ed81b5036e229a096c4130111046601782f081fb03f4105820d0d9903f635582090d59025e227831d1015022e096828b1035020e07081870db6022a00ec26903c9004e2af856500b6158c004853f0106139c044801d05ee0f7c223818107e61cf44b18013083d020e04480830aaa157c0b785588107025c2a585630aca002429f82db01fa020c0fc40fd8012046429f4097812e158a066c10b0111025e066840b012e156c004855901fa059c29d808109da051412488f11221059e43b82d705a20b34092843d02e60ee207ec00903e607f429d824b0326083a066c5590a72002429f855f11e614ec46180cd1181025e04b85648167230c21488c8814f03b40b34097801214fc2af8563012e14e40e3853b0166152c053855511d2156204bc2ff08be02cc2a58137001214fc07e8097032622c449941f9858e14ea059c0090a7e02cc08cc14b0a7102ce16d800900da14fa030c1f700bb10340fe811880b7148402d851b00ba01841db853280b7016c279852103f202cc28888430a5d07e60048501116a142202dc05b0012140202dc05b0a2d01f6205835f06c601f409841f58ce619bc20d867681c72534071406780ce01a405080a312e104c6034813083cb03cc141418b8ce211520c2c1850315074e0fa82ce81c70b4c07182d082b700242e3410381b620d40ad810283470a8c25c4143828605740d141d180120afa0e7c3030ffa09240dc82c5043505fe1e4845c82bf0b8447c8305049a073a0a1c17f028504264a9815e817302e443740dd81ba04220d8c03b036103c601980f10355073e13388db0a56216c14d837702e2141a0e4c2d5028d071e0dd8306828705740a141c3924e189a0e0c59b0b5e0b6c2cf415f83ea0b32080c03f01b6057c08041678102059c0a240bd817a219c01984aa80f701ec10e41bf8e1e1c420d9c48d061212b20d8c36906b201c20d2c3b10255040e082810300861eba0c5c37d01610426144810880e302e423d8070817f1e443ca8709017e1e4a0b3c16703e6238207ec13703fa03f2089c8c70b8d03f613c88b6811300242e2861112361582036c06d0609020e47187a310c101b60c8811280ab238c0b140538896111c2ed40498ae203ec2e840398776234201bc03705ce0aec0d88316806f0aec02488af11da05740a482e705fe00dc3ce873903c207943c780390f2d00de13a82bb05ce0124429886303fe23b40d0827702ba056c0a4805300aa0fec49e86e70cbe1b9401b867080ab0e9c1bf404985ce0aec024831711da05fc02a80fd0349015615d82e7009201540298401055e0e9c0d9404980a60aec4b088ed05ce01b402480830f7223540f288e4810702241ab86050c0e1cf4304404984ea254c15d88ed05ce062c024828d047501b6476847d078e092402982bb04ea218c0f9896105ce0c6c228844f03661004208835f011201b42d6805f0841) (ReplayFast.packedGroup 6 0x2e400640ef8b8215ac0cb88050b910396092800c81c70ebc1e8400d8782003206fc3c50019035e1a3800c81ab0d2c00640d3827a0032068c34d0019033e1e6800c818f0f3c00640c5827e0032060c137001902f61cb800c81770e6400640b98722003205bc243028902d643180e2816320940a640af861e21aa054c0650265029e48180ae812302442e340a58e7a0222048c5c900a2081427e8089088e0f7c209818107e60bdc39e841f046205f404881e4812f0f1c1e4806e8057102c015800d079205ea015c08900561cf2048c2d705b6236c2d981470b61023648085c0811704742bb408384d2099c2e5407184fa04e201cc2d704ea0b4c18181250afa1da40ab4031826a0032007c03103ee003c4a4800f03fa00e2037c16b0019018e1e1800c80b30efc006405180a2004a02bc133001d014630780091236170a026c70d0c29012e00485c8808f246c2e440218ffa1ed40dc80a6800300040104043800224f201ec001061900ee00081de807300041de4035800224d2019c00108a900c60008440805f1034412814703fa07240bc805080330b6c036400d801a17fc30b80190c2e009e1f3808880330cbc305400d8c2e00643de800c804b00043f64019801216fc2c38009011a22fc305401181aa0302006c0090b7e109c2d2400b865e109406f400787ca009c100827b02e200342ae4001808600e401280830032000400381ed0022002c351401183d6259c018805708d6011c221841b00161a6434b822701e20a5404b80f301ca004408f80128017048c0094007808607b40008043007207ac01289670106006422180070d3200d4354866b00ae0414236814908ee203c32c891501b2080c33e4007801607ac4b380470886089c017810503ea199c334881301e211ac14a8007012e207c33a402f844e002c20d81eb12ce10b4219844f08a6110c01786970d7619a4019831d012e1ac415a830101b22454083813b093617b2019c697008e039440f867b0d72082402c402f8292089c02381eb0886204c07881bd08d611c4239829508ca12cc0e8809705fe03941278207002202ec35386550d360ff440f86a10d4a0dc433381010219004633c8689000e207c343400b83d6110c36386a30ce61adc082803301e2052414a81d1012e0bfc072819b0d09000602180250106006422180010d8e00443398105001605240b086b7037a198a008c083003200043638227008607ac0128967088600c402b846b08e607b424784b30d6e013407882950896074407982ff0616052405b86ef0cc60a5c0ae869301a605d40ed812b07c20e3c215400b83d6259c2218105011605240b08205005e198a000c0830072106c02181eb004a259c023801903da082c02b846b0fce000436586bb044e03c414a81d106161bc400589930de60e9c344400183d6259c02b846d08ee11ac247844300021aa4008803b0cd6203c0a4810480231aa409380110292203c32c80c702ba1a34069803d017a1af201ec24107fa061436286c902ee0692008c44301e500060f5896700ae11cc259846b008e110c113803d0096000432b866901e6031c03187e7091e05240ae868b01a60044355824107fa061435a86b902ee0dc2008c48102520a542a986b08003089c3f381eb12ce011c078895f052a112c0e8896b05fe0c2c1278205040e00040d0819f00221b4400589930da60e9c33f401184820044058836502e601bc22c81b70c5101be00581750cca057434a400188a6110c07980010cda045c1fe835e8097089c02b8473096611b423b804b01e202dc14a82ff03a1012e221866900960524079404b80d601bc05c804b042500f602b846d08ee11ac3f381eb088604140a4803d037a01bc07e80b900970ff435a403d888604140b08657035a03c414a81d1061600f2021c03903d600944b380830032110c0f886e9017e106c11386ed009601c4235846d090e11dc04880430dd6064c0a480a510da05840c7865f040a134a052c44f08a6062c1d380a480870dac02140a5817e10b421986830562034408f88370dc2060c26e409180e211ac00c8083004a00e4374841b0dda02fc11380470d3e001c375881f0dc20e9c43a868280e3009437481410dc5012e0f5844f08a60bfc18c825f103e1bac1b5804308d612b405a8057049e197c01882050fd2062a021c047089e114c11c86910206062c01881ce807300e402181eb04be012c34f40438072110c2e381eb004a259c04180190086089c03882ff0576094c2ec84b108de204c02b8031050901c60418019004a00e4021880b052a03c4038804b809617e2038c1ed0d2d012e00981990c45010e0f589670d8e1a64021803500ae11ac239848709661234360880b052a0a8c08a867c80871a640f5844f05fe0c7401a805708e611d4259849709860e24365881f0d9100d601a86c2807b110c082881502c2194c08886608077110c32c80910cd500e60c881eb004a259c0418019007200ec10580570e8211cc11484b3060a095201dc443040a00f43138927007500f622185c7042e1aa201cc1ed007100be0178807016900ee22185c70c4e00ec01e88ef03a900f6018888a8077042c313403983d60094041801903e202fc22784530072208c0c540398886010c0838105031e058410281190cbd009601e8633004a191404180190c76089c025864b018a))) (q (ReplayFast.packedGroup 6 0x1400d4019800200c2005c00b0002005c00c804304fe009446c815f0b3500962c98577058e159a00cc0170002001420680190116164a00cc0170166002e00580170002161400285a3038e0142005c01704fe17840058614802f00cc004800100de0f1c05285c8801717bc0008585029616f2000c019005e00042fd86150c12005c2d7824b11320644012821500d605a4076800b00a100960008615002e16bc02f804a802f00142f58009007e1722000c009005a005c01280010b3616540e0806c8003117c000402d802e00942f785dd001200fc2da4017840a010c00b80330bba017c3fe401780060064016802f04960c0c16d89430bbe005c3a28012805b006400182c7005900be00c802f001200d401c85b50b920b1c2ca4039805e00e401fc223002500e601a802f003218542f782c70b4500d6004802f00420242017c019005e000c2cd80030bba00d42f5402f800617ac00c80510112104c08581b909d6023a00cc62f02b617e400180190bd100b600485b2805317bc2be88d900861772011c0370009006e3fe8015050d005e1978050801f044c1424007919e0016003823d012607a4003823d03fa005c47d8093000a02ac0ee8832800b001c049801704ea214407081c50009001e00b81fd028e1034008806b000e003c3e0801b00fe01cc02082490071006e00b800f000e09d4428800501c2050c0b3400583fa23ec20680670009003e13a885103fa23ec206806701b600fc002c04f0009001e00b827510a207f447d840d00ce0044003801b005203140078085013a00b2007c40d00ce005c003827510a203a40a382a300f200bc42a400783fa004400780070186008a007c01104ea07f40a382a5081a003c027807303de010200bc01700a6022200bc051002e22840dc80cc802f0184022801705ae00440fe80090192024421e80f50822016c22c804c80c3011400881fd012608f40578869031206340f480dd02cd011600880f7003f07f4166827b04fa1f2c087837b05a21034033806100c6034c00f807f0261007e042801f0089018e0fe82cd04fa1f2c087837b05a2103425487a701ae0102030c1fd059a09f4168810f013201cc25480d10399016e02d85908087000c018c04304fe03cc02182870062017c021405b8b2615c402d857c80bf06ec028405d8bfa03ec2c0405781de1852018c04302a200c2021c009008615ac2e08047832a004a021c56b0b92170402180b907ae0f1c00980f301ca054a021c8050b8100f6140805080770974041402b8b92171c2e0802b0b7900562bb80fb0bc1000e004801100a202241ef80030076249c00a83ea807700ec044800300a200944b185b50b72092c046403b800600240098011006e00ec01e80430b8216f41d080ed1212049406087bf07921722021c0370012004c021803d804a011c028403b8012004c01b8051004a00f40c88089125600ec0d385c10b7224742e3403b80a225a407c803a807b006c0048013006e0094028803d008f25a401d80f9125100f601e804380a20fb4012403d801216f448b879f018100ee0128051111625a2001c40b000500d647f8088806700242da4031917e168a016c04512e1009600880330b5e00b42d180250062169a019c011005a102c2d080510736168a016c011005a01442d1840b0b420cbc02f80c10172037c19e835a804b117c008802500be00442d785ad03020222001c0350006117c01940358066117c01a80370076174c3068919002500ee004803b0c2a011c009403b824a00b4053802d079200dc01d85d1089204b422b403b876a00b201ac009005a17242de85c10066117c018c3b5000500b6060802c80070044001809d0062046c27a4031806600c405688ed06260b3c07f843f087210f42608400806302b404e88ed00220d041bc84f506260b3c07f888e800723b40088031005a019c02b816501d6000c01a809900ee01141f1803b059e0b4c01e83fd0086022405b8013039602fc0df83f10a161daa01dc01100ce00c402b816501d600d4016809901c6058c47687d9111d00d60b8808703a609f403e40038022019c018805701d60594016803501c6026417580870006067201ac03100ce015c0b180eb02e2039c075816300ce00d406c8893033900d6027819c805b00b40348095013e0284051829900c500b60198031005a035403180df06fa026a018c1ff05a60b4421e896e805b00ec0b8805d02c603ac0e6802d05a600c405d80df07fe0e9401a405d88be015e0cf81ae807702f406880de8023004406081fd03520004168806901aa017422f401180e200ec00881fd10a20b4421e82d70e86188c208817e802301c4028803b081a07f4428806705a204b421e826f04ea0b5c030809102fe004201dc065025e015c12e803b081a07f4054823d126201ec0fb806103c6038c0848317016a223a02bc08100ae01440588010814f0f243df861280af04940328071076e0cf402b400d8172031c006408180120242038c03b0c12189429a862f01e207f4038840d083a2404208824900f605b201dc1fd081a020401284ed08be00ec05340c7818e033c14c40f185c618ba031c0c100c5004631285f30022174a041c28712ea020c14140ef8b9203ec2c9406f8ad617040cb80ef01e21724402806e80b302e402c40f18ad61704048859502aa16e2077c12501de) (q (ReplayFast.packedGroup 3 0x1c2f08003118215da005c00704fe057a003c00304fe0072001c0030022002c2f085eb0bc60014028800d0bbe001c1ea83c7001e0f2419e8058801f0cbc26a400d8006004400585e10002097404781b91216004a005c00300421cfc001800104ba001420687f103f601d40f982c9024a01540c880130446185430685fd01960032003c5e30702177a001c03d000601440dd859b007e168a002c0050086008c2ec8003000e06e4004800f0b8d001630985e9001200fc2e340018016056c00c80010016231c3da80050bd1002e005801b002e0004014401b802e09fc000800b0ed21ed400285dc8017000400b800b0032) (ReplayFast.packedGroup 2 0x9000201440158969004d00060058007000a166c00085e3000615dc00a800d03720c7c035804702b10016000803700060014306858b1196174a002c0030002010c01b827f000a003c02b8049025a112422b8459012e0b5c02e801f0702220c11e400f8002010c01b803a80170814021800b001b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14008 : (runProg 6 (evenMask 217) (s14008,get4 s14008 0) p14008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h84 h94 h100 h107 h108 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u100 Z2270 100) 107) 108)
  have u112 := (R u108 (R u107 (R u100 Z2273 100) 107) 108)
  have u124 := (R u108 (R u107 (R u100 Z2276 100) 107) 108)
  have u76 := (R u108 (R u107 (R u100 Z2277 100) 107) 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have good : Claims4 f s14008 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u117 Z1067 117),(R (R u117 Z2766 117) u125 125),(R (R (R Z5736 u60 60) u112 112) u124 124)⟩,⟨Z293,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z3385,Z6190⟩,⟨(R Z487 u76 76),Z1614,(R (R Z4307 u60 60) u124 124),(R Z6782 u68 68)⟩,⟨(R u71 Z736 71),Z2044,(R (R Z5010 u60 60) u124 124),(R Z7444 u28 28)⟩⟩,⟨⟨(R u65 Z25 65),(R Z1128 u94 94),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R (R Z5845 u60 60) u112 112) u115 115) u124 124)⟩,⟨(R u71 Z325 71),Z1372,Z3503,Z6326⟩,⟨Z551,(R u1 Z1663 1),(R (R (R Z4667 u60 60) u112 112) u124 124),(R Z6891 u28 28)⟩,⟨Z798,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R Z5266 u60 60) u124 124),(R (R Z7745 u28 28) u98 98)⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1171 71),(R (R u121 Z2964 121) u125 125),(R (R Z5990 u28 28) u68 68)⟩,⟨(R u7 Z342 7),Z1447,Z3645,Z6414⟩,⟨Z646,(R u117 Z1900 117),(R Z4799 u76 76),Z7056⟩,⟨(R u84 Z892 84),(R (R Z2344 u110 110) u125 125),(R (R (R Z5401 u60 60) u112 112) u124 124),(R u84 Z892 84)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u84 Z1225 84),Z3317,Z6066⟩,⟨(R u65 Z424 65),Z1560,(R Z3976 u76 76),(R Z6534 u28 28)⟩,⟨Z689,(R (R Z1975 u98 98) u110 110),(R (R (R (R Z4896 u60 60) u76 76) u115 115) u124 124),(R Z7205 u28 28)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u57 Z2521 57),(R (R (R Z5549 u60 60) u106 106) u124 124),(R u116 (R u84 Z1000 84) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),Z1079,(R (R u117 Z2771 117) u125 125),(R (R (R Z5752 u60 60) u124 124) u127 127)⟩,⟨Z297,Z1322,Z3425,Z6230⟩,⟨(R Z491 u106 106),Z1637,(R (R Z4415 u60 60) u124 124),(R (R Z6808 u28 28) u68 68)⟩,⟨(R u71 Z745 71),(R Z2055 u36 36),(R (R Z5036 u112 112) u114 114),(R Z7491 u28 28)⟩⟩,⟨⟨(R u65 Z32 65),(R u7 Z1137 7),(R u57 Z2947 57),(R (R (R (R Z5862 u60 60) u114 114) u124 124) u127 127)⟩,⟨(R u71 Z329 71),Z1386,Z3519,Z6350⟩,⟨Z620,(R u65 Z1704 65),(R (R (R Z4702 u60 60) u115 115) u124 124),Z6895⟩,⟨(R (R Z809 u76 76) u112 112),(R u108 (R u107 Z2225 107) 108),(R (R (R Z5301 u60 60) u114 114) u124 124),(R (R Z809 u76 76) u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1182,(R u57 Z3031 57),(R Z6006 u68 68)⟩,⟨(R u71 Z363 71),(R (R (R Z1472 u30 30) u61 61) u157 157),Z3670,Z6438⟩,⟨Z652,(R u117 Z1909 117),(R Z4813 u76 76),Z7071⟩,⟨(R Z915 u114 114),Z2404,(R (R (R Z5417 u60 60) u124 124) u127 127),(R Z915 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u57 Z1242 57),Z3326,Z6114⟩,⟨(R u65 Z431 65),Z1581,(R (R (R Z4042 u60 60) u76 76) u124 124),(R (R Z6550 u28 28) u104 104)⟩,⟨(R (R Z704 u94 94) u110 110),(R u7 Z1984 7),Z4944,(R (R Z7249 u28 28) u98 98)⟩,⟨(R u84 Z1007 84),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R Z5584 u60 60) u120 120) u124 124),(R u84 Z1007 84)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R (R Z1100 u30 30) u54 54) u150 150),Z2825,(R (R (R (R Z5781 u60 60) u106 106) u115 115) u124 124)⟩,⟨(R u7 Z316 7),(R Z1339 u94 94),Z3443,(R Z6254 u28 28)⟩,⟨Z514,Z1641,(R (R Z4547 u60 60) u124 124),(R (R Z6847 u28 28) u68 68)⟩,⟨Z758,(R u121 (R u107 Z2121 107) 121),(R (R (R Z5054 u60 60) u120 120) u124 124),(R (R Z7589 u28 28) u98 98)⟩⟩,⟨⟨(R u1 Z37 1),(R u7 Z1146 7),(R u121 Z2952 121),(R Z5954 u68 68)⟩,⟨(R u71 Z333 71),Z1391,Z3547,Z6366⟩,⟨Z629,Z1732,(R (R (R Z4724 u60 60) u120 120) u124 124),(R Z6907 u28 28)⟩,⟨(R u1 Z823 1),Z2310,(R (R Z5325 u60 60) u124 124),(R u1 Z823 1)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1205 u20 20),(R u126 Z3201 126),Z6030⟩,⟨(R u1 Z389 1),(R (R Z1497 u94 94) u125 125),Z3696,Z6458⟩,⟨Z663,Z1924,(R (R (R Z4836 u60 60) u76 76) u124 124),(R Z7077 u104 104)⟩,⟨(R Z938 u20 20),(R (R Z2451 u112 112) u127 127),(R (R (R Z5471 u60 60) u106 106) u124 124),(R Z938 u20 20)⟩⟩,⟨⟨Z269,(R u121 Z1270 121),Z3355,(R Z6130 u28 28)⟩,⟨Z444,Z1591,(R (R Z4114 u60 60) u124 124),Z6598⟩,⟨(R u7 Z714 7),(R u7 Z1992 7),(R (R Z4964 u60 60) u124 124),Z7304⟩,⟨(R u84 (R Z1017 u68 68) 84),Z2632,(R (R Z5632 u112 112) u114 114),(R u84 (R Z1017 u68 68) 84)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z1123 u94 94),(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z5830 u60 60) u115 115) u124 124)⟩,⟨(R u71 Z320 71),Z1358,Z3491,Z6298⟩,⟨(R u107 Z535 107),(R Z1654 u94 94),(R (R (R Z4584 u60 60) u106 106) u124 124),Z6887⟩,⟨Z777,(R u121 Z2128 121),(R Z5221 u127 127),(R (R Z7733 u28 28) u98 98)⟩⟩,⟨⟨(R u1 Z41 1),(R u71 Z1163 71),(R u121 Z2957 121),(R Z5974 u68 68)⟩,⟨(R u7 Z338 7),(R u84 Z1422 84),Z3613,Z6390⟩,⟨Z637,(R (R Z1790 u36 36) u43 43),(R (R (R Z4749 u60 60) u76 76) u124 124),(R (R Z6996 u28 28) u104 104)⟩,⟨Z864,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z5371 u60 60) u124 124),Z864⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z1210,(R (R (R Z3233 u61 61) u64 64) u191 191),Z6050⟩,⟨(R u65 Z415 65),Z1554,Z3854,(R Z6502 u98 98)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z1937,(R (R (R (R Z4866 u60 60) u76 76) u106 106) u124 124),Z7193⟩,⟨(R u84 Z948 84),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z5506 u60 60) u120 120) u124 124),(R u84 Z948 84)⟩⟩,⟨⟨Z289,(R u121 Z1277 121),Z3375,Z6174⟩,⟨Z456,(R Z1603 u127 127),(R (R Z4248 u60 60) u124 124),(R (R Z6738 u28 28) u68 68)⟩,⟨(R u7 Z722 7),(R u71 Z2018 71),(R Z4978 u127 127),(R Z7401 u28 28)⟩,⟨(R Z1049 u53 53),(R u117 Z2757 117),(R (R (R Z5650 u60 60) u120 120) u124 124),(R Z1049 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1070,(R (R u117 Z2767 117) u125 125),(R (R (R Z5741 u60 60) u114 114) u124 124)⟩,⟨Z294,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z3388,(R Z6194 u28 28)⟩,⟨(R (R Z488 u76 76) u106 106),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z4308 u60 60) u124 124),(R (R Z6783 u28 28) u68 68)⟩,⟨(R u71 Z739 71),Z2050,(R Z5013 u106 106),(R (R Z7445 u28 28) u98 98)⟩⟩,⟨⟨(R u65 Z26 65),Z1129,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z5850 u60 60) u112 112) u120 120) u124 124)⟩,⟨(R u71 Z326 71),Z1373,Z3505,(R Z6330 u104 104)⟩,⟨Z557,(R u1 Z1666 1),(R (R (R Z4668 u60 60) u112 112) u124 124),Z6892⟩,⟨(R Z805 u76 76),(R u108 (R u107 Z2219 107) 108),(R (R (R Z5275 u60 60) u106 106) u124 124),(R Z7756 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1172 71),(R u126 (R u121 Z2998 121) 126),(R Z5994 u68 68)⟩,⟨(R u7 Z343 7),Z1461,Z3647,(R Z6418 u98 98)⟩,⟨Z647,Z1902,(R Z4800 u76 76),Z7057⟩,⟨(R u84 Z901 84),(R (R Z2345 u110 110) u125 125),(R (R (R Z5406 u60 60) u114 114) u124 124),(R u84 Z901 84)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z1232 u120 120),Z3318,(R Z6082 u104 104)⟩,⟨(R u65 Z427 65),Z1566,(R Z3988 u76 76),(R (R Z6538 u28 28) u98 98)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R (R Z4901 u60 60) u76 76) u120 120) u124 124),(R Z7217 u28 28)⟩,⟨(R u84 Z1001 84),(R u121 (R u117 Z2550 117) 121),(R (R (R Z5570 u60 60) u112 112) u124 124),(R u84 Z1001 84)⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),Z1082,(R u126 (R u117 Z2806 117) 126),(R (R (R Z5766 u60 60) u106 106) u124 124)⟩,⟨(R u7 Z305 7),Z1328,Z3427,Z6238⟩,⟨(R (R Z492 u76 76) u106 106),Z1638,(R (R Z4416 u60 60) u124 124),(R (R Z6839 u28 28) u68 68)⟩,⟨(R u71 Z746 71),Z2083,(R (R (R Z5040 u60 60) u112 112) u124 124),(R Z7502 u28 28)⟩⟩,⟨⟨(R u65 Z33 65),(R u7 Z1139 7),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R Z5866 u60 60) u115 115) u120 120) u124 124)⟩,⟨(R u71 Z330 71),Z1388,Z3521,Z6354⟩,⟨Z621,(R (R Z1706 u98 98) u99 99),(R (R (R Z4704 u60 60) u115 115) u124 124),(R Z6896 u104 104)⟩,⟨(R (R Z810 u76 76) u112 112),(R u107 Z2234 107),(R (R (R Z5305 u60 60) u115 115) u124 124),(R (R Z810 u76 76) u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1197,(R u57 Z3033 57),(R (R Z6010 u68 68) u104 104)⟩,⟨(R u71 Z368 71),Z1487,Z3689,Z6446⟩,⟨Z653,(R u117 Z1911 117),(R (R (R Z4824 u60 60) u76 76) u124 124),(R Z7072 u28 28)⟩,⟨Z917,(R Z2423 u43 43),(R (R Z5429 u60 60) u124 124),Z917⟩⟩,⟨⟨Z247,(R u57 Z1248 57),Z3351,Z6118⟩,⟨Z436,Z1582,(R (R (R Z4044 u60 60) u76 76) u124 124),(R Z6558 u28 28)⟩,⟨(R u7 Z707 7),(R u7 Z1986 7),(R (R Z4950 u60 60) u124 124),(R (R Z7250 u28 28) u99 99)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z5586 u60 60) u124 124) u127 127),(R u116 (R u84 Z1009 84) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R (R Z1101 u30 30) u54 54) u150 150),Z2830,(R (R (R (R Z5786 u60 60) u106 106) u120 120) u124 124)⟩,⟨(R u7 Z317 7),(R Z1340 u94 94),Z3449,(R Z6274 u104 104)⟩,⟨(R Z515 u43 43),Z1642,(R (R Z4548 u60 60) u124 124),Z6884⟩,⟨Z770,(R u121 (R u107 Z2123 107) 121),(R (R (R Z5056 u60 60) u124 124) u127 127),(R (R Z7590 u28 28) u99 99)⟩⟩,⟨⟨(R u1 Z38 1),(R u7 Z1148 7),(R u121 Z2953 121),(R Z5958 u68 68)⟩,⟨Z334,Z1392,Z3550,(R Z6370 u98 98)⟩,⟨Z631,(R Z1734 u36 36),(R (R (R Z4731 u60 60) u124 124) u127 127),Z6918⟩,⟨(R u65 Z843 65),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z5338 u60 60) u124 124),(R u65 Z843 65)⟩⟩,⟨⟨(R Z162 u20 20),(R Z1207 u20 20),(R u126 Z3204 126),Z6034⟩,⟨(R u1 Z392 1),(R (R Z1498 u94 94) u125 125),Z3756,Z6482⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z1925,(R (R Z4837 u76 76) u127 127),(R Z7128 u28 28)⟩,⟨(R Z940 u20 20),Z2463,(R (R (R Z5492 u60 60) u112 112) u124 124),(R Z940 u20 20)⟩⟩,⟨⟨Z285,(R u121 Z1271 121),Z3357,(R Z6150 u104 104)⟩,⟨Z452,Z1600,(R (R Z4115 u60 60) u124 124),Z6706⟩,⟨(R u7 Z716 7),(R u7 Z1995 7),(R Z4965 u127 127),Z7308⟩,⟨Z1023,(R (R Z2635 u52 52) u179 179),(R (R (R Z5636 u60 60) u112 112) u124 124),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1124 u94 94),Z2888,(R (R (R Z5835 u60 60) u120 120) u124 124)⟩,⟨(R u71 Z321 71),(R (R Z1363 u28 28) u155 155),Z3498,Z6302⟩,⟨(R Z540 u76 76),(R Z1655 u94 94),(R (R Z4643 u60 60) u124 124),Z6888⟩,⟨Z779,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R Z5233 u60 60) u124 124),(R (R Z7734 u28 28) u99 99)⟩⟩,⟨⟨(R u1 Z42 1),(R u71 Z1165 71),(R u121 Z2961 121),(R Z5978 u68 68)⟩,⟨(R u7 Z339 7),(R u84 Z1425 84),Z3632,Z6398⟩,⟨Z638,(R Z1791 u43 43),(R (R (R Z4782 u60 60) u76 76) u124 124),(R Z6998 u28 28)⟩,⟨Z882,Z2336,(R Z5374 u106 106),Z882⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u84 Z1213 84),(R (R (R Z3234 u61 61) u64 64) u191 191),Z6054⟩,⟨(R u65 Z418 65),Z1557,Z3866,(R Z6506 u99 99)⟩,⟨Z679,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z4881 u60 60) u76 76) u124 124),(R Z7194 u98 98)⟩,⟨(R Z969 u115 115),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R Z5508 u60 60) u124 124) u127 127),(R Z969 u115 115)⟩⟩,⟨⟨Z290,(R u121 Z1279 121),Z3380,Z6178⟩,⟨Z459,(R Z1604 u127 127),(R Z4276 u106 106),(R Z6749 u68 68)⟩,⟨(R u7 Z723 7),(R u71 Z2019 71),(R Z4985 u114 114),(R Z7413 u28 28)⟩,⟨(R u117 Z1053 117),(R u117 Z2758 117),(R (R (R Z5652 u60 60) u124 124) u127 127),(R u117 Z1053 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1076,(R (R u117 Z2769 117) u125 125),(R (R (R Z5745 u60 60) u115 115) u124 124)⟩,⟨Z295,(R (R (R Z1312 u28 28) u58 58) u154 154),Z3390,(R Z6214 u104 104)⟩,⟨(R (R Z489 u76 76) u106 106),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z4362 u60 60) u124 124),(R Z6784 u68 68)⟩,⟨(R u71 Z740 71),(R Z2052 u36 36),(R (R (R Z5019 u60 60) u106 106) u124 124),(R (R Z7446 u28 28) u99 99)⟩⟩,⟨⟨(R u65 Z28 65),(R u7 Z1132 7),(R u57 Z2945 57),(R (R (R (R Z5852 u60 60) u112 112) u124 124) u127 127)⟩,⟨(R u71 Z327 71),Z1374,Z3506,Z6338⟩,⟨Z599,(R u1 Z1672 1),(R (R (R Z4686 u60 60) u114 114) u124 124),(R Z6893 u98 98)⟩,⟨(R (R Z806 u76 76) u112 112),(R u108 (R u107 Z2221 107) 108),(R (R Z5290 u60 60) u124 124),(R (R Z806 u76 76) u112 112)⟩⟩,⟨⟨Z88,(R u71 Z1174 71),Z3018,(R (R Z5998 u68 68) u98 98)⟩,⟨(R u7 Z344 7),(R (R (R Z1469 u30 30) u61 61) u157 157),Z3649,Z6426⟩,⟨Z649,(R u117 Z1903 117),(R (R (R Z4811 u60 60) u76 76) u124 124),(R Z7058 u28 28)⟩,⟨(R u84 Z902 84),(R (R Z2346 u110 110) u125 125),(R (R (R Z5410 u60 60) u115 115) u124 124),(R u84 Z902 84)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1235,Z3319,Z6090⟩,⟨(R u65 Z428 65),Z1574,(R (R Z4012 u76 76) u106 106),(R (R Z6542 u28 28) u99 99)⟩,⟨(R (R Z702 u94 94) u110 110),Z1977,(R (R (R (R Z4903 u60 60) u76 76) u124 124) u127 127),(R Z7228 u28 28)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u121 (R u117 Z2551 117) 121),(R (R (R Z5575 u60 60) u114 114) u124 124),(R u116 (R u84 Z1003 84) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),Z1088,(R u126 (R u117 Z2807 117) 126),(R (R (R (R Z5772 u60 60) u106 106) u112 112) u124 124)⟩,⟨(R u7 Z308 7),(R Z1336 u94 94),Z3428,Z6242⟩,⟨Z493,Z1639,(R (R Z4462 u60 60) u124 124),(R (R (R Z6840 u28 28) u68 68) u98 98)⟩,⟨(R u71 Z748 71),(R u57 Z2089 57),(R (R (R Z5045 u60 60) u114 114) u124 124),(R Z7522 u28 28)⟩⟩,⟨⟨(R u65 Z34 65),(R u7 Z1141 7),(R u121 Z2949 121),(R (R (R (R Z5868 u60 60) u115 115) u124 124) u127 127)⟩,⟨(R u71 Z331 71),Z1389,Z3545,Z6358⟩,⟨Z625,Z1720,(R (R (R Z4722 u60 60) u120 120) u124 124),Z6898⟩,⟨(R u1 Z814 1),(R u107 (R Z2241 u99 99) 107),(R (R (R Z5310 u60 60) u120 120) u124 124),(R u1 Z814 1)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1202,(R u121 (R u107 Z3060 107) 121),(R Z6018 u68 68)⟩,⟨(R (R Z386 u68 68) u104 104),(R (R Z1495 u94 94) u125 125),Z3691,Z6450⟩,⟨Z654,(R u117 Z1914 117),(R (R Z4825 u76 76) u127 127),(R Z7074 u98 98)⟩,⟨Z932,(R u107 Z2438 107),(R (R Z5441 u60 60) u124 124),Z932⟩⟩,⟨⟨Z267,(R u121 Z1265 121),Z3352,Z6122⟩,⟨Z440,Z1584,Z4060,(R Z6566 u28 28)⟩,⟨(R u7 Z710 7),(R u7 Z1987 7),Z4952,(R Z7256 u28 28)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z5606 u60 60) u124 124),(R u116 (R u84 Z1011 84) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R (R (R Z1102 u30 30) u54 54) u150 150),Z2842,(R (R (R (R Z5788 u60 60) u106 106) u124 124) u127 127)⟩,⟨(R u71 Z318 71),Z1341,Z3471,Z6282⟩,⟨(R Z518 u43 43),Z1649,(R (R (R Z4582 u60 60) u106 106) u124 124),Z6885⟩,⟨Z771,(R u121 (R u107 Z2125 107) 121),(R (R Z5206 u60 60) u124 124),(R (R Z7592 u28 28) u104 104)⟩⟩,⟨⟨(R u1 Z39 1),(R u71 Z1158 71),(R u121 Z2955 121),(R Z5966 u68 68)⟩,⟨(R u7 Z335 7),Z1393,Z3551,Z6378⟩,⟨Z632,(R (R Z1787 u36 36) u43 43),(R (R (R Z4732 u60 60) u124 124) u127 127),(R Z6922 u28 28)⟩,⟨(R u65 Z849 65),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z5350 u60 60) u124 124),(R u65 Z849 65)⟩⟩,⟨⟨(R Z163 u36 36),(R Z1208 u20 20),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z6042⟩,⟨(R u1 Z396 1),(R Z1499 u125 125),Z3757,(R Z6494 u28 28)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z1928,(R (R (R Z4857 u60 60) u76 76) u124 124),Z7189⟩,⟨(R Z942 u20 20),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R Z5497 u60 60) u114 114) u124 124),(R Z942 u20 20)⟩⟩,⟨⟨Z287,(R u121 Z1274 121),Z3359,Z6158⟩,⟨Z453,(R Z1601 u127 127),(R (R Z4116 u60 60) u124 124),(R Z6713 u68 68)⟩,⟨(R u7 Z719 7),(R u7 Z1996 7),Z4966,Z7309⟩,⟨Z1044,(R u117 Z2749 117),(R (R (R Z5641 u60 60) u114 114) u124 124),Z1044⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1126 u94 94),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R Z5837 u60 60) u124 124) u127 127)⟩,⟨(R u71 Z322 71),(R (R Z1364 u28 28) u155 155),Z3500,Z6306⟩,⟨Z547,(R Z1656 u94 94),(R (R Z4644 u60 60) u124 124),Z6889⟩,⟨Z783,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z5234 u127 127),(R (R Z7736 u28 28) u104 104)⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1167 71),(R u121 Z2962 121),(R Z5982 u68 68)⟩,⟨(R u7 Z340 7),(R u84 Z1431 84),Z3642,Z6402⟩,⟨Z641,Z1871,(R Z4791 u76 76),(R Z7043 u28 28)⟩,⟨(R Z885 u20 20),Z2339,(R (R (R Z5380 u60 60) u106 106) u124 124),(R Z885 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u84 Z1219 84),(R (R (R Z3235 u61 61) u64 64) u191 191),Z6058⟩,⟨(R u65 Z421 65),Z1558,Z3868,(R Z6514 u104 104)⟩,⟨Z680,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z4883 u76 76) u112 112) u114 114),(R Z7195 u99 99)⟩,⟨(R u84 Z997 84),Z2507,(R (R Z5519 u60 60) u124 124),(R u84 Z997 84)⟩⟩,⟨⟨Z291,(R u121 Z1280 121),Z3382,Z6182⟩,⟨Z472,(R Z1605 u127 127),(R (R Z4305 u60 60) u124 124),(R (R Z6754 u28 28) u68 68)⟩,⟨(R u7 Z725 7),(R u71 Z2023 71),(R (R Z4989 u60 60) u124 124),(R Z7416 u99 99)⟩,⟨(R u117 Z1058 117),(R u117 Z2761 117),(R (R (R Z5715 u60 60) u106 106) u124 124),(R u117 Z1058 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1077,(R (R u117 Z2770 117) u125 125),(R (R (R Z5750 u60 60) u120 120) u124 124)⟩,⟨Z296,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z3422,Z6222⟩,⟨(R (R Z490 u76 76) u106 106),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z4364 u60 60) u124 124),(R (R Z6796 u28 28) u68 68)⟩,⟨(R u71 Z742 71),(R Z2053 u36 36),(R (R Z5034 u60 60) u124 124),(R Z7452 u28 28)⟩⟩,⟨⟨(R u65 Z31 65),(R u7 Z1135 7),(R u57 Z2946 57),(R (R (R (R Z5860 u60 60) u114 114) u120 120) u124 124)⟩,⟨(R u71 Z328 71),Z1375,Z3517,Z6346⟩,⟨Z609,(R u65 Z1703 65),(R (R (R Z4688 u60 60) u114 114) u124 124),(R Z6894 u99 99)⟩,⟨(R (R Z807 u76 76) u112 112),(R u108 (R u107 Z2222 107) 108),(R (R (R Z5296 u60 60) u112 112) u124 124),(R (R Z807 u76 76) u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1175 71),(R u57 Z3029 57),(R (R Z6002 u68 68) u99 99)⟩,⟨(R u71 Z362 71),(R (R (R Z1470 u30 30) u61 61) u157 157),Z3651,(R Z6430 u104 104)⟩,⟨Z651,(R u117 Z1905 117),(R (R Z4812 u76 76) u127 127),Z7069⟩,⟨(R u84 Z904 84),Z2401,(R (R (R Z5415 u60 60) u120 120) u124 124),(R u84 Z904 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u57 Z1239 57),Z3322,Z6110⟩,⟨(R u65 Z430 65),Z1580,(R (R (R Z4041 u60 60) u76 76) u124 124),(R Z6546 u28 28)⟩,⟨(R (R Z703 u94 94) u110 110),(R u7 Z1981 7),(R (R Z4935 u60 60) u124 124),(R Z7248 u28 28)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R Z5579 u60 60) u115 115) u124 124),(R u116 (R u84 Z1005 84) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R (R (R Z1098 u30 30) u54 54) u150 150),(R u126 Z2818 126),(R (R (R (R Z5777 u60 60) u106 106) u114 114) u124 124)⟩,⟨(R u7 Z314 7),(R Z1337 u94 94),Z3441,Z6250⟩,⟨Z499,Z1640,(R (R Z4546 u60 60) u124 124),(R (R (R Z6841 u28 28) u68 68) u99 99)⟩,⟨(R u71 Z751 71),(R u57 Z2100 57),(R (R (R Z5049 u60 60) u115 115) u124 124),(R (R Z7526 u28 28) u104 104)⟩⟩,⟨⟨(R u1 Z36 1),(R u7 Z1143 7),(R u121 Z2951 121),(R (R (R (R Z5872 u60 60) u120 120) u124 124) u127 127)⟩,⟨(R u71 Z332 71),Z1390,Z3546,(R Z6362 u28 28)⟩,⟨Z628,Z1729,(R (R (R Z4723 u60 60) u120 120) u124 124),Z6900⟩,⟨(R u1 Z817 1),Z2295,(R (R (R Z5312 u60 60) u124 124) u127 127),(R u1 Z817 1)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1203 u20 20),(R u126 Z3200 126),(R Z6026 u68 68)⟩,⟨Z387,(R (R Z1496 u94 94) u125 125),Z3694,(R Z6454 u28 28)⟩,⟨Z657,Z1919,(R (R Z4832 u76 76) u114 114),(R Z7075 u99 99)⟩,⟨Z935,(R u107 Z2440 107),(R (R Z5462 u60 60) u124 124),Z935⟩⟩,⟨⟨Z268,(R u121 Z1268 121),Z3353,Z6126⟩,⟨Z443,Z1590,(R Z4084 u106 106),(R Z6582 u104 104)⟩,⟨(R u7 Z713 7),(R u7 Z1990 7),Z4953,(R Z7297 u28 28)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z2629,(R (R (R Z5615 u60 60) u106 106) u124 124),(R u116 (R u84 Z1014 84) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1105,Z2843,(R (R (R Z5826 u60 60) u114 114) u124 124)⟩,⟨(R u71 Z319 71),Z1352,Z3472,Z6294⟩,⟨(R Z519 u43 43),(R Z1653 u94 94),(R (R (R Z4583 u60 60) u106 106) u124 124),Z6886⟩,⟨Z774,(R u121 Z2126 121),Z5208,(R (R Z7692 u28 28) u104 104)⟩⟩,⟨⟨(R u1 Z40 1),(R u71 Z1161 71),(R u121 Z2956 121),(R Z5970 u68 68)⟩,⟨(R u7 Z337 7),Z1421,Z3609,(R Z6382 u104 104)⟩,⟨Z635,(R Z1788 u36 36),(R (R Z4745 u76 76) u114 114),(R Z6936 u28 28)⟩,⟨(R u65 Z851 65),(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z5367 u114 114),(R u65 Z851 65)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u84 Z1209 84),(R (R (R Z3232 u61 61) u64 64) u191 191),Z6046⟩,⟨(R u1 Z398 1),Z1553,Z3823,Z6498⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z1931,(R (R Z4860 u76 76) u106 106),(R Z7192 u28 28)⟩,⟨(R u84 Z945 84),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R Z5501 u60 60) u115 115) u124 124),(R u84 Z945 84)⟩⟩,⟨⟨Z288,(R u121 Z1276 121),Z3373,Z6166⟩,⟨Z455,(R Z1602 u127 127),(R (R Z4246 u60 60) u124 124),(R Z6733 u68 68)⟩,⟨(R u7 Z720 7),(R u7 Z1997 7),(R (R Z4977 u60 60) u124 124),(R Z7310 u28 28)⟩,⟨(R Z1046 u53 53),(R u117 Z2755 117),(R (R (R Z5645 u60 60) u115 115) u124 124),(R Z1046 u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1127 u94 94),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z5841 u60 60) u112 112) u114 114) u124 124)⟩,⟨(R u71 Z324 71),Z1370,Z3501,(R Z6310 u28 28)⟩,⟨Z548,(R Z1658 u94 94),(R (R (R Z4666 u60 60) u112 112) u124 124),Z6890⟩,⟨Z787,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z5245 u60 60) u124 124),(R (R (R Z7743 u28 28) u98 98) u104 104)⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1169 71),(R u121 Z2963 121),(R Z5986 u68 68)⟩,⟨(R u7 Z341 7),(R (R Z1443 u76 76) u124 124),Z3644,Z6406⟩,⟨Z644,(R Z1897 u53 53),(R (R (R Z4797 u60 60) u76 76) u124 124),Z7054⟩,⟨(R u84 Z891 84),(R (R Z2342 u110 110) u125 125),(R (R Z5395 u60 60) u124 124),(R u84 Z891 84)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1222,(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R Z6062 u28 28)⟩,⟨(R u65 Z422 65),Z1559,(R (R Z3967 u60 60) u124 124),Z6522⟩,⟨Z683,(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R (R Z4892 u60 60) u76 76) u114 114) u124 124),Z7199⟩,⟨(R u84 Z998 84),(R u57 Z2509 57),(R (R Z5540 u60 60) u124 124),(R u84 Z998 84)⟩⟩,⟨⟨Z292,Z1288,Z3384,Z6186⟩,⟨Z483,Z1606,(R (R Z4306 u60 60) u124 124),(R Z6780 u68 68)⟩,⟨(R u71 Z733 71),(R (R Z2024 u99 99) u104 104),(R Z4990 u127 127),(R Z7439 u104 104)⟩,⟨(R u117 Z1064 117),(R u117 Z2764 117),(R (R Z5730 u60 60) u124 124),(R u117 Z1064 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14008 ok14008)
