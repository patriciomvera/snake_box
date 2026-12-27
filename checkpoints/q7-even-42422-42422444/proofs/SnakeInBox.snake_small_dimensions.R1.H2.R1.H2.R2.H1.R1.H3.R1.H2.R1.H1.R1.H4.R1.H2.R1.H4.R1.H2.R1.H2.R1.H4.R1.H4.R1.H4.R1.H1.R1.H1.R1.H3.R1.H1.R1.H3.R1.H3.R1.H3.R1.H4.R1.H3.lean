import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s12471 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 1515701) (lf 109963646165050) (lf 77978150488493595035746308)) (node (lf 10134659219) (lf 8412670170696942895236) (lf 1035940076561465396) (lf 10134659219)) (node (lf 14966841503) (lf 14094483606) (lf 15436775624) (lf 14966841503)) (node (lf 97318390243469) (lf 7181254698) (lf 97318390243469) (lf 97318390243469))) (node (node (lf 11074117765) (lf 140200686117051) (lf 109963377868828) (lf 11074117765)) (node (lf 14295474325) (lf 58829979623499) (lf 109963646517306) (lf 14295474325)) (node (lf 55528894275619) (lf 1679517) (lf 126458065944652) (lf 55528894275619)) (node (lf 62126769446957) (lf 140203907735727) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 1155085) (lf 869299194036617376) (lf 116561655726124) (lf 1155085)) (node (lf 10805764233) (lf 936861435992506508) (lf 15436775606) (lf 10805764233)) (node (lf 15503646887) (lf 15772459235) (lf 7010483400919983849484) (lf 15503646887)) (node (lf 12282405043) (lf 132507124760752) (lf 12282405043) (lf 12282405043))) (node (node (lf 1695883) (lf 55530505150531) (lf 1080963978207559732) (lf 1695883)) (node (lf 18143888236565) (lf 1080978823360118928) (lf 1026930679088971840) (lf 18143888236565)) (node (lf 1400875) (lf 16040911047) (lf 1400875) (lf 1400875)) (node (lf 828761849185206420) (lf 100067101990956) (lf 828761849185206420) (lf 828761849185206420)))) (node (node (node (lf 1597573) (lf 3959767066) (lf 14228717707) (lf 1597573)) (node (lf 10403111059) (lf 127007083520195) (lf 1053958873117704244) (lf 10403111059)) (node (lf 12953329821) (lf 6308978714) (lf 1026940575230492762) (lf 12953329821)) (node (lf 95119165653132) (lf 130857655943338) (lf 95119165653132) (lf 95119165653132))) (node (node (lf 13221798021) (lf 140200686117039) (lf 1026930676673052700) (lf 13221798021)) (node (lf 99516339626117) (lf 129206509461699) (lf 112163609296972) (lf 99516339626117)) (node (lf 15369281699) (lf 14967070927) (lf 126458468663386) (lf 15369281699)) (node (lf 132503030849709) (lf 140203773452495) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 112711552868493) (lf 106115221553312) (lf 126458065682476) (lf 112711552868493)) (node (lf 87970997764232) (lf 16040730831) (lf 1026940574022533210) (lf 87970997764232)) (node (lf 1368229) (lf 15504007363) (lf 855785094202769428) (lf 1368229)) (node (lf 12550856883) (lf 15168323762) (lf 12550856883) (lf 12550856883))) (node (node (lf 1695903) (lf 125907571876035) (lf 8633913994989921583156) (lf 1695903)) (node (lf 17594132414484) (lf 14295916739) (lf 1026937276158738496) (lf 17594132414484)) (node (lf 102816082665643) (lf 15504023753) (lf 102816082665643) (lf 102816082665643)) (node (lf 855785096552530086) (lf 1026919680415924276) (lf 855785096552530086) (lf 855785096552530086)))) (node (node (node (lf 1335443) (lf 104466155454634) (lf 139653278687332) (lf 1335443)) (node (lf 14161240211) (lf 15503843527) (lf 1144034164199866420) (lf 14161240211)) (node (lf 11476967587) (lf 122610245066955) (lf 126459139653732) (lf 11476967587)) (node (lf 16040468655) (lf 62129856929871) (lf 16040468655) (lf 16040468655))) (node (node (lf 1630343) (lf 140200551866543) (lf 1035953269090582556) (lf 1630343)) (node (lf 1237139) (lf 43985633099844) (lf 15436677302) (lf 1237139)) (node (lf 12148056197) (lf 140202699612319) (lf 17047535828) (lf 12148056197)) (node (lf 11879686289) (lf 8855513644349823500462) (lf 11879686289) (lf 11879686289))) (node (node (lf 81605370723245044590002182) (lf 15235326147) (lf 1080990365949755436) (lf 81605370723245044590002182)) (node (lf 101165808386184) (lf 14966972615) (lf 139653279039588) (lf 101165808386184)) (node (lf 11879620745) (lf 8634112179769926238370) (lf 855785095008075808) (lf 11879620745)) (node (lf 12550824083) (lf 17114579134) (lf 12550824083) (lf 12550824083))) (node (node (lf 10805715085) (lf 117111478853765) (lf 8633941016587685855284) (lf 10805715085)) (node (lf 88521223348365) (lf 1728659) (lf 8634103152771341254720) (lf 88521223348365)) (node (lf 129205167038635) (lf 1892553) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115288719541) (lf 14228570119) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 2483200005) (lf 1564735) (lf 900818891990007836) (lf 2483200005)) (node (lf 14295408787) (lf 14027399365) (lf 1080990366486626356) (lf 14295408787)) (node (lf 12013887651) (lf 1794253) (lf 128658297127018) (lf 12013887651)) (node (lf 12819226791) (lf 132507192090831) (lf 12819226791) (lf 12819226791))) (node (node (lf 1155211) (lf 9371810785588483047582) (lf 1026920782142144556) (lf 1155211)) (node (lf 12282159251) (lf 112713566560397) (lf 116561924243532) (lf 12282159251)) (node (lf 125905692565637) (lf 778321) (lf 139653413634148) (lf 125905692565637)) (node (lf 12953460881) (lf 7584202832) (lf 12953460881) (lf 12953460881))) (node (node (lf 1433745) (lf 14161633475) (lf 116560447832116) (lf 1433745)) (node (lf 50031738707987) (lf 7583965261) (lf 1026930678686318650) (lf 50031738707987)) (node (lf 1515697) (lf 15369789605) (lf 1515697) (lf 1515697)) (node (lf 3557064724) (lf 3219847) (lf 3557064724) (lf 3557064724))) (node (node (lf 14027071633) (lf 125908377182341) (lf 1026930678283665460) (lf 14027071633)) (node (lf 10671579287) (lf 117112082825364) (lf 126457529040972) (lf 10671579287)) (node (lf 8633913991695749628042) (lf 1974473) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12953526455) (lf 119858982379610) (lf 12953526455) (lf 12953526455))))) (node (node (node (node (lf 1138821) (lf 1581241) (lf 126456320581690) (lf 1138821)) (node (lf 10403094675) (lf 8412670172896167501956) (lf 8633995059783214399540) (lf 10403094675)) (node (lf 1318945) (lf 14899789974) (lf 128657089167466) (lf 1318945)) (node (lf 792728653582860428) (lf 131407411962027) (lf 792728653582860428) (lf 792728653582860428))) (node (node (lf 13221601413) (lf 106115691372719) (lf 1026920781068402716) (lf 13221601413)) (node (lf 12147925125) (lf 113813212455107) (lf 109964049170496) (lf 12147925125)) (node (lf 55528894341157) (lf 119860996178076) (lf 1035953272311808076) (lf 55528894341157)) (node (lf 62126769446929) (lf 140203773485287) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 42334217805837) (lf 106115624272048) (lf 981894681473007660) (lf 42334217805837)) (node (lf 12416458903) (lf 14027448523) (lf 128657089020010) (lf 12416458903)) (node (lf 8486322024707295297670) (lf 15369789635) (lf 855785093665898508) (lf 8486322024707295297670)) (node (lf 12550840499) (lf 1859795) (lf 12550840499) (lf 12550840499))) (node (node (lf 1302663) (lf 55530505150469) (lf 139650192015412) (lf 1302663)) (node (lf 18143888236557) (lf 1080978823360086160) (lf 126457260539968) (lf 18143888236557)) (node (lf 58827831877675) (lf 15503777959) (lf 58827831877675) (lf 58827831877675)) (node (lf 99517749035156) (lf 918828891312324652) (lf 99517749035156) (lf 99517749035156)))) (node (node (node (lf 1204363) (lf 105015911276715) (lf 125357748478052) (lf 1204363)) (node (lf 12013723795) (lf 15503794375) (lf 139652205281332) (lf 12013723795)) (node (lf 106113677893777) (lf 51683154018330) (lf 126458468565082) (lf 106113677893777)) (node (lf 96768634421388) (lf 129207784521898) (lf 96768634421388) (lf 96768634421388))) (node (node (lf 1122439) (lf 140200686117023) (lf 126457260245020) (lf 1122439)) (node (lf 117110136283269) (lf 129207314768067) (lf 14228717750) (lf 117110136283269)) (node (lf 12148121765) (lf 17114587355) (lf 126459139752036) (lf 12148121765)) (node (lf 12953460911) (lf 140203773452463) (lf 12953460911) (lf 12953460911))) (node (node (lf 112711552835717) (lf 13356277955) (lf 139652205215788) (lf 112711552835717)) (node (lf 101165808402580) (lf 13893198023) (lf 126459139506276) (lf 101165808402580)) (node (lf 1450151) (lf 15504007331) (lf 6272613645666841002010) (lf 1450151)) (node (lf 12282388643) (lf 140203773386943) (lf 12282388643) (lf 12282388643))) (node (node (lf 1695919) (lf 125907840311491) (lf 900825490670485556) (lf 1695919)) (node (lf 17594132414476) (lf 14295916691) (lf 126458065846336) (lf 17594132414476)) (node (lf 129204361732267) (lf 1892581) (lf 129204361732267) (lf 129204361732267)) (node (lf 855785096552530070) (lf 102266796335162) (lf 855785096552530070) (lf 855785096552530070)))) (node (node (node (lf 1597587) (lf 104466155454618) (lf 17047535755) (lf 1597587)) (node (lf 7748434236364146507923) (lf 8486430125394151096454) (lf 1035953270701195316) (lf 7748434236364146507923)) (node (lf 12013838499) (lf 122610245001371) (lf 1053967670552903780) (lf 12013838499)) (node (lf 11745452199) (lf 62129856929839) (lf 11745452199) (lf 11745452199))) (node (node (lf 1122437) (lf 140200551866527) (lf 819754099771080748) (lf 1122437)) (node (lf 12282224791) (lf 43985633099788) (lf 128656283713642) (lf 12282224791)) (node (lf 15369412773) (lf 17114587343) (lf 1035953273251332186) (lf 15369412773)) (node (lf 16174686381) (lf 9372026984762365821102) (lf 16174686381) (lf 16174686381))) (node (node (lf 1187979) (lf 13624729795) (lf 139653413175340) (lf 1187979)) (node (lf 1269787) (lf 16040714439) (lf 17047535798) (lf 1269787)) (node (lf 1450149) (lf 1876069) (lf 1450149) (lf 1450149)) (node (lf 6863008549520194945170) (lf 140203706269886) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 11879456909) (lf 125907571875973) (lf 918844287226576948) (lf 11879456909)) (node (lf 10537312397) (lf 14698569923) (lf 1144039662563393600) (lf 10537312397)) (node (lf 6862972516324592599178) (lf 16175112393) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12416639157) (lf 14228570247) (lf 12416639157) (lf 12416639157)))) (node (node (node (lf 9463472261) (lf 106115691405495) (lf 954862087518453788) (lf 9463472261)) (node (lf 99516339626131) (lf 13490495625) (lf 139653413240884) (lf 99516339626131)) (node (lf 15235113123) (lf 1794205) (lf 17047535816) (lf 15235113123)) (node (lf 16040452263) (lf 132507192090799) (lf 16040452263) (lf 16040452263))) (node (node (lf 1269899) (lf 9371806279240076607646) (lf 126456052416556) (lf 1269899)) (node (lf 12282224791) (lf 14027432133) (lf 1026932877441138764) (lf 12282224791)) (node (lf 8412526040113556504708) (lf 663585) (lf 1144046262049177700) (lf 8412526040113556504708)) (node (lf 16174817457) (lf 7584202800) (lf 16174817457) (lf 16174817457))) (node (node (lf 1695889) (lf 15235375299) (lf 1026920782679015476) (lf 1695889)) (node (lf 6862900449933387776138) (lf 62127843418129) (lf 918844288031883328) (lf 6862900449933387776138)) (node (lf 1450121) (lf 15369543845) (lf 1450121) (lf 1450121)) (node (lf 99517816152213) (lf 100066028249116) (lf 99517816152213) (lf 99517816152213))) (node (node (lf 14027202705) (lf 8412670172896167502018) (lf 1080973873812209716) (lf 14027202705)) (node (lf 12819095707) (lf 14967005383) (lf 139651668574284) (lf 12819095707)) (node (lf 24741830492172) (lf 131956832239816) (lf 24741830492172) (lf 24741830492172)) (node (lf 1515703) (lf 128655075401834) (lf 1515703) (lf 1515703))))) (node (node (node (node (lf 1204357) (lf 1531963) (lf 14228717575) (lf 1204357)) (node (lf 12013707411) (lf 113812943986883) (lf 1026937275353432116) (lf 12013707411)) (node (lf 4362346525) (lf 122059885166742) (lf 131955624050800) (lf 4362346525)) (node (lf 96768634470564) (lf 130857656139978) (lf 96768634470564) (lf 96768634470564))) (node (node (lf 11074183301) (lf 106115691372703) (lf 116561655595036) (lf 11074183301)) (node (lf 14295408773) (lf 129206375243971) (lf 1026926280371372096) (lf 14295408773)) (node (lf 11611185315) (lf 1826911) (lf 1144039663368699980) (lf 11611185315)) (node (lf 11879702701) (lf 140203773485263) (lf 11879702701) (lf 11879702701))) (node (node (lf 95117487743109) (lf 106115624272032) (lf 1026930677746794540) (lf 95117487743109)) (node (lf 10805747849) (lf 14027448519) (lf 131955623903344) (lf 10805747849)) (node (lf 11879637157) (lf 15369789603) (lf 7010456383720266088468) (lf 11879637157)) (node (lf 12148170915) (lf 1859763) (lf 12148170915) (lf 12148170915))) (node (node (lf 1695879) (lf 112713432342723) (lf 900822192135553076) (lf 1695879)) (node (lf 15944730714125) (lf 1080978823225868432) (lf 1053952276853243968) (lf 15944730714125)) (node (lf 58827831894059) (lf 127008828350631) (lf 58827831894059) (lf 58827831894059)) (node (lf 101167217803412) (lf 126455381057580) (lf 101167217803412) (lf 101167217803412)))) (node (node (node (lf 1335435) (lf 105015911276699) (lf 131954818244720) (lf 1335435)) (node (lf 14161207443) (lf 13893165251) (lf 1035947773142974516) (lf 14161207443)) (node (lf 12953329809) (lf 6107512858) (lf 1053962172994764890) (lf 12953329809)) (node (lf 11879702699) (lf 1071985919098699946) (lf 11879702699) (lf 11879702699))) (node (node (lf 1237127) (lf 105015911309471) (lf 1053952274437324828) (lf 1237127)) (node (lf 7822230220957683957892) (lf 8043708269824413548682) (lf 119860190691418) (lf 7822230220957683957892)) (node (lf 11611185285) (lf 14967070879) (lf 139653279285348) (lf 11611185285)) (node (lf 132504104607919) (lf 9372026984762366017742) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 6346382602072256233604) (lf 13624713411) (lf 1035947772606103596) (lf 6346382602072256233604)) (node (lf 101165137297544) (lf 14966972619) (lf 1053967669344944228) (lf 101165137297544)) (node (lf 1368201) (lf 15772442819) (lf 7010483408616565243930) (lf 1368201)) (node (lf 12282388627) (lf 17114710238) (lf 12282388627) (lf 12282388627))) (node (node (lf 7600842271574581133446) (lf 125908377182403) (lf 954868686198931508) (lf 7600842271574581133446)) (node (lf 15944663597068) (lf 1794259) (lf 8412697187890150195264) (lf 15944663597068)) (node (lf 102815948431523) (lf 16175128777) (lf 102815948431523) (lf 102815948431523)) (node (lf 828762948696850582) (lf 105565331218496) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 1597603) (lf 104466155389082) (lf 900814493943431196) (lf 1597603)) (node (lf 1220629) (lf 13490512069) (lf 8855464075059188760628) (lf 1220629)) (node (lf 15235063971) (lf 999919527894007962) (lf 1080989268317175908) (lf 15235063971)) (node (lf 12819226795) (lf 132507192090855) (lf 12819226795) (lf 12819226795))) (node (node (lf 1187977) (lf 7084410014100092207262) (lf 900818893063749676) (lf 1187977)) (node (lf 1302679) (lf 43985633050636) (lf 131954818596976) (lf 1302679)) (node (lf 15369281669) (lf 17114587295) (lf 139653413552218) (lf 15369281669)) (node (lf 106114751766673) (lf 9372026984762097385646) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1187975) (lf 14161600707) (lf 109963378065460) (lf 1187975)) (node (lf 50031738724379) (lf 16040845519) (lf 116561655840826) (lf 50031738724379)) (node (lf 1515685) (lf 827460) (lf 1515685) (lf 1515685)) (node (lf 434212) (lf 3195139) (lf 434212) (lf 434212))) (node (node (lf 14026940557) (lf 125908377247941) (lf 116561655791668) (lf 14026940557)) (node (lf 12819112095) (lf 14698569875) (lf 116561924390988) (lf 12819112095)) (node (lf 8633859947400709554314) (lf 1974501) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12416639157) (lf 14228570123) (lf 12416639157) (lf 12416639157)))) (node (node (node (lf 13221568645) (lf 106115691405487) (lf 1035926880811122716) (lf 13221568645)) (node (lf 117110136283283) (lf 936859236700815496) (lf 8855491096656953032756) (lf 117110136283283)) (node (lf 8338730055520019054755) (lf 1745101) (lf 139654084493424) (lf 8338730055520019054755)) (node (lf 16040583343) (lf 140203907735783) (lf 16040583343) (lf 16040583343))) (node (node (lf 1400971) (lf 4362584096) (lf 139650191949868) (lf 1400971)) (node (lf 10805764245) (lf 14027432077) (lf 119860995997786) (lf 10805764245)) (node (lf 12282290339) (lf 6308888608) (lf 7010429357724455305228) (lf 12282290339)) (node (lf 132504104607889) (lf 62129789599792) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 1302667) (lf 8338874188302428700867) (lf 126456052482100) (lf 1302667)) (node (lf 8043492070650799079562) (lf 1080978823360118984) (lf 116561655889984) (lf 8043492070650799079562)) (node (lf 1515657) (lf 125909249589412) (lf 1515657) (lf 1515657)) (node (lf 101167217918116) (lf 109961632899100) (lf 101167217918116) (lf 101167217918116))) (node (node (lf 7674638256168252833928) (lf 7822338331541218279556) (lf 139651399974964) (lf 7674638256168252833928)) (node (lf 14966579355) (lf 14899888326) (lf 119860996145242) (lf 14966579355)) (node (lf 26391299260428) (lf 7382851658) (lf 26391299260428) (lf 26391299260428)) (node (lf 12953526453) (lf 131953610285168) (lf 12953526453) (lf 12953526453))))) (node (node (node (node (lf 1335429) (lf 4161232922) (lf 14228717579) (lf 1335429)) (node (lf 14161191059) (lf 13490512067) (lf 126458065748020) (lf 14161191059)) (node (lf 12953329823) (lf 6308978762) (lf 17047388360) (lf 12953329823)) (node (lf 96768634470540) (lf 130857656139946) (lf 96768634470540) (lf 96768634470540))) (node (node (lf 13221666949) (lf 140200686117047) (lf 981894680399265820) (lf 13221666949)) (node (lf 14295670933) (lf 120410416439491) (lf 126456723587136) (lf 14295670933)) (node (lf 12148056227) (lf 6376087583) (lf 1026940576035799130) (lf 12148056227)) (node (lf 106114751783085) (lf 140203773485231) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 95118293082253) (lf 106115624206496) (lf 139651399909420) (lf 95118293082253)) (node (lf 828750302433935496) (lf 14966989007) (lf 17047388342) (lf 828750302433935496)) (node (lf 11208532105) (lf 15772475619) (lf 7010483405318030360596) (lf 11208532105)) (node (lf 12148170899) (lf 1728691) (lf 12148170899) (lf 12148170899))) (node (node (lf 1433759) (lf 117111478853827) (lf 1035930180956667956) (lf 1433759)) (node (lf 18143888187405) (lf 1745107) (lf 1080973874617516096) (lf 18143888187405)) (node (lf 58827831861283) (lf 1071983720075411622) (lf 58827831861283) (lf 58827831861283)) (node (lf 105015642742935) (lf 918833289358835764) (lf 105015642742935) (lf 105015642742935)))) (node (node (node (lf 1597579) (lf 105015911211163) (lf 1080989264223535204) (lf 1597579)) (node (lf 12013756563) (lf 15503777987) (lf 8634058110177997701172) (lf 12013756563)) (node (lf 864779649745649808) (lf 14967070875) (lf 139652608098394) (lf 864779649745649808)) (node (lf 12819243183) (lf 1957999) (lf 12819243183) (lf 12819243183))) (node (node (lf 1368199) (lf 140200551866551) (lf 1080973872201596956) (lf 1368199)) (node (lf 12282159251) (lf 8634058124478159274122) (lf 125357748830308) (lf 12282159251)) (node (lf 15369347237) (lf 140202699612367) (lf 131956832108656) (lf 15369347237)) (node (lf 12953460909) (lf 9372026984762366017710) (lf 12953460909) (lf 12953460909))) (node (node (lf 7526974222789667537028) (lf 14161584323) (lf 8855464070661142249516) (lf 7526974222789667537028)) (node (lf 101165808402568) (lf 16040714443) (lf 1080989267109216356) (lf 101165808402568)) (node (lf 12416589989) (lf 15772442787) (lf 855785094605422618) (lf 12416589989)) (node (lf 12550824099) (lf 17114710206) (lf 12550824099) (lf 12550824099))) (node (node (lf 9731940489) (lf 125908377215173) (lf 1035933479491600436) (lf 9731940489)) (node (lf 10537361557) (lf 1728707) (lf 1035953271506501696) (lf 10537361557)) (node (lf 129204227498147) (lf 1974503) (lf 129204227498147) (lf 129204227498147)) (node (lf 855785096552431766) (lf 112162400985164) (lf 855785096552431766) (lf 855785096552431766)))) (node (node (node (lf 7158066364012550996100) (lf 102816283967642) (lf 819754098697338908) (lf 7158066364012550996100)) (node (lf 12147925139) (lf 14027399367) (lf 1053968768722354228) (lf 12147925139)) (node (lf 11476983971) (lf 1794261) (lf 139653279187044) (lf 11476983971)) (node (lf 16040452267) (lf 140203907735787) (lf 16040452267) (lf 16040452267))) (node (node (lf 1646729) (lf 9371810785588751483038) (lf 109963377999916) (lf 1646729)) (node (lf 1499287) (lf 13758980293) (lf 17047290038) (lf 1499287)) (node (lf 125906229502117) (lf 1144036915530023070) (lf 1080990369707851876) (lf 125906229502117)) (node (lf 132504104607917) (lf 62129856716849) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 1302673) (lf 15235342531) (lf 918834391621926964) (lf 1302673)) (node (lf 50031738740763) (lf 8781650092566125297862) (lf 981894682412531770) (lf 50031738740763)) (node (lf 1351817) (lf 827428) (lf 1351817) (lf 1351817)) (node (lf 434196) (lf 3211535) (lf 434196) (lf 434196))) (node (node (lf 11879587985) (lf 125907840311429) (lf 981894682009878580) (lf 11879587985)) (node (lf 14966595743) (lf 14295802005) (lf 1026932878649098316) (lf 14966595743)) (node (lf 8633913990596238000266) (lf 1876169) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12953526455) (lf 14228570251) (lf 12953526455) (lf 12953526455)))) (node (node (node (lf 10000375941) (lf 106115691405471) (lf 8633886960198017777692) (lf 10000375941)) (node (lf 12147990677) (lf 1663051) (lf 1144042960293019700) (lf 12147990677)) (node (lf 1351717) (lf 1745053) (lf 1026937276964044876) (lf 1351717)) (node (lf 1450033) (lf 140203907735759) (lf 1450033) (lf 1450033))) (node (node (lf 1663115) (lf 4362469408) (lf 900822191598682156) (lf 1663115)) (node (lf 12416376981) (lf 13758931085) (lf 125358554136676) (lf 12416376981)) (node (lf 12282355879) (lf 15504023779) (lf 7010456379322219577356) (lf 12282355879)) (node (lf 8855301943827497320592) (lf 7583957040) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 1433739) (lf 1613893) (lf 1053942380443287604) (lf 1433739)) (node (lf 1286173) (lf 941365585509941392) (lf 981894682815184960) (lf 1286173)) (node (lf 828759099600830600) (lf 15504007367) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 101167217918100) (lf 126454307315740) (lf 101167217918100) (lf 101167217918100))) (node (node (lf 1812111379) (lf 8412634141899923931268) (lf 954875283268796468) (lf 1812111379)) (node (lf 12819095703) (lf 14899888278) (lf 125358554284132) (lf 12819095703)) (node (lf 97318390292621) (lf 7382851626) (lf 97318390292621) (lf 97318390292621)) (node (lf 12953526453) (lf 17047142539) (lf 12953526453) (lf 12953526453))))))
set_option maxRecDepth 524288 in
private def p12471 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc0416883368caf04cc10085668cab01a4170465385de0a1c12e45e385de0f2210bc2170bc6084a328c1fb0af5193e0fc85d08c9b001c00a827c8c9707ec0f4464984d60d72323c2d908e5191601d803d042907461508594839f073c0e880168c87065c1e7464184420f421dcc2d9077118fe0e4822f04250ace16c8043056518f60d082d9077d18ee00f80730099184e0fd81410c2518e60dd82428c6f0bb42e5463583760f0230fc1c90436084a010c021009d0b0e161861e8c6704bc0c24631842203ec06e462f80d208e2316c1f703dd18ae17780168c5306cc0c5462787721272312c1eb01f303e404480dc8c2f06bc30b4623802e0744310c2f10791187e16783c08c0f0a2c303461d836a062a30dc1af031504e613b813906b91866097835c8c2f04bc0c54615825a062a2eac1b1031501de0c78076862703f41894599820216622acc1fd0ba901d600f80748327064c2ac417b824605ea309c1c903d1184611083ce8c1f089c1e74281800a004c140860d863a09fa305c3c703d9182616a810107960cda303c2ed06560bf2037c0250159006e037801a86970d2c00b43f986c20fe2302c3cd046d0ebe1a682a507090eb61d6806b075d180e0b8818486270c4c06e4601805a03322ffc31704f917f60d0823e8bc30f1c182455187860c022a7c1b704911536018802d05ce0c022a5c221048d151e09b85418bc2077229fc06505250fe61698292871b0d1c1c642b985720934156425b85de096c1e443f7873a0f321f7c2e707910fae11383d0856b03d42f8427380860ad2134c26904e6005a1edc3db01cd0f8601c803d026e06221edc039007a06bc095818281db04ac0f240e781ce0faa075c3250679039e07580e707b503ae1f0820300a60fdc18b83f901aa0c741f7804301da03ac04a810301950ffe09181d487fb0a841be43fb82c60a841c043ed823e07521dec039007a061a070c039007a0622061c3250611014e070854700a608641ff83cf071e030c1de831d07ed0ef61f783fd07c20fb40d082d90779030e1ff8219079e0e3c061819f07760ff2029c0e10432014c0dd80c38486030c12340538a8e0fac02e80e707b6014c1ff85410a7e0fe408780d5007a00ec1f083ed07f604140b1854a8a8f00f401c818902a6061a2a2c33f0791150e01e80390a79038607380e107b5038e01c803d036e061a070c05d00be0fac07180e10476150410380d507f1150601f803b05da0cac18a453f807e00f42d5453d835e061a070c0e1017e02f412240e181c2030c01c803b0a85038e073805f00ba08d41ed80e307d9046e095818881c700e401d823d0206038405f811b0a9d038601c803b01c603842a380e50a81038e071854c81cf0c7c1fb40e38a8a039c29f40e181c2038c29e454980ba014c08745438a9e150c07285488237150c07185508233046408d83c88bf701ec17045ad849616b22fcc1ff0bef028c0f2407780ee03d403645f580ee03dc03645f385a60f322f8c03d032a01b2157c387055d0b2e1a483c885070b2c14145ef831e08ea2f6c1af049117ae04f81de8bd304ac0ee45e7814e07fc0ef45e58106036a2f1c19504710a0e129829284f709ec00482828bc30f141ae45df8386085a2eec1ff03c9176e05b83048bb309bc2ebc2e705f1175609981e48ba700dc06841e18382078213ac27506b9174605b81ea8b9f05c410b45cd86820e122e5c0b705fd17260dd82488b8f065411b45c5868a0d0c00b43a1874201b22e1c171070d17060db83c082eb04440ba45bf835e090a2c6c10501d5083e0ca820f0b1916f601c807100d916ee011804e8b730d1c1c2401b8036013a2dbc08f0386036a2c2c34f0b0916d61a883c884ab095c12a83c88b670b1414945b1873e0f322d7c1c103b916b614a82928b570e5c1c445a9820208d22d3c21f00d9159608085648b4b0ed41d98347071515960ce85648b470d041c545a1858a0b7a03ac07501e60af4027459f802a09fa2cec1150275166e169824b052516661e5819d0471165e125827e84a3092c140424f84a2093c1e4407980f20b7a0c6c0310319165616c82b085cb00f417242ad807e0ab20a1c02f028505e601e817882e700f40b94175807a05d22acc03d0ab105de01e8176852700c4149404f8072013a026c0390099024601d809081bb00ec06e40db8076036a2a9c02f0aa516161a6801687af02bc04943d585160c020c6c07b058a01b2028c03d031a01b2000c00100a20f5c1ea4181807201cc0c085848b2705540c5459183ee090a2c7c14503d1163607d823a8b17054c121458985aa0cda2c3c06904751616010804c8b0700fc161806c87b306640f643d787b20f5a2c0c05700b208ea2bfc39d079d15f601a80ce8af702dc0f640e981aa03a22bcc1c103bd15de082823c8aeb08042b9c1c3014e077a0dec079049106b60de81ad00d915c6008801306a10b960ca817285bb0b7402d82e48adf0014009827c8adb044c08882168ad7084c10b803d022206540ba455d84a61572157c03f0596094c157456983fa07722b3c1c303b901960308065002d045608981150791159616a806c8ac70f0c17f456180ce043a2afc1910769157601f82cb0559156e15083068ab3045c0b94557878e07ec0a081ec861b0a84186409181220372175c2e905d6005a2aac1a1077d154e08b81930285) (ReplayFast.packedGroup 6 0x179a0f5c1cd03d50e7e1cf86a9079d1d161e6823a86230c4416682588e870c042a883c703db178c0f6474189120be2384c2eb0d850bd617a82f3002d01be037870906b9170e38c82cf0b8518661a086188e7f0d3c0b78386841b05c40c3408f81f6083404742e380ae01a417145cb84b60b9c1c581190ca6122212dc34d069e122206dc5cb0d8202dc1a6825b070e082c06d45f38be6158a0f3c1e70331091601b837a80f701ec17141f187d6089c0f88244823b05bc1a7811c8e7b07341eb42b18ab60a84158448f8496123c149473b806e1b220f5c0b703f607aa39cc24b0d0d1c8e07a86e28e0f0dac22e47038cf6005c1a783ee84ff000c13f46ff852619b2065c10303f6032a37ac2190c3d1b9616782ac8d7f02dc2ab46818072060a2f9c6870aa1172e2ae825906010f6602f867b07b104b6092812d002d15be2b7870887b30f64385457d812a1a9a24fc5bb0305066e00d815e8287154c0a1819b0d6512761cb86f4892f0f1c389448f866617ca0e7c06900d601840e7867b0469122604c80a5002d02260e680888907080c2be44718e0e1c0a234c2010dfd0ece1e583b288bf07dc37243a1836e0612187c1f90d7d03c60788722846308c41d040ef839a1a02041c0fd010603bc187441f86aa0e760eb825f012a0be219ec489067a127c1738317091e0c7c20f845f0b9608bc192830908d10cf619e849d093e15fc24b433d89120e7423882e7063e107c082831d09060b6419e83250b96117a313c1f70e510e761ce849d09120c7424182d90e720e3c313439d893e1ce41ce84968e73127c307845e8b630cbc2d8463f814a09c417c413f827e05041d846258c7e0724117862486130354184462d828218b239bc28b0e6b0b9c17e4633833e0efa0bec1af0c65010e021817c8e670e8c2dc47318116074a397c38b070a065c1da472d82be06660cc8142847303ec11c472b844e163a394c24507a1174610d81c90ba1174e04f85d28d57088412286408c6f0cac31b433b877e0cec11f43b7821a1aaa075c38f076e03ac1e946ab837209221cfc6a90dc60e7a1d4c3a90799091612282430d560f3a341c0310d051c9e1cb860e8c5703d40878059046904f609e857a810f021c315457d821a15f2111c1fb027e088c339472581060372391c071075f007c02742b98716062416782b882ef00540b98177032e0eba390c2010ce11c7e0b881888c3f0e5c1e740898436187c04481f703d51c7633f81e283eb07040fa857a8e3704ac2d7458f83821ae40f8858f048507660db824282f70d1c1a0837a81cb048c34a816302f603940ec471982e20e2a38bc3ad076a0b3c1c5430f861e037238ac34106b916b61b085ad07f20dec12b835c8e23092c388436586ca0f221c1c38307911c4e08c81788e230a541fc470f85ce0bfa386c1b30ded1c2e33d81ea815b007c0564709804e02b206dc259055a1c041e4408f811e036a074c10501d1078608f81f503c1046e01c803d02350dfe0b1837e87b7177c1ed438d807e00f41c6470384061c0a383c221035e039a382c03f007a0e2a381c6450b7e039a2efc03d0076177a380c0150026074a37fc12b0ce11bf604c80b101991bee01e803f0b45180e0b886030df30624039804e8def04ac0c246f586560f32379c36706f5038e07180e68de30b6407546ef8286057a376c0c902ba032a375c3330b611a960fd86a48d4f07ec35346e983fa18e2373c34707460e1a372c2270b7d167e003859e83db07b400b46ab85aa1aaa371c33507a11a4e07e86928dc30bb412c46df8d7e089c1e78241021a0e7a36ec2e70db702dc180431385ce172a10ac171042a08441e2808f06260e2a1d9c2d5076516be0f985ae872b0e542dc46d9875a0ec416a83d08daf065c0bc46d58d520f42369c15b04910ece0ce83b284ff003c13f46d1823205ca172c11905c91b3e002801304fd1b3610185be8d97080c31c46c9816e033a363c0a703c91b1633f8017012e077a361c0a705f11b0616682ac87330f1c17f42c385860e641c246bf820e089412046bd85e20c0235dc1f10af11ae60f885ae8d6f00a434646b586c616b2359c341070d1ac616c833c8d5f0e5c1c341a7836a069c03646ad8256062a1d5c3ab079d0e861e781970c86085404780dc873f0e7c1d046ab832217d2354c22b045201b2353c0370d4b02dc066461d808e18720c9c38703260d9a0f6c67b0c4102be05781ec8d470f1c0f546a180a6033a34fc3450252047609e811c8d3b040411b469b816a033a34cc2ef04b91a5e05880928d2b058c104468d807e1a32349c10104251a4617683c88d1f070c0ef468d849a005a345c1b703151a260ca817884b30964156408d805a0234315468785a20a4a342c67b079114fe125853e8d07092c33f468183da02341e4439b87160e6c0b9409b8136005a33fc1c5038e005a33dc1cb0cf519f605880c68cf7073400b4679858e0b7a33bc2f1039a0f2233ac0b3019119ce05b81ee8ce3027c0f2466f878e07a2336c0bb060919ae04280870791169e0458300843b08742d3466982a60772333c0bd0601199602c8057047117260fe85c8831f063c11c46638cbe0772330c14903d9190e118864304210d2e0d6824886930f241a4834a8cbf049c09880168cbb080c2e442cb85de0b2a32dc33307990ce6142825c85630ce4158465985fe)) (q (ReplayFast.packedGroup 6 0x2a40988127005908e610085d2815307740f280a905f500b601682fb03bd084608080ff060505d60e1856702ea08e42b541758386159c0ba821085cb02c41a1402180420612038c071030d087e0998720843b09b40e2809c82c308040e1856702c21a3a0ffc1ff043e087408682e480e701cc1d743dd8d66168c1d282ac86ff0e042f14367826616ba1a4c1350252005a170c05900d60b820f6c26b03d906f62fd81bd05c108961a0867683df040419b40b383f2089405981ee804300840c34343868617ca198c5b305810cb602d8069021d0a86176832d0cd902ae02b805b066d0276055809c8517183417c420987d60b54307409d813a005a057c1cd015d07b617581ec840f0a2c36e41b78afa075a0d6c1fd0d1e070c2b48161824e04c4043809706910396177834881b30d1c1f740d585560e1204dc047096d01f60ca809a808f03640f0804704421b2a023c20703c2036403e80470e4e089c1f5845f0b1e160c06a8161035a0cac23b80e50a1906b61f5832b0885058620081ad09ad035606c81e107ba06b4213404780fa011c18b84ac80fb078403e80d507d60c9418480d903c2117c307838f0e4e160c20a837f0859035610383fd01aa11541ff843681ab03640f0807d008e0c7c18e842101aa06dc0b0407d840e078420084a100fa11941ff845f087d081e26c81e1008e082422285830852081c28a41ad87d607e42d88331035a0d9a103c0d901aa1a541508206841303640238317036e0c7c284831d085203540b0c20902c2081c1d0818704320084038824687fb07841d9804683c3078421580d883c3011c06c831f062e0c740f08577043215fc28584f9079e187c1c783fd0a3110ae1b784e2881b02542eb42a18dea144a0f0c36f0855036606c84b503c20364206810a81b3011c0f083b30542036426f44e1840a060a26dc6d9079d0a8615081e088170edc26a42a18816042c25741e18542136c0f0804709be072411782e70c960c4c36e825506ca1a1a26fc41f08a9136e0f08047095e0724117851105ce192c1b286dc854307842ba804683c3078427384e1008e0a84235841f85ce107a150c0a7062e137c18e85d709b6097c1dc859505420e3c14f84e50b72138a20cc2e70691078627b8583008e0784173841f06aa097c2eb8317012a029c23280e908ed0786173841f084210641ab80a703c113de2c18429020a13dc2574515862e142227bc515008e0c4c192831d0d6213da2c5c1a5036201b22b0c0590ac11616199806c87530ccc1d44583863e011a1cfc6eb073d15e6110864503fe10122b2c203091100ae01585ca8a0700ac3a144d5805615e217ac02b05e91226015858a83db00ac0f6442580561d0212dc02b04b510260158702825b00ac0964407805612221ecc02b07b1073e01581ce880b00ac39443f780561c72043c02b010d0d260158348873f00ac1cf43d38056160a1ddc02b0e150e560158684870300ac2e2437d8056188a1b3c02b0dbd0d2e01586d4834f00ac0d3433b80561aa2185c02b0d890c1e015868c843b00ac10e42fb805619fa175c02b0cf50b96015834a85b700ac32f4269805609a215ac02b05690146015805084c700ac2fa4259805617c203bc02b00ed081601585bc835b00ac0d6406d805601b200bc02b002d015601582ea808f011c10284ab045e01520f8c34d0bc5035e0e182010bd1011e02386370955030e19583ea808f011c06b84fd09aa0c84212850101aa030c1fb419385f61b420b3c1790dae06541e74165872e06cc1e082bd0d59058e1a3819281af035c27f816308ea12ac22f83ff0881058e204807d0955042e01582270c4d0366113860f071e0eec0cf859081af011c28284dd09fe12ac06b8357023e036422083ff0b5e11d206cc357023e12ac2808141067607ec2bd819f0ce618d40c240d789fe12ac06b844106ae047c2d7812308e9035e01584ab08121c6c23a81d70a0202541a38733074619dc152873f002e00cc352409b8b56026c357404789ea13f402380d70a060a8428083f7064a0c1a06bc0470a020fdc1ca8325053e0c1a023c04709e901f601581f0808f096427e84d5080e140c282840509fe0a8406b84dd07020df40b1838f08820f34192830b01aa10940158409079a0f3c19a833305ba069c354810b008e09240ae807c81af0a841aa838106fa0984131816702ca0e4416d830d01ae036400042db85b6068c1df425985ca0dec1d18733078609642ae831100d601a41b383d302821d12172c02b06f60d1c1d1873300c60f3c1c3855d059a04042f8819505ca0d9c31c8141046a1874191454d805616121f9c097014300ac331409b869a1b02031c3a30799015628084ab0c261352016c02b0152026a015c02b040615340164031826e062a017c109049100ae01581fb0a9a0fca015c02b005b00c4017802d0602182c1f9402b80c60154016802b0aca033c050810e8c03182c18245e7878e077a2eec34707460d9a2c5c2210c8a1aaa2bcc6a90e510ede10183b68767029c0ff85790aca0f6c1d94565805618021d9c0a70bba179c1e382f900521a0c18e81ff0ae6071c3a387090d6e005c136856501da0f141e381970b160f141e383b30c73052437943b387660bf20cbc3850716065c3684635832a125a2b2c65d0c72043417e86790aca18d2384c63f0d8a099c3844747838a) (q (ReplayFast.packedGroup 6 0xe404e82e102ea0d3416e8299052e025c054409d809a177c1f98657013a0dec2b381c3050e093c0c040a98026070c0478287080102760b0804d813a01342f483c7078a02a41ba836b07c2151c050824d049604842e681ad0e5d048604e812b0242065c2f481c5078e10dc15841ad85aa0bf20cbc6f9030902a60548379013502a604e804d0152046c05085e90072026c0008265078a0f1c1c8825d050a0a2439740a980720004026812b015206cc386818b06de04c600d84d681530274026811b014204ac36385e9078a0f1c19182ab070a04c41b8872f00d20b540548314826317a41e2832305560e141e3812b04f6111412e409d826217da04bc2ab05e60972026c1ad009a04cc04d404d812e0de404b803903ba0f141e381e5014600040cb803703ba07141e283c703ca028c01c83710e0a0134050828705f9025e0ee81c5078a0f1c0f280a3012e00e4000809d0135065e0cb803f0556028204ec715060e065a033c1df078a0f1c1c9809d032d01360338337015601ac026406780ce015c02641098d0e0e6207ac28f0e5d03761cd8384811f037410b404d837e1bba01cc1c10e5600e40268109047101360e0857905920f6c0508039076e0ecc0fe80f5025601340478265080a1354114822b058e0a8c160408f876607042bc83b70592028400a81fd06460bd420284d5011e07d207ac1c1007207f42b483c7078a101426a808f050a07d407a832283eb0cbc15341bd837a06020f9c3a50cb5076e1e2815305f507060e081d18b5e05240fa41c1807206b61b884d2833b06bc1b88199882a057a0c6c2e102e705cc1b6418182ae0a720a9c2a5071503d613282a304b900e60fe803881c709b41ae40398072055c07140e584aa0c02071c03903ca0314369403981c600e40fe802e81c7054c0fe8671007300e40e086bb0d7207f407185c9017a1982071c0e300720d9c1bd40e383e600e601c807b86ea026a01cc07b033201ec01c80f503fa0a3c07181e503be071c16d4039807a00e42ef818701cd038e07a807b03fa038c01281db024e0d7c07240e386c6057a03dc0f503a2038c0fe82c5035a01ec0f281df0302071c0ce82c104a60b6a03dc0e303a203d416281ad00f606320d6c003007200fc2ef80e705820f84128418d850606ac0d7863b035a04cc098825105820b8c0c641ad850607f40ee828d033a0cc203dc0f5052201ec0fe81ab035e18ec33481ad01c603d40fe83c7078a067436882c106c20c6415740f581c60f6c1218241063207f42e481bb0dd203d4193812702620c3434781ff085a0b0a186c0bd010e0c02161c1e3066d09061ed824301c60b240508241051b07f4186837a83a30c74071c1d101c60d9c0f9837a83a312ac12180e303fa0f6c0e8837a84870dac04d4199833215641bd419983320906099837a83330f6c0fe81dd02be0f1c0e2837b0332090405180a10a82092c33340e38376038a0ffc1ff03be0f1c17e41ff817a0c0a0cec33b0d05038e0fe80e30d72070405b866081c707f4124810d048603d40ff80e3073e08ec0f1819d00f20f020ffc249021a090c07a85df038607fc3478567014602f41ce82c3051a0282161c3030aa20b5419482c30b820ff21cec5a10cf20c0a072c62101ca005a04ec33b007e093417d809c8727179c17c4391807e0a94050436d8e2e0e1a1adc387071200fc2a642a7854e0c52193c1dd038a0982186c26b0a810b16162807a856307940518567024200c40c2804f00b21c4a130c72d048507462ac813303a2150210ec3c504b9027604e81de83c701ac2c341d186b608740ee407f808e11f2000c00103a201fc26180a703c501fe00081d1098601fc04a81e38bb212ca0e8c001099a074426180a705ce0be412f835483a3000426684c3083e0cf20d1c001063e130a09bc11f06ad04860f183e1026e151c0ee80a309c9000600c831d000204842558369098104860008121014e068a090c0010242068e0d185d90951068e18b85d90bae097c15884ac8243025403fc1d70e0d0006000807f0002029c18b85d704be0d5409084a106da12ba03fc42b09810006000801989560dc426040018946000403f8019062e048412f85d7012a075c20b845708c203ae0828577077203ac11f412186aa12ec26781d1099103ae10c80ea80ff118c27182e7073900661bc81e08003128c18f84590956131c0eb84c103aa0064303836d098a0fc425c83f5097e12f416c83b906aa04842ad830d077e0e4c1c88261064e01fc0d180008947128c1b884a687ef00e40c441e3826e078c1fb83c50c910fde09b83e103c60fdc1e28138815316dc054408d811a0c0a273c20101d9139613582fa89c70d5426844df84da0bea26cc3350b09135e2a9815e896b011c28344a186aa132a1f9c1c307e50d0e19f8342835b177c0d64465808e145a105c20b0c690ae615c8386888b0b4c2d6423180ce08c2024c0490ba9110e025843f8316062421bc1a502f110ae1b5842a885b0ccc205442b83e6109e1b8809a83e707040f981410af50cee098802703c905862ef81608143080417d80a086170f3c199833a81430c2c00880a087e708041f9868e859304c42fc40438342010a163c2c705921d12067c0d10102033a210c335079910562a98184880302d4349830287fb1c942b540fb8e461a6a047c08f01f602a62f281de805b) (ReplayFast.packedGroup 6 0x7841b884668237075c08bc57d027d03ee0a9813e81e3126c1b8807e81b703c4015835504be036c20681d681b7036c23540f1805602cc26e81b708d9036e1b8846e8167013c1aa809b04be02cc0eb809506e2175c26040b380060dc422e4031893a00c201cc473040e11fa015c0b30056013c1b880468057013c01580b301b600e4027860f071e046a06dc04f099600ae059802b01b607dc0a082270ce5036e059802b00ce036c0d780f081b702cc01582030912039c06bc3a9025503361d180630b72036c1e7406d806e080c1d480fb00d900ae059802b019a013c22f80d6805702cc08b802b0266048c1ff83eb07c6050a091c60f071e0d5c09183b908a104ce01583ff087500ae0598117000600ac1f5860f071e04cc1f38143844602dc24184d882670ee424c402b8006013c0598047022e120410184890006039c219800308ce121c20e8499062e0b64159848d04e60a7c1fd825f00560cf208bc0b3009e00e2078c203076e1b34124822b0752050a06bc37b006e045a059c04f0166023c232804f0a4a0de429d82d90c66058426840b381ae0dc406b808f009e02ca06bc0f1009e035c1bd80370266045e0d782030331035e06b83ff08a5041e08380d481af000c24d40b38136050405980d6819b080c06640f186f20dbc28d40cd8d16006c1d081bb0a9e07640af80f106de045c0f380cc82c30c3c06b408f811e141a099c61b026603c4353415386e2121a0a1c2b509c101b60dc81ab08e201b209fc353096904ce0fd873a81b70b3406d402b8056175a098c2950db904ae101840a824f000c2ce4121867e0b9208dc5370772148a081c21507a100260b88603000a002418b8103078a18c42e741038e32170c156404f86d6013a068c0b905e2196203cc3330b15013e1bb804f063e01e40018475016e0d0c0eb835d0cee025432686a503f6053430580d081e706840eb823f012a040c376404f809e01e406ec37701c502d61738424809f02d403c800306ea013c29883770c6e02dc1a1835d0c9a15bc0fd86a50c4a03ca027c6fb0e2a0d04112804f01ba01bc051826900be02dc35280330a0503ce00d843e81bb08941a086fb06560bb434881cb04d2017c2ed404f844a0d0438a86fb06460bb434881cb04d2013c02f85db03160a84194858a816b037405a837309d614bc290863d0891037605a800300f20dd405b84750a0a137422081d70bfa025406540b586ee01e4079860f044e02d406e807901e6089c2c840f5827e19ca079c50700f20dac071c3130dba02dc343834301c503b60e4821b0c9d03760c881bb06d61b62063c0b7018d035e18b80d585ce02dc32c40d1816e033436d801d0a7d02d61a0871500f20ddc1b581f700be02dc36d830305da1a8c18886090b990276113840480f30ddc1b584b0809f008c027809d00f102a617885a70791015e02b8654814705bc15c400f801a003c1a840a187461aca03ec6fb00f9024604880f905fd023604682fc8107084c04183d0812f04542da407d874e0e940364031872e187c018807d079901ee08c816680cf08a41d5405980b206a40ca8021030e0af41e0403986f2011a018c3970062187a013c38707120d34156400380ce1c6c001836b084d000e03380390e36000408d812b004e01ec001820103ba03b405180a10722076c04b817f06f6099405482970581025e100807b0006009c12280968007019c01c871b000205940014087802e021c04082fe80f7019c234807a812f019c38d812b09ae1bda03dc09700ce04ac10081dd078a0f1c07680390e36000408d80030146028403d858b066a02d417f40978402019c38d812b031604c437b407b85520e941c2401f8c06007c38f40318b520f32013c06700721c6c000811b01a2009c135827705f617a40ac82bf0061009e033812b00721c6c000834106ee034402f811b000601ec013820103ba0f1c0e281c702860c1c2e683a5043e025c2c5833505f9025e095819b006101ee273806680f30d6c01e854d01aa005a033c1d100cd01ae16a872e80cf01ac1b88067095501ae2608067807200040358201014e0794093806680d7070c2ef81f107e5017e141859b0709000e1008002809b09e426f40038006070c2f5804c805b01ac3174003809a00e402f8079005a00f4001800b06b6068a03cc07906f201ea03cc04d064201e41438079051e025c0264079809a00e403c81a281530f1c10e4097843e0dea03cc05f069a0e14026824d01a2017c03c837b0552025c09580ed01e6062c0ad85fb0539025e026824d01a2017c03c80a9012e19c2054c34d002a063203cc34d06e20dac31c867080bf013403c80a90072035c016811b0346017418d8589007a017c16985a500a600342b180dc81af013403c80a9002a095c06b80f50072068a07ac46901b9035e03c804d01ae0d841d640d784ae02a416980f481a304cc38a40a9807e094c016409f869a05dc0a9407980f20c84026409d80b2016c1da4079809a01e410f85eb078e0c7c1e28671013e055c0668053005a097413d808f86e214c203cc04d0ce2027c10f803f005a0934167809700f20de4047407985be01e401a80d0812f060404d408f85c20dc41da404d809a177c1f9808f03860952047c039009a177c1f980970026070c2008319011d025e04b8379009a05842b98500812f01342ef83f301ae)))) (q (q (ReplayFast.packedGroup 6 0x175a067c3870dca0e2a051c3970889021e13385d6802300441f780b70d4e028a008c3ef069e0d340088087014a005c070814f028a15ea043c3bd080d004604380110016004c05a40b9817202be14a86bc810f07ec05c80af00260014008800b0d7a021c16886b480d3016c1a58069074e1362063c113022218c42b640c585ce175c180873905fd0306045862081770044002857106f9020604085f30cd500a6014812680370c7400d40ad815a0c741d740b386f600dc14e405b80b601841d28068814f0ba407540a3868e03a2050c1fb0165024e17780e4811b047c06e404b825e012c02740638746184403140898e0207c2037c2e70026048405883c902121af2026c1d3014e013417c406784ea013a031c3a300ce01bc0314071863a0c7c004811f00e20d5c24a407186ee045a037c0a10326058a02ec6e100b901a618583cc80cb09342ff855c80bb157417e4051816e034a025c051068a0d0409780e100ca012c02e800103f6028a02ec345068205f434486cc8097019409780e100a20d141a083c507860dac0348617035e05f4025816907020174044820304c101a60328319025e03840288341078a0004034818b00960e040f58001045a0342034c159029615ea032c05106820f141ba836b00ca190c26d8221045e0002032c12f01c201441a2834100e2059c0be8185000205640a580ae80bb05740a680af000216fc07d817d041e0314060809280a304bc1ae8051057e062a028c12f06ba06bc08d805100c2019403785cd02960564135813900020bac0f44051836204bc02e858b00a20fda02ec12f06ba09ac032811b00de17340ac81af0272000402e80ba80cb046c03785cd025e0d740d7826b06ee0dac032829300d2000408080ff02960564300406980ca06c4097825907ee162a032c06f0236052c0ac812f06ba06bc1bb836b00ca00b424782bb06660b5a032c139025e0d7413581af039e01a40d280ef00ca1a7c0b685c706661812037c1b102960564097815b035e09d41908003011a033c305866f01de03fc037810f018d01f61da807d0761033e0d2812f06ba09ac09c837506d6033c1d886fb0729033e097835d04d604e40308394811b04bc1ae826b036205640ad81a5035e04e4190837506d602342af8717075a0184034816f002e043c067408d86ee04bc1ae826b07f204740d881a506ea0dac04683b1042201f2046c3cb034a06bc097835d027201840348235057e06240b6808c823b06c40d2837506d61b8c03e86d8823704bc15b835c8107046c1ba86fb03ee020a08dc3410df607dc076837504460274059836b02e5045e001847b07da14740238117085e0c840274117822e037c08d83ed0011046e18e8504822f000c23d410582261cc207ec5cf078a1c6207dc2030bd903de18f831d0b7501c61a0838106b2110a010c0710041035608a80da81470354097837706d6028c21f804b0702192400b40d581aa0d0430c813903d9020e1b5809d02fa185c07b8377016e02cc11185d1010605e41a082250c32017c011827d060e0bbc035830481ef185c0be804b0166088c2e88179068207b430c40f18dba0a1c203408982fa02240bc40dd863a013a041c09d01ba0c5c04140a3800a004c05c82f101460eea06ac1cb01a902ee05d83ba81d70aa4133833881d30d342f940db8232065a06ac1250239034e23a83d5090d0096012813a819b0c7400440b3839604f2051c3d9046e1a7403486fe81070c4c36e82d101aa07bc07b8673028e1b2203fc03d0d0101b61a780a280d701ac1c2403380720c7c00c402f800601fc041803900660ffc18f8441005e01b4260408380720c7c22c4033806601fe01c81af005f080c0174059872e187c2108059046900ce0198462807300e400c40418442040a01cc31d005500ce1ff843c8063080c01b819c805704dc004c009009e00e4015851f0a46081c041402b8012013c01c84ba8013000c06d80090062013c01c802b0002075c04a85d702621192018c0090056000406d8039009e124c10384788013036c173807f0072013c074800903ae025401880b3020a15dc11f8219033e187c01980cd031606141de804102de16342eb846501a6099c011801705d60f5a066c44f0de20c4a019c5fd081e1b742eb80cd0d4a00cc2cb40b38852081c2184031812a0b9c20880b70dba0c4c18b85d70cb2092c07b80fd0cea1cf400e8408801301fc01c804f005602cc00480f10062108c07584ce81e300e402784d0816701fc01c804f09a202cc07884388167041405940f1847a17f410c861f099d03a606d80e90072013c1f480cd08f103a601c804f08b5036e027803901b612140eb80950d4e13fa06dc04f007212fa059c04f0072108a03fc00300fe00ac0278039016600042788313064a13cc31b855b09d9033636e82e70d4e18fc1438099081102ce0278039005601fc2798317019a13ba03fc04f005613a401cc00300fe036c059841f0072120206dc00300fe02cc23f81d7012a1a9c27a4083808e13ea03fc00300fe02cc1aa825f01d2036c11781c90106175a074c0fb023602ca03fc0b301b6072402780e9083e01fc24d83170e6e036424883250ab60cf2074c0b30236122a06dc0db01660d540eb825f012a175c08b40db809e00ac06d80f101f6048c1aa825f03c20dc418b841d091a175c04a80e88247) (ReplayFast.packedGroup 6 0x3c00d8017063a0ddc00a80710016004c2aa8434802b007400a8017803a003c0018016803b00741b580b7003a008c0128046803b00740118003090e06dc023401d80960072011c531004e141a00ec01d000600a401580230d7e0142015c027088100a600e801b0a0a009e05b80258aae0f52011c1d7012a001c01180b7004a13741bb84e8804b032c2fe401d8006008c00d801d090e0ddc05b8505088203cc26e4023803607e405b8023004a000c113860f04121b8c35182230c5a120c085805100fa14ac1ff83e4804b008c283853108960da4003852c8047117c047402181ba047c1b4800303aa11f200fc465000e111a00dc01b06ea0de425a401d8a56001c224401b8006003c1ba801785ce006c08a8029004a0be2009c00306ee11aa008c0850cf9002e323847a800b0044025800b0022004c00285268027011c00b831d0025005e1ab811f00120c7c009c3710a51004600580110026011c27e8015811a0752009c37700260dc4299401387fe0dc42264011800611dc1b8848c8017143c1b88534800f001c18e802b063e001e00383ff0006122a003c3ff00060d4c023800700160c7c2438459000602dc18f855701a5002e01c841d040e106a003c0df07fe0d5c08f8009063a000c0a98474800b0c7c00e800701b20014007801f0026002c1de834707461cfc00b80c1062e00442dc831d0ab90046373816b074616e42ee85e102921b0402484d8800f007400583bd001e007c00982e7062e001c00a802d080d002e007801f003a004402c8003001a0b9c0118027062e00b40bd83ef03a6002c00e800d07de017c04580210bc100b608a806c802b0014007801d003e004c00682e7063a0a2c06a86fb0029009e0118005001e007400f8013001a0e8c1c685b9068e1cfc00b831d00ca02a2011c00f003e0074009800707460e3439f80b4800f003c006801d003e004c008805902f60fbc002800305ce0c742eb80d50102074a002c00d001e007c00e801100b20b9c0018007000a074c0114011803a150c03481b50022011430a4011801e007400f801300b6003418b831d055a1ccc00883dd0b560dea009c00301110046013801d0a860c7418b801100b600341568017005a1734009402d85ce18241c1808b0e1d009e00e854300b60f3c37183a7034e101412382050b25007e00e801f063e010200fc31d063e007a011c17b0791007e18b801d001e05c40f98103004e08cc2cc809100ba03f200ac06f002900760078001063e007c00e4021866a01e200fc64104420cac19a83330c8a08c40d384d9021a152a009c013050202d200ec2e700f614f418e801d036a01cc07b85d6803b0c7401080fa802b0b9c00b804d06fd0036006801d077a175c04c82e7001e005401880fb025a02f40114015802a003c000401d802a003c0d78000802b0c7418b801106f20072008c01500210076006801d0a8602d400e8203001a175c00e854304b6029c143831d037a007a00ec00f003a007c016803b007e0ef403580fd02a21a82016c00d062e0c74173802d00221092016c037001a0c7414385d704b6029c17386c3001e0a7403a85fb041a1c041f7401f801a175c04c82e70d8618fc18f831d001e1c5400f80e1032e096c0b5816f016a074c16582870ca6154c059803702be06c402b83d2803b00342eb82e70c7e0c7c18e80bf003a05540cb816f016a008e1438300803b0ef40a780e0801b0b9c31f831f063a003c133800d062e004400e82950601007605880f9002e0c1c07e805280230d3c0b780ce801b0c7c18e8009001e0044006826705ce18fc08a8017016202ba006c26704de0b9c006800b0c8a014c1ea82e7012e000c0e9401184ce09bc173800f0022000c00d8115003a002c1b8809703a60884000401d803609bc1738115006e099c18f800f025a101c05886fd07aa032410180bb0c55006e18f80cc80230c7c18e800f052a084400d801d03c6004200ec267052a084400d801d063e0c74007802d007a01fc0d78022805b099c173863f063e0c74203816d032d008e332818f093d0076173863f063e0c7400780e1032e083c1058195047605b434b801680370a54108826705ce18fc18f800f0536008c18b8337003601840f186fd0039008e14a8734803b031c00b401b866e080c01640118b0217bc2dd82590305003e00d800f00221b7417383650ca1004618986dd05a20954149400f8dba02dc00780a30036004417383d5050e025a007c0a30036004417380b7004600741ea8087001e02840784023863a0c7c05b801b05ce175c05280e1032e024c08c8406803b0c7418986dd05a202dc051801b05ce167c367827f0496101c00b868706ca008c00e864b031601dc064400f801e0f22043c31d0146006c00882e7010e175c1f7831f04e202e407084190139028e1bb812f00360b9c2a280e2813b0d4404b800701b5006e0fd809d03960724008831f0d92006c0ab843e813b0274051831d0392004418f8561065a0c4c24b82630041027605181f7013a0c5c08340a38a8601ae18f8548802300440e581cd01ca01ac01f801704a61b72035c0d105ee00441e2838506260c5c304806b03f60524339406b80220f141c5803d01ca072c0e680170ca6034418f831706261a6414783850006028c03580ab015a18a2072c0a501a30c5c36e8011078a0c742ae83850e22)) (q (ReplayFast.packedGroup 3 0x18c1a08067098100460078129001e002c008809f0df60bc41a44011801e1bec1a080030792074c0348203021a00d4008400b800a003c009804f067e000c08f81d50015004e0078377001e000c0278129002604d400a80e700aa0f240e9866b020a035c0624015801e0054027811f0006075423a401586ee003a009c00f009e0554244400f800a011c1b8802f0995002e002845c800f0fb40334005800e001400e800f0016081c00f400b800e0014010801c800f001400e800f05ce104c22980070a72146c06e85d9022a03c2002c00b0186007400283eb064a089c07680b7063e042c31683df0612100a005c003003a) (q (ReplayFast.packedGroup 2 0x3c0068000802f0ddc000401580221342009c039094900460028032800f0c7c007400386f200060018005000212da001c003000a026a001c00500060d0422a8007001f001400c40018002002e007804b001e00440058209044e183c1ba81f701e9002e007837700160c742554011801e020c2b2800f0022) (ReplayFast.packedGroup 1 0xc00b800f063a00140038009023e003400080110026108c2678439008612ea000c00500020ddc0058014801b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12471 : (runProg 5 (evenMask 217) (s12471,get4 s12471 0) p12471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h60 h61 h64 h76 h84 h94 h107 h110 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u124 := (R u60 Z3071 60)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have u59 := (R (R (R u60 (R (R (R Z3093 u28 28) u52 52) u58 58) 60) u64 64) u188 188)
  have u44 := (R (R (R u60 (R (R (R Z3097 u28 28) u52 52) u58 58) 60) u64 64) u188 188)
  have u108 := (R u44 Z2242 44)
  have u42 := (R u60 (R u48 (R u44 Z2254 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2259 44) 48) 60)
  have u49 := (R u59 (R u57 Z2939 57) 59)
  have u41 := (R u59 (R u57 Z2940 57) 59)
  have u25 := (R u59 (R u57 Z2941 57) 59)
  have u123 := (R u59 Z3018 59)
  have u63 := (R u60 (R u59 (R u57 Z3019 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3020 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3022 57) 59) 60)
  have good : Claims4 f s12471 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u84 (R u76 Z1434 76) 84),(R Z4376 u36 36),(R u1 Z18 1)⟩,⟨(R u65 Z415 65),Z1762,(R Z5368 u51 51),(R u65 Z415 65)⟩,⟨(R u71 Z751 71),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R Z5667 u36 36) u42 42) u51 51),(R u71 Z751 71)⟩,⟨Z1114,(R (R (R (R Z2744 u49 49) u54 54) u61 61) u181 181),Z1114,Z1114⟩⟩,⟨⟨(R u65 Z67 65),Z1583,(R (R Z4954 u27 27) u36 36),(R u65 Z67 65)⟩,⟨(R u76 Z479 76),Z1879,(R (R Z5419 u27 27) u36 36),(R u76 Z479 76)⟩,⟨Z873,(R u126 (R u110 Z2394 110) 126),(R (R Z5712 u42 42) u51 51),Z873⟩,⟨Z1197,Z2860,Z1197,Z1197⟩⟩,⟨⟨Z247,(R Z1653 u94 94),(R (R Z5248 u36 36) u42 42),Z247⟩,⟨(R u76 Z577 76),(R Z1973 u118 118),(R (R (R Z5468 u27 27) u42 42) u51 51),(R u76 Z577 76)⟩,⟨(R u84 Z952 84),(R u121 Z2538 121),Z6937,(R u84 Z952 84)⟩,⟨(R u121 Z1265 121),(R (R Z2928 u118 118) u128 128),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u71 Z326 71),Z1718,(R Z5324 u27 27),(R u71 Z326 71)⟩,⟨Z653,(R Z2080 u112 112),(R Z5592 u36 36),Z653⟩,⟨Z1023,(R u116 Z2645 116),Z1023,Z1023⟩,⟨(R Z1338 u122 122),(R Z4196 u27 27),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z1472 u25 25) u30 30) u61 61) u157 157),(R (R Z4476 u36 36) u42 42),(R u65 Z23 65)⟩,⟨(R u65 Z424 65),Z1794,(R Z5378 u42 42),(R u65 Z424 65)⟩,⟨(R u76 Z796 76),(R (R (R (R Z2318 u41 41) u46 46) u61 61) u173 173),(R Z5681 u36 36),(R u76 Z796 76)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z2769 u118 118) u125 125),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z71 65),Z1588,(R Z4996 u36 36),(R u65 Z71 65)⟩,⟨Z483,Z1909,(R (R Z5443 u27 27) u36 36),Z483⟩,⟨(R u84 Z894 84),(R u107 Z2438 107),(R (R Z5763 u42 42) u51 51),(R u84 Z894 84)⟩,⟨Z1212,Z2868,Z1212,Z1212⟩⟩,⟨⟨Z289,(R (R Z1658 u94 94) u128 128),(R (R Z5272 u42 42) u51 51),Z289⟩,⟨(R (R u76 Z594 76) u108 108),(R u71 Z2013 71),(R Z5482 u27 27),(R (R u76 Z594 76) u108 108)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u121 Z2547 121),(R Z7128 u28 28),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u121 Z1274 121),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z331 71),Z1741,Z5336,(R u71 Z331 71)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u121 Z2117 121),(R Z5611 u42 42),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1051,(R u116 Z2695 116),Z1051,Z1051⟩,⟨(R Z1389 u123 123),Z4292,(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1495 u94 94) u125 125),(R Z4692 u63 63),(R u65 Z31 65)⟩,⟨(R u65 Z431 65),(R u107 Z1808 107),(R Z5396 u63 63),(R u65 Z431 65)⟩,⟨(R u65 Z843 65),Z2332,(R (R Z5693 u36 36) u51 51),(R u65 Z843 65)⟩,⟨(R u71 Z1165 71),Z2828,(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1594,(R Z5042 u51 51),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u107 (R u76 Z523 76) 107),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z5449 u27 27) u36 36) u51 51),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u84 Z904 84),Z2443,(R (R (R Z5782 u42 42) u51 51) u63 63),(R u84 Z904 84)⟩,⟨(R u84 Z1220 84),Z2874,(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z317 7),(R u65 Z1695 65),(R Z5304 u51 51),(R u7 Z317 7)⟩,⟨(R (R u76 Z598 76) u108 108),(R u71 Z2021 71),(R (R Z5498 u27 27) u63 63),(R (R u76 Z598 76) u108 108)⟩,⟨(R u84 Z1008 84),Z2556,(R Z7444 u28 28),(R u84 Z1008 84)⟩,⟨(R u121 Z1280 121),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z362 71),Z1753,Z5348,(R u71 Z362 71)⟩,⟨Z689,(R u121 (R u107 Z2125 107) 121),Z5639,Z689⟩,⟨Z1058,(R u116 (R u84 Z2702 84) 116),Z1058,Z1058⟩,⟨Z1421,(R (R Z4329 u27 27) u42 42),Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1553,(R Z4940 u36 36),(R u1 Z43 1)⟩,⟨(R u76 Z470 76),(R u116 Z1856 116),(R Z5409 u51 51),(R u76 Z470 76)⟩,⟨(R u65 Z854 65),(R u126 (R u110 Z2382 110) 126),(R (R Z5698 u36 36) u51 51),(R u65 Z854 65)⟩,⟨(R u71 Z1172 71),Z2854,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1604,(R Z5216 u27 27),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u107 Z535 107),Z1957,(R (R Z5454 u27 27) u42 42),(R u107 Z535 107)⟩,⟨Z909,(R u48 (R u44 Z2459 44) 48),(R (R Z5856 u51 51) u63 63),Z909⟩,⟨(R u84 Z1225 84),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u71 Z321 71),(R u65 Z1703 65),(R (R Z5317 u27 27) u42 42),(R u71 Z321 71)⟩,⟨Z618,(R u48 Z2044 48),(R Z5526 u36 36),Z618⟩,⟨(R u116 (R u84 Z1014 84) 116),(R u116 Z2590 116),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z3868,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z369 71),Z1758,(R Z5357 u36 36),(R u71 Z369 71)⟩,⟨(R u71 Z742 71),(R (R Z2186 u108 108) u122 122),(R (R Z5658 u36 36) u51 51),(R u71 Z742 71)⟩,⟨Z1075,(R u116 (R u84 Z2711 84) 116),Z1075,Z1075⟩,⟨(R u76 Z1426 76),(R Z4340 u27 27),(R u76 Z1426 76),(R u76 Z1426 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u84 (R u76 Z1437 76) 84),(R Z4404 u51 51),(R u65 Z20 65)⟩,⟨(R u65 Z418 65),Z1764,Z5369,(R u65 Z418 65)⟩,⟨Z758,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R Z5668 u36 36) u42 42),Z758⟩,⟨(R Z1123 u94 94),Z2758,(R Z1123 u94 94),(R Z1123 u94 94)⟩⟩,⟨⟨(R u65 Z68 65),Z1584,(R Z4960 u27 27),(R u65 Z68 65)⟩,⟨(R u76 Z480 76),Z1898,(R (R Z5431 u27 27) u36 36),(R u76 Z480 76)⟩,⟨Z882,(R (R u110 Z2396 110) u112 112),(R Z5738 u51 51),Z882⟩,⟨Z1202,Z2862,Z1202,Z1202⟩⟩,⟨⟨Z267,(R (R Z1654 u94 94) u128 128),(R Z5250 u36 36),Z267⟩,⟨(R u76 Z578 76),(R u71 Z2007 71),(R (R Z5469 u27 27) u42 42),(R u76 Z578 76)⟩,⟨Z969,(R u121 Z2541 121),(R Z6992 u28 28),Z969⟩,⟨(R u121 Z1268 121),(R u121 Z2961 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u71 Z327 71),Z1731,(R (R Z5326 u27 27) u63 63),(R u71 Z327 71)⟩,⟨Z654,(R Z2081 u112 112),(R (R Z5593 u36 36) u51 51),Z654⟩,⟨Z1032,(R u116 Z2649 116),Z1032,Z1032⟩,⟨(R (R Z1339 u94 94) u122 122),Z4212,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1484,(R Z4492 u36 36),(R u65 Z28 65)⟩,⟨(R u65 Z427 65),(R u107 Z1799 107),(R (R Z5381 u42 42) u63 63),(R u65 Z427 65)⟩,⟨Z798,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z5682 u36 36) u51 51),Z798⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z2770 u118 118) u125 125),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1589,(R (R Z4997 u36 36) u51 51),(R u71 (R u65 Z115 65) 71)⟩,⟨Z486,Z1914,(R (R (R Z5444 u27 27) u36 36) u42 42),Z486⟩,⟨(R u84 Z901 84),(R u107 Z2439 107),(R (R Z5774 u42 42) u51 51),(R u84 Z901 84)⟩,⟨(R u84 Z1213 84),Z2869,(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨Z292,(R u65 Z1689 65),(R (R Z5276 u42 42) u63 63),Z292⟩,⟨(R (R u76 Z595 76) u108 108),(R u71 Z2016 71),(R (R Z5494 u27 27) u51 51),(R (R u76 Z595 76) u108 108)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u121 Z2548 121),Z7295,(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u121 Z1276 121),Z3257,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z332 71),Z1744,(R Z5340 u36 36),(R u71 Z332 71)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R u121 Z2119 121),(R (R Z5612 u42 42) u51 51),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1053,(R u116 (R u84 Z2696 84) 116),Z1053,Z1053⟩,⟨(R Z1390 u123 123),(R Z4316 u27 27),(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1496 u94 94) u125 125),(R (R Z4708 u51 51) u63 63),(R u65 Z32 65)⟩,⟨Z436,Z1814,(R Z5403 u51 51),Z436⟩,⟨(R u65 Z845 65),Z2336,(R Z5694 u36 36),(R u65 Z845 65)⟩,⟨(R u71 Z1167 71),Z2829,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z1595,(R Z5193 u27 27),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u76 Z525 76),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z5450 u27 27) u36 36),(R u76 Z525 76)⟩,⟨(R u84 Z905 84),(R u107 Z2444 107),(R Z5823 u51 51),(R u84 Z905 84)⟩,⟨(R u84 Z1221 84),Z2875,(R u84 Z1221 84),(R u84 Z1221 84)⟩⟩,⟨⟨(R u71 Z318 71),(R u65 Z1698 65),(R (R Z5306 u51 51) u63 63),(R u71 Z318 71)⟩,⟨Z599,(R u71 Z2022 71),(R (R (R Z5502 u27 27) u51 51) u63 63),Z599⟩,⟨(R u116 (R u84 Z1009 84) 116),Z2560,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1282,(R (R Z3263 u123 123) u125 125),Z1282,Z1282⟩⟩,⟨⟨(R u71 Z363 71),Z1754,(R Z5352 u36 36),(R u71 Z363 71)⟩,⟨(R u110 Z696 110),(R u121 Z2126 121),(R Z5642 u63 63),(R u110 Z696 110)⟩,⟨Z1070,(R u116 Z2704 116),Z1070,Z1070⟩,⟨(R u84 Z1422 84),(R (R Z4330 u27 27) u42 42),(R u84 Z1422 84),(R u84 Z1422 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1580,(R Z4942 u42 42),(R u65 Z62 65)⟩,⟨Z472,(R u116 Z1860 116),(R (R Z5411 u51 51) u63 63),Z472⟩,⟨(R u65 Z856 65),(R u126 (R u110 Z2384 110) 126),(R (R (R Z5701 u36 36) u51 51) u63 63),(R u65 Z856 65)⟩,⟨(R u71 Z1174 71),Z2855,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1605,(R (R Z5217 u27 27) u51 51),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u107 Z538 107),(R u110 Z1961 110),(R Z5458 u27 27),(R u107 Z538 107)⟩,⟨Z915,(R u48 (R u44 Z2472 44) 48),(R Z5861 u63 63),Z915⟩,⟨(R u84 Z1226 84),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩,⟨⟨(R u71 Z322 71),(R u65 Z1704 65),(R Z5321 u27 27),(R u71 Z322 71)⟩,⟨Z646,Z2046,(R Z5587 u36 36),Z646⟩,⟨(R u116 (R u84 Z1015 84) 116),(R u116 Z2602 116),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1322,(R Z4064 u27 27),Z1322,Z1322⟩⟩,⟨⟨(R u71 Z370 71),Z1759,(R Z5360 u36 36),(R u71 Z370 71)⟩,⟨(R u71 Z745 71),(R u107 Z2226 107),(R (R Z5662 u36 36) u63 63),(R u71 Z745 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R u116 Z2713 116) u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z4356 u27 27),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1447,(R (R Z4473 u36 36) u42 42),(R u65 Z21 65)⟩,⟨(R u65 Z421 65),Z1792,(R Z5376 u42 42),(R u65 Z421 65)⟩,⟨(R u48 Z774 48),(R (R u107 Z2241 107) u123 123),(R (R Z5669 u36 36) u42 42),(R u48 Z774 48)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z2766 u118 118) u125 125),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z69 65),Z1585,(R (R Z4992 u36 36) u42 42),(R u65 Z69 65)⟩,⟨(R u76 Z481 76),Z1903,(R Z5437 u27 27),(R u76 Z481 76)⟩,⟨(R u84 Z891 84),Z2401,(R Z5742 u63 63),(R u84 Z891 84)⟩,⟨(R u84 Z1209 84),Z2865,(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩,⟨⟨Z285,(R (R Z1655 u94 94) u128 128),(R Z5252 u36 36),Z285⟩,⟨(R u76 Z583 76),(R u71 Z2010 71),(R (R Z5470 u27 27) u42 42),(R u76 Z583 76)⟩,⟨(R u84 Z997 84),(R u121 Z2542 121),Z7059,(R u84 Z997 84)⟩,⟨(R u121 Z1270 121),(R u121 Z2962 121),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨(R u71 Z329 71),Z1739,(R Z5328 u36 36),(R u71 Z329 71)⟩,⟨Z657,(R Z2082 u112 112),(R Z5594 u36 36),Z657⟩,⟨Z1038,Z2655,Z1038,Z1038⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z4236 u51 51),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1485,(R Z4504 u36 36),(R u65 Z29 65)⟩,⟨(R u65 Z428 65),(R u107 Z1802 107),(R Z5392 u51 51),(R u65 Z428 65)⟩,⟨(R u76 Z801 76),(R (R (R (R Z2320 u41 41) u46 46) u61 61) u173 173),(R Z5683 u36 36),(R u76 Z801 76)⟩,⟨(R u71 Z1158 71),(R Z2771 u125 125),(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1591,(R Z4998 u36 36),(R u71 (R u65 Z125 65) 71)⟩,⟨Z491,Z1919,(R (R Z5446 u27 27) u36 36),Z491⟩,⟨(R u84 Z902 84),(R u107 Z2440 107),(R (R Z5778 u42 42) u63 63),(R u84 Z902 84)⟩,⟨Z1217,Z2872,Z1217,Z1217⟩⟩,⟨⟨Z294,(R u65 Z1692 65),(R Z5287 u51 51),Z294⟩,⟨(R (R u76 Z596 76) u108 108),(R u71 Z2018 71),(R Z5495 u27 27),(R (R u76 Z596 76) u108 108)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u121 Z2550 121),Z7298,(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u121 Z1277 121),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u71 Z333 71),Z1746,(R Z5342 u42 42),(R u71 Z333 71)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R u121 (R u107 Z2121 107) 121),Z5626,(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1054,(R u116 Z2698 116),Z1054,Z1054⟩,⟨(R Z1391 u123 123),(R Z4320 u27 27),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1497 u94 94) u125 125),(R Z4925 u36 36),(R u65 Z33 65)⟩,⟨Z440,(R u116 Z1847 116),Z5405,Z440⟩,⟨(R u65 Z847 65),(R Z2347 u125 125),(R Z5695 u36 36),(R u65 Z847 65)⟩,⟨(R u71 Z1169 71),Z2852,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z1600,(R Z5196 u36 36),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u107 (R u76 Z526 76) 107),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z5451 u27 27) u36 36),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u84 Z906 84),(R u107 Z2446 107),(R (R Z5831 u51 51) u63 63),(R u84 Z906 84)⟩,⟨Z1222,Z2876,Z1222,Z1222⟩⟩,⟨⟨(R u71 Z319 71),(R u65 Z1700 65),(R (R Z5315 u27 27) u36 36),(R u71 Z319 71)⟩,⟨Z609,(R u71 Z2023 71),(R (R Z5522 u36 36) u42 42),Z609⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58) u178 178),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),Z3319,(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z364 71),Z1755,(R (R Z5353 u36 36) u42 42),(R u71 Z364 71)⟩,⟨(R u71 Z739 71),(R u121 Z2128 121),(R (R Z5653 u36 36) u42 42),(R u71 Z739 71)⟩,⟨Z1072,(R u116 (R u84 Z2705 84) 116),Z1072,Z1072⟩,⟨(R u76 Z1423 76),(R (R Z4331 u27 27) u42 42),(R u76 Z1423 76),(R u76 Z1423 76)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1581,(R Z4947 u51 51),(R u65 Z65 65)⟩,⟨Z476,(R Z1866 u108 108),Z5412,Z476⟩,⟨Z859,(R u126 (R u110 Z2391 110) 126),(R (R Z5706 u36 36) u63 63),Z859⟩,⟨(R u71 Z1175 71),Z2856,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5221 u27 27) u63 63),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u76 Z573 76),(R u110 Z1965 110),(R (R Z5465 u27 27) u42 42),(R u76 Z573 76)⟩,⟨(R u84 Z945 84),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z6892,(R u84 Z945 84)⟩,⟨Z1228,(R (R (R Z2902 u54 54) u64 64) u184 184),Z1228,Z1228⟩⟩,⟨⟨(R u71 Z324 71),Z1706,(R (R Z5322 u27 27) u51 51),(R u71 Z324 71)⟩,⟨Z647,(R Z2077 u112 112),(R (R Z5588 u36 36) u42 42),Z647⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z2611 u118 118) u122 122),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z4076 u36 36),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩⟩,⟨⟨Z386,Z1760,(R (R Z5362 u36 36) u63 63),Z386⟩,⟨(R u71 Z746 71),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z5664 u36 36) u42 42),(R u71 Z746 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R (R Z2740 u49 49) u54 54) u61 61) u181 181),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u84 Z1431 84),(R Z4360 u27 27),(R u84 Z1431 84),(R u84 Z1431 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z1470 u25 25) u30 30) u61 61) u157 157),(R (R Z4475 u36 36) u42 42),(R u65 Z22 65)⟩,⟨(R u65 Z422 65),(R u107 Z1793 107),(R (R Z5377 u42 42) u51 51),(R u65 Z422 65)⟩,⟨(R u76 Z790 76),(R (R (R (R Z2316 u41 41) u46 46) u61 61) u173 173),(R (R (R Z5671 u36 36) u42 42) u63 63),(R u76 Z790 76)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z2767 u118 118) u125 125),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z70 65),Z1586,(R Z4994 u36 36),(R u65 Z70 65)⟩,⟨(R u76 Z482 76),Z1908,(R (R Z5438 u27 27) u51 51),(R u76 Z482 76)⟩,⟨(R u84 Z892 84),(R u48 Z2405 48),(R Z5762 u42 42),(R u84 Z892 84)⟩,⟨Z1210,Z2866,Z1210,Z1210⟩⟩,⟨⟨Z287,(R (R Z1656 u94 94) u128 128),(R (R Z5257 u36 36) u63 63),Z287⟩,⟨(R u76 Z593 76),(R u71 Z2012 71),(R (R (R Z5472 u27 27) u42 42) u63 63),(R u76 Z593 76)⟩,⟨(R u84 Z999 84),(R u121 Z2544 121),Z7073,(R u84 Z999 84)⟩,⟨(R u121 Z1271 121),(R u121 Z2963 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u71 Z330 71),Z1740,(R Z5335 u51 51),(R u71 Z330 71)⟩,⟨Z663,(R u121 (R u107 Z2112 107) 121),(R Z5595 u36 36),Z663⟩,⟨Z1041,(R Z2665 u123 123),Z1041,Z1041⟩,⟨Z1384,Z4272,Z1384,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1487,Z4684,(R u65 Z30 65)⟩,⟨(R u65 Z430 65),(R u107 Z1805 107),Z5393,(R u65 Z430 65)⟩,⟨(R Z808 u112 112),(R u110 Z2325 110),(R (R Z5686 u36 36) u63 63),(R Z808 u112 112)⟩,⟨(R u71 Z1163 71),Z2825,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1592,(R Z4999 u36 36),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u76 Z522 76),Z1923,(R (R Z5448 u27 27) u36 36),(R u76 Z522 76)⟩,⟨(R u84 Z903 84),Z2441,(R (R Z5780 u42 42) u51 51),(R u84 Z903 84)⟩,⟨(R u84 Z1219 84),Z2873,(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨Z295,(R u65 Z1694 65),Z5300,Z295⟩,⟨(R (R u76 Z597 76) u108 108),(R u71 Z2019 71),(R Z5496 u27 27),(R (R u76 Z597 76) u108 108)⟩,⟨(R u84 Z1007 84),(R u121 Z2551 121),(R Z7353 u28 28),(R u84 Z1007 84)⟩,⟨(R u121 Z1279 121),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z361 71),Z1752,(R Z5347 u51 51),(R u71 Z361 71)⟩,⟨(R u110 Z685 110),(R u121 (R u107 Z2123 107) 121),(R Z5638 u51 51),(R u110 Z685 110)⟩,⟨Z1056,(R u116 (R u84 Z2699 84) 116),Z1056,Z1056⟩,⟨(R Z1392 u123 123),(R Z4328 u27 27),(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z1498 u94 94) u125 125),(R Z4937 u27 27),(R u65 Z34 65)⟩,⟨(R u76 Z469 76),(R u116 Z1850 116),(R Z5408 u51 51),(R u76 Z469 76)⟩,⟨(R u65 Z849 65),(R u126 (R u110 Z2380 110) 126),(R (R Z5697 u36 36) u63 63),(R u65 Z849 65)⟩,⟨(R u71 Z1171 71),Z2853,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z1603,(R (R Z5210 u27 27) u36 36),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u107 (R u76 Z529 76) 107),(R u110 Z1955 110),(R (R (R Z5453 u27 27) u36 36) u63 63),(R u107 (R u76 Z529 76) 107)⟩,⟨Z908,(R Z2451 u112 112),(R Z5854 u51 51),Z908⟩,⟨Z1223,Z2888,Z1223,Z1223⟩⟩,⟨⟨(R u71 Z320 71),(R u65 Z1701 65),(R Z5316 u27 27),(R u71 Z320 71)⟩,⟨Z615,Z2024,(R Z5524 u36 36),Z615⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58) u178 178),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),Z3384,(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z368 71),Z1757,(R Z5355 u36 36),(R u71 Z368 71)⟩,⟨(R u71 Z740 71),(R u110 Z2180 110),(R Z5657 u36 36),(R u71 Z740 71)⟩,⟨Z1074,(R u116 (R u84 Z2708 84) 116),Z1074,Z1074⟩,⟨(R u84 Z1425 84),(R (R Z4332 u27 27) u42 42),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1582,Z4948,(R u65 Z66 65)⟩,⟨(R u76 Z478 76),Z1871,(R Z5414 u63 63),(R u76 Z478 76)⟩,⟨Z864,(R u126 (R u110 Z2393 110) 126),(R Z5711 u42 42),Z864⟩,⟨Z1182,Z2859,Z1182,Z1182⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5223 u36 36),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u76 Z575 76),(R u110 Z1968 110),(R (R Z5467 u27 27) u42 42),(R u76 Z575 76)⟩,⟨(R u84 Z948 84),(R u121 Z2535 121),Z6923,(R u84 Z948 84)⟩,⟨Z1232,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z1232,Z1232⟩⟩,⟨⟨(R u71 Z325 71),Z1712,(R Z5323 u27 27),(R u71 Z325 71)⟩,⟨Z652,(R Z2078 u112 112),(R Z5590 u36 36),Z652⟩,⟨(R u84 Z1017 84),(R u116 Z2642 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z4104 u51 51),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),Z1761,(R Z5363 u42 42),(R u1 Z392 1)⟩,⟨(R u71 Z748 71),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R Z5666 u36 36) u42 42),(R u71 Z748 71)⟩,⟨Z1105,(R (R (R (R Z2741 u49 49) u54 54) u61 61) u181 181),Z1105,Z1105⟩,⟨(R u76 Z1432 76),(R (R Z4368 u27 27) u63 63),(R u76 Z1432 76),(R u76 Z1432 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12471 ok12471)
