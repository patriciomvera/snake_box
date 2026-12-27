import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s38608 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 720657308937617428) (lf 90117)) (node (lf 778271) (lf 1080989264223535204) (lf 778271) (lf 778271)) (node (lf 1613957) (lf 8855337975369133785142) (lf 1613957) (lf 1613957)) (node (lf 1630363545429098538) (lf 1130534358286712852) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9731907717) (lf 900805696441352220) (lf 999900282681540634) (lf 9731907717)) (node (lf 127005875298467) (lf 8855401009271242670104) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 1117015860944044090) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011731607728) (lf 138000521019440) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14027202705) (lf 1116992772475125814) (lf 936856486981271620) (lf 14027202705)) (node (lf 7449485359) (lf 9150485866255372320796) (lf 7449485359) (lf 7449485359)) (node (lf 135804653068439) (lf 963880279876485192) (lf 135804653068439) (lf 135804653068439)) (node (lf 3350935) (lf 693629114103578632) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462613) (lf 8456241163) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 1008905279020417076) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321425) (lf 8855473106447699329120) (lf 15101321425) (lf 15101321425)) (node (lf 3391797) (lf 7453151215494289850380) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138823) (lf 3187075) (lf 999880487445512212) (lf 1138823)) (node (lf 123705863938193) (lf 1117021359777448042) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436416071) (lf 8855446061760190873654) (lf 5436416071) (lf 5436416071)) (node (lf 15906726061) (lf 1130496975293464602) (lf 15906726061) (lf 15906726061))) (node (node (lf 80999653353768227677749252) (lf 94561892663307) (lf 8191102054232423186464) (lf 80999653353768227677749252)) (node (lf 101166211170440) (lf 9150666008041444212760) (lf 101166211170440) (lf 101166211170440)) (node (lf 62128917192777) (lf 136347898544186) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859763) (lf 138003608223814) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 123154631229498) (lf 1071971067906097222) (lf 1220629)) (node (lf 62126769446957) (lf 9150611967044938924060) (lf 62126769446957) (lf 62126769446957)) (node (lf 2039961) (lf 1035937873914544200) (lf 2039961) (lf 2039961)) (node (lf 3260687) (lf 7231862342004387381256) (lf 3260687) (lf 3260687))) (node (node (lf 12416458905) (lf 981902375571374166) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 900818889976905780) (lf 16711622809) (lf 16711622809)) (node (lf 15772459235) (lf 9150639029324633423974) (lf 15772459235) (lf 15772459235)) (node (lf 3440961) (lf 693631313126834188) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 702645114081869848) (lf 747680006213517334) (lf 1409392645)) (node (lf 15235080355) (lf 8855139800492854706200) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 125351036977210) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 110621361578709332567638062) (lf 1130514567882424352) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 647215) (lf 98965106720820) (lf 999900283084193824) (lf 647215)) (node (lf 1053936882281627786) (lf 819740898383806492) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15101206673) (lf 117656200593472) (lf 15101206673) (lf 15101206673)) (node (lf 16577650871) (lf 828739306377019400) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312389) (lf 136347495383051) (lf 10537312389) (lf 10537312389)) (node (lf 3691421747) (lf 981879282807029804) (lf 3691421747) (lf 3691421747)) (node (lf 1126020317460381850) (lf 8486529212276024311894) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522841) (lf 7231916385199915925512) (lf 3522841) (lf 3522841))) (node (node (lf 119857170497674) (lf 1008926172358901850) (lf 119857170497674) (lf 119857170497674)) (node (lf 8523309103) (lf 1026919679543509044) (lf 8523309103) (lf 8523309103)) (node (lf 125909249589412) (lf 1130496974085505032) (lf 125909249589412) (lf 125909249589412)) (node (lf 3293515) (lf 8781397853597086302220) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7231862348606289805445) (lf 1026904287253135384) (lf 828750302701420570) (lf 7231862348606289805445)) (node (lf 15369412773) (lf 1035911484024504344) (lf 15369412773) (lf 15369412773)) (node (lf 13624713357) (lf 1026938369496236090) (lf 13624713357) (lf 13624713357)) (node (lf 1974385) (lf 1130511269750145062) (lf 1974385) (lf 1974385))) (node (node (lf 5435957261) (lf 98964502642699) (lf 999900283486847014) (lf 5435957261)) (node (lf 103915460059277) (lf 1116978477548388380) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 1117018059967332416) (lf 14698569875) (lf 14698569875)) (node (lf 140754267504828) (lf 5682272789415183171592) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 819738705199775878) (lf 125351036977163) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 169328347742228) (lf 9150593961442522431532) (lf 169328347742228) (lf 169328347742228)) (node (lf 105785658228184424664121374) (lf 9150612001129799385178) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 999873890375745544) (lf 3309863) (lf 3309863))) (node (node (lf 103914654638221) (lf 119856096591962) (lf 103914654638221) (lf 103914654638221)) (node (lf 1017928978064244931) (lf 1053942375476838454) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1108016365720846502) (lf 1130500272888872972) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440993) (lf 8191264172823892541452) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3359091) (lf 6272631656766815633428) (lf 155659)) (node (lf 35736342732825) (lf 125352782102539) (lf 35736342732825) (lf 35736342732825)) (node (lf 47834058006599) (lf 8265105215404137693238) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411962059) (lf 1130494776001740822) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7379382255801213173892) (lf 1008892087766876188) (lf 1071941381092065306) (lf 7379382255801213173892)) (node (lf 12416508069) (lf 981868290106933272) (lf 12416508069) (lf 12416508069)) (node (lf 7449731143) (lf 1080989262411497530) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 1130534360165761072) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 4295442439) (lf 114361557975110) (lf 1812111379)) (node (lf 385063) (lf 8486484144393913319452) (lf 385063) (lf 385063)) (node (lf 2040023) (lf 9150566955237920948296) (lf 2040023) (lf 2040023)) (node (lf 3211529) (lf 6125039683181291503624) (lf 3211529) (lf 3211529))) (node (node (lf 10805780631) (lf 981894679258415176) (lf 10805780631) (lf 10805780631)) (node (lf 1107986675685277846) (lf 1116991671687921716) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 17248821457) (lf 1053965466563592288) (lf 17248821457) (lf 17248821457)) (node (lf 3522869) (lf 5903633720499123699724) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3383707) (lf 6051252714582900473878) (lf 1204363)) (node (lf 123156108116112) (lf 1117024658312331376) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535120437257) (lf 8855464076158700388406) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941733) (lf 137999044624410) (lf 1941733) (lf 1941733))) (node (node (lf 10537279629) (lf 981879282806915083) (lf 765699902281170976) (lf 10537279629)) (node (lf 32438747504683) (lf 8412490002516081475612) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716473473078771728) (lf 1026930672914726976) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8523817079) (lf 1130534361910591562) (lf 8523817079) (lf 8523817079))) (node (node (lf 29138736029701) (lf 126450682773511) (lf 29138736029701) (lf 29138736029701)) (node (lf 11216124826914795126800) (lf 1035913684658733084) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1117015867253129368) (lf 1080973870188331080) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3195157) (lf 6272640657369000624136) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 1008923973604081750) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 8412697181293080428596) (lf 12685058221) (lf 12685058221)) (node (lf 15504007363) (lf 1117019159881777254) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 8781343810401557757964) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 819738704125280280) (lf 882806692101259286) (lf 4630683653)) (node (lf 1351717) (lf 8855247886883911794712) (lf 1351717) (lf 1351717)) (node (lf 13893198019) (lf 136347495432250) (lf 13893198019) (lf 13893198019)) (node (lf 132507192090831) (lf 1130494776941264932) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433745) (lf 963869285364187188) (lf 8781532972581023940640) (lf 1433745)) (node (lf 26941055131661) (lf 8412535038512355262492) (lf 26941055131661) (lf 26941055131661)) (node (lf 8855446076609906933904) (lf 1053962166686400576) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17249018103) (lf 7674476113383164837896) (lf 17249018103) (lf 17249018103))) (node (node (lf 1237015) (lf 9329164346) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 1116987273641410604) (lf 3959873587) (lf 3959873587)) (node (lf 191321466421276) (lf 1035945570495938646) (lf 191321466421276) (lf 191321466421276)) (node (lf 3277083) (lf 101164197134344) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 1026940568519524363) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362477601) (lf 9150639001836842729524) (lf 4362477601) (lf 4362477601)) (node (lf 7449927751) (lf 137997836664840) (lf 7449927751) (lf 7449927751)) (node (lf 3244369) (lf 8781415867995595816972) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 1116976279532273688) (lf 747682205236772890) (lf 319495)) (node (lf 8412526040113556504708) (lf 1026904284635594776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906513037) (lf 117656200593466) (lf 15906513037) (lf 15906513037)) (node (lf 7583965233) (lf 1130525563401519142) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288604689) (lf 100064618348598) (lf 8781587019075087368230) (lf 3288604689)) (node (lf 130304007577741) (lf 981870486714056732) (lf 130304007577741) (lf 130304007577741)) (node (lf 1613973) (lf 1117019159478976576) (lf 1613973) (lf 1613973)) (node (lf 17249018097) (lf 6272568599774962565128) (lf 17249018097) (lf 17249018097))) (node (node (lf 963870385950048390) (lf 126453166161984) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101716973625493) (lf 1026915281496997932) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245099727) (lf 1035947769519194202) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309867) (lf 8191291192222633558024) (lf 3309867) (lf 3309867))) (node (node (lf 846764701413228684) (lf 1026943869671735392) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490495683) (lf 900819985864589366) (lf 13490495683) (lf 13490495683)) (node (lf 8121098343) (lf 1130525561656688652) (lf 8121098343) (lf 8121098343)) (node (lf 3391845) (lf 828744804740546580) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 828755799856988180) (lf 548883)) (node (lf 35736342700049) (lf 1080990363735162982) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217785703672605851654) (lf 963870384271835190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234498250) (lf 137998776188950) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 352267) (lf 1080949681536499740) (lf 8781650062872800903194) (lf 352267)) (node (lf 12416508041) (lf 9150593950447406153752) (lf 12416508041) (lf 12416508041)) (node (lf 16040730831) (lf 1080990361923141690) (lf 16040730831) (lf 16040730831)) (node (lf 2056439) (lf 138003608961118) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 109960223064122) (lf 1071971072872398928) (lf 12013707411)) (node (lf 11879702695) (lf 8412724189696705167388) (lf 11879702695) (lf 11879702695)) (node (lf 15101255833) (lf 1008916276150272072) (lf 15101255833) (lf 15101255833)) (node (lf 3178765) (lf 720650711867850760) (lf 3178765) (lf 3178765))) (node (node (lf 88520954912905) (lf 1026930675532202056) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639157) (lf 1008905279020466228) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564843680) (lf 8855473108646722584676) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440955) (lf 675616914617319436) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3539327) (lf 828750302432985110) (lf 1597587)) (node (lf 2885984291) (lf 131950724497520) (lf 2885984291) (lf 2885984291)) (node (lf 14027399365) (lf 8855491097756464660534) (lf 14027399365) (lf 14027399365)) (node (lf 62129856929895) (lf 1130534358689366042) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11611119757) (lf 1080958477897957420) (lf 7453277327278972731424) (lf 11611119757)) (node (lf 90068884532267570048622602) (lf 8043591149838238384156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16174948559) (lf 1117002666804314176) (lf 16174948559) (lf 16174948559)) (node (lf 8523800679) (lf 5460866824533992112136) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516339626131) (lf 128649974464519) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849709) (lf 1116978477951549468) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107521051) (lf 8855419057754612645974) (lf 6107521051) (lf 6107521051)) (node (lf 3211543) (lf 7674593206973476683784) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 1035945568885194763) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362559543) (lf 8412724202890844700724) (lf 4362559543) (lf 4362559543)) (node (lf 8634112179769926238370) (lf 1117024657439916144) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260743) (lf 7231844329804901122060) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 900803497418096664) (lf 1071957876451164182) (lf 11074084997)) (node (lf 11611185315) (lf 8412535036313332006936) (lf 11611185315) (lf 11611185315)) (node (lf 15772246211) (lf 1008916274136809530) (lf 15772246211) (lf 15772246211)) (node (lf 131407411994831) (lf 137999715713060) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1433735) (lf 1026919680415924276) (lf 1071944679626948640) (lf 1433735)) (node (lf 1351106279510458380) (lf 85766202408988) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1761491) (lf 1026943867054456896) (lf 1761491) (lf 1761491)) (node (lf 2056427) (lf 5682263782215928414216) (lf 2056427) (lf 2056427))) (node (node (lf 47832447049751) (lf 117653516058635) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170899) (lf 1053936877918748716) (lf 12148170899) (lf 12148170899)) (node (lf 53332690001999) (lf 1117010363788755030) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211553) (lf 1071957875511640072) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397525) (lf 1035947770391609434) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 1116991672091082804) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 1130534357481406472) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408215) (lf 909828289194442764) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1368199) (lf 810733704162213916) (lf 7674611231267590848538) (lf 1368199)) (node (lf 10847144912192639614982) (lf 1116976278525181976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129756332376204) (lf 1053962166686400570) (lf 129756332376204) (lf 129756332376204)) (node (lf 141303419363505) (lf 1130511270018580522) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805715085) (lf 963870384875814966) (lf 999900283755282474) (lf 10805715085)) (node (lf 8707655931444491223180) (lf 1053928081825726492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641372183) (lf 128651317035072) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 675614715594063880) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768329) (lf 131948912050183) (lf 18143619768329) (lf 18143619768329)) (node (lf 828761849185206420) (lf 9150666019036560490540) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123160269340878) (lf 1080983765792981082) (lf 123160269340878) (lf 123160269340878)) (node (lf 3457325) (lf 5903624713299868942348) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 1117015860944044039) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 1026920777310011446) (lf 15369543875) (lf 15369543875)) (node (lf 7584129097) (lf 1130493676355878932) (lf 7584129097) (lf 7584129097)) (node (lf 3309929) (lf 6272586620770541846548) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 936849887495585812) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 126452293746699) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1646665) (lf 8855419040162426601526) (lf 1646665) (lf 1646665)) (node (lf 9224444022773874507946) (lf 1130534358420930582) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1400971) (lf 85770362912775) (lf 828753601639006240) (lf 1400971)) (node (lf 12416589961) (lf 1026904286380720152) (lf 12416589961) (lf 12416589961)) (node (lf 1071978771065200842) (lf 1117021358502264890) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056419) (lf 1130525565414785092) (lf 2056419) (lf 2056419))) (node (node (lf 14161207443) (lf 117653516009483) (lf 999906875724578884) (lf 14161207443)) (node (lf 16040452263) (lf 1008892086894460956) (lf 16040452263) (lf 16040452263)) (node (lf 2040033) (lf 1026930674659786824) (lf 2040033) (lf 2040033)) (node (lf 3326221) (lf 8781370829800298774536) (lf 3326221) (lf 3326221))) (node (node (lf 10268876937) (lf 1117002667811340360) (lf 10268876937) (lf 10268876937)) (node (lf 16711622839) (lf 1080962874132135988) (lf 16711622839) (lf 16711622839)) (node (lf 7181492323) (lf 1053967665586847844) (lf 7181492323) (lf 7181492323)) (node (lf 3309887) (lf 6272586616372495335436) (lf 3309887) (lf 3309887)))) (node (node (node (lf 872488965) (lf 123154362793995) (lf 8191075027137100775446) (lf 872488965)) (node (lf 12013838499) (lf 136348771008632) (lf 12013838499) (lf 12013838499)) (node (lf 114362699776136) (lf 109955995140154) (lf 114362699776136) (lf 114362699776136)) (node (lf 61030076833871) (lf 1130500274231050272) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647185) (lf 94566456066059) (lf 882806692772347936) (lf 647185)) (node (lf 129204361715875) (lf 8855247889082935050268) (lf 129204361715875) (lf 129204361715875)) (node (lf 15101206729) (lf 1035945568885194816) (lf 15101206729) (lf 15101206729)) (node (lf 16712130775) (lf 6051162634893771505672) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537345173) (lf 131948912001035) (lf 10537345173) (lf 10537345173)) (node (lf 132503030833297) (lf 7896026213243641315372) (lf 132503030833297) (lf 132503030833297)) (node (lf 120410684874907) (lf 8486511197877514797142) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 7231889363602151653384) (lf 3326231) (lf 3326231))) (node (node (lf 85772310036618) (lf 1117010364392734806) (lf 85772310036618) (lf 85772310036618)) (node (lf 8523358263) (lf 1008905281033994292) (lf 8523358263) (lf 8523358263)) (node (lf 1603336999258325028) (lf 1130488177992351752) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162443) (lf 8781370831999322030092) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 981868290979348504) (lf 999881586957139990) (lf 13221601413)) (node (lf 12148121765) (lf 900803493190123544) (lf 12148121765) (lf 12148121765)) (node (lf 8634058124478159274122) (lf 1080973869248479290) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 1130534359360454692) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 1116991672695062580) (lf 792723699068698660) (lf 1187857)) (node (lf 103915728511147) (lf 1026906483658801180) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698602707) (lf 123153758814272) (lf 14698602707) (lf 14698602707)) (node (lf 2056381) (lf 666607516339306504) (lf 2056381) (lf 2056381))) (node (node (lf 84023517546408279848181766) (lf 119852807749643) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 9150548925446248644652) (lf 1482805) (lf 1482805)) (node (lf 69825364451415) (lf 9150593986731289870426) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 8191237149027105013768) (lf 3162407) (lf 3162407))) (node (node (lf 103914386186389) (lf 1117012563415990362) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161584323) (lf 981884780365168694) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 1130491476795719692) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277151) (lf 909804095509413900) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9739988966106397196292) (lf 85771235573788) (lf 7674638252865355120666) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 8855337958876459368472) (lf 15503515811) (lf 15503515811)) (node (lf 5436465227) (lf 1026943867054456890) (lf 5436465227) (lf 5436465227)) (node (lf 1153054011731837136) (lf 1130525563669954602) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11879456905) (lf 1035927979182309430) (lf 936849889374634032) (lf 11879456905)) (node (lf 1433647) (lf 8043681221830785957916) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 8043744296414825070664) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3252619) (lf 8781325793804024987656) (lf 3252619) (lf 3252619))) (node (node (lf 1261025489527685128) (lf 136348502523968) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 30239992635415) (lf 8855256909476329340980) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338081) (lf 8855464099248444571744) (lf 6510338081) (lf 6510338081)) (node (lf 3260721) (lf 6493920523659648335884) (lf 3260721) (lf 3260721))) (node (node (lf 253979) (lf 123153758814219) (lf 253979) (lf 253979)) (node (lf 15369576645) (lf 1116992771199598646) (lf 15369576645) (lf 15369576645)) (node (lf 1621357445350457416) (lf 137998641971220) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3441003) (lf 6125039689778361270292) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 7453205263087864905748) (lf 155653)) (node (lf 1318945) (lf 1117018060974129252) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 9150485880549023481910) (lf 15369543813) (lf 15369543813)) (node (lf 1630361895557480490) (lf 1130488178931875862) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 13490004101) (lf 900805696709787676) (lf 882790194058133530) (lf 13490004101)) (node (lf 127005875364007) (lf 963853891597418520) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 123153758814266) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011597390000) (lf 1130514568956166192) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7674638256168252833928) (lf 100064618856502) (lf 999906881764573252) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 900805695837372444) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951382) (lf 8265123239698251857992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3514795) (lf 7453178234893030866952) (lf 3514795) (lf 3514795))) (node (node (lf 10268893333) (lf 9329164352) (lf 10268893333) (lf 10268893333)) (node (lf 135802102669479) (lf 1026919677798334516) (lf 135802102669479) (lf 135802102669479)) (node (lf 17248821471) (lf 1035951068054077536) (lf 17248821471) (lf 17248821471)) (node (lf 3424565) (lf 7674512144379207122956) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1204359) (lf 3219847) (lf 8781650059574266019860) (lf 1204359)) (node (lf 88521156264080) (lf 128651317035019) (lf 88521156264080) (lf 88521156264080)) (node (lf 44535120453641) (lf 9150593966940080570422) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177957) (lf 1130500273828397082) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887580933094851559428) (lf 94567328596012) (lf 8781397864592202580000) (lf 9887580933094851559428)) (node (lf 101166882275464) (lf 1080947481909264408) (lf 101166882275464) (lf 101166882275464)) (node (lf 53331750363153) (lf 963880277192015936) (lf 53331750363153) (lf 53331750363153)) (node (lf 1728691) (lf 138004682096710) (lf 1728691) (lf 1728691))) (node (node (lf 29138736029715) (lf 125351036928007) (lf 1071978764487606342) (lf 29138736029715)) (node (lf 62125695672337) (lf 1026906485403975708) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711950537) (lf 8855491107652069310536) (lf 16711950537) (lf 16711950537)) (node (lf 3293455) (lf 738665110377365512) (lf 3293455) (lf 3293455))) (node (node (lf 12416393353) (lf 981902375839809622) (lf 12416393353) (lf 12416393353)) (node (lf 1116994424628740248) (lf 8412679166894570913844) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 15369789635) (lf 1053968765098475622) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 7453178237092054122508) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 774702707851493400) (lf 7674593214670058078230) (lf 2483134469)) (node (lf 12013887651) (lf 9150287705672744402968) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094792527882) (lf 126450682822714) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 110621361578709332299202606) (lf 1130517866417356832) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81605370723245044590002182) (lf 98960341893131) (lf 1071957877122252832) (lf 81605370723245044590002182)) (node (lf 1053937981793255562) (lf 7379517370382741323804) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174948497) (lf 1008926169741606976) (lf 16174948497) (lf 16174948497)) (node (lf 1117028512710705334) (lf 7231754255613330292744) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12147990677) (lf 136348770959418) (lf 12147990677) (lf 12147990677)) (node (lf 3959857203) (lf 1026915279751823404) (lf 3959857203) (lf 3959857203)) (node (lf 794715) (lf 9150611998930776129622) (lf 794715) (lf 794715)) (node (lf 3162395) (lf 792708305905909768) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 1008926172627337306) (lf 1286173) (lf 1286173)) (node (lf 8523309087) (lf 8855473082258443518004) (lf 8523309087) (lf 8523309087)) (node (lf 1062975421309026468) (lf 1130500272620437512) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342667) (lf 828755799320117260) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1105927) (lf 1035911486239457304) (lf 7231844337501482516506) (lf 1105927)) (node (lf 15369281669) (lf 1116976278525132824) (lf 15369281669) (lf 15369281669)) (node (lf 15906463885) (lf 1035945568885194810) (lf 15906463885) (lf 15906463885)) (node (lf 7584211025) (lf 137999849930790) (lf 7584211025) (lf 7584211025))) (node (node (lf 2214731785) (lf 98965375664180) (lf 882796791127900198) (lf 2214731785)) (node (lf 103915728511141) (lf 85770363158556) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728709) (lf 125352782102592) (lf 1728709) (lf 1728709)) (node (lf 8523800671) (lf 5903633718300100444168) (lf 8523800671) (lf 8523800671))) (node (node (lf 963853893275631750) (lf 125353654517824) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996995733) (lf 1008900882987483180) (lf 103915996995733) (lf 103915996995733)) (node (lf 105785658223678075989245982) (lf 1026940570264436826) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326247) (lf 1071931485487415304) (lf 3326247) (lf 3326247))) (node (node (lf 103914386137229) (lf 1026943867054456839) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 1080963973643714614) (lf 1613893) (lf 1613893)) (node (lf 7584145509) (lf 137998105100300) (lf 7584145509) (lf 7584145509)) (node (lf 3490145) (lf 8781587004781436207116) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 6493992585651732906004) (lf 286731)) (node (lf 53328528777241) (lf 125353654730852) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687899719) (lf 8412679167994082541622) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962027) (lf 1130496975025029142) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1138699) (lf 1026906486276390940) (lf 8781559990880253329434) (lf 1138699)) (node (lf 11208532105) (lf 8412724187497681911832) (lf 11208532105) (lf 11208532105)) (node (lf 7449862223) (lf 1117018059967332410) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 16845832262) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 9060220986) (lf 122058139484230) (lf 1812127763)) (node (lf 7449468967) (lf 8855419025868775440412) (lf 7449468967) (lf 7449468967)) (node (lf 1761433) (lf 981894678385999944) (lf 1761433) (lf 1761433)) (node (lf 3227913) (lf 6493974564656153624584) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462601) (lf 1008916276754251848) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 98964502691892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101206689) (lf 9150666047623862812768) (lf 15101206689) (lf 15101206689)) (node (lf 3359031) (lf 6051207673089068548108) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3408255) (lf 6125039690877872898070) (lf 1335435)) (node (lf 123156108083344) (lf 131949851967495) (lf 123156108083344) (lf 123156108083344)) (node (lf 4899512329) (lf 1026920779055136822) (lf 4899512329) (lf 4899512329)) (node (lf 15906676909) (lf 1130514567479771162) (lf 15906676909) (lf 15906676909))) (node (node (lf 11611021453) (lf 1026915282369413164) (lf 8191120068630932701216) (lf 11611021453)) (node (lf 58827831877675) (lf 9150359765465805717532) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901350691461298454544) (lf 1035937872303685696) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147495) (lf 1130525566220091472) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182728842672787832836) (lf 126452897726522) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 91882494649641645491191824) (lf 1053928083168247836) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1794139) (lf 1117002667207360584) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 828753600028393480) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 1026938371845161046) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 8855419039062914973748) (lf 12685058205) (lf 12685058205)) (node (lf 15504007331) (lf 9150666053121420951658) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 6125039685380314759180) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 83571943882776) (lf 101165136658454) (lf 4630814725)) (node (lf 55528894341157) (lf 819738698957897752) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698537163) (lf 8456241210) (lf 14698537163) (lf 14698537163)) (node (lf 132507192090799) (lf 1130496975964553252) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695889) (lf 981883683873701940) (lf 909815090625691680) (lf 1695889)) (node (lf 24741897609229) (lf 8486322014807327686684) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1080983764853276736) (lf 1728595) (lf 1728595)) (node (lf 16712130745) (lf 8190984947447971807240) (lf 16712130745) (lf 16712130745))) (node (node (lf 47830433718291) (lf 109960223064128) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840803) (lf 94566456180780) (lf 3959840803) (lf 3959840803)) (node (lf 1826911) (lf 1053959969005453398) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 909828288926007304) (lf 3293467) (lf 3293467))) (node (node (lf 1946378253) (lf 1026940571136852058) (lf 1946378253) (lf 1946378253)) (node (lf 175926222913568) (lf 1053941277307781172) (lf 175926222913568) (lf 175926222913568)) (node (lf 7449927719) (lf 1130514566271811592) (lf 7449927719) (lf 7449927719)) (node (lf 3293521) (lf 828759097855049740) (lf 3293521) (lf 3293521)))) (node (node (node (lf 581639) (lf 1116976279800709144) (lf 6494019610548032061466) (lf 581639)) (node (lf 30239724199971) (lf 1035911484024553496) (lf 30239724199971) (lf 30239724199971)) (node (lf 15906414733) (lf 1008926169741606970) (lf 15906414733) (lf 15906414733)) (node (lf 132507192107217) (lf 1130534359494672422) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5436088337) (lf 100059853537291) (lf 8781650069469870669862) (lf 5436088337)) (node (lf 103915460010125) (lf 1008892084880932892) (lf 103915460010125) (lf 103915460010125)) (node (lf 14094467220) (lf 126452293746752) (lf 14094467220) (lf 14094467220)) (node (lf 17249018081) (lf 6493929528659879837704) (lf 17249018081) (lf 17249018081))) (node (node (lf 1253401) (lf 128651921014848) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 8855473077860397006892) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008928926708973774) (lf 8855491117547673960538) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3375405) (lf 8781650052977196253192) (lf 3375405) (lf 3375405))) (node (node (lf 846763051944411276) (lf 1035951068658057312) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13490495683) (lf 963870381587300406) (lf 13490495683) (lf 13490495683)) (node (lf 7584145481) (lf 1130534357749841932) (lf 7584145481) (lf 7584145481)) (node (lf 3424613) (lf 675621312663830548) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 828759098391920660) (lf 548899)) (node (lf 53328528744465) (lf 1117019160485757030) (lf 53328528744465) (lf 53328528744465)) (node (lf 98531217821732469624815622) (lf 8265123229802647207990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234498218) (lf 1130514567211335702) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 614411) (lf 1080949681804935196) (lf 828752502127362080) (lf 614411)) (node (lf 12416589989) (lf 1008889887871205400) (lf 12416589989) (lf 12416589989)) (node (lf 14966972619) (lf 1117019159478976570) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 138004682702958) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 109955995090955) (lf 1071978769453793374) (lf 14161191059)) (node (lf 16040468655) (lf 8486511165991677591580) (lf 16040468655) (lf 16040468655)) (node (lf 16711868617) (lf 8486529204579442917448) (lf 16711868617) (lf 16711868617)) (node (lf 3195149) (lf 7453205256490795139080) (lf 3195149) (lf 3195149))) (node (node (lf 101715631349909) (lf 1035937874518523976) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107974297) (lf 1026919677798383668) (lf 101717107974297) (lf 101717107974297)) (node (lf 1859683) (lf 9150621013826612281444) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 7453160222693544607756) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 9060171787) (lf 720658408449245206) (lf 1597603)) (node (lf 2886000675) (lf 136347898544135) (lf 2886000675) (lf 2886000675)) (node (lf 114912455598217) (lf 1053942376819408950) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574827) (lf 1130493677161185312) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6346382602072256233604) (lf 1116987274648551468) (lf 7674638256163890004000) (lf 6346382602072256233604)) (node (lf 90068884532267569981440010) (lf 8264952078723155656732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085573321) (lf 109959619084352) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800663) (lf 5534653800828964536328) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537312403) (lf 128649974464523) (lf 10537312403) (lf 10537312403)) (node (lf 16174686383) (lf 9150395803058917769260) (lf 16174686383) (lf 16174686383)) (node (lf 52232909840411) (lf 9150566962934502342742) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 8191102041038283653128) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897477251082) (lf 1035945571368353878) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362559519) (lf 8486511179185817124916) (lf 4362559519) (lf 4362559519)) (node (lf 1876069) (lf 1130480481410842632) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 720652910891106316) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 900803497686532120) (lf 882787995034877974) (lf 13221568645)) (node (lf 12148056227) (lf 8486322012608304431128) (lf 12148056227) (lf 12148056227)) (node (lf 15772377291) (lf 1026930672914726970) (lf 15772377291) (lf 15772377291)) (node (lf 131407411994799) (lf 1130514568150859812) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695879) (lf 1035926879402246196) (lf 8781587015776552484896) (lf 1695879)) (node (lf 1351104630041640972) (lf 900805692213379100) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1794259) (lf 1035951066443415616) (lf 1794259) (lf 1794259)) (node (lf 2056411) (lf 6124985639985762959368) (lf 2056411) (lf 2056411))) (node (node (lf 84022336846697872777953286) (lf 117657073008704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 1116987273641459756) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701911) (lf 8412724223781565628506) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 882780298453483528) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397517) (lf 1053962168901124186) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 100059853570102) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 1130484879725854732) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490135) (lf 936849886958714892) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 819740903148535836) (lf 8191120065332397817882) (lf 1122313)) (node (lf 10847144912193109417990) (lf 83571339952152) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129755929673868) (lf 1080983764853276730) (lf 129755929673868) (lf 129755929673868)) (node (lf 132507191877809) (lf 138000118366250) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 1008906381149601846) (lf 1071957877793341482) (lf 11879456909)) (node (lf 8707709976289488486540) (lf 1080949679992602652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12618104422856248672326) (lf 1117024657037197376) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3187075) (lf 7453160220494521352200) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 131950455947328) (lf 18143619751945) (lf 18143619751945)) (node (lf 846776247694688404) (lf 1116987274044571692) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122610177982670) (lf 1117012562812010586) (lf 122610177982670) (lf 122610177982670)) (node (lf 3178801) (lf 6051198665889813790732) (lf 3178801) (lf 3178801))) (node (node (lf 270367) (lf 1117015861950873696) (lf 270367) (lf 270367)) (node (lf 15369543875) (lf 1035927976698970166) (lf 15369543875) (lf 15369543875)) (node (lf 8121000009) (lf 1130494775867523092) (lf 8121000009) (lf 8121000009)) (node (lf 3342697) (lf 828747003763834900) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 999900282278887444) (lf 1204357)) (node (lf 87046201075363972919820304) (lf 126453166358630) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120453701) (lf 981884782781349942) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177963) (lf 1130491477735243802) (lf 16175177963) (lf 16175177963))) (node (node (lf 1663115) (lf 85770362912779) (lf 7231871362397781671968) (lf 1663115)) (node (lf 828759099600830600) (lf 8855473066865280729112) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1712209) (lf 128651317035066) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 1130534361507938372) (lf 2056403) (lf 2056403))) (node (node (lf 12013756563) (lf 119855827861562) (lf 1071964470836248644) (lf 12013756563)) (node (lf 1071953480082866342) (lf 8486529180390187106332) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1843353) (lf 8634112164368642523208) (lf 1843353) (lf 1843353)) (node (lf 3162383) (lf 6272631650169745866760) (lf 3162383) (lf 3162383))) (node (node (lf 12416393365) (lf 1117002668079775816) (lf 12416393365) (lf 12416393365)) (node (lf 136901614297241) (lf 1116991671687970868) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181459523) (lf 9150666049822886068324) (lf 7181459523) (lf 7181459523)) (node (lf 3350935) (lf 6493947545257412608012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 136348502523915) (lf 6272631657866327261206) (lf 1409359877)) (node (lf 15235063971) (lf 8264843990133075312664) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 117653516058682) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 138001058627616) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385035) (lf 94567329153068) (lf 101165807747104) (lf 385035)) (node (lf 783720904639398026) (lf 9150395794262824747036) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16174948553) (lf 1053959967663112256) (lf 16174948553) (lf 16174948553)) (node (lf 16712130743) (lf 6124949611188743929864) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190661) (lf 131950724382778) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686353) (lf 819749698637578284) (lf 16174686353) (lf 16174686353)) (node (lf 1126021967331868874) (lf 8855446079352376918102) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3408153) (lf 765686708141637640) (lf 3408153) (lf 3408153))) (node (node (lf 981870491076804746) (lf 117656804900950) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8523358255) (lf 8486529193584326639668) (lf 8523358255) (lf 8523358255)) (node (lf 125909316706469) (lf 1130491476527284232) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 738667309400621068) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 1008889888475185176) (lf 1071939182068809750) (lf 11074183301)) (node (lf 11611185285) (lf 981868287690752024) (lf 11611185285) (lf 11611185285)) (node (lf 14027415749) (lf 1117002666804314170) (lf 14027415749) (lf 14027415749)) (node (lf 1080995317913600174) (lf 1130496976098770982) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1140957193) (lf 1116991671687872523) (lf 999900283352629284) (lf 1140957193)) (node (lf 97318390292621) (lf 1035913683047759900) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 1035953265466703936) (lf 14430134467) (lf 14430134467)) (node (lf 2105581) (lf 7453151213295266594824) (lf 2105581) (lf 2105581))) (node (node (lf 84023517546408279781031942) (lf 119856096297024) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856932) (lf 963864886713696300) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364451407) (lf 1008926171754922074) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211559) (lf 8781532959386884407304) (lf 3211559) (lf 3211559))) (node (node (lf 103914386186381) (lf 1117012563684425818) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235326147) (lf 1008906378532044854) (lf 15235326147) (lf 15235326147)) (node (lf 130857387704486) (lf 1130493675819008012) (lf 130857387704486) (lf 130857387704486)) (node (lf 3293535) (lf 936825693676290060) (lf 3293535) (lf 3293535)))) (node (node (node (lf 79791760533807327459983364) (lf 85766202163207) (lf 8191147086930162090010) (lf 79791760533807327459983364)) (node (lf 12282355879) (lf 900803496814116888) (lf 12282355879) (lf 12282355879)) (node (lf 5436465223) (lf 1035951066443415610) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011731837104) (lf 1130534359763107882) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14026940553) (lf 1080963975187660854) (lf 936845484885590064) (lf 14026940553)) (node (lf 3288719403) (lf 8265042150715703230492) (lf 3288719403) (lf 3288719403)) (node (lf 14430134423) (lf 8265105225299742343240) (lf 14430134423) (lf 14430134423)) (node (lf 3293443) (lf 5903651732698609958920) (lf 3293443) (lf 3293443))) (node (node (lf 1261025489527668744) (lf 136347495432203) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3691307031) (lf 98960341942324) (lf 3691307031) (lf 3691307031)) (node (lf 53332689952801) (lf 9150612004428334268512) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309873) (lf 828743704692031500) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 123154631475296) (lf 6375596059) (lf 6375596059)) (node (lf 13490495621) (lf 100064014368822) (lf 13490495621) (lf 13490495621)) (node (lf 1925227) (lf 1130514567077117972) (lf 1925227) (lf 1925227)) (node (lf 3457387) (lf 6272613642368306118676) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 7674566191972782178324) (lf 286725)) (node (lf 35736342749209) (lf 1117018059967332363) (lf 35736342749209) (lf 35736342749209)) (node (lf 15369543813) (lf 900819989488533558) (lf 15369543813) (lf 15369543813)) (node (lf 131407546245347) (lf 1130491477466808342) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 13490069641) (lf 981870490002604060) (lf 909811792090808346) (lf 13490069641)) (node (lf 8486322024707295297670) (lf 8265123213309972791320) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 1035953265466703930) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 1130517867491098672) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 100064014286859) (lf 1071964475802632260) (lf 1204243)) (node (lf 385067) (lf 8412679153700431380508) (lf 385067) (lf 385067)) (node (lf 1843415) (lf 8486484168583169130568) (lf 1843415) (lf 1843415)) (node (lf 3383707) (lf 7674539163777948139528) (lf 3383707) (lf 3383707))) (node (node (lf 88520954929289) (lf 963880280480464968) (lf 88520954929289) (lf 88520954929289)) (node (lf 828762948696850582) (lf 1053941275965210676) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101321377) (lf 8855491120846208843872) (lf 15101321377) (lf 15101321377)) (node (lf 3473717) (lf 8191020978444014092300) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335431) (lf 3416479) (lf 693636810684973078) (lf 1335431)) (node (lf 1008894837687255184) (lf 128652189614186) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 4899528713) (lf 1008906380545622070) (lf 4899528713) (lf 4899528713)) (node (lf 1974509) (lf 138001058578458) (lf 1974509) (lf 1974509))) (node (node (lf 9887652990688889487364) (lf 94562295316491) (lf 6494019613846566944800) (lf 9887652990688889487364)) (node (lf 101166882259080) (lf 1116976278928293912) (lf 101166882259080) (lf 101166882259080)) (node (lf 12396644407632502259728) (lf 981894675969933376) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1126035161941164210) (lf 1130517869235929162) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 29139004465171) (lf 125351036928011) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446929) (lf 8634112140179386712092) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711950489) (lf 1053952272424058952) (lf 16711950489) (lf 16711950489)) (node (lf 3326223) (lf 7674584199774221926408) (lf 3326223) (lf 3326223))) (node (node (lf 6789122479188201341064) (lf 1008923973335646294) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959775259) (lf 8855401024664405458996) (lf 3959775259) (lf 3959775259)) (node (lf 15369789603) (lf 9150666050922397696102) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 7674539165976971395084) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 774702708119928856) (lf 8191102048734865047574) (lf 4630618117)) (node (lf 15235113123) (lf 702645113209454616) (lf 15235113123) (lf 15235113123)) (node (lf 12175328519692063694858) (lf 128649974513722) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 110621361574202983892762670) (lf 1130525562998865952) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187979) (lf 900818890580885556) (lf 882793492593016864) (lf 1187979)) (node (lf 1417261) (lf 8043600157037493141532) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 1026940568519524416) (lf 132506252353737) (lf 132506252353737)) (node (lf 2039929) (lf 630578719320277000) (lf 2039929) (lf 2039929))) (node (node (lf 12147925125) (lf 9060728890) (lf 12147925125) (lf 12147925125)) (node (lf 3557187619) (lf 1035922479140782124) (lf 3557187619) (lf 3557187619)) (node (lf 745501) (lf 1026938371241181270) (lf 745501) (lf 745501)) (node (lf 3195163) (lf 7674638242969750470664) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 1026940568519524359) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417493144888000542) (lf 9150620987438333214772) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 129757741613220) (lf 138001058430984) (lf 129757741613220) (lf 129757741613220)) (node (lf 3178833) (lf 765688907164893196) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 1035911486507892760) (lf 720660607472500762) (lf 73735)) (node (lf 125906229502117) (lf 83571339903000) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906513093) (lf 1080981565829988410) (lf 15906513093) (lf 15906513093)) (node (lf 7584210993) (lf 1130514568285077542) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473609) (lf 100059450884107) (lf 936839987327451174) (lf 3288473609)) (node (lf 97318390243469) (lf 900805692213428252) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728661) (lf 1053968763756265536) (lf 1728661) (lf 1728661)) (node (lf 8523735135) (lf 6051207670890045292552) (lf 8523735135) (lf 8523735135))) (node (node (lf 7896026202252887867526) (lf 126452897726528) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 8486529189186280128556) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025195727) (lf 8634112174264247173210) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 7674755336560062316552) (lf 3195179) (lf 3195179))) (node (node (lf 720662262378037388) (lf 1026943869403299936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1459205866317692932) (lf 1116992771199549494) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8121016421) (lf 1130514566540247052) (lf 8121016421) (lf 8121016421)) (node (lf 3514795) (lf 8781650055176219508748) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 8191102047635353419796) (lf 548875)) (node (lf 53328528777233) (lf 1053968765970890854) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630687883331) (lf 8486466144289054965814) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411765419) (lf 1130500273559961622) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 106507) (lf 1035913685262712860) (lf 8191291202118238208026) (lf 106507)) (node (lf 12416589991) (lf 8486511163792654336024) (lf 12416589991) (lf 12416589991)) (node (lf 14027448523) (lf 125352782102586) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 138002266783818) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 4295442443) (lf 130854232637510) (lf 10134659219)) (node (lf 909359) (lf 9150566931048665137180) (lf 909359) (lf 909359)) (node (lf 15101255881) (lf 8412724213885960978504) (lf 15101255881) (lf 15101255881)) (node (lf 3293449) (lf 828750301493461000) (lf 3293449) (lf 3293449))) (node (node (lf 10268893321) (lf 1008916277022687304) (lf 10268893321) (lf 10268893321)) (node (lf 1107986675685179542) (lf 900818886352961588) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 17248821409) (lf 1080987064327864416) (lf 17248821409) (lf 17248821409)) (node (lf 3359035) (lf 6272568601973985820684) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3441023) (lf 6272613643467817746454) (lf 1597579)) (node (lf 1335331) (lf 131950456062064) (lf 1335331) (lf 1335331)) (node (lf 5436416009) (lf 8855473083357955145782) (lf 5436416009) (lf 5436416009)) (node (lf 1941677) (lf 1130517866014703642) (lf 1941677) (lf 1941677))) (node (node (lf 10537246853) (lf 1035922481624170540) (lf 828759099197227040) (lf 10537246853)) (node (lf 90067113590792198824411146) (lf 810733698726395932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448521) (lf 1053952271081603136) (lf 14027448521) (lf 14027448521)) (node (lf 8121147479) (lf 1130534362313244752) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 126450682773515) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11216124835161333678096) (lf 9150666010240467468316) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376087627) (lf 8412697199984778100822) (lf 6376087627) (lf 6376087627)) (node (lf 3277077) (lf 7231871349203642138632) (lf 3277077) (lf 3277077))) (node (node (lf 50031738707987) (lf 1026938372113596502) (lf 50031738707987) (lf 50031738707987)) (node (lf 12684992669) (lf 9150566944242804670516) (lf 12684992669) (lf 12684992669)) (node (lf 15772442819) (lf 1080992561886003306) (lf 15772442819) (lf 15772442819)) (node (lf 3211591) (lf 6272613637970259607564) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 83566776221707) (lf 936849887629803542) (lf 9463472261)) (node (lf 55528894275589) (lf 819738699360550936) (lf 55528894275589) (lf 55528894275589)) (node (lf 15772278987) (lf 963880277192015930) (lf 15772278987) (lf 15772278987)) (node (lf 132507192058063) (lf 1130500274499485732) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1433739) (lf 981883684142137396) (lf 936836688792567840) (lf 1433739)) (node (lf 26941055082509) (lf 8855256896282189807644) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1117012562409111616) (lf 6107619411) (lf 6107619411)) (node (lf 17249018041) (lf 8781280757807751200776) (lf 17249018041) (lf 17249018041))) (node (node (lf 47830836387863) (lf 109960491499584) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282405043) (lf 900814488306450476) (lf 12282405043) (lf 12282405043)) (node (lf 53332690034775) (lf 9150666042126304673878) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391773) (lf 936849886690279432) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 1035947770123173978) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 9150666023434607001652) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 1130517864806744072) (lf 6912794663) (lf 6912794663)) (node (lf 3342673) (lf 792710504929165324) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 83571944439832) (lf 828755800259641370) (lf 1122439)) (node (lf 10846928735012479320070) (lf 1053925882802470936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129756332376260) (lf 1026940568519524410) (lf 129756332376260) (lf 129756332376260)) (node (lf 132507192107185) (lf 1130500274902138922) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5436219409) (lf 100064886784054) (lf 792726997603581994) (lf 5436219409)) (node (lf 6936768500368374268044) (lf 1026906483658850332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1761367) (lf 1080992560946430016) (lf 1761367) (lf 1761367)) (node (lf 17248952545) (lf 828744803935240200) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143619768341) (lf 128649974513675) (lf 18143619768341) (lf 18143619768341)) (node (lf 846777897163571364) (lf 9150638997438796218412) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123160269373654) (lf 1053962168028708954) (lf 123160269373654) (lf 123160269373654)) (node (lf 3391789) (lf 5534689831825006821388) (lf 3391789) (lf 3391789))) (node (node (lf 846764701413179532) (lf 1080987064931844192) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 125907571876035) (lf 981884780365217846) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121016393) (lf 1130485979774369812) (lf 8121016393) (lf 8121016393)) (node (lf 3457381) (lf 7674521155976508391444) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 882806691967041556) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 1117019160754192486) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821735768226848774) (lf 8412697182392592056374) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023324234301610) (lf 1130517865746268182) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155211) (lf 1116978478555529244) (lf 8781388857392947822624) (lf 1155211)) (node (lf 11879620745) (lf 8486529178191163850776) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 126452293746746) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 138001863196740) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 109960491499578) (lf 909834881834991684) (lf 10403111059)) (node (lf 11745452199) (lf 8855446047466539712540) (lf 11745452199) (lf 11745452199)) (node (lf 16711868569) (lf 8855464086054305038408) (lf 16711868569) (lf 16711868569)) (node (lf 3244301) (lf 7674566185375712411656) (lf 3244301) (lf 3244301))) (node (node (lf 10805780629) (lf 1035937874786959432) (lf 10805780629) (lf 10805780629)) (node (lf 136901614297269) (lf 1035926877187342388) (lf 136901614297269) (lf 136901614297269)) (node (lf 6913040483) (lf 1035953267077333092) (lf 6913040483) (lf 6913040483)) (node (lf 3211583) (lf 8781325796003048243212) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 9060220939) (lf 7453205264187376533526) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 136348502573176) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 1080963974583681078) (lf 13490495625) (lf 13490495625)) (node (lf 69826572574823) (lf 1130494776672829472) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 253969) (lf 1116987273641295883) (lf 8191147090228696973344) (lf 253969)) (node (lf 129204361732267) (lf 8412526031313100505116) (lf 129204361732267) (lf 129204361732267)) (node (lf 132505178595529) (lf 1008923970718318656) (lf 132505178595529) (lf 132505178595529)) (node (lf 7986798679) (lf 5682227753418909384712) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147925139) (lf 128652189450298) (lf 12147925139) (lf 12147925139)) (node (lf 11879686289) (lf 819749694074175532) (lf 11879686289) (lf 11879686289)) (node (lf 122610245066955) (lf 981902374967394390) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 6494019600652427411464) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 1080981567373705302) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8523358267) (lf 8855446060660679245876) (lf 8523358267) (lf 8523358267)) (node (lf 6778806309) (lf 1130484879457419272) (lf 6778806309) (lf 6778806309)) (node (lf 3342663) (lf 7453205258689818394636) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 963853892201398296) (lf 8781532967083465801750) (lf 10000375941)) (node (lf 15369281699) (lf 819738703521300504) (lf 15369281699) (lf 15369281699)) (node (lf 129206509461699) (lf 1035937872303685690) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080995317913796814) (lf 1130517866685792292) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695919) (lf 1035926879670681652) (lf 8781650066171335786528) (lf 1695919)) (node (lf 1351106279510409228) (lf 981870486714007580) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1728707) (lf 1080987063388209216) (lf 1728707) (lf 1728707)) (node (lf 2105595) (lf 828743704423596040) (lf 2105595) (lf 2105595))) (node (node (lf 84023517438318590189256710) (lf 119852807749639) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 94566456229932) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701903) (lf 8486511200076538052698) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277089) (lf 7453367386077380771848) (lf 3277089) (lf 3277089))) (node (node (lf 103914654638235) (lf 1080983764853276683) (lf 103914654638235) (lf 103914654638235)) (node (lf 6644392003) (lf 900819985864540214) (lf 6644392003) (lf 6644392003)) (node (lf 135805726941351) (lf 1130485979237498892) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178845) (lf 999900281742016524) (lf 3178845) (lf 3178845)))) (node (node (node (lf 40133852209157) (lf 85770967138332) (lf 8781415875692177211418) (lf 40133852209157)) (node (lf 88859811120685952352403462) (lf 8043681219631762702360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129756332327052) (lf 1117012562409111610) (lf 129756332327052) (lf 129756332327052)) (node (lf 132507057660081) (lf 1130514568553513002) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940557) (lf 1026920779927552054) (lf 936842186350706730) (lf 14026940557)) (node (lf 8707709974640019669132) (lf 1116978477548437532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104422856248672278) (lf 131949851967552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 7674521149379438624776) (lf 3195139) (lf 3195139))) (node (node (lf 1261025489527685140) (lf 131948912050187) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 846777897163456660) (lf 8412535051706494795828) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1843297) (lf 8486529217773582450784) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 6124985642184786214924) (lf 3211569) (lf 3211569))) (node (node (lf 6375612447) (lf 1117015862219309152) (lf 6375612447) (lf 6375612447)) (node (lf 1646789) (lf 1053942375476887606) (lf 1646789) (lf 1646789)) (node (lf 8121098313) (lf 1130496974890811412) (lf 8121098313) (lf 8121098313)) (node (lf 3359083) (lf 7231817312605183361044) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 882786895523250196) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 1080992562758418538) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4899528773) (lf 8412724203990356328502) (lf 4899528773) (lf 4899528773)) (node (lf 15906726117) (lf 1130493676758532122) (lf 15906726117) (lf 15906726117))) (node (node (lf 1155085) (lf 819749699509993516) (lf 747685503771656224) (lf 1155085)) (node (lf 101166882275492) (lf 1035911485635477528) (lf 101166882275492) (lf 101166882275492)) (node (lf 53331750412361) (lf 1117024657037197370) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056371) (lf 138002265882694) (lf 2056371) (lf 2056371))) (node (node (lf 14161240211) (lf 119856096297018) (lf 8191291225207982391364) (lf 14161240211)) (node (lf 1450033) (lf 8634103132980131954716) (lf 1450033) (lf 1450033)) (node (lf 2040009) (lf 8855473093253559795784) (lf 2040009) (lf 2040009)) (node (lf 3211535) (lf 6493992579054663139336) (lf 3211535) (lf 3211535))) (node (node (lf 101715631349897) (lf 109960223506504) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 8486403092794760036404) (lf 12416622745) (lf 12416622745)) (node (lf 7181459491) (lf 1080989263351119972) (lf 7181459491) (lf 7181459491)) (node (lf 3375425) (lf 828747003226963980) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 9060728843) (lf 6493992586751244533782) (lf 2483101701)) (node (lf 11476983971) (lf 8412417942723020161048) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 119852807749690) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438291535) (lf 1130511269347491872) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647179) (lf 819754097288069172) (lf 909828290536620064) (lf 647179)) (node (lf 8633859947400709554314) (lf 810733703289798684) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399313) (lf 1080981565829988416) (lf 14027399313) (lf 14027399313)) (node (lf 16577781975) (lf 6272523563778688778248) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876933) (lf 136347495383047) (lf 10268876933) (lf 10268876933)) (node (lf 1080961229026328720) (lf 94562295431212) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1126021967331868826) (lf 9150593984532266614870) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3424537) (lf 8191120055436793167880) (lf 3424537) (lf 3424537))) (node (node (lf 119857237680266) (lf 117656200593419) (lf 119857237680266) (lf 119857237680266)) (node (lf 8523358239) (lf 8855464075059188760628) (lf 8523358239) (lf 8523358239)) (node (lf 129757741859012) (lf 1130493675550572552) (lf 129757741859012) (lf 129757741859012)) (node (lf 3244363) (lf 747674508655378444) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 1008889888743620632) (lf 8781650060673777647638) (lf 13221666949)) (node (lf 15369347237) (lf 1008889885857628184) (lf 15369347237) (lf 15369347237)) (node (lf 15906513099) (lf 109959619084346) (lf 15906513099) (lf 15906513099)) (node (lf 1080995317645164718) (lf 1130500274633703462) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2214731789) (lf 1116991672963498036) (lf 936838887815823396) (lf 2214731789)) (node (lf 103915460059301) (lf 1053928081825677340) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134419) (lf 1053967664244621376) (lf 14430134419) (lf 14430134419)) (node (lf 2105533) (lf 7674512142180183867400) (lf 2105533) (lf 2105533))) (node (node (lf 100615582834835) (lf 123151745286155) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347856916) (lf 8412724198492798189612) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825364418639) (lf 8634103167064992415834) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227943) (lf 909801896486158344) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 119855828156506) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 1026920777309962294) (lf 14161633475) (lf 14161633475)) (node (lf 135255434215590) (lf 1130494775330652172) (lf 135255434215590) (lf 135255434215590)) (node (lf 3318163) (lf 999876089399001100) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 85770967187484) (lf 101165405093914) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 8265105198911463276568) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 1053965465221333050) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367919390896) (lf 138001058758704) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879587985) (lf 1080963975456096310) (lf 8191291214212866113584) (lf 11879587985)) (node (lf 3288719399) (lf 8412616103305648078876) (lf 3288719399) (lf 3288719399)) (node (lf 16577716439) (lf 8486466154184659615816) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 6125012661583527231496) (lf 3318163) (lf 3318163))) (node (node (lf 88520954929301) (lf 136348770959424) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512780695877238806) (lf 900818886352912436) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510223393) (lf 1026943868799320160) (lf 6510223393) (lf 6510223393)) (node (lf 3326257) (lf 7231790286609372577804) (lf 3326257) (lf 3326257))) (node (node (lf 253975) (lf 1035953267681312868) (lf 253975) (lf 253975)) (node (lf 125907571875973) (lf 8265042165009354391606) (lf 125907571875973) (lf 125907571875973)) (node (lf 61030076604459) (lf 1130517865612050452) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162479) (lf 828750302298767380) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 8191075026037589147668) (lf 548869)) (node (lf 53328528793625) (lf 1117018061242564708) (lf 53328528793625) (lf 53328528793625)) (node (lf 47833655337027) (lf 8043744286519220420662) (lf 47833655337027) (lf 47833655337027)) (node (lf 130307900137643) (lf 1130493676490096662) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 13490135177) (lf 1008892087498440732) (lf 936833390257684506) (lf 13490135177)) (node (lf 11879637157) (lf 8412697165899917639704) (lf 11879637157) (lf 11879637157)) (node (lf 6375989319) (lf 1053967664244621370) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 1130525564072607792) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 100064887291958) (lf 111063023042630) (lf 1543675923)) (node (lf 7449468971) (lf 8412697168098940895260) (lf 7449468971) (lf 7449468971)) (node (lf 1761481) (lf 8855419050058031251528) (lf 1761481) (lf 1761481)) (node (lf 3178761) (lf 8191047997842755108872) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349911) (lf 981894678989979720) (lf 101715631349911) (lf 101715631349911)) (node (lf 1107986675685277862) (lf 1080962874132086836) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123710025113761) (lf 9150639026026098540640) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506485) (lf 8781316788803793485836) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597575) (lf 3359103) (lf 8191048005539336503318) (lf 1597575)) (node (lf 123156108116120) (lf 1117024657037197323) (lf 123156108116120) (lf 123156108116120)) (node (lf 5436416069) (lf 8486529194683838267446) (lf 5436416069) (lf 5436416069)) (node (lf 16175177901) (lf 1130511268944838682) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652997286160605194) (lf 963864887586111532) (lf 828755800662294560) (lf 9887652997286160605194)) (node (lf 1400875) (lf 774704901707366428) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540187664) (lf 1008916274136809536) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023543) (lf 1130525565817438282) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 125353654517818) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 8855473069064303984668) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711753881) (lf 9150666034429723279432) (lf 16711753881) (lf 16711753881)) (node (lf 3178773) (lf 8191093033839028895752) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1008923970718318603) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 8265123228703135580212) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772475619) (lf 1080990362862747750) (lf 15772475619) (lf 15772475619)) (node (lf 3195205) (lf 8191048000041778364428) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 810731504870522904) (lf 6494019608349008805910) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 8412526029114077249560) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 131948912050234) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 1130534359092019232) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187975) (lf 900818890849321012) (lf 8191237162221244547104) (lf 1187975)) (node (lf 26941055131685) (lf 8264961085922410414108) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085524113) (lf 1035947767908483136) (lf 123709085524113) (lf 123709085524113)) (node (lf 25233924214) (lf 7453115184498247565320) (lf 25233924214) (lf 25233924214))) (node (node (lf 6641530511650192507012) (lf 8456192011) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187603) (lf 1053936877918699564) (lf 3557187603) (lf 3557187603)) (node (lf 794653) (lf 8855473100950141190230) (lf 794653) (lf 794653)) (node (lf 3244315) (lf 882806691161735176) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 1026940570868416602) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732696716321784971294) (lf 1035926878798266420) (lf 11732696716321784971294) (lf 11732696716321784971294)) (node (lf 1892455) (lf 1130511267736879112) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 8191120057635816423436) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 1080947482513244184) (lf 738675005982015514) (lf 188423)) (node (lf 125905692565637) (lf 1008889885857677336) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027366541) (lf 1117010363385823290) (lf 14027366541) (lf 14027366541)) (node (lf 62129856716849) (lf 1130517866820010022) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5435957257) (lf 100064886734902) (lf 999890383050162214) (lf 5435957257)) (node (lf 103915728511117) (lf 963856087936139292) (lf 103915728511117) (lf 103915728511117)) (node (lf 14161584277) (lf 1080990361923141696) (lf 14161584277) (lf 14161584277)) (node (lf 1720444884563640414) (lf 6124994647185017716744) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 963870386017198214) (lf 126450682822667) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103916265447573) (lf 9150611975841031946284) (lf 103916265447573) (lf 103916265447573)) (node (lf 123710025162959) (lf 8855473103149164445786) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244331) (lf 8191264170624869285896) (lf 3244331) (lf 3244331))) (node (node (lf 846764701413228692) (lf 1026943867054456843) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11953940559313576148996) (lf 100064014319670) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040457) (lf 1130517865075179532) (lf 6913040457) (lf 6913040457)) (node (lf 3539297) (lf 6272568606372032331796) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 286739) (lf 3539315) (lf 6494019607249497178132) (lf 286739)) (node (lf 53330676293661) (lf 1080990363466727526) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 8855401025763917086774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207851638955) (lf 138001058545686) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 221195) (lf 1035913685531148316) (lf 8781587012478017601562) (lf 221195)) (node (lf 11879637129) (lf 8855446045267516456984) (lf 11879637129) (lf 11879637129)) (node (lf 14966989007) (lf 1053968763756265530) (lf 14966989007) (lf 14966989007)) (node (lf 1666396739890462770) (lf 138002669437008) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403094675) (lf 9328656442) (lf 999913478834339920) (lf 10403094675)) (node (lf 11879702699) (lf 981870489130188828) (lf 11879702699) (lf 11879702699)) (node (lf 16711950551) (lf 8855446071655795523656) (lf 16711950551) (lf 16711950551)) (node (lf 3326217) (lf 7231844327605877866504) (lf 3326217) (lf 3326217))) (node (node (lf 12416393367) (lf 1026930675263766600) (lf 12416393367) (lf 12416393367)) (node (lf 1107986125593821334) (lf 981883680853590068) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 141302345375905) (lf 1117015861346893920) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391803) (lf 6493929530858903093260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3506559) (lf 6493974572352735019030) (lf 1335443)) (node (lf 2617548835) (lf 131949851967499) (lf 2617548835) (lf 2617548835)) (node (lf 12101424440460528091144) (lf 1035927978309894198) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1957999) (lf 1130525562596212762) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 1053936880133685292) (lf 792721500045443104) (lf 11610988677)) (node (lf 90068884478223274941366282) (lf 810733699129049116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206735) (lf 1080973869248479296) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 1130534363252768862) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 126453166161978) (lf 10268876947) (lf 10268876947)) (node (lf 11879702701) (lf 1080949680932519964) (lf 11879702701) (lf 11879702701)) (node (lf 6376087579) (lf 8486484176279750525014) (lf 6376087579) (lf 6376087579)) (node (lf 3162391) (lf 747672309632122888) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 1035945571099918422) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103915929829532) (lf 981883683269722164) (lf 103915929829532) (lf 103915929829532)) (node (lf 15772442787) (lf 1117021358905032810) (lf 15772442787) (lf 15772442787)) (node (lf 3227975) (lf 828750301761896460) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 83571943931928) (lf 999900282413105174) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 7379517368183718068248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698504387) (lf 981894675969933370) (lf 14698504387) (lf 14698504387)) (node (lf 132507192058031) (lf 138001058660388) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695883) (lf 1008905281906409524) (lf 999887084515278880) (lf 1695883)) (node (lf 1351106279510458404) (lf 819740902544556060) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5839151171) (lf 119855223881792) (lf 5839151171) (lf 5839151171)) (node (lf 140754200477880) (lf 5534689829625983565832) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 47832447000599) (lf 117656804573248) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170915) (lf 1026915279751872556) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701915) (lf 1080981566769725526) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 999900281473581064) (lf 3178785) (lf 3178785))) (node (node (lf 10477894764999764770828) (lf 1035947767908483083) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4765294659) (lf 1080962875072053300) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365639) (lf 1130525561388253192) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359063) (lf 101164465569804) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1237127) (lf 83571339624459) (lf 765696603746287642) (lf 1237127)) (node (lf 10847144907794593103878) (lf 1080947480969347096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114362766885004) (lf 1035947767908483130) (lf 114362766885004) (lf 114362766885004)) (node (lf 141303419363537) (lf 138001058709546) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9731940489) (lf 900819990092513334) (lf 909828291207708714) (lf 9731940489)) (node (lf 8707709976289488486564) (lf 1035913683047809052) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 47834326425623) (lf 1117021358502264896) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303889133792) (lf 7231799291609604079624) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 13745439023113) (lf 128652189450304) (lf 13745439023113) (lf 13745439023113)) (node (lf 846777897163571348) (lf 1053936879261270060) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 123160269373646) (lf 9150666044325327929434) (lf 123160269373646) (lf 123160269373646)) (node (lf 3440941) (lf 5682263784414951669772) (lf 3440941) (lf 3440941))) (node (node (lf 2214846491) (lf 1080987065200279648) (lf 2214846491) (lf 2214846491)) (node (lf 1614019) (lf 1008906378532094006) (lf 1614019) (lf 1614019)) (node (lf 8121098341) (lf 1130491477332590612) (lf 8121098341) (lf 8121098341)) (node (lf 3539301) (lf 8191029990041315360788) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 101165002440724) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 126452897923174) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217821735768159698950) (lf 8486484158687564480566) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224435015574619766954) (lf 1130525562327777302) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1269899) (lf 1116978478823964700) (lf 6494001599448057430048) (lf 1269899)) (node (lf 12416491657) (lf 9150611964845915668504) (lf 12416491657) (lf 12416491657)) (node (lf 16040845519) (lf 1080992560946430010) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 1130517868833275972) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 117656804573242) (lf 936856480001867844) (lf 12013723795)) (node (lf 16040452267) (lf 9150593952646429409308) (lf 16040452267) (lf 16040452267)) (node (lf 1843401) (lf 9150611991234194735176) (lf 1843401) (lf 1843401)) (node (lf 3293453) (lf 8191075019440519381000) (lf 3293453) (lf 3293453))) (node (node (lf 101715094446217) (lf 1080973871060746312) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 1053941275965259828) (lf 12416639129) (lf 12416639129)) (node (lf 7181475939) (lf 9150639028225121796196) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 6125012663782550487052) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1089541) (lf 117656804573195) (lf 7674566193072293806102) (lf 1089541)) (node (lf 11476967587) (lf 136347898544139) (lf 11476967587) (lf 11476967587)) (node (lf 14027399305) (lf 1116992771602710582) (lf 14027399305) (lf 14027399305)) (node (lf 69826438324327) (lf 1130496975696117792) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385041) (lf 1116987274916986924) (lf 8781442900588476366880) (lf 385041)) (node (lf 129204227498147) (lf 8486313007608072929308) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353743) (lf 1026938369496236096) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130791) (lf 5903588682303826657288) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339658901) (lf 131948912001031) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686381) (lf 819749694476828716) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 8412724221582542372950) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 828755799051681800) (lf 3293463) (lf 3293463))) (node (node (lf 120407060603027) (lf 1080981565829988363) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362526751) (lf 9150593965840568942644) (lf 4362526751) (lf 4362526751)) (node (lf 6778560549) (lf 1130485978969063432) (lf 6778560549) (lf 6778560549)) (node (lf 3457353) (lf 8191075021639542636556) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11074117765) (lf 981868290710913048) (lf 936831191234428950) (lf 11074117765)) (node (lf 125905692565667) (lf 83567179153432) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314768067) (lf 1053952271081603130) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317913796782) (lf 1130525563267301412) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 927837190414745734) (lf 1080962875944468532) (lf 765702101304426532) (lf 927837190414745734)) (node (lf 97318390292645) (lf 1008892084880883740) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728659) (lf 1117015860944044096) (lf 1728659) (lf 1728659)) (node (lf 2056429) (lf 7231790284410349322248) (lf 2056429) (lf 2056429))) (node (node (lf 84023517546404981246148614) (lf 119855827861568) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 819754100241744018) (lf 900814491930394668) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232909938767) (lf 8855446081551400173658) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227941) (lf 7674728314962298044424) (lf 3227941) (lf 3227941))) (node (node (lf 86322065875085) (lf 1080983766665396314) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 963870381587251254) (lf 13624713411) (lf 13624713411)) (node (lf 135255904018658) (lf 1130488178260787212) (lf 135255904018658) (lf 135255904018658)) (node (lf 3211615) (lf 882782497476739084) (lf 3211615) (lf 3211615)))) (node (node (node (lf 40133852274697) (lf 85765799510027) (lf 828759098794573850) (lf 40133852274697)) (node (lf 12282290339) (lf 8265042148516679974936) (lf 12282290339) (lf 12282290339)) (node (lf 1695823) (lf 119855223881786) (lf 1695823) (lf 1695823)) (node (lf 141303419117745) (lf 1130517867088445482) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805715081) (lf 1035927978913873974) (lf 909828291610361904) (lf 10805715081)) (node (lf 8707709976289488437388) (lf 85770363207708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104419007622332438) (lf 136347898544192) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227907) (lf 8191029983444245594120) (lf 3227907) (lf 3227907))) (node (node (lf 1261021641035644936) (lf 131950724382784) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1499191) (lf 8633895980591412068404) (lf 1499191) (lf 1499191)) (node (lf 6510338129) (lf 8634103170363527299168) (lf 6510338129) (lf 6510338129)) (node (lf 3244337) (lf 6272559594774731063308) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 123154363039840) (lf 2080595991) (lf 2080595991)) (node (lf 15369576645) (lf 1080963973643763766) (lf 15369576645) (lf 15369576645)) (node (lf 1621361844068073572) (lf 1130500273425743892) (lf 1621361844068073572) (lf 1621361844068073572)) (node (lf 3391851) (lf 693635711173345300) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 936830091722801172) (lf 1597573)) (node (lf 88521223381137) (lf 1117021358502264843) (lf 88521223381137) (lf 88521223381137)) (node (lf 40136939708425) (lf 8486511180285328752694) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 1130494776270176282) (lf 1941739) (lf 1941739))) (node (node (lf 24740957921293) (lf 94561892663303) (lf 7674593220167616217120) (lf 24740957921293)) (node (lf 96768164659336) (lf 8855491081263790243864) (lf 96768164659336) (lf 96768164659336)) (node (lf 62127843434569) (lf 131949851967546) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859795) (lf 138002668585030) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 123154362794042) (lf 999913472794427462) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 8855464061865049227292) (lf 35737416622125) (lf 35737416622125)) (node (lf 1646745) (lf 9150620998433449492552) (lf 1646745) (lf 1646745)) (node (lf 3244303) (lf 828752500516749320) (lf 3244303) (lf 3244303))) (node (node (lf 10805780617) (lf 109960491941960) (lf 10805780617) (lf 10805780617)) (node (lf 16711622837) (lf 8855337974269622157364) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 1117018060370149476) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 7231817308207136849932) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 702645113813434392) (lf 828753600967917590) (lf 4630585349)) (node (lf 12013854883) (lf 8486204919017992585240) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 123151745286202) (lf 58829979607107) (lf 58829979607107)) (node (lf 110620845065368920025317422) (lf 137999447277600) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 647199) (lf 98965106671668) (lf 936849888300892192) (lf 647199)) (node (lf 1053937981860438154) (lf 819740897981153308) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16175079633) (lf 1117010363385823296) (lf 16175079633) (lf 16175079633)) (node (lf 16577781943) (lf 6493884492663606050824) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147957909) (lf 136348502523962) (lf 12147957909) (lf 12147957909)) (node (lf 1466419) (lf 900814488306401324) (lf 1466419) (lf 1466419)) (node (lf 1126021967331803290) (lf 1008923972731666518) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3490073) (lf 828759097586614280) (lf 3490073) (lf 3490073))) (node (node (lf 981870491076804746) (lf 117657073336406) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8523309111) (lf 9150611980239078457396) (lf 8523309111) (lf 8523309111)) (node (lf 129757741858980) (lf 1130494775062216712) (lf 129757741858980) (lf 129757741858980)) (node (lf 3260747) (lf 8191102043237306908684) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221798021) (lf 1026904286984699928) (lf 6272613645666841002010) (lf 13221798021)) (node (lf 12148056197) (lf 1026904284635545624) (lf 12148056197) (lf 12148056197)) (node (lf 14027415693) (lf 981902372551442490) (lf 14027415693) (lf 14027415693)) (node (lf 1076488969238724782) (lf 138001058676774) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288473613) (lf 98965107228724) (lf 101166210400294) (lf 3288473613)) (node (lf 95119232770189) (lf 1080949679992553500) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 1080989262411497536) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 8191020976244990836744) (lf 1941693) (lf 1941693))) (node (node (lf 118209782145171) (lf 123154631229504) (lf 118209782145171) (lf 118209782145171)) (node (lf 1387137825643986964) (lf 8855446056262632734764) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105784551419033653416149022) (lf 8855464095949909688410) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 936823494653034504) (lf 3260711) (lf 3260711))) (node (node (lf 103914654638229) (lf 119855223881739) (lf 103914654638229) (lf 103914654638229)) (node (lf 15235375299) (lf 1035927976698921014) (lf 15235375299) (lf 15235375299)) (node (lf 135255904018598) (lf 1130496974353940492) (lf 135255904018598) (lf 135255904018598)) (node (lf 3375457) (lf 1071933684510670860) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740205143287027277830) (lf 85766202163211) (lf 909828290133966874) (lf 9740205143287027277830)) (node (lf 15503646887) (lf 8412679151501408124952) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 1080987063388209210) (lf 7449747535) (lf 7449747535)) (node (lf 9445818464107209818288) (lf 1130511270421233712) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14027071633) (lf 1116992772206690358) (lf 107764488126532) (lf 14027071633)) (node (lf 401455) (lf 8855337961075482624028) (lf 401455) (lf 401455)) (node (lf 14967038103) (lf 8855401035659521736776) (lf 14967038103) (lf 14967038103)) (node (lf 3326211) (lf 828747002958528520) (lf 3326211) (lf 3326211))) (node (node (lf 84122774184073) (lf 9060728896) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957927) (lf 981883680853540916) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401457250336) (lf 8634112177562782056544) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375413) (lf 666609715362562060) (lf 3375413) (lf 3375413))) (node (node (lf 6375596055) (lf 1035953267949748324) (lf 6375596055) (lf 6375596055)) (node (lf 1876165) (lf 8486403093894271664182) (lf 1876165) (lf 1876165)) (node (lf 1630363545429098570) (lf 1130525562193559572) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3260783) (lf 7231844334202947633172) (lf 3260783) (lf 3260783)))))))
set_option maxRecDepth 524288 in
private def p38608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4495052a78db21a7434c86d70da20db495052a59c4a1b4436a86d705260e5c7118cf105920c841e48dd71b5a386c0788683097e08aa951c6d1253d4a865e5824b0b7e366294bc6d1252e4a7e1df83b119e14a6e2f78d98a52f465434e86910da24a541da929725364a76144838f17e94a6e8ca869d0d221b4494c5297a32a1a7434886d1252e4a661c48bf4a52f46543688bf50d3a1a6434886d70da20e3c1cc827f19de16fc67285e519b94a5634e86990d221b5c3688c3307120e3c1cc828904fe36bc2df8da30bca3662949c299052e388c1638e1c840f03ac061820709494a4604b86d3021e075c0df518781e2461a947c17102de37bc8e58dd2a51b38842fe8e2aa26b44d46dc528b8da61b5436b86d10b0e125c944c6830cb54a1e34c86910da24a162ee865ea507124406b5281a432396c73985cd04e549fe24b856ea4fb0f4c00a527b890e398a93cc0ef245549de0879178a3cf37c40b68e06a377479c03487210ebe030c31e82749c97030c8dd87649bb7392c6ed8ddea4eb08cc2e88274a48301a48cb924104e549ce06191eb232d49c6408875ca4df382c6fa8dc124db05bc0a9526b81ca037c6d94e4b859a0b2472552698ea61c2e408870aa49f01a492752678bfa3992932c171042d498e2448e62a4c3019c06191ed02b5497e36984ed09e215cc734525d81da030a92dc8290f1949661eb8474a4af023416680a4a4ab03a40728dbaa4a71b4467291f10c6a33c2928c76523ee0ca26edc2c71bb506460278190a49f00ec03c524d9cca174474e51f9a3f20292925c8230e2546468c88328a4933a7c22f8de2a48f0ddc8cb52458b96387a921c6d301d203b471a85871ccd49062e88e72a47f18d43188d6ca47b03d491dc057016548e6157875b246f208c3b251eba3d61d7291ac069242148ce3198d68a46307bc0e3922f8186028c916c71b10421c42915c095009a02ca914c6d1192a18cc647417f80de1b649138089030a05fc0f352278db2013402781ea8de700e437e807d04de1c1c00986f30f561042912c48509123a728f0c7b50e03030c38087248dfb1d643b086f30dfa1c1c3d991e0a4471c7c06151dba3b60c0436991dd1c4239cc73b8dc10912199c6b38c9103561be6061871b0e3e1bcc37c87070f5e47868f0807ca443030c208871f243f20443d7521d85be0afa90dc7610fba1eca90cc06900d6398a90bc4930ae548561379213845a0b0a908c23304dd483e2b984ed1d0248362e883d3082d482e1e984f1082d482601782c2a40f472c71c520589123a02901c0ff2403162c1155195812e46528ffc5850add47f62c2822aa3f701e40018152865703b423f832aa3cb479423f8dcca3f31c4c8fbc8230ee947d604d848d01ad47a68f480c2a3e7204439951f18da233d4676863719cd47be36b86d50cf547b639991eb90221c7a8f4c72123cf45440a951e58602476c6e6832b8186199c391832b0ef71bf43bd51e38b9218fa8f0c0070821477e2fe8e12a3bb023c0488e20a3b703b40728dcca3b30fc42de51d7a3ae393a8c3c09503ba461a8ebc2c71cdd4756410872ea3a701e4061918da31a1c1a8e8c66506591d264008748a39f1b4411e82c2a35346a43ac51cd83ee054a8e5c1d3236947264108758a38f208c3a251c585ee470e11b82c2a2771b4c230845f1d463a6c756806b08f60f3c20d91bf1d5e124c2b785730aea13b489d51c190421eaa8dfc47b00d607ec061871b0e3e1bcc37c87c50f5e12942a6840ea37b1d148ddc8230e3946e63a488010f7d46de061918d0e9d46d636991b3812e06f28c4d189038e02546f551b184da46be39a88010ebd46b60a9807923571cbc8d4c8210e0d469e4118728a34b01348a651a39d5a117c6f5514f8136453a8d0c737046609b48cfc6fd0ec1467641587f7904a1fda8cdc76101861bf439151958da646528ccc0972329465e119826ca32b04540e05193864e4646061918f8ee64636410871aa31703b419387730de61c6c061847b1d4546260e181c5038e38046f5918780aa02ca8c2c4871d45460e36a869123030e64367517f8a9616428bec3ff0b7945ee13f85d8a2f31b4c8bbc0970381458625c8678904f19ec34184910cbd09068b0878c847f08fc12086a48e0b1c1441340a9815211d28bac34322e71b1c1ae9171902a1e0641287808e0b1c1440986c6a2df0eac370516d8d6a102c279516b869a0dba8b4c12106b9459e37486cea2cb1aa43635163847200d23cec7050f391e2e414878aa2c320a43bf473f86820d72381c7030e7d1f3e41487cea2bf4574352478390321e0a8aec02f006216c28adc14f09e9456618a82bc85bb08dc16e82baa2af0d940888146a2ab032c112419180da03dc0c88088a2a71ec48a8c8010e6908ee06780d3006908e611c823b0d49453e2498458a29b01b407f819f229710dc044514981ee061411151478cf21a0c189849701ad451607b806d033e10d404451438a56161c89a5141891e132289fc6d1193544f607e833ca277103c25291398f5620843e25137862619722c7c58f0dc144d66e585331b9d161e2c3848f0add10ce03680fb08660222899c3ad0dc144c618b82bea25f08f415d47e9904a1fa2263c62d0dc112ce25984c701ad44b64148826a2571ab436341bb823a06ea894c6af0d8d449e26a84d70069449611e83150509) (ReplayFast.packedGroup 6 0x1ed2934c0950da20b6c15f522da45a030a929c71d018546f61d280c3237a06ba91dc3130cf148e61d28e6ca39f02645114b5196a20f2a8dbc6d101320b5c160518da4d2085a89fc06501b644fa6f8c039007637c46e982e51bed44fe050807b1b5b1c2c38a4da38216054a6a5c3a5055933c604882ac99db205c0614ce5861e0b0a511c6d114451e3e412878e99bb019407181f1042e054c8f98752837b1b6404b86d3037a45e408781ed013a46549478ded02e6381238cc79b0e312dbe3b487dd0e2d0b9604a80f305ca48ea5a8c4b30f411c0638087cc944708f418a82c292db1f7437d49339c2e1b9470c4931884622be061918d00f520be00d804d03da06fa413d1b70435205e40087208f1b19cc32d44b39032205a1a5c72301850cae3e987e5105d0ac61a1835c85530aa41a582b1232a1e3419584b30db21a7434886d7071e0e2413d91cf05120bbc499478d89661b6434e86910dae24cc31e838f071209ec8e788268c7b1b443c642b18da20ac431e878d99ba24c489f463d85620cae368863c85630ac4064834b1c460bfc154869d0d221b441bb827b1c3e0e1c034839907220e5c45782a7062e38c41958e1b03e60f24074896d23261224714432b9c62388c17f86d30da208ac511878d19e20f0c3728e2f0b0e38b44b6832a944738c471186d30daa1b5c368913f0dca38bc2c38e2d0cfe25be3338c968f1b1b441da8bcb1b5e0d0c1d3878d1052204c89585051a9524ce3688932915f01a471091dd046648e48cb42b186960aa415884b30da2473c457893396a22d1a457c6d90dae0bbc1448e248c7b337462244b38db21b5c3688099012a0bcc45742b19c3e0d2c71182ff05521b6436b86d10c7a386c259913f168e24d44998c4507722f846438e250eba0e5c408876705623884161823705ee03c40588222896718f470d8b6f00de387c1a58e2305521a743488cdd070e0e5c4b780d901ca03b406f8223045636e47168dd702fe0254259496f99ba0ddc03482ff0da225bc1da83b3144a321c3b087590fba20843918773065219846728a2301853396368847701ae196c07f8e3108fe38b2643c0690da2321a4b7c0690da225bc193877710221d74643d19704da484c710463d9c3e01a41a58e2305fe0aa436881f3079203a4622896d19e20c9c8c983bf0eee11dc408875d04e64a1c31e8e3096df387c34e86910da2380c1c7837b19ba2f82413c28905dd0d2e154834b0d3a1a6434886d70da22dbc19b8cdd104e0ed46d68c87070e0a1c13f85bf1b46178c6cc4c878d321b5c3688293073216fc94d8dae904f0d2c4138b6f19ba0cbc19b869d0d22339413f8c87070d3396368865724a638c25b7c34b0da22d465b783b516a1209e1a5869d0d224654413828d071e3376368929f0da230cc1da8bf4990f1b4434c82930dae16fc146869116a2337419b8ced0bc61774672479d8f3a1e32413d1950d3a1a441c4834b0da2209c5fa83bf19e1209e34e869107120d2c36883b5076230ca1a5c69d0d221b4489f8b47066e325c622834b232a209c1c48930904f1b4464b86990d221b5c14682930b7e321c2f185dd191d0d2e89f86990dae1b441dc8be11c4a0a4c1cc85bf193217bc64342a986960aa489f86990dae1b444138e25052638742df8c8704962e141c89292904f44fc34e86910da246544139296a533123c2498470904f465489f869d0d221b44146838f25250d2e154913f0d3a1a6434886d70da20d2c8ca9299104e31141dc8be1071e0e441448b851c9a16fc1258c86904f1b444138c44a2e345c41ad4827a32a44fc34e86910daa1b5c3688321192e0ee45f0838f04fe09ec4135299a32a44fc34e86910da24a5e1c49293988a24c61dc8be08697389471182a90da244fc369929301aa0d2c70e82c71c420c5c71886e51c5e15bc4988c9706423112498c6d50dae1dd625f867e86970aa471192930da224d41628289052e36e4072834b1c3e035471182ff0da224cc498913f1c420c6c11982b30ece1d9440888230eba1dd48cb92110772171c94ac32d0cc21952949c2ff0da20aa44998935126244fc16282bf1c420b1c9498e1d1b720a240728e1f04660acc3b387651022208c3ae8775232e48441dc85c70b960cb471886610cad2dde1a1835a8693025c3688348869708dc16042a98da24a7c1544349858200bc8bc42a985520d243c688290efe1a7434886d106964a541da8b77252e465494c5297858a1b44710929701324a7294ac2a9058a1b445129295232a388494b929d845a0b025bbc6990dae1b445bb8391172e0d6c12485bf25492dde3688bf486970aa434e86910da20d2c5bb43498d3a1a4436882a9074e0d2c1a48b7786864a5c8ca9295076a4a8494e9195012e1b64369869d0d221b441c48b7706de043c0e052a18db21a743688b9717ea0e441b65297858a1b4c36a86d70da2388404c82c1057e00cc11b823d01aa0be4187831708b2387470f8e231c6238ac166806904da024c2428dd70ec21f7439187c108860f4471384671c5a19fc076866701860f0c6d642a985524a5c95192a1076a4a9c712929305120a4c6dc8e1f1c460194072919705921d843ac8dd70fba20843868773065a19a471684671c4e10ac01f807ca54f387471286990dae1b442df8bf5254b0e445cb824b19b94a8634c86d70da230cc9528e1d254e)) (q (ReplayFast.packedGroup 6 0x17449a981f926c54d4e2978e79268e03949a9830f1d0d4d8e74c86f91d413a66750841f08463a6422d8eaaa6c339a475786990d221b44750935f8bc2323e2e88c8ea4d30c3c934535585924d42320d3550cce19049aec42326b618c4253535b8846019420a854d09494be604d86d30da24be29acc3d726af03cc23a52f9891a040497c8458a6ab108c2a784a4964b1b443198635245206a459252fd80ca3a8c97e8e9aa6971b5436b867926954d4e04d86d101b2039406d80e726420b0c01280d7091a3a149348de6a6a300e4052534f8ba21be2321c7230fba200c7548307230a0e943728e9d1d524d2c33085c90c854d2e3688c9b0d321a4464f86310bae32523b3cea90d321a442f0924d192906ae04780650da61b440d5852f268e026c24a932f08b23a8473c83cd07ae3a6401f841f26963aac22f8de901b64d3417c831306323a1c73482c904660ab403e870b0ecd4d3604d84950da61b4422c802726674ccc32d534b811e0194073847b26960be40fc9312a69711ec07386d10cb6197c33085c7094e44e49a1534981ca120497653478a5e14c4753534188f201941e99340a68b1b4432f85c708f2039c0478065060a030c38e871f104620443a287650f5e4bc4750934380ca4d062118410a62301943688a23058639a411b83092622395a99fc0e501b6378299ec0e5090e173497648a389221b4432d867324fa4cf445180d700e24a1a451ce830db21b5c451527d8da20264161802524f9228e04a8de505e60b24451533d9d0639d436c86d701fe03d4720933b9bca0bcc99ac2c925c54cce04d9336a4fb1b6436b86d101320afc16180d7046e4cca8dfc40f00f606b6276816b02c506ae0d581ad237e4cd4068927ca673198419653358da20e9493e8e79004a008416152f9804e035a8dfc5330da61b441d291bf004a008401380d101a60b0c97c5273860649ca93ec08f0db21b5c36883a51cf202645118317057e4cbc1618e691d4e08b411b83091cae00f493e8eab09224cd293ec06501ce11e4061871d10461bd493e8ea0a66f130c06b51bf8a660e948df8e73265e3a7299ac65b01ae19cc999c0f505ed4cbe04c86d1062e0b0c01986d3092a1162996c5c7233546fe1d28533035206ac0478065090e4cb48df849b01fe12449988e752642026c06d803901ae028c17c922ca37f121c299808f0da61b5c368932b0136125422c8033079a0f5c23a932f01e246fc06b83171ced4cae03286d11cea3a9404c8a23062e039c995532d890e023c03286d1265a126c24893311c6e4c84071803924620be417f931f0cb54cc624886990d221b4404c8a23062e4a12996c4870a66023c36986d70da24cb404d849508b200cc1e683d708ea027499791bf26420c5c16151bf811e039c21191bea65f1b4417c82ff01ae0b0c0798e6ca65b01943688e411cea3a94071809914460c5c995c2c30846399411b83091ca64c46061803d26214ca6368865b1d0219cc74f53279d5e13c470c53258d361a4428186d31c1639e473d84f10dca34d2991cde908be3aaa990ce791bbe39dc299845f1ce94c7e73686731ced4c7670c810b26370e940da53199d4638fc912847f038e49228c4ce4723120e9416281b5001e0ab298bc72501854c5670b85331c2524ce18291cf1ce5158e8ee86d30ac631dc0da810b1265158e94e83a51c1639e437284f10ac54c4e06193118e362084383807ca61f38dc0e28df4a61b108c0b7807aa61705bc0aa530980ca05c40aa52ff80ca4bfa983c2a9251a38c2982cde51bd614cc981c5fd088d4c0636986e50a662c3a959c30525654bfe061871b10421c1c03292fd807e107c03e52fb8da61b443e487cd10221e6c3d787250822030c1e683d3060a4be622c8e74a5ef208497ac7c5094d4bce0e38ad2a5e30c141d28011002606d421f82b2a5df13c43728c68a5db109437cc0650df14bae2a281aea5d314c463852e789e2498266ec17119b948969128ea309023aa2972c71b01854b8e1e483a516794b8621684aaa5bf477471092dd8466466a96dc4871c51463e06183c9231e0cb296cc42309554b5e1d28c6aa5ab0cdc15f52d3861a0c2473552d18da639d437285331ad1466e8cd826ea59f122471f480b904a202c34752ad8da64ab4966c3b1077231da965c6d317da333c964c3bf18794afe03292bea58f0e941e252c58e161dda961c06500fd4b0627685750ad94afe01e8078a57b05c407182fd0e194aee2e3865ea57339ec8db8e58934f1a4436a869b012202340498e371bbe39d4739845f09e2140c2c88e770af6269a95bc06523a54ad601c803b1bba4a446f952b3861a39ea958d1cf0cc239cc7408e3f060a0394957c3c9065947ee2128410a35b15ec255470d80ca1c343ee876104da003c00291ac8e1b0194386873723f546162459184a3d747ac13952ad8da6306c1da8bd8a55720043cb52a98906030a953c37b1c1918e60f891b50db21b4c04b81c1021e080c0f680f3020a070c18182330122054c3978735104220043a787210ebe086406182750aea1b4c04b81c1004611dc31c80d70ade0c4c8c28eae8c7b18f462252a58e460ab43b4c7dd0ed1470e3688e4d1cda02648e152a38626197a94ed29d1c6146de11b91b6a5430354264529f80de13fc0b1529d874a39ea3d4c8110f514a6e11b82f2a52f0c3c72d52938f36) (q (ReplayFast.packedGroup 6 0x20443d7939d273f4d1c27f8e10a73b01946d6840f083e160474b52d983564b649b28e9d03561eac96c93650da611dc2b783a5090a11e421e939d1d464e5e18c9329063a4e5a9cec47727364d54912539b8da61b4474f8e810b0e38fc9ccc3c918894e5e36a86d70da2196c9c9c4bf0d054d9636984770ade120423d9364a5b34b649c952b18da615bc2ba86d10632196c970928b25614b86188831d0da24ca432d866125c14cb6032932ca68f07e40479346a5d7125c75152d98f560c1404781f900ca030c38f88110f5e1c7441183a503561b4c29892d90ae615bc276939525d6103a9cac42326cb160475252eb8e8a023c00892eaa5b31eac18292d90a6206ac24793651d494e4633384a6a6cb108c04781f900ca030c38f88110f5e1c6c410870726ca4e3e032936b800e01f29a9c57509554b7692692dca5b31eac1d281ab0daa1b5c36892d926a64dac75484970632196c4518682a6d71eac182808f03f20194061871f10221ebc38e88230eca1d140d586d325e24dac06a83190ae615bc276840f08464d8a9a9d2d90f560c1404781f900ca030c38f88110eba4d4c732937d8b9a48429a9c7ab060a023c0fc806501861c7c40887af0e3a208c3b287450e3620843e28773054e06ac36986d125e236b48fc93690ae615bc18d84ed082e171c32a86610b023a142c292af1c854b663d58305011e07e403280c30e3620843e283a503561b4c368935306224dac75484970cb6228c2b786611d4a15d496c536b8f560c1404781f900ca030c38f88110f5e1c7441187650e8a1c6c41087c503564bc46d69368a6a706ac34c86910da24dac754849726a54dae3d58305011e07e403280c30e3e20443d7871d10461d943a2871b10421f140d586d325e236b48fc93690ade0c4c9b1536980ca1b4c36891f90ae615bc27684170b8e197c9b1c5811d5947e624784971d5936b603286d30846103c96084a48f5707e40d5808f0da61b449b1809b0926116401983d70f56398499782c305820c3c1628dad1d463a0474a847f007e49248fc938e9b5b122423d8e9b23464bf401f8dad0149398604d86d30da2124c22c83d70ade069c36c8e731ce2122423d841f1cf639dc22f934d0b0e12e46ef81e9062638dc0e38e6d07922b923d5c6d3092615cc276809b0da211641eb83cd004e00cc03287ab14464cbc16192d3061e030c38d871f1042204438387af25fa39849c88e629cc301942078417083e174473047ab8da6124c2b7857501361b4422c83d7079a01947398e7126d2107c3d587af104220443e2871f094a030c73b82f9269a4aca9b1c1ab26d648949be830d03f206ac047806501861c7c40887af26c6473c73a8e7326ff473c1e9937f26d3019436985730ade13b4207842326d14dfe8e7848f1cee17249a05363a6fa06ac9bf9363272714c474e539181321c7c408875d0e3620843b98707061a01943688e81271e0b14160802f045a08dc1368e5106ee0dec95f8e1102d605829c7c30d0da60c9c19483c90cce4e3671f85871d3d4d8e04c830d011e07e403280c30e3e20443ae87af0e36208438386d127163994926826f04e608b4009800506ee0dec161841700f2384c06884ed26c54e2e047806501861c7c40887af0da60f4c9c2938701aa15cc2b784ed081e108c9c4c5811ccd4e1e04c871d10461bd438d88210e0e023c03286d1058608b411b8e49007a005403e8109083e37cc2748e60a70b0f4c04c806501861c7c40887af0da61b442e8841709da15cc06a82c3270708b48cd538180ca3a629bfc30d011e07e403280c30e3e20443d78e751cb639cc03286d307a6174420b934109da39dc2478572a6fb06ac9b58ea9244a39ec04c8a2325a607e4047806501861c6c38f882110221c1c3d7921d1d454dee2769260a43b1b4c1e9921d08463ab49bcc48f26df16042b7521d8132019436986d1081e01f42768039007a15cc6f58e5901aa487295cc71f10221d7438d88210e0e39ec04c8a231cd64b4c03286d125720c3c11792bf058609b40b58025005e0ddc1bd81611c314dae0fc808f00ca1b4c36884970ade15d49b791cf0632196c73993750cc24dac3d587af084a208440887c50e3e12ac06182ff263d4dbe9b3937126ea4dba9bbc37b0e194dd69b98e9d1ce611e49988e9ea6e7120423d8e7526623a929b8c2ff061239729b7c49703f2023c03286d101861c7c40887af0eba4dac7399215062e4aea9b6c6d50dae1b4418b865b24fa1a0a90ac0650da2398c7398099062e48529b5c6d3092e15cc276856f00ca1b4499583d3082e103c2e384230cbe0c5c9b4c5811ced4cae73a933126554d9e24b93558d321a44368935386264a129a3c10b0a5f0dec93041ab835614bc9a3892b26a54c8e1198e998ba2466a495ce99011e07e41d2892a9d33036c073932292573abc1838e991d42122403280c30e362084388892b1d0e1be49a58eab08be4d546f4534b8daa1b5c368849b0cce19fc64f8637192d24ae74c8eaf1d421224183806501861c6c41087070e3e20443d7875d12561c7441187650f8a0c4497c8eab26964d962e49342a6970c1c00982b3269618cc253492b9d5e0c1c750848900ca1a643488e690bc208cc2e882751256104420a837706f6001c2768e1700f64d8e0b58166a6a706ac2978eaf268e3a84244809b011e39e45118e690616) (ReplayFast.packedGroup 6 0x4d549db53b981fa035a9dbc6d30d321a443688ea11d4617843728d6918ee35b44ee8631074a35c473993af861e4eba9dac06501861c6c410870700fa00148cd53af8da2026415f93518672035a91fc17d0356019491f92d581aa033c0d586d30d321a443688ea11d4617843728c771ada35a41d286311ce64b546b8523f83f211dc06a80cf011e1b4424a8e9d1cc60c24061871b0e3a208441187110e8a1d943dd8441000e4bc42b1ce7324d20afc6f182c5014905f60be935525a6108c23d81ab011e069c03286d30d3a1a4436881f901861c7438f87211046204440087450f5e1f646f884ed247e03f49a8809b08b2009c01880d7061e158c0b48163030e0e1a9a8c71f10221ebc38e88230f761a4434c85e108f606ac047935126864ebc220924ca767396c9348ddca75f11ec0d586910d3217849a8871d10461eec04784411d514d4636983d3081a3a9c75493118dca35a291fc06508f6108c9aa871f10221ebc6f8871d10461eec3a2871b10421f1438381f90d221a642f081ab0da61b4496b9311013611641e684a7247e4d0a988c49b0daa1644211847b0356023c9889343249a17442238e691c6a18c48d652d789361b542c881ab0da63abc72392b90af64b5a988c1ab011e0194369800700220f4c206807b036239041058d549be3103c20a83cd07a64e749268ea88e33208c3dd844082fb108c23d831d011e01940fc871925a6030c38d871d0e3e208441188110e0e1f143a287af26a213b49888df1275e05ac0be807b000e00ec9a18e010ba237ca9d7c7b5261f15d42524df181a606ac0d380650db21a74348930f02d2058c1c3816b030201ec0f3803d1be14c4604781f900ca030c39088010fb21c74411874501aa033c0d581a70da2158c9939311058613c411693811c114d4638f88110f5e1c7441187450e3620843e2870703f2032c211847b0356023c032840f082a001c008807b036a06c40b583a50386129495c8575041617441128e348e3307e406a80d3019e11ec04780650da24ebc38c84ed26a2030c18283091cd2396c27882c31c1200bc0c48162a6a31c649d7849501aa108c23d86d10e361c7438f8821104620443e287450f5e4ea49a185c70cae198425593ad0aea06243dac0cb04551c6624a81f901aa033c211847b011e019436893b101860c14184932b1cb60f4c93482bf081e377416287b50e324d429d8c0650e3a1c7c41188110e8a1ebc9d4840ea75f12540fc847b0936023c03286d7275e030c18283091cb649a423853af892a108c23d81ab00ca1c7438f882310221d143d793a9081e4d0c27693ab275b173473484f11c114eae069869d0d224c3c0b48163031e0e1a987c1f901aa033c04786d1005e041408682c3036a06c41d2930ea75307e40d5808f00220f4c0da83a526554e9e2b785811d3d4e9606191ed02a94e8e061871b0e3e208440887070f5e01ec003840ea50b1a6434886d105f24a129d0c3cd07a64e74752536b81861c6c38f882110221c1c3d7936b081d44e618c847b0da2196c32f86610b8e44e29c4c4890da615cc276856f00ca4e241e683d3273a49349ca8414a73b1b4c368938d813611629c4c4890da615cc276856f00ca105c2e89388a273105489c84aaa71719843688c9b0c6a4d7a9a9c71f10221ebc38d88210f8a108c03286d307a64d0420785d109da39742b6866726a54d7e9148c90a27744ec047806527163a0c8edc667232144ee180830b1cb91f1e03280731cda396c2e891da8f5700e41e980a30e2a1c4c40888230f5e1f1c6d641ab83561b4c3d580e301ce44ec9c65319891e3a7a89dc1ab0f56038c06d80e726be025407292f325b20e9406c86d3227615bc9cb931908be1614721539780e20c4406b513b8356124c89d535f8da6379c2c38dd8a6331b4c34c86910da24d542f08aa70b0e39047238e350bfa323a553cea51d5a17f455352f38da638e42c38e84a5b31b4c94485871c6e49a46ec52899bce49a473b51a39cf649a46f5513b8f56039c0d5848f0a623a92553c6990d221b449af8e668f5706ac36c86d30dae1eac15383a525b2124c2b7939d22762a9c9ab8e811d2a49249cb939b013a0b24751863b05e62d2a74ac6d50dae1b4424d847f1d462c9618c9288954f026c36986d10356124c22c83d71d2a15bc1e682a7034e1b6436b8b2526aa3a048d192491d3e0274164858705e638fc0f481c7154d468e01f8065085201f438488230f4e0f92592c6d3034e1b6434c86911d46178423f92491d3e02742c384bf263207a456f8b2515c544ee9ce81ab25b2124c3d583a5060a1b5436b86d1091211ec89d8e9706324d5c9a692889d2f026c36986d1092611641eb83cd0062009c2b78581060a023c0328e671d2e08cc01f841f00fa1c1c41086f10eb200548cb810902160ddc6fe8e1502c20604747513b81361b4c36881ab092611641eb856f011e069c36c8e9b2276468c756841f0b0e12e472381e925e54e7636981ab25b2124c2b785750ae613b404d86d108b20f5c1e687ab060a07e4047806501861c6c38f882110221c443e287af273a3a5401f93a11cc64d5c74093a324920b2405253a3885212929abc09b0da61b4422c83d7004e1b5c18892f926ae035a9d0d2d901361b4c36881ab092611641eb856f079a15cc27687ab060a023c0fc806501861c6c41087c50e3e)))) (q (q (ReplayFast.packedGroup 6 0x3a241179380a6af07e424a80d5268b126c0be808f00ca1b5436b86d126e2030c909931f8b8e4c66341865683970c14061871b242620842e387c50cae1984253417d863a05f418881cb08ee24cc98c9329230a4c6e9808ea0a63324cc23b831109024b8497c878d24494b869ab8ea4926711dc23d847926ae3a720e5c1f9039624cc0be8311239e0c740d592b926524b8297fc6d31cf639dc372810113c2035a95cd3191ce63a6c75092b18da60e943728c769d373a8c321c4911d3d072e499817d0622473c0d5808f00ca1b4c32181cb2566030c38e871f104620443dd87af1d364c6c495856f26ae4ae49ca83d326064da274dc08f00ca05f48e783111266190c0e592b3018601c40d586d325620e9463b891d0dca035c0808eac83970c7403286d10cb6197c3c6931f0b8e4e8418281ca8c8724cc0be91cf011e01943218c4f2566030c38e88230f7624cc627817d239e06ac047937f1256123c24991f926063a92627c49709223aaa321c93302fa473c0d58065189e4acc047806501861c7441187bb0e8a24cc0d586d325620e9463b92ff036a1b9474d80111d5a116c2208642a5631c7441187bb126605f418891cf0356023c73b92f9252f4ec473a4c4f811e12542488ea51cee0f4c182871981861c6438e493383f24d8c0be808f00ca313c49980c30e3620843b987c5252e4ac4970d1cf03561b4c3688ea326ae39cc1d28c7125af17f474e52b1a5623a8294bc08f00ca05f4627893301861c6c41087c525ae4d8c0be8311239e01c40d586d325c239cc2bd83a51c7e24749dc4c4fa6c605f48e7808f00ca108c94b8c4f2566030c98dc71f10221ebc38e88230f761d140be91cf0356023c03286d3125615cc2769357081e4ae4008931a925706ac0478eaf1cf224ac9818ea6989f108c0be8311239e313c89cc42300ca1b4c2b9856f09da15d489c4c4f893606ac03986d30da239e49a283a5189e3a9a94bc17d239e023c03292972566030c96bd36302fa0c448e780710356069c36992d701fa035c48e89e10dca4a7296bc72110021f642a5817d239e06ac36992d70dca31dc2b083a50af638da97dc095013611c294bc17d06224d8c368865f0b8e196c33091cf00e206ac04780650da64a5c07e80d7013624744f092130782030a94bc54b0846126c0d5808f00ca01cc36986d50da2164497d92971c6e030c1d29213189f2474627845907d210e297dc6d30af646b44e192faa6070f4c98153a78da631dc635855318bd4d8e0be91cf26c64e9c24d81ab0da61b5436b86d11d4639cc1d28c7118ee18cc33c8c72a74f07e49d353b187a611029d3c17d239e4d8c959808f00ca030c38e88230e8a1c6c4108707274e108c0d5937f074a4ebe0da800300f94dfe8e78e7909264ae638f88110f5e473c95c937f1ce94e9e9b1808f00ca030c21181ab0da64e9c1d28c7725fe313c37283f51d354e9e39088010fb206ac95c86e5273f15dc2b0536382fa473c0d5808f00ca12540fc93631ce63a74182938f81861c7441187450eca1eec9785363811e01949c780c3060a05f48e793631cdd4e3e9b18423092a125c0be8311239e1b4438d92131042171c3e286570cc212ac7488495084639bc0d586d327620e942a98c76a6c70a340be5297860a38da909c71f10221ebc38e88230e8a4ea49a151eba3d6030a8fdc303232d1e3636883130f19072e061871f10221ebc8fd417d82fa06ac0e5847724264d5494b93018da611dc9d352978da611dc2b7848926c5484e23b9213230a3abc24493b6a42711dc9aa41cb839605f490981f9011e01949aa92d301861c7c40887af252e4e2436993a6a52f1b4c9b1856ea42706ac36986990d22123c24b91f92632399c2f085d118de35a41da8cc6839705f40d586d324264d540e58e691cce39ac372810118ee27744f080d7074a4a5a0e5c1f9011e0194909935525a6072c0614df19d5639e40808df0a47f071c98041cba5a605f40d586d30d321a4436885e1276e072c2e889cd1aca31bc6b483a50dca18cc73c93af1acd072e38e88230eca1d140fc81ab011e3ab495c8101074a08cc0d981b5055a462408482c51c02072c8c38deaa42705f491f92d325aa06ac36986990d2217849098e691cd64d3e37285c91ad1484e0fc808f00ca030c38f88110eba035406781ab0da61b449a785d118de35a41d283bf0dca39e49098274a69f07e4047806501861c7441187bb0eca1d140d58eaf1d5a4ae4246864325e34bc4220523f83f205f40478065092a12447528e671d3e0f4c18480c30e3e20443d785cd23f536b63d6844590461eea0bec17d08ee11ec23f93551d4505f60be844526aa4b4c6d64df181320c3c06b4dad8da615cc2769355011e07e403280c30e3e20443d78563273e398a2b1c065084637c2222c1f902fa023c032849709264b4c061871b0e3e208440887c50f5e11147318e6507a636b2222c08f03f20194061871d10461eec38d88210e22124c06a80cf03561b4491f842325d63a7422284410bfa001c2b1523f811e07e403280c30e3a208c3dd871b10421c1c34884970d32178424980d3035648fc74e938f088148fe04781f900ca030c38f88110f5e1c7441187450e36208438381ab0da648fc1d281b518de0414008800302161744207807b035a386291fc08f03f20194061934f257105f691f817d0356) (q (ReplayFast.packedGroup 6 0x1946b592d301861c6c4108773035a05f40d586d30daa1b5c36892151c923a8c3e38d6d0c6219ec6b847c78da61b4431b86350f8e31c290ac1cb1ce5392604c80c30e3620843b986d123d6466c1bb822d255a0b041628326839701fc0fc808f00ca35ac96980c30e3a208c3b287450e36208438381ad02fa06ac72481cb074a1a4434c85e10356023c36986d118e231dc48e81b5036631bc0078109038618dc1568e0125fa0b14164805d1bd639c607a80b2839706ac0be807f1ad6392434886990bc207e4047806525a6030c38f88110f5e1b4c0e58e6b1cb639c49c4934f1cd139c606a848d270e0f4c73241cb835635ac34886990bc207e4047806525a6030c38f88110eba1c6c4108773035a1b447388099039619848c8832d058a4ab41608377045a09b20e5c6910d3217840d586d30da248542e881cb238548560d5817d00fe3924047806501861c7441187bb0e36208438392fd08b64ec47544e718da639ec92085d118de0efc6b44e498d221a642f086d30daa1b5c3688e670cfe3ab42e881cb1acd35ae0fc8d6b1ce20c1490a808f00ca030c38e88230eca1d1403f8643035a06ac36983a518ee24740da81b3001e070c15682c505920b1c724806501861c7c408875d0e3620843b986d1232e4cb41dc9294a42b01fc0fc808f00ca39c418280c30e3e20443ae871b10421dcc6b58643035a06ac3688e670466465c99683770caa4ab499c4e7180fe07e46b5864302fa4db47394d6b9ad639c418281ad0356023c03286d301861c7441187450eca48541d2891d036a06cc00781c3055a0b1416482c71c93377491e8e48a42b1c7c408875d00ca4df2738c30500fe023c0328e67046607e42e6919a9ad706b40d5808f00ca48542489331250a07e40618d6b0e3a107c4118e710e8a1eec22d93a908824caa90ac1ad00fe1b447338e770612026418b82c3057e07e411682c526a506b60be81ad1d013a562ec8d68835b05f40fc808f00ca06b4744830d01861c7c40887af0e3a208c3dd807f1d0a06ac3698e95239e39b489d937912553a567448e852576123c9c441ad82fa07e403f8e8509223a548e78319265239b421281ac9d2b05f40fc808f00ca4dc4061871d10461d14740817d03f201fc74281ab011e4cc47369239035a06d420f81091cfe13a46fb407f82fa1b5436b849b00fe11dc23d8e950d064852919c3a506f62f6290ac47b08fe3a8c36884770caa1a6434885dc8f8f0ed4196407fa42a48cc8e7849b02fa1b5436b87c70cfe01fc0d586d31d4639cc33383a518e548ce90a849b02fa1b5436b87c70cfe01fc0d59232a6a7023c03280c30e3e20443ae81ab232609b41bb92aca68b1b4c33386e51ae148ce34c86911d4617849a2521582fa01fc74047c780fe126c0be81ab011e01943e39215239e2c9417f849503f23a749c78e72a42b07e424d817d0daa1b5c341808f00ca01fc3e382ff01861c744118745242a06ac368865524660e940da800f265a398a919c07f0f8e4854368865b062e10b46b552158356023c03286d1019e03540fc8e630612030c38d871f104220443b9875d242a171c32b866123220cb416292ad057e0ddc8cb8e72a42b398c032921124291f1e0be8e80839748cc6b2407f83f21f1c03f91cf2566023c03280c30e3a208c3a2871b10421f1438381ab02fa126c36a86d70cfe4d4c0e5842326ae1b4c73d86671ae212ac37285750ade39e203fc17d0f8e072c0d5808f00ca4b4c03f81f9018501fe34886990bc24b4c24d86d50dae19fc21186d30e361c7c41088110e0e1ebc3ae856309da15cc95d9345264e01bc03f53458cce470a03fc4ed00ca39ac993807d00fe00140b5826d06ee059a95dc6910d3217843698e5d1d123a1c909c6e50ba235a23e3c17d0936072c59281f90f8d2c9636a86d70da22c923e3c423011e01943e3830501861c6c38e882110461c1c3a29356835b023c032817d060a030c38f88110f5e1c7441187450e36208438382a703561b4c91c891b036a041400880030216103c03d81ad1c191f1e0be93710f8e072c211808f00ca1b440618d6b265e0c5c95d92129ad7023c03280c30e3e20443ae871d10461d1438d88210ee61c1c0d586d11cb64ed403e85c70006001432a81b504da19841d8832c8f8f05f4736932f062e4d120e5c1f9035605f43e391cf03964acc211808f00ca030c38d871d0e3e208441188110e0e1d143d78d6b26af0e940d5808f00ca4eba9a9c6d30da248e47448c7118ee4a763198c729ad7126c36a86d70cfe1b4c3688e6d1cf6199c6b88d6b0dca18dc73c9341092639d20e5c1f90395487674384f11c19072e24a80d50846023c03286d1039612543e391cf02fa06ac04780651cda39d417f871987a61c623e3c1f90f8d470e36986d11ae235ac31b8d668f8f05f49ab92d30f8e0a9c047806501861a4434c85e109361b5436b867f084648748e18e691cd6124c1d29353249a4d7a90ec2a725a606ac8e192b11cd5470e047806501861c7441187450e36208438381ab034e4ed403e85d100064a740da513ba5623a223e3c6d70db205f436880d5019e069c24d842326ae1f1c15f82c3046e0bdc162808f00ca030c38d871f1042204438387c50f5e470c9b1849922764874754536388461184253866725f91f1e34886990bc21b5436b867f0f8e39ea8e1ce5d2386) (ReplayFast.packedGroup 6 0x25c8da81c10046043c6f880d692571e346f3913b00221b64369892b227238a404b91b503824e5c0878df0a2731e346f3913b26a924ae36883130f1a379c89d865b0cc224ac18280910022019423d842326aa44e40d5923d81864bdc38d4de78022038c06d80e71c86379c8e58e2ca277004424b81ab092a11dc067892b060a02443c6831300ca1b4c061871b0e3e208440887070e66481489d8e2d189e46540e08e15020a043c904c4f1261637f2902c01100ca1b4c7149195038238440878df923c300ec8d1c16f00f144ee00880650da605f47158ea7232a07047098105021e13c49858dfa9acb46540e08e1314470414499c37b25cd24ae3c6831300221b643698a231256473c73b8e211266025c8da81c1021e35949cb8df181e603f40f64d65802238848ca8e0b0da6025c0e0810f1bea05bc01d82a900ca125424b891b1cf2190c21f842309e201ec20789cda3821c1a3c6c4910f1924ae9aa8a23062600440678495092e24ac321891b03560c244e64a2381b6039c94449cd812611dc189801100ca030c38f88110f5e05f47168c4f0b9a46549058e148c87004436986d11c52190c739492b80221b4c3688e1f0c86396a48dc0110da61b447158e750c8748240e041ab83fa080470b91951c5d05f6049842300ca1b4403f80c30b8e1c6c32b88210cc24bd203fc065012647849a040118022039c07280e3035601fc0be864325e644ec743464382fa0e940d5807f0c861b4c34c86910daa1b5c143828d0b7e175c3678c6d18de179463a47c78f4a1e8c1e546438da606ac0be83a500fe31dc3688c710d321a442f08c6f0c6e12d673585cd1d4506b62e68e6a82fb06ac00880e501ce01fc07186d302fa4cfc9798e891cda02547438a230dca39740d685cb1ad106b600880e502fa01fc99f80951cda288c34c86910bb105f60d5801101ca036c073807f02fa038c34c869123464b640d68071239e0c4473c92f925fe4ae42eb85c925a106b600880db2766038c07392d900fe468c0d581ad276e1b4c34c86910ba217844e68d690dca37c20d6c1ab0022039406d80e700fe05f434c86910bc24b542e884250da61b446b28d691a0a18cc25a91c282fb1b4c34c86910da23a147569289074a4ac46388c771d5617f431b8ea518de124c97085e080ff06ac724807f09221e3400880e701ca06b41d281ab0da6036499f80951236035c18c8e5d01c638e405a80b7011e019434e869106ee0e3c1c39197030e49f43b0407f8022039c06d80e501b206ac3698e851bce4a2418983a5012a246c06b807f051a3a3a03fc6430da61a643488e670b9a17746374011802205f40d586d30da21f1c03f9185114624ac1d28c7118ee18ec75785871c8e3a5e1e48c3c80ff1f1c008923d00fe01c418c86d108ee196c0d586d3074a247499b407f9d2e48f490287c703561b4c1d2807f0b0e30f41e48e3e80ff01fc0d587c7247a48140088e49074a06ac3698e69017e030404780650d3a1a441bb8387232e0e5c3b08c3d0fba0f243a58e45036603fc0e1822280ff06ac0be807f0f8e481491e8e97074a4a1415386d90da61b5c924845f05920bcc5a052858022120c74e527d8fba088c3a581c303653a5e91e92050f8e0044243848100fe05f40d583a524fa3a5c9b2527d854e1b6436986d71d4e117c1798de924cf0b245a0523d8f8e01fc74f817d002211dc592807f0902121c7528e971d554816008847700fe05f4742920506324ca49a684811d0548160be87c71d02004403f817d0902121c7418e971d0d1f1e008847700fe1f1c8c2892b1cc2122498d4e7187924b2a730c6d326de3aba72ac397070d24ae008918500fe3ab475584892601228e9028e888f8f00440be81cb1ce6121c9b98e611cf1072e23b936c835b3a14736831724f900460d6807f02fa06ac047806503f20bfc061871d10461d143b287c71146004417f81f9011e1b4c36883a518e224740da81b31caa003c08481c3055a0b1416482c724924b5c738401191461f1c03f81f9011e01940d6817d0396473c17f80c30e3e20443d7871d10461eec3b2874503561b4c36883a518e231dc48e81b503660044007810903860ab416282c9058e395491e8e71256218dc4958417248313b42b94e719c0237ac72c805b1ce148f636981ab074a247463b808f0196123c246892b260a1b940598e0100b6396272ac6d318ee1b4463886d50dae19fc94e8eac9147072c8e78e6f114639ca6b5c6e50cf619946b848a39146072c3e381f9035a0bfc0d58d6b1c934ab49654d6ba39e023c369837707024c94705857302164dea451c1cb239e01fc73b81f9011e01940d682ff01861c7441187bb0356123494b47c780fe07e40478065035a072c17f80c30e3a208c3b287450f8e0c64038807f02fa06ac04786d30da20e9448e81b50366003c08481c3055a0b1416482c71ad612449a6865f01ae228c2e380f52692378a6b5cdfd1bce3954592805b019602ca3e3c319239e1b4473b84910cbe171c9768e72839707e40d6808f00ca35ac96980c30e361c7438f88211046204438387730e8a1d943ae81cb1c9206ac03f92d303f2023c36986d1074a31c40da800f055a0b2492487c7242b499c73547c783f2023c0d583a5036a000c08286d3123631dc0329197242201e41bb87c702d6058498e4e498396398c0e581f9011e))) (q (ReplayFast.packedGroup 6 0x1c8406180e301b638dc8e58dde8ac700440d586d3012e07040878105232a019473d8eaf24de02448c2873510021c846ff80c280ff0f0496986430022019436986d100fe15cc2768563013611640198031079a45e47188e1f248a122420b87b30fba1d84672801100ca484471045638c861b4c03f857309da15bc1e092d300220aa434e86910ac646546f8838f061e1604288850d0b0a379c0de8639149e108c9ca85fd1ced293e5278a7b077e296231cc1bd232a004415480651c3239ec7358e4706f618e22b1d225002201947188e1f1c561bcc2e883d3236e105c70e87b3045e1f743b0826e80ff1a441e086990bc24b4c321801100ca1b4c36881ab00fe026c22c8031079a0f5c8bc8e271c6238bc922841f09121b942088a190f5e204438f80c301b6379c22f8dd680ff1a441e086990bc24b4c321801105521a7434d922500fe158c8ca8df1071e140c18791bb012244ec2fe924d1d4e384c3729204a2771b4c04b81c1020a465400881ab1c324c9c735837b24c237fe07180db2529158e34886990bc200447168e311c3e38bc37981010dca174404c830f142e035a03fc3c1244a00440d592d30c860aa403286d30d3a1a44073807f012e46540e08df1071e0414087830f237637fc04880c30e3e20443d787330ac649bc27891de80ff039c91280111c62387c71585d100fd37c636c86d31be11bce00893068c87190c37980d501a60f048e78e9b232a1b4c06781c1005e44ec34c86910bad4a3604892609d3700441548e2d1c624be494646f38022190c94e80d5019e0aa436986d10de63a6c71481c1005e0b0c73985fd1d3a4be474f529d81aa033c00882a90da61b4424791f9092638b475281c10bfa00bc1618e768de71a441e086990bc2190c06a80110d361bcc97c8ead1c5a399c75585d1232a1b9470a8503240b13c46a446f3802206ac1e092d301aa033c15486d30d3a1a4436886f3232a07041c7802f020a043c161891b01c6036c8dd92950bfa39048e58de4a3771a4434c85e11cf24a1490246f388ee0354067801105521b447188e1f1c564a3404992690586375c11680db2701190e06a80d3019e0f0436986990d221bcc3219297232a070401791ba8c870044379864303560f04969929c8c870354067801105524bac24992d70c854a76073847701aa033c03286d30da24a5c8ca81c1005e041408782c31ce6398c7088df901220dec0b791e8923711dc00882a900ca246c04880c30e3e2044399926f0bfa3994709926d1bf549be0328e191c0249b4735491b88ee0354067806500e6246c72d8e0b01260dec06191ed24dd4a5e0088e28915f108c073847701aa033c032807f1236384c6fd8091007605bc45746f38d220f0437991951256034c36980cf038200bc34c80d52377175c89d492b81aa1b4406786d3038200bc161810f020a465400882a90d3a1a441c7892b092646ec944c1fd1c32384c90ac5fd1c1546ee95980e708ee0044154806523764a1404880c30e3e2044399921500ca174470c8e0124db0dec93651bb8d221a642f080e708ee0354067806500fe3aa4732891b1c2637ec1198091237524ae8ca869d0d220e3c34c85e101aa1b4406786d3038200bc16192b3021e04148da81c30846039c23b80110552019434d81ab0a0637fc49593250122030c38d88210e221f1425384a50aea15ec9d382ab014e4a2431892959c8e472c6f552898da635a42a98d2e9bff00440d586910d32178495980651d5e39e47348e171bfe02442e8823323770dec0b791bb185d24ae959842301ce0044154806512564a1404880c30e361c7c41088110f8a1ebc252935d0a9a38642978e6aa50b39ec2e88e5a92571a4434c85e12566039c0329205012224aa902ce7b1cb6382c89cc6e506f630ba379c0e708ee004415480651c620c3437991cf23ba4a3424981ab1c5e030c372871b0e3e1c84410881110021f143d787d926ba4e7a379c0111c620c3421180e708ee0aa436986990d22178470f85d10de64a342498e2f1aca4c42379c01100ca49a43798dd69acb00447188e1f0ba21a4434c85e1061a039c23b8065035638bc3728a191257030c38d871f104220443e287af26b50f061e0878d18be1b44189865b12564d5262fc6d725f524ae19d9396878324ac3c68de700221b4c348869b019e11dc24a8497035648146b28e2d189e3a948ca81c101263854281810509e234d462f83c1227148160088497035611dc067878d1bce0c4c032864301220c14061871b10421c1c9024d658022125c0d5849508ee033c495878d1bce0c4c36986910d36359448d8e2b1d4e024418291950382384c281810509e234d462f9139877e49826b2cd65239e004424b81ab08ee034c067878d1bce0c4c03286d3227246540e0802f020a043c89d85c7268201fc3d88305100239e47058df50e6a49f6278930aa2771a743488285051a0e2289ccd65239e004424b81ab08ee1e346f383131c420c140be4d658022125c0d5849508ee033c3c68de706261b4c89c8e65123638ac75383090122359289cc011092e06ac23b80cf06261b4c3689139232a070401782c32276492618283091cb544ee1e9809308461e346f3806500fe030c38f88110f5e4eb420751398022125c0d584770f1a379c70f83090b9a01fa495c78d1bce0c4c00886d90da644ec4958e2d1be3) (q (ReplayFast.packedGroup 6 0x491470f86d30d221a642f0848d0926190c7168d65139d05f60088065092a4cbc9ce803107ae45e47138e231c52387c710803f083e039403e870710421d649be415780220aa40ab81bd239e1bcc8ca928902fa3a740ab81bd239e1bcc36980970382043c03f872f232a4acc03280930782489406143c180220aa48e789b100ca1c6c4108707078217f48f08df487831c6c410870700ca478470041bd82fa004436986d7252e46540de81fd03e606ac7028587239611c20dec07f02ae05f496992970da6025c0e0810f0e5e46546f6815725a601fc0be9297012e465439786d3038200bc082810f123606f41e08483090a11e47308eac87830d2404986d3012e070408781050e5e465403280c30e361c7c41088110e0e1ccc93783c10c724ad470491a31be518e6049806501861c7c408875d0e3620843b98711058a004415483290c62466c1398005045e0dec0528e0705be37521e0c0651c1a37dc9368e5c837b1b4c04b81c1021e04148ca86391bfd05f60ab807f00220aa40be91cf0de64654397856325121bcc36980970382043c8ca92b3244a019439a81bd1cea384c6fd8091007605bc061871b10421c1c03d8423272a4a742b741bd8da6025c0e08105232a4acc00882a900ca024c4d880c30e3e204439983c10ae615bc2768585037a05521e0d2b300ca024c061871b10421d3c3838011055246544d886d3012e070408791b50386123c94e83c10f5617f494792950792085a39ac6f30da6025c0e0810f020a465491280110552019439a809301861c7c40887331362293c2fe932726163802527c0651bea49f473c49b1a42a386239ac0651cea384c6fd8ea7012205bc27893a48ac73a0c73685fd1d1105f60ab807f00224b4c39a919502fa06ac6f3892b253905f603f815725a61cd436980970382043c082802f0d3a1a448ca838f0e5e489448d817d0ae615bc2c2850d0b0214440de8a4f08464e547568e6701264e1431c417d82ae4b4c03f8735012e465439786d3038200bc082810f1236489403289b101861c7c408873317ce055c03f92d30e6a46544d886d3012e0704082869d0d220e3c397922502fa158c1a482c51be126c634d86910a061a642f080931d52384c753924d09e226c26f8c6910d321784032913b232646442e89229076247aa2b1ce83254e383490e809324c105f639a8097232a1cbc36981c1005e0414087891b244a01940be91bb0ac6024496e491b8da20354161891a8e6b1a4434c85e1244a004436986d50dae38c47118e2b1c3e174439a81f30356386c2c3867f1c5a4d7c33383c31b4d1cd62e880930022388c07292ec8c87026400880650da20354161822d233609bc0d586fd08464a720abc07f00221b4c0ab86430e6a01c459283191c52025c8da81c101ae043c6f847358c86055c94b91951bce01fc0ab8643252e025c8ca91b50e5e1b4c0e08023021e37e418b810526e201948d0857309da3a6c72d8e091be63994048816f02aa1cd4400872101861a74348838f00220aa421e8e48a34301fc0ab8643252e025c8ca91b50e5e1b4c0e08023021e37e418b937100ca3a6c72d92b51c1237cc734809102de49ec8e94e9b80fe190c94b8097232a1cbc36981c1021e4dc43864df98daa1b5c368865b01ae37c4341470d9c221c346fc4df18db23a6a321c15700fe1b643698643012e46d40e08023021e37c4592831901ae3a6e07f80f503d937c60ab8643232a379c03f872f0da6025c0e0810f26e24a1c18b817d1bdb39947098dfb0e1b0dec0b7870c9bcf004436981fd03e606ac8ff8e048e5f038c0729207267d05f61e9848101264dc436980970382043c082919500ca030c38d871d0e3e208441188110e0e1bd4399875d02fa1cbc5f3ce091be6497c985472f8da6025c0e0810f020a46540328233002a00ec6f6837b232d05f636980970382043c8ca8df51c1605f472d464382ae01fc00886d30da2388c71582ff0126190c59283190cbe171c9a481f30356161c70d464380fe004471186d30d3a1a4470f86430ae615bc27f85810a1a1614701838f1c5a386c1bd842307922fa2321c0111c3e024c17f81ab267a38ba0abc07f0022019436986d1019e035423b8491092e379c0d58157232a0704017810f058622bc3218e9d1c2237e4049803b02de474a321c07f01aa1b4406786d302ae070401782c3115e043c8ca8011092e06ac24886430b8e1cba457c30505fe39b2397c8af1cee3a9474280912691190e36a86d70da24c621e0cde700ca37d47058e7700764c320bec16f249d055e0088497035612446f3847701aa388c7158e2d1c520bfc0be407f87821b4c36b86d10c8601fc8e783111be23a6c379849b013611649ac939680ff190c00886d30da201fc0ab809b08b238a401881c082af01fc1e092d30c86004415480650da61a743489297012e46548da81c11be20e3c0e18105021e0c3c5f3857309da37fc8d085fd1cca384c6fd837b007605bc0ab872f10421c9c09551a1a32a39d470581fd0c7137fe0328e191cf639ac0fe837b234249ba5f3c30f0da6025c0e0810f020a465400882a900ca06ac2b186391ce63a847328e131bf608cc372837b02de2f9c0a982ab0e6a2cec40083310ebe30d431882748c731b4c04b81c1021e04148ca80110552019404984850bfa396c6fa8e0b02de0dec0a987351002) (ReplayFast.packedGroup 6 0x9493486d70f761a743488499071e1c3434c85e1035a39947098ea9249a44e475341ad8e1a1a4424c869d071e1f5c0d68e488faf1a4434c85e10da61f5c7358e631cd214cc2e48c168faf1a6c34885030da614c460b8c070b964c9c751449982fa1b4404c830f0586009493486d709321eee23887ab82021cbe24780d689331c340be86d101320c3c16184990d221a642f080110da636fc6e88dc9226a484c6e7470d82fa49a436b863d8f1a11c2296c6d708e1126601780250d3a1a4414c8387031a05821e0d22d014905f60be83c103f24c1a1e0c1f926ce06aa0d6c533262a0dec734417d8d2206b434c85e107824c1c34e817d071e0e9424c8e651c263aa4926837b17bd12661e081ad260e1a74348817d071e126225acabf07722b4224cc3a509321a4434c85e10da212d473585fd0c7912d6368837b1c2238644d88c8e89331a4434c85e10da22f845ef85fd09690f060d693070d3a1a440be838f1cea396c705837b0da61a643488e730bc24a142988c16835b1a74348817d071e06b47158e1f1c060dec36986910d364d9c71485031c5e13c42968c06835b05f40d6869d0d220e3c92491dd26ce0f049b393550f1a0e9424c86f38dae11c4236804d2289126634d86910a0611dc90c86d50b221bcc98a84990216399474e8ea70e5a24ca379c6d317b24e9c734837b1c2d126623b8533262a39a47228c4f02160dec0758bdb01861c7438f882310221d1439981af0416054a1e0c69d0d220e3c00886d31b7e36dc89a9232835b1a74348838f1cea396c705837b1c161b4c348869b26ce39cc2818e7909e214cc603417d878205f498384990359159e75786d50acd06b637986910d32178407c806f074a06b47328e9d1d5217449af892f06670ccc06b41ad8da606b427f8572835b0e9436881ad0bfa326c3729360835b1a4434c85e11d463abc29981ac8acf16443868eac893305f41e087ab0de61cbc0c280cb0932159c11547ab878205f423b924923ba126424792190f56399474e872d26463aa23d5c17d23ba0f0424c848f2492486423b80cb0da61b441d287670a6231c42fe8e4701d6030c38e88230e8a1d948c481b28ecf2a9c74f470d8da60e949588c6b0af6391a24cc49909361c347538ea9074a1b943b3470d8e1a3abc1d285fd26c11c3634886990bc214cc95c81ad8da60e9495881ad18dd1bce00886990d221b446df8dcb1ba20e942fe85e1191e37220bed35502fa03f400886f30e1a36e2379c49702fa03f400887ab0de61c346e747ab81fa00446e5870d8e5e061411591490a1a05fa379d21908ee05f407e83c124924774299870d10461c743d6875b0fae030c37981850e5e13b42af857504551cd62ee86568e5f0614037869d0d22059c14c83868de714cc90c84770f1a01bc00886d31b7e37346e483a507a631dc379855f09da062492381668de7154c379470d88ee190a0bec78d062601bc92480110e1a36e47168e1b01f203ac0be8c5f01ad1c369aa878d078249248ee8477092e05f4396870d1c8a03ac627472d9d4a03ac720470d874a18e490c86d50b221b4c299864318ee31ac41185530f5a063452d82131c7e390c1e986f38946103a321c7bb0eca1d1429992f08c7300446dd80eb1b990f060088dc1053239ba0bed219092e11dc3c691dd0022030c0be83c10c7219066dc82991c4918e624b83770022392489a82991d1a11662998e90878311dc90c80c30e3e20443ae80cf06260f046438e1e878311dc90c80c30e3e20443ae84970d3a1a441e08387232e399473485331c9106f60de82ac878311dc90c80c30e3e20443ae871d10461d1424b8011074a06f414c826d1b7d06f60078233036a39942998e6882fb1c8440087d90e3a208c3a284771cea388473b8e791c6e14cc2bd855f09da4eaa0abc497164901fe400872c802301fc00886d302ae05f403891cf115e0f040de86d10da6026c00880650d221b5436b869b0c723a8c7408e291ce603948ca81c1012200c422c8477091a124c0618e9f0cfe3a84281871b0cce4d1437288211a9e1f142a684a88c731b44369809b00ca1a4434d86410c7246d40e0872f00620414087845908ee123424985030c861bcc38680c3012202347058e791bbe472c4d3470d80ca1c6c38f882110221f14399870d1c2a4824755470d88464e42379c0651cf638647008ead012200ec0b789308c87070c00882a91d0e383490e8df71cda3a2474286e525de00ec0b7809108460aac89f8b5b0162378231cc01100ca1b4c7118e0323ba38c4072848901861c6c38f8723104220443ee87c50f5e200c31c939d079a0f5c713841f081e13b427885731c5d19060088065232a388c8ee8e3101ca1224061871b0e3e1c8c41088110fba1c1c3e287af100618e49ce8031079a0f5c713803f083e46fa31cc0111c62122471180e50daa1b5c24684931c5a19fc717864126890f0603886d1092a0c649998b2482fb1b4c0ab801102fa06f60d584930ae613fc6f3417d80fe4dc43698157013600440be8e811c52398c07291950382043c386417d80fe055c9b8817d0da21b4c04d869d0d221a6c0de919503820e3c0188459125612342498e151cce3ab4755850306f61b942788c10837b4dc40be801100ca38c47118e1f248a122407292df037a4e741eb8e27083e4ed437e800b04dd06f60088e310912))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc39a851084df01a4137473580d238e404c86d101aa123c1618e851d0208b40758e98893301a40fc808f0da6378406e80c30e3e20443d781cb01aa483a0e5c0990db21b5c36891c5057d062e9b881f9011e1b4c34e86910a661b944998e49199e0e3c0c58a89042a08442b080c3102e1f620bfc6d502fa06f49b881f9011e1a6434886d70636072c0bf82ad00da126404a80ef01ae123c33f92190bc21cd41d2876714b61c7441187450eca1e5c007853103691e5e15985fd1c8e0f243348c468e6b39ec71b8e770792190e33391f0893305f40de86d9039607a424c83a50dae0bcc2988b5a89334dc43698e5b1c6e377c03483c9038e313c2a18ae8855b00443688dd11b8236ec2fe83a5273105fe0be81bd03960ab44958931074a05fc55f864282ff24c4495937102fe126473441cb8da61b442b1923925d106f60be86d90dae1b440de8099062e0afc1618025046e0bdc0e580f101ae124434c86910daa1b5c36886830e69072e0de83170da2026415f82c502fa4dc40fc808f0f2e39947418e4100d20f2407481cb23251e5e0be81bd0dae1b643688099062e0afc161823705ee08b401282c526e207e4047801103961e5c24b80d701de293c6e147978daa4dc40fc808f0da6273c52780ef01ae12442c892191236399c71a87971cd1246e04781f926e2246c38f88110eba1b5436b86d1263e09ba527c0111b7e36ec92a80690792464a4e7c0110da61b546e18e391d0e03bc29980d709221644742857b1363330c63583b51ab51eee36c86d705e600446e08c5f1b85190e734853317cd0ab60be8e5b157e1eea0dec17d26e207e404786d30c86399473a806904660e944e782ad037a125c2c38a4e837b00446e5804d074a39940348e8326e207e40478ea7037a208c38e855b13623a925a3c19d1d19242624880f700da0224484822a936300448a68dca8ab703b423e80c2837b00446e580f7011e1d143b281bd058a48ac8c381c3136237ea156ce751d061b6436986d705e6379416480df16820ab45a5876510461c74061855b1d4e161c23849cf9cea0e940088dcb1d061b4c72083c90e1a03bc026889f092e14462b785110ae5242634c86910da213144e7451180da144244fc6d3187a312c0088dcb00da3a9c2ac854f1876144461f470d9cea3a0c36c86d72675190e0be86d30e1a24242c38c71190e227c8d28642934f064427546438da6161c0be937103f2023c0088dbf226a373c03484830c86208c3ad92471c91227e1d2817d26e207e404786d90da61b5c36882f3191e269c16480df1682227c5a38533087a39a406182332549323e00886d3226a499c6d94c87874a1b4c2c380110db21b5c6e18e870a6624cc14b82ef1c9a2d0416591a51bc131c607f86d30b0e12449b881f900221a6434886d11b8239b472d8e7900da01a4241853312660674638804d0112177425d865498e300446e0819d01fe023c6ef80df01861c6c38e882110461c443a28c710b160892638c0df011e070c0d882970006376c05049098e1a12440be937103f2023c00886d30da231c46df8e5b1cba38d403680fb074a0f240748909188a30f421e8533018639a438d856f104215d425c874f043608740e281c702d637cc6ee8055011131c638684910da64dbc55f4c5f802236ec99a8db2989f07e404786d30da239b46ef8e37038e037c1e48c1784362bc45748755087a33b2603c72101852afe034817d26e207e404786d1125624c455f83a5180e2f9c2998e45079203a4622843d01861c7441187450eca06f41638e57052e3a425f3c04d0da61a7434c86910dae24cc7248c3d071e0f240c58433052e170c71e8be71c65301e02686d30d3a1a6434886d71d0e14cc4998e49071e062c21982971cfe170c7268be78b6e31b255fc09d09364dc40fc808f1cda38dc73c932101d239c424180c306ee1c7c408875d250124c636c86d705e607a449883a5157e2d6c2998e45266a37a25adc6d3187a2d041e482c91bb12afe3698e391bc23a1c0e3853315a924c63698e6d1bbe38dc73c81c7079214cc574492b80221b4c6e08dc31b7644d41d28e968e1b05f438686f31262396c1d2817d1cba1c3403686d30a5a38d4077804d079230f4299892b1cd124c60be870d0de624c2553c49723fd296e23c925c949f1a6434886d50dae1b4434189cf8bba19524d8c109035d129e33484a6934f1b6436b82f30da637846f485331682376c14b89338d3a1a441c38e48926305f4386806d26e21b4c29680ef009a05fc495c4970ade15cc288c5110a1a02220bfc0ef00d207e404787bb074a08cc48d871d10461d143b282ad058a48ac0bf81c3036606bc085931492371f5c7428e431d5603a495447d788f2030c07680eb1c7105fe07786d7245605fc21a846c8f771b542c886d31cda38dc73c8e770f2f0f24299857b19851c369b881f9011e00446df8dcd1b82370c03480ed08f20e9411980c30e3a1c8441188010e8a1d943cb82ad058a0b241638db31b7a025402b870d230e03c46da80b30212070c0d7470d874a07e400886d31b7611641e484970ae64b1c1bd84ff1b6d190606e92308acf004436c8dd1226a373c6dd92b11b8249a40f4923f1b65126629992b10acd116636a859100221b4c89a8dcf1b9a36ec2bd8c6a835b1164724417d82fa0044320417d82fa1b4404c830f0586) (ReplayFast.packedGroup 6 0x1c4422c8e391c9a37840e380430596028222ccddb232110ce36b804d00a611ca1e1ce6d1c6e4dd473980e900d6463a191c319092203ec8e780711262025406b41ad82fa0c640bf86d5055a1b5c3688b25092e4c6413f829103590ab68e780110da237046e18dbb12561eec1d282ad07920c6424b8b250cb6372425d8467187210746e3417f82fa0044191817f02fa0a3c8e780110da61b446e88dc10bfa0e94974417f82fa0c44368817f092e197c2e3865b0cc21e348e791dd0da607e41e18e751d4a1cb474e830500d611ec21080c30e361c7c41088110f8a1ebc25592c108290f0e0fc817d06221b440bf84970cbe171c3c691cf23ba0a3c0088dc10c7237346e4830508f201ac1e98421244105fe0be801102fe0c8e1478dca82ff05f40bf828f0acd06ae72582b282ff05f48e7878d051e00446e083a508b105f636986d50dae05f40bf8e2b1c464dc4049863b0356161c716847901da0c8c718867f0cce38947188e1f00d200446dc86990d220a5c70e85d9045e172c6d3919b07864d7a191c6d3154d06ae31d817f1c56024c0be8e2f035638c437283231c4a38c471180111b721a6436a86d7033a0a5c0de8e1d0cf616fc71386650b6e3672191c0110de636e20d5c55b1c4a387c71184911c5e4b6c0d580111b724dc434c86d7033a0a5c0de8e1d0b7e389c2db83230866037c6eb804d121110ce11780690da2466c8c885c7058e1c9432f43239c46124436c86d70da21984219865b064a0c8c18b82ef169d156e71792db0356387c03493711c4600446dc8e2d01da156c38d88210f8a190c7124725862e388231dc17f1c3e01a4715809302fa4dc471182a90da2386c0f983c901d218ec9838e3101321214061871b10421dcc8c992af058a18c49c182c08c77387c31d84811c5118ee07481f3012618ec3308669086638b231dc0e903e601a48c74499813244c2219c0690da2124432d8655062e171c96f41bd80a610ca0d4c3170cbd05fe047817d00221b4c0fc9371037a05fc0d485870932372c7328e831d523a94034847f01da199c061871b10421f145a380f700da088c11592270aea18ea24cc4990a6224ca24cc17d037a05fc0d486d30b0e1cd424c84850daa1b5c33f937103f2023c00887450ece36fc9218e6700da03dc0ce8667044608ac91385750112106425587cd0f361c9452d8937076a28aa3b3c17d037a05fc36981a90b0e1b5436b867f0e6a12643a2876701ee06748fe47678da6161c008869d0d223734333852d01e21d9c1c78db706f61e5e5f183b518691d9e0c391fc8e8b1a6434885d90cca47c239ad37103f2023c7448e6b1d5a01a423c80ed01861c6c41087c51d2603b40088dd10c8703dc036819d044608ac91385750cd218ee0448419095514466ce85e51b4d126636a86d70da6161c33f82030d321a4497985d90cc614c48e1431b80221b446e08dcd074a17f44b741a9837a05f40d48ea91d4e1b947548e831cca1a6434886d50dae12620d4c17f037a05f428881a9063639a434c86910daa1b5c33d85d90cca172c8f8935f076a369a18dc6990d221b5436b831a8abf00446e091352562373a288d37103f2023c008869d0d2237447358eaf00da03dc03491850a6624cc724819d052e0ddc1c78e59229208bc11581c304da15d43b087dd0e961f6c0d8855f020a13b40b144998cf6176433285cb1b4d0c6e33d85d90da61b4429986e5238635b43188d6883533a2474385330dca3a2472e86d30d321a442e58e9483170b1c5a0417f82fa06f49b881f9011e0044369817f1b9639947418ea91c8201a41e480e9031606a4753831b009a03bc28884770f2d0c6e7418e4101d2023c36c86d30da237940f481cb038e035457b8af10ade18ec2ba8826835300446e5806d1c823aa40fc808f0db21b4c8c286e50186333c625871b0352208457b874f244e07a410d821701de15ec0b5914b1d49062e7418e41079200446e5806d1d521b5436b86d1063639d438683a5012a01340778c451896227c06b8633091e19fc623417f82fa06f49b881f9011e0044369817f0932062c39a86431c6a36ec723804d01de144403492cf01321b4406a848f057e390c16280ed23b5190e9b880110da60f243a28dbf009a03bc2888e6b0d321a4436a86d7091e19fc73385e10c851d1607483c903f2023c3698745090a1d9c02680ef0a221e5e03480990da2035415f82c523251d9e0fc808f01d201a424280c30e3e20443d783c900221b4c3b3857309da48346e447678132004436880d5091e0afc16291e48e8b0f240fc808f00221b4c6e8804d01de144403480990da203548fc82bf058a462a39ad37103f2023c36c86d303d2072c06a856f0ae615d427687351c6a391c9678dd900d2037c061871f10221ebc9068e3e8e6b07e404783c901d21d146ee81c710f61cd23a2c1f9011e01a439a81c71bd61214061871f1bc620441e985d10f5e105a39ac6d30da2305a0c5c17d037a1b4c39a876707921d1473592631cd214cc4aa818a8ecf1b5436986d71c8e39142998d6a8e8b1b4c36883c90e8a14c46648ccf0c6647bc665474581d201a49b881f9011e3abc8c28533018624cc738871f06ee20443ae829704da08bc72c473580221b4c6e88dbb226a373c1e486e5199d12669b881f9011e00443698dc31cba38e44518e8900d2062c7438499009a)) (q (ReplayFast.packedGroup 6 0x226036808881670254059416580de05920b1c06f02c5185636886148c331b4430c46118da218420ddc097037506e604b81b8837f025c0df47238876030a390c05322891c7e03891248e3b00446e7471b8022373238bc0111b951c4e0088dc88e1b00446e346fb80223702379c0111b7d1b8e0088dbc8c8700446dd463d802236da31dc0111b6518e60088db88ac711a4370455fa31a01e20b0c06f02c1156e2d6803488f31c244118729025511664038770887f1bb4341418580de06140b0443d887a071c0e28f80887b3ed40e4900288670bfc07483c9064d0fa68fb8764878707e4034837b1b450c8e2c582268553161411242078b0a089a0e0c6e30d8d06762b7857109b215020c5c7dd0f3105fe3cd87c282fb12ec236415790421d0a061c19d1d1a055c0be80c308b21b4c04b81c10036472c19140c382ae05f40ce82ad0126069c34e8691232a0e241548e49087a030c8e7828b115e05fc4578e7d1c7607f403380e90792475c8c9417f8126465421984788187055c34e8691232a06741c4817d055a030c8ca81a705524dc40c5817f1c9210f4103806d012e1b64369869d0d321b5c8da81c1005e041408781ed06de03bc05882690b7a119c1fb808902d6383c0fe815323da0f0a0cec17d02ae4654008819d1b963a0c7098291052e4dc40338e651ca60dec117826d0ec21f7438b83e9239646d46f281c3011a037c166804301410fa60ab817d033a00446e582911cca0a5c729822f26e24654709806706f609b43ac88210ee61a74348838f1d06069c1548e4101d20f245e9832705560b141a48e74833b465404b86d90da61a7434883e900da0a4414b838f018603dc0ce91b50382074400d8373011208ac29183a28187465434e8691071e024c0d382a91c9210f421f919502fe4dc423c80970da60704082810f018638d47198def06f608bc023826d0a5b00544b6876081871b4c04b81c1021e46d40e181fd26e246540bf852d01d20f2406191930e360b1441083490e9e085c0b691e7058e37d2296c17f1cba37dc72692a7045e46c418d4479a32a38147068e0703e603a41e49193058a0b1c1a48e0a87d300446e1845905fe0fa222cc093236a07440e191cb232a00443698dc31b6e49ac6d98db505fe019c0fe804108b2028438988230e3a296c0618dcd0906161c6e7445980220b1416483491b8110ce0358e1087d346540088dc324aa36dc6dd81fd079249dc6da810702da00448ca8db700ce024c36991b50386085c3a9875510222004399872102aa030c2768477090615cc6e743c381261f5c0618e8501d2390a18dc10702da054a0bec01102fa0a341478dc4835b025c3d5417d82ae05f404b86d3038200bc18d801b2396069c15481ad055a0c8e8a6852c835b0a640d6431b8da233920c5c18b1c1d0ab60088dc4835b004436b8dcb1b8217f431e8dd082fb055c04b86d90da61b440be80f9040e06b4934830f058600bc0df81ed055a14b20d6c15702fa0a6414a80f9035a0c6c36c869b236a07b423384ea8637081c156c199045b01b48a54207809e025c36c86d3105d06b60ab91950d3a1a441c792491d1a1a6434e82471c9201b48ca817f034e0aa404b86d7012610f421f8e6f1c1e07f40c5847108da4a440268e5f0466465c3b087dd0e461bec3e581ad02d6022420c83e9006a041400a82071bde011c7194207840e3a3a0d6c7230e6e030c0a981071bde03ac6fe418b86f6397a0bfc06700d238220bec1a70552465404b80111b7e372c6dd8db700d20c2404981f306f605f46e884850bfa37041a491b724d20b146de8db301ba010c1e0417d812601a400886d106261e346e6863908f2030c38f88110eba05f413a822d04660b0c6e0417d802217346e44157802205f40ab8db9052238920abc17f040605f48e786d90da61b5436b81ad055a0e940ab829105160bbc746818b0b0e1a0c18d83230daa1b5c36985870d061a4434c85d71d263a3c9a5935e86471b442b18e8925e6198c64b431b86324a2a0c5c3a50da639f4748853316820b1c7274157855a0e940d6817f02fa473c008831b02ae062c1448dc4831700446e186d90da61b5c6de82ef0315055e00891352286055a18dc0111b86372c36986d50dae37442af85870cfe0c6a156c17d239e00446e082911cdd06b60be828f00220a346e2417f8daa05fc0be91cf00221b5c36881ad1b963a0c7208e750e1a0f241d2804d01de312c622889f055a3aa4319867b188d0ab602691cf00e21b6436b86d10632125c592865b0ab60a2c17741ad82fa05fc1568459086e1b640be817f239e22bc15681ad08b218ec2199225064603ec36b828b05de48ac0f380710785159e0ae811e86470e940fc91cf23ba1a6434882910516175c2b383230db21b5c1798e891c8e376c971463b83f21b548e788af23ba1b5c7368e7b1c6e121407483c90cf619944b8918e88b305f40bf82ad239e01c414586d90dae0bbc219852d01de1b5c915846d07ea1b640f383c383320222191c4590bfa4e2a0d6c17d02fe1b6415681f9239e22bc8ee80710dae1b4418c81ad0936124432d865f0cc20c8c1e183a5086609fc148828b1c920bbc2b3863b0ab6116622c86431c72037c6ec464381d203746f0455b81f612ec2ad80888c77120421e939a8acf01ac745455b81f61b64915819903cd1166061871b1042) (q (ReplayFast.packedGroup 6 0x17bc4e54e5b8c2e186430d865c9cb3191c33d4e5784c216fa729cffd1fe6071c7bd4e4d8c36185271fc6251c7d392e3cd87849c8f0d04093835c9c8b025404b81ea9c871e0c5bb4e41902a1e045bb4e3f8136025425f84709c7b0aac71bc0991c6e38f40e381c91ff538f671b809501323ddc0e28fac968f026c04b8b469c5f0ea47174e3b8c4e0bca71cc2ab074e18043d787929c6f025404c80971f32417c0e68ff09c6b38d448383b511d938d61d88e33877e260a64bc481192d38be12c82f49c5b13242384e278136025c712c4d90a81388e04a809703d1387601481610a1605a248ec54f1239386e1dc89489c3346ac0a946898d0a1a242794e17848609143524e1589020f4c20b8dad088d384e2c285709c2301a411786f09c1f024c24187c29c1b0c2410092229c17037c0748eb69c130c3c16b8e07846e0aea702c0510111380e2f985ef1a3934562f485ed0bca3452700c5970b71313e627840e9bff03fc0788f829bfb416c2e59040835f07dc08581ae87b70f6c38a4dfb901a1c526fcc6290b7937de30f86129beb046c8bb4df380ce4e926f8c05f006933c611882cb19e137be2d48ded8d7e1a926f5c0cb0192196a1f4c2fb064e0fa46784de9891217242084de7869a0eac1b74de58f061e826f1c0b103d9378612c836c9bbf136429e491b8dd2246a6eec5930c05376e30d86e09bb31ba43704dd78c461a0a6eac78906b5259e26984ea925b259c4964dd189a6373e1ff84ea9b9b1b042814dcb8d820e226e4c6ed0dc1371e1a683709b8b114c2a04dc387fe170a6e0c5411b7f043c0dc4a198f221e0c158496794320ed44b34dbd88a614ea6ddc8150d8d36e60a084ea9b6f16942d180349b6b134c29d4db386624d42110c22101ad368e0a1837285a30c841684d6d86860e9a6b5c5970c05359603487b3243e467c911800b04dd352e04984850f8533b604a80f101ad339636f846c999349649c64c9b83fa07e41009026992f0f4c21289cd8822273403e472f81fe1cba647c06709e21f648a9815a990f07340504c71807e0394215807c98bf169c30843c585fe0f241a5818b0789313e4e6807a830b04540c24c4b8ad2136429d4c45822a06e261ec62d08e5305e33191e297cf046c0dc455f879207cc2af4bd383fa0dec0a948298c3a20a25b7c1b92366047429d42af858e08c4157480384da200c3ad4b5b8a5a09ba5a7c0b103d1209632e88250cb5156e2d7855a968f134c2a04b418b621a92336c66d06790ba61748b258c4a0cf255fd293081d2a9e216807c94b7024418291bc949f0eac1b641ab81220c141d281aa945746a413743c386f60f0c8d7826c939f06841154971a35209b2413c82704e125be1a6836c830f061c111467186260cf431286710dc125b630f861692ab16842de49378e6e467c39a493380de035a402c039100919de33b86750dc124c62ca85b892570e940fc81ae9237189437049098cba196c457c5a70c2d228e32480d68f1b1e343b1489f821a05a23a8c2190146492c3a8487b84de004c208482f85fa172c332863e9053168430b4827a4361052412c5a70bb9208e30d86168e570b2c3954805900a01e2410c4f102b5206609882530069205e27f8166902308e4134443f8e1601f2178c4b9087d0bb617886df05d9203e25d8682855f0bec92882ae8f6f187c37047338e6a46bc39947458f6e1d12406c70b00f1202601d847988f201e2395c043046202845b782ae87b71cac09543d987b60f643524807871a058a402c7091007492c05148018e2a028a3fec1710e650e363608386870b0e1434b838c878302341e047fb80d2466a3fac06923d508b6027822c8fe7024c9a447f185fa4cf237ec06b0df91fb60488d4a8fd711f48d647e585fe4aba3f1c09326051f7618493468fb701ac93a47d98906482a18dc1f106351f5e0f893088fab07c495e47d388f64d0a3e6c011226901f6032807c80f3019403c407b80ca01ea0d7c08f035d09b6034826c814b023405242af81220aba0d8c08f036106d604781b4882701ac209441180d61042050c08d0141110e0498442881f01ac207441780d6105a20ac06b082906ce04781b284e301a4138427580d209d2139c06904e5056e033815a82ab019c0aa415980ce05620a9c06702a5110604984408147023405140a7811a029a159c0910565111e04984468e7b206439e47cb90321faa3b6c8250ed91d36412874c8def204437b475790221d5a395c8110e551f0e41092e48de3208437847b990421ff23d2c8210f711e8e3d287a28f131e943c447418f4a1d023ddc7e50fc51ede3f287d28f5f201c3fd47a7900e1eda3cdc8070fd91bfe41486fe8f3320a43fa478d8f3620123b8c79b0fe51d9e3cd87cc8ecb1f7440147618fba1fc23aec8010fb11d5640087548deb208c37a475990461e9a347c80f0d1d1d16406868e8dff202434745498faa152200ac6ff00291bde37b80148deb1bd400a46f18de200522afc0e300ca157a3a1c3a503f20c141e2473580d247ea399c10b00ce47321b4c36900b6064c0a3472d81324562394c05b22ad0b7604c82dc8c271b44309428580e20a12161c09905850aee04c82ba857b026415e42bf81320afa392c099225d0b0604c82c08a7b1b4c29e46178da2185a29fc6d30a7d150636985408a771b4c29d416780de059a0b4c06f02d1) (ReplayFast.packedGroup 6 0x1604274842d084a445a501c42509d244620cac1951d3627cc50185ed13d5280e0ca873d140644c474d89f3083201b42748e93227710747a35131a39a46ea501ca03032a3a6c4f9873d226217b48db91cd13d544c639e81951d3627cc20c806d1e923a4e0cd85290bda17cc4f5918f13c9280e274873c907f20543c0873e8e7b1cf40368ed9107e10b480f47e19fee40040f287e11efd20fe0ca873d2042034c2c08e9b13e617b42f989eb13ca463c2b8473d884a1cf2402c1c710091f860e3883e8e7b1cf43f085051d351f860368edf0e7a142c282806d0fc2280a39ec06d1dbe106439e919b00da1604501d1311db91cf628d806d22763b7a0cac0d300da15d42518a031d36065476e8edf0fc2142c2b584d309d6116c1ff873c8fc31064036852923261344275845b0e7b3b6c03680711da63b646d684b38b9a27f450941958aea452474d8a030946106406980c700e201b425981951ebe3d242648ead09d2066c294873d0fc247b249bc07100da3cbc0378ef101a2008c00b802506ce051c1d183ad03b20ddc15d8f011e7624dc742473d80da034c2ba80c708323d7c2648ead033614a4274807100da3cbc3f085cb1ec512ce50184a31d36065439e84b31d2647be31780710b9247b62ed91eb90c608544b24e938832034c063806d1d2613248f24e9388323a6c03684e90a523a348f191491d363ab43f04e8d883a3d6a3f0c0d301a201c40368023002e0094339866f0dc20d9c0a383ad22961b0414f82691d1a16f42d0865e8e7b066c259c06d140610742748f46832b01b42bf87e109661cf40bd819510d21b1c2f686a710c617cc74941958336065478651e78b3e16fa4fec5ed0be627f28f2c4e923c710747ab51e1811e19028efcd4b0e0d476e222875aa3870c249bb4a039406470c8ed91cd88323a6c037842b084a477c274819b0a52446482984fd02e23a348e651db9406470c212842b23b6477e27491dda38a43128edc42b1d3601bc274819b20a605c443485ed10c5280e2128a02a3af1e041b04dad87a6120406985c70ae215bc276852b1b5a105a501ce9b01a601bc7f590210856407450185df0ae2463c2858fad200205c48e6c869239717cc42f4a038bce17b41ff8a028bbf284c2f983ff13f9176e2ef86930bb547160d08faca38746ec8dfc425202d46f68248171217146ee27491b78856109487f51b1883e44028d6c00d082d46960f180b2a34719dc15144a3884201b425191a1885a3d221edc1cd07b53e867d0906503923eca7d0c1cd038a3e82343c68d0d0e13ca8cdce9b0a51128e21684a2a32f01bc819919582de40028c9c4d11b9d463e35e8e8ca31b1aa4373457d88a61842251c42100da3d848c6849d0946034c2be816b0336068476c8f11231e13b42b8518f80da01bc77881f1020e01c479783091be5463603680d30126023c7ae8f01231714dc2b7457d884201b4063857d231308ac78851858c5a02c423a516d845e24d28acc6250cf11c6604987189b5b36b42205157804645da8a5c36702720e8a8a4c0d300da1b4c2b7871c916722cc46c824b140545161bd91e8a287450c75b81c91df5450e0e681c51d6944fe063816b04563fc289dc0d30ae10f6e1ed80a2a273416c7a447e98fd21f4289ac06d08423d22898c06d08423b624e6c013000a2732897c5711e2d4496037806d08423bc2891c06d08423c42875c6230b793fc6037806d1fe1416e211842921fd409e38391c1081d400e96283289d37034c74f8e9a9fe33fa47f88ed500de01b47f9c16d1dd93fc60378fe900da3c327f4cff102e205cc7f44ff19ffa05bc8184fed84ea46bc0ad4eab9dea05b476e4ea982de413274dce9b0a3a3aac284816b00da3eb47548f611e2e3a9c2748f59083a2142754c16b1d5205c48678425130a053c1cc88ee9d573a6c0b5806f1f5a3aac8278fb582e243027d6c0c704553ab606980c70c4a1322755c06d1e9d3aa60379059207210944284ea780de01b477b8f1702da3b7a752cf4f209e05bc80d4ea39d42439c2e490ea9d4317342e591229d37148474d8e9d9d3a212443683b9109d3a7e28485709d3b01c403783849d3721b41cc884f077221226f1c3ad1bc521464c58851042a252a74cc17102e63fb274bc9a5042a253a74ac8631d273a3442f48e987920dec4744e8d80e2167c2ee47458d6a1d148b649db8c1a183c2eb493585fa1fea37ec6fd04dd1ea611784a5861609ba21fc4a5087e1f22026c04d01de02221f2c44107ca1ea43de46198136026431785fd13b624d449785a70c313a2606580c90cbd1d9608481c9036118fe221863f0eca1f02743c53303693a160fb810b02b53a0e1ef86a48d030c0c13a467d8cfa1b6c3404e8183ae36fa73fc1fd02b5312e2258c4a9cfb13a423a4e7b999211c23ccc7990efd39de03781630052035a73ac4d11ce71b043524e718726379a737c45308e539b62cf85bc9cd71b6c22684709cd31b6c2c484749ccf0d4409a83729ccb04cc0f643fd875a18b405882f287db0fb41fe8034915f026c04c88ae9bab37543f74265812a0264315826505e9393612c8374945728ac03e49db8136026431a86371276393449a49bf819e033404d80990d261adc72d49a98a86276a4d1c9a31352153c4df4e638136025c29f4e618d6e1b3a72fce5f1386154c4f04e5f8a9a15644fd4e5d93ae)))) (q (q (ReplayFast.packedGroup 6 0x534788858d0b0a3d8423e87510dc218b423e807100da3cbc06880c70f4e219c17e830b1e8619b47b1486790ce01c40368f2f01a2018c012922324e21cd4474c2bb1e75219e068806d004a02440498f3b1eba181c15e47a781a2031c03680ed164a3d0a3a8c07100da3cbc06880c700c6009411181e1075a3b1415d808d01c249cc79d4733832a1d44433858d0a3201c40368f2f00de3bc47a4871301a2031c01288690f4e1b8411183ab075a07541d182bb1e020ddc3998f3a90cf011403681950aea3c440e08f5f103703ac38047a78c4a17d443347518a360652380c06d00de3bc40f8810700e23cbc38082190ea647cc5e9470180da008c0e18563838a3a4a217c1cd0ea107060ca806d00de3bc47a480450b163c440b681c10a4a12fc03680711e5e01bc778842f0bea0e5c1bd88fa885f01b40388f2f00de3bc41cb837b11fd070603685811ec2126c7a481c110d21b2c25f88670bd617c474a41c190be0f8c21787a710da206c0e0455780820f0606e83da832b155c20c83c11d5a034c06384c900da01147a4819503423c440388f2f0242158c38088e91ec6172c50989fd13830ffc2de89378d3e13aa474c06d008a3d240ca806f1de2068478883c101a6031c20c84c9072e01c4797867311d23d0a380c4ed01a601c403685db0ce615c47a18f610aa60f244bf4563874206522abc04500da3d240ca81210aae27942f991e48aaf034c03684ed07fe13ac269856b1382271c7b043c180da3d7c0228f49032a068478883c10af601c40368f2f00de3bc47a4839706f623ca1e0c06d09da034c2b88f60832b13b4036806f1de2106406385291d3606547af918902da15ec42d419589da01b42948e9b0a9601bc7788121238a3c440b6885b0a9a215c269853b08b613aa022c41901a60344063807100de01b40318023002e00940ca87011da20f0476e84c91d5a158c74687131ea63bc47978ed903fe066c8e28f11126e13b429486cd0dc20d9c241918f028e3b140e181d9011a037402280a305763c043888f3b0216055c18181b10aae190249bc06d238a3c440cd80711e5e24dc3378f630b963b5a49bc06d0e264714788819b0dc224dc2848e9710a93b5e03885db23d627aa746c41901a6031c264807100de01b4243841d1dae3cb4777819b238a07fc27885cd1e1e46fc7a086730bb63a348f789eaa37f173417e80e91aca105c0068013126945e6294914b89a213aa2b1ced10e0201b42b14edd8e023b443e64edb80da3c3c78a841b1e211f3603691a50f9a3d4a401c41b1e611cf67a0841b1e890f06768870100da0f0439e8f531e22162c3e6c4271ebd1cf6036841d1e1e162c8d2466b811a0bf406f931687833b44380806d0782158e89d8f4887833b747688701032a01b43358f5307823b62234c5890ac50f060cd806d0e26109c7af858907823b1423486e10907463c39e43c180da109c7af858903361c4c0fa80d1004a037402283c10dc20d9c8c78edb0a32070c8a582bb06ee3cec181823310050f06068806d00c60094316861f08ba0af47ae8f3b09060c0c1e082c905963d0c1498f228cd71c04768819504063b742ba854b00e21f3436d85910a32141480e85cd09e226bc4dc85db0bea19ac4d24f3980e21af42ee47cd832a1f343808ed11dba3ce43708589237e13c48bc51bf80de01b4777841b1de9469621091e2a2f314143808ed1032a1f3476e8f390dc21bb436691a48f9b152c069806f00da009c011869b0d221b4c31e939d22f2140c27887cd13414076037806d1fd710747774f39890e07d403685cd083a3b5c0cd83671db63ce40f1851901220c0c76183a301ba276276eced10e0201c40368f2f083a3cb2768c42b1da13b6e01180170a36051a3eac37b0fa93b4e38380789da310943808ed1085a445a768c701084a43fc80e806f20a63b44769817123b93b4e0cd807121c601bc829885f10d20e641bd88489da31c0421290ff203a066c03790530b1643140b8885f0a3221a242fc5ed0bea17cc431886710be3b3e3118e6c93b30ddc3fa470189d21c023f0c06f00da07d40ff8ee28e0327640ca87e1084a01b4243807100de018c76e8ecf1da6116c76d83d30b9a1f643d68445088214ac29991571da112a638084a893b310843f049a593da14144da47e180da1f84274901f085a3b62402c06f0d3e1a4c28147e1832a1f84274858b200201b476c806f1fd605c407181ff0aea152c22d84671efe00e44028ff716de070c3a8480582e220123f0d1bf032a152c22d84e909c614ec8f8850b0fc226944e089c78ab227da3f0c1950a9646fc274845b09c614ec23387e123e2142c1ff91f9138e17cc4ec51f98a9e47de2a689baa3e301bc7f5806d1db24714800817110ae216c8f6c54f10d91f860378feb00da3b6429091571f5a1f840b89000a37f01b427491bf1da920160718804a3cb0e844f951cda73a030a8ddc4f1234b26d42fa89b8a33718b419e518f8046005c1d483ad028d452611987faa2630c0c91a511983fa4dda749c1b91e01280e31386e08e7b031c00b91a4832b065439e806d14063a4c2c08f61083a13a47ac4e938e7a280c88c8e929e7303440368023002e00941b3814709d20eb415d8f388e47034c0368027273a1c5e3918716a23301b421091e49d27280c39e806d1ebe109c2748f52940710ac39e81951406) (q (ReplayFast.packedGroup 6 0x1cf600b82e9043a1c0433680a5034205ac022810700e201b4031873d090210747968f0f1e820bf40f880e922891cf6036873c8f9b07c40748df28e031c04049806d08be1cf620e8f548e030234036841d1d8519d6047808d012203440368023004a19d475a8ebd05760eb40dc4675811e024c036821908be3c0a204c7310812494a10ec01705d219d4036866d0e7a0bf405281a11db603a40f8816b008a041c03187cd10020de410e88350e01200633a82fd03423b6c07481a11db605ac0f8810700c620d43808745042d1f3603682e90cda005c39e80a503420f2476d474580da008c0e181c503723c12380c7530e9e47cc3e1840988120552336c2e9014a005c022866d0f9919d6038806d10063cb2336c5250ce601c42ed867507420cdc149839d0b8a01b420e89fd11663c82292c4190342034c06384c90cda1624292862d0ac519b606880c70679158e39180d1018e01b401186e1067a0eb417381b9228622542fa889085d701b40e0c41d1e1d02960228121014a3fc40b5806d002e01bc0e08eed08460bac75441c180da0294022816f02d604847f881c105d7031c90042d78842005a052c06d05d202940e0d1351e99029603682e9002e44ec022806d00de0ba4776810700e23cac15680170832034c063806308ce3b04020845b1e9612041e982eb099209ac78680a50e62158c0fb8eff0382468a052c08d00e201b479580d100c60094222924b0dea20dc221822f1e6e17ec78f82bd058a0b5c05280df1e7d158e174806d00c601140388f2b00de3bb42338ec1002e116c7a5848107a609ac786810701a6055427684f11c263d3a135c041011a041c0f8875101ba1c5438891f30dee1f0c135815285d7011403682e908ce3b04020806f1dda041c2c58f0d05d607c43a884ed0e2a47cc0aa42eb80da01bc1748eed002e011409081a510aa13c42c08f4e85d3109400b419589e2215200bc195002e46dc0ca804500de005c825816f0076008c216910908ce3f3c06d80790e12492c05181c3039206e483e4017808a065400b849f05d20bac0b782eb00e210b487290fb05fa039488c42eb80de0baa251c3210795127e2c591c485d30ba406880c70c4a466a174c2e900da1c4c06880c700de00940d091c50446162c2c686e1075a0aec149842d20ae43747ed90f502de0b2c42142e980da1c4c1ed80d1018e0ba21edc0c703424714111858d07ab07843704017832a011400b83db00763ecc06d849f10023ecc06d8121232e0f5224fc1c31f42008c0dc43db885a10ac866846721890bae2169056802f0bac00b43798aea127a00bc379002e0654022806f20ae041c0b980e310110de600b80450046070c0e282eb0372421a175c42d03290b7624f88868433008c0ed81b8802f005c0f88195008a01bc0b980e3007610ac829807908ce1c247c8924b0ea1005e0ca80450832034c06382191d5a132400b82dd05d60de21eac03b10190de60b980e3007601b438980630dc219dc337842b00f21c1c384924b0ea23f347ef8fd705fa116c6a58fd885d7034c063841909923ab4233845f02e6038c01d806d0e26018c370866f05d60c2c215911523be01e216ec195008a01c416e8fbd08ce10ac87142dd80de01c4820810702e6038c01d83da802f06542158017032a01140b980e3007601c416e8fbd1bf61d4216ec017032a01140b980e3007601e4384924b0ea20b747eb845b06f10b76068807100da009415d82dd05b20a7a1bcc17301c600ec037806300f21c1c38491d52392492c3a88f911fb23f1408387d706360c0c41b923506f2383c26783d50e89005e0ca804502e6038c01d806f08ce117c00b80790e12469c2159053093b041c09542eb8856446a10cc195008a05cc071803b043220343a942198aea0654022817301c6008c10c81c305d606e47d044698b121b82175c46708be005c036871308d1005e06381c3002e02cc0e2817301c600ec038806f00c6008c17082eb03724214833906f210641a481283d1257e041c41b8708832b01b4389804501a2031c7a481950cda3c4424e84a31ebe158c06e80e91d8a3d0c23482e7097e0cf22b1c57500da01bc778816d0e01128e2ba806d00de3bc40b6881a893b01b40378ef1008a3d240ca866d1e2207c4083816d02aa47cc3a987370ef61cc420c88671ebe03ac24f82190386073424e8ec4893f15ec251449d81d601b40378ef103e2041c0b681550e6e1dec8a880711e5e031c03180170166127479d88e905b6128424f8f4310720bf4603449d81d601b40378ef103e2041c0b6815523e61d4c0388f2f004602441818df3093a158c10c486780da3c4406980c70992198443388fb0082012476284671ea523ee925806d00de3bc408380711e5e018c3a88ec508ce3d4c22f88e91eba3cec1e8883691d3031c00b80b3058a01c40368f2f05b63d0c17e80e906511d460e6875090cf492c036806f1de23c4408380711e5e04840688063004a070c6f187a71d8a119c22f8f531eba01241e888e9106f024411986f48f4f01043a8c0dd014519b68e2806d00de3bc408385750b1616147af8f610a32141441b89b90cda3d0c2f985ed0bea26ac4d789a50526167c399c6250b7d19b6036806f1de207fc23e80711e5e0bf4076852e8383008c0ea81b8832b01b40e08f5f032a01140378ef10e261ccc0b5814f02da) (ReplayFast.packedGroup 6 0x9ac69147ed80be11d23f5c83f22511f9620182670b851f8e25d83f708711f862f68d748fb7005c46247d984ba17123d3c25d0b7d1e961058a688ecb005c4404757847a0c54161475581920b0c01781b88ea30cd417b443f81ce10fa3a2c25f10311cf60fc8a5a835707e40d5472d80d23832393c1ff191d1c962448c1687870c241e1422d81f608b238ac0fd04551c4602192568e0b07ec74347018bca380a37ec625101d1a0618287ec8ceb03ac3f5466d81d21f92335c4810fc50c1e18387da8637019c18d4589811e024c7158e29012238848e78e1f265e38c434c86910b1109961d48264826f04dc7384657862a1c9232ac05704d106260c491548c8317441e0463f811e02446b645df892e0c5c06b45898ba2178449642d384960b4a2b1c6b30dcd12ce9d18001001a313a252c6a10bb9127e2d0861d0b7d110e07283c0886746ac03d4409858e10ca1edc495062e183432c43c1939a1bf21bcc2330d010c0e2f785e919090ba635a86ad0d6636a216ec5f10bd617d46c942d784d634843188d2484d718d43198d1a849f178c2f885ef1a3d089668b8d151a250876117830904d9086e269853c84331a941ec81d18b5600d20e0c23d0e59065608e853922ed064e249918a82af187c2d684510c2104261d680a58dda280a051c2350509016632a80d50cad011602c80b2804f031c0c981d1044900962e884a4802f01bc0368027014a005c01284251dc6127c0ab4025802e1094022802700de01b40518eb3039a080c0128109002e048420c80d3018e07b416e8ef51d5a1324036806f00e23b9c31e86e10cde176c2e6888c814701b4013806f002e028c0abd1251de9028e036806f08ce3faa012c017083a029408491c500de01b40138017008a03440388063004a10947738ee301463bbc0ab8ef508ce116c7598ef3008212041e987510e221e9422084430a5617ec8ab8ee10c820c0c1618ee882af009c8924109802e10940ca85810b1601bc03680270c7a005c0228ee31dee1f840e08469021219d40ab8eb28213121c037806d08ce0864777845f1dc20f3c7798109038a14cc22091b90361055e037806d004e18f40ca8017038211a42c585811dee1f847718575008a008c02080dd039a1074777821b058a0eb464381b90e223b840ab845b0eca14cc779421b80da009c03780711dce005c2e6848701a2031c10d8ee5045e45b43fd8eeb06160cf43398ef8843701b4013806f00e23b9c00b8487014a018c1498eeb05fa301c3aa83c904350706232901c832b01bc0368027002e0ba42108ef4816f1c543ab824e81470344037806d004a02440468ee9016e3aca013c2e9008a005c0528027014605b403691a5093e0702051c0270146005c0228419043a0654090914a832b0654294421d804e028c00b806d043a21a428791a510aa1604278841d1eb10876051885f004f0b5c05180a5002e0114038806d04d608740b78379004e0f0478485cd0bbd0f06038806d093e3cc42e691c50a0a16144d784f11ed1009e0b7841906f201c403685db0782009c31284651e2a4714282858523763da21e0c0d3018e01b41e091c51e2a19bc2644027883205bc2e3837909c6041c090807100de01b420485dd0b4e009c28285031f5a3c5422d8dad1e25009e20c816f0e461b841bc84e3024201c403680630a52009c7848f1508ce116c2c084bf1d6e3c4c753856309021f640ff8f0b252619aa013c0d3018e009c24f858504460f6c0ea8471085f14f49c644098b8e1c8c06386bd0d7e14a4204822322de0e8a204c07100da3c2478a845b0b0207f41bd8f13191e3a9a1e0c5890b1a3c521bcc07100da14642848e9b09e247141cc8f0905d70dec478421d8146005c10e85190a1206560ca8e9a84d7028c0228121083205b4135857505d614a4434919323950bae13585750af23a6a135c04502da028c42d8519008a05b410ec0a310d2028c1ff91ca82571c1437340b785c20aea051c017008a0294174821d05d610840d0816b020e01b403183ff0a36148428580a304d60de47b28f1501260f4c09580b701d23d141498f250b9a011c1178b5a82570f4c049810700da0f047a282931e4a011c70887270e8a04aa1e0c1f107a6120404980d300da018c17e87cd081213c422283c11ed10de60b581a107fe146c290850b014609ac08380d300da018c2338ec71d6e024c24083d306f207c475f80e905fa1f3420484f1088a3b2c1e0c42f088109ae038806d1e62119c75d40a3820e01c4036804101460f0478440a3813a106406980c700da018c1358f15099218fc2598f0b1c16028c0ff912e896701c433985db096518fe17e830b1e1619cc78c40a380c6010404e808d020e01b401184092496028c0e181b9228509ae020808d020e07c406e826b0ea114962c0842f8a5615aa1bcc3d3090201b403884671d76034401285250cc219cc2e68ecd061618fc2fd85fd05863af2175c21d08b60ba405281a102d60114083801700e201b403184610cda0bac1bc8f311e2a07c40e680dd0f4e09ae38a924b23e610240aa80c1080e09aa1bcc04500820ba405281a102d6038489181f106f210ba175c2e9002e01b4175466d80da0234175c4211d91087617480a5034205ac0228107002e01c403680630cda0874380873d05d607c422f841d1e5a3d0476182fd01d207343d3924b0811))) (q (ReplayFast.packedGroup 6 0x25c04d8540a4671b74341523187120a241c751b7a34646da8b7c097012a03148b74e63812e026c0ce8e62a45b1a5434b811ea3b3168c8ec522b8c4648a62028f54a44f0a341c752258d421a4c1c452218baa1a92525c3b5149548763ed89a5002e2d6c477521b89a6135c8bb52199c8a04e478c52158b4a095c2df520d8c8e193c16151bf819208aa6acc35522ed34ce7568d331ab13fce8df8cf69cd712c47354cbb89b60f82418c6c110610ba61748cba9fd30bd417b8331058504c61d581ed03d204c490642cf85560b3a786cfe91e1a3fcc76a47998f321802909c40b1aa148461ff8474a41f191c30948198d7a2062906c0970069482e32b85daa4131b740f65207911a0aea902d1030dca4412900ce890cf9475e04d91d6a3ff1b7433d51fda71a392e2588e4aa3f71b4c8fd4b3587720ed459a51fba34639ca8fcc48f0ae147de34a85dc999306dc66451f1861e0afa739c4d91ce547be18783130c2547ae18782baa3cb017c2de51e3846e0b028efc11502c147760f4927703d9475e1eb803482ab041c0aa4bc997922cca8e5c16307153cfe79f8540a37f32841d88c36900f201c1c251978d7e468c3525181a302465a5eac3b517a946ee640855318cd30ce1d882ab186546e61c581190d492f265c482ab1791468621091a0a36f1b0440c51a58c2e192c15d4351869e0d4401a51a386a60d5401a519d8cbe19f2674c3b519d104ae354812aa3370c64142519798920efc5fc4d338aa634ca4eec9f723ee27728c7c6c109ba0d54352518d816211c25ebc3b507722f5a532c3b114c9462e2a68a82896701ac259518187720ed45f2517f8d7645fa089c11102261a928bfc355070d087e10f80d6a2e30e6c1c3516f845607920d5c23303553326270853c99771aac6a44bf5999211c222ec45d0dc129b65fa8a6d029e32ea8b4c6a90d5a353a8adc5e50bde2f0a254c66709510a6e124829aa2af165c2ff51558546381414e51458bce369289dc5592275450e101917ea27713348ad4e0196e2092c5e6432b8d660cac3734cc989263322260c0cb0ae512be26084af01ad0d7e125835f1c0144d62f98b8c9fb71af435281d18b5207420bec62507ea05f26eac5ab1fb51f2e26a912486570cac27a47839baa3802345c7cb0f060d841ad81210d164214275512fa24e44961f784eaa247094c12f8034a2371afc13f91198b52177288ac62508e943ee3b6879ea1eb03b43338301232136ee3578dbaa1bb0e5486e50e398260ee46ad4feb815a07b241ac8351fd6363286ec14306dd421e1908faca10b0f8c2dc4d318a9e154c69850838a8635c2837c5970c0141a62a18d5ea0cf3b6c405473b8f021cea443c4ad110d414e14a8438a04b032c2b8501d82320592418c4db0d491f1e3e388309fd718c46c14fdb84f217727ebc59f0b813f3e35f85dc9f7b188c2e24fad842a0f2a7c8c053053d37b62cf8dec9eab098c2e24f458c52007c056840313993d06247844b08d93cfe24985709c5b025404d80c5019e38b2798c0ff01513cb60b183849e4b169412a85c29e4304cc2754f1f8b3218c43004ec19d8213aa5cec5f517393c66062822b1c4527364e6847298131ab43578c089e170f8401a4f038d5245ca77cc63323193bd614486ce9ddf1afc13f859f0bb13b6e265868d1db53bb63118dd89a971afc6a545638ab2158a775c55923193b9614085dc9dbb18a442d4edba2d213aa76bc6291cdb0ffc7364ed1a4f210e2766c05501653b26317867a938f153c4e34ec78dd2193c2ed83110cf53b0e14785da9d8304e42944ebb8d7e16ac3524eb79ac2150c6bd4eb580aa03cc0594ead8ab2153c69e4ba9975235642a28b169753150c2a38b0c974f02b4200847495672ea42a18bb095632ac45598545174d2ac62a1854715613aa660e854318293a5e31785db051e19f274ac543161d3a4e090881a95d32ba42a18aea9d1b156469b4e8799ae151c57a4e838b4a09542df4e718d7a1a92708ce111c01395635f827f071d2ede5db85471575392e24a867c9c63134c715c05f00b613aa6dcc31d1b7138a668a919d0d6318dc35886e69b770d044058dba9c43383c62747618ec21eca70fc5530dcd384672583609c1f48ec3414e0da5461a0a705c59f1c071afc6894dfb84962d6e5ad91289bcb1ba46c94dcd897e16426dcc203079536b625f867886670cec1994d938d7646026a5c27f1ca934e61a0835a9a3f0f747414d1d8dd219e268dc24923cd345e12583609a2b166431b85fe86bf392c1af4d1384fe177260bc337182d323e1ef85b0990f0cdc3414c4f892a197a60bc25d05dd2f4e00b898a96b70d048b84b2589a64e3252dc48d099128b6158835d06822f72501c20f04122a2a40dc81b0d8d27f60998034939b4e3424684748f4b1e9457649c78aa634b24dac4011b7126ae0878146934b005c4cc494b802e252a474c3f511d123ee51689ed0aa626d2474c4eb0a3e051a462cd291b4e179c6ce48b3805e00c416180d5271922460d38d6c911b00bc8bb4887897a035a440cb510d8d219e1ef938c90bf125418b82c300664e3242dc3f71cd9210e07f84c8907f125432d48398d6e175a41bc6330c6e347241ac6330c6e360240dd1d71029206626e86a4901f156469c480d89ba057c6e648099bca0f2a401c0ed247909066b6824116ed20061da8c8a84d7) (q (ReplayFast.packedGroup 6 0x433c82c90210637038c18d803b086514b6013829b09fa052c29683b9109e1a9a277c07100de439c82285cf09de1bfa353c29b06ee1b141d1455580e2176a296c29b09fa005c4ce852d0a3e21b2296c017133a44ac40987cf0d5a053c93b84cb09a6277427a414b8fc6005c069857100de14b40a5899d0a3e21b40a7904f13ba134c93b452d8fc6005c35680d30ae201c4037852d120626741c589450d4649f2296c07100de154c095910b21c218bc2e683850bb623da0a5c0710aa6052a27ec29b119213f409089bb0d5245d448b44fd802e26143f185431342127626988ca881b01bc7538325200e05c47f7432582de05cc81c429b8fc60a6c27e89f285373a6c51a893f076a25e20a5d26f21c101fe2a387e280c70d0c781402780c6009c14d849d01a613b42b88e9b00fe1f8c0a590cf042a0c94434414b8536034c24e84ed0ae2018c8e2910a80c7009c14d849d01a613b42b88e9b00fe1f8c0638071134a018c28f8869045608548504063804e0a6c74d89a50a3e009c14d849d01a613b42b88e9b146a01fc46c883b0fc6031c037806d00c621a411582151e2e40e4860816f24d6053c0a583a3200e20ac35f84e90f02284c8638361081a00fc296449d804e0a6c74d849c8537009c3f1829b093a1ae427ec01721bd12764f589b88537009c3f184ed053627ca192c51f13490a6e3f184ed004e01fc00b8bd30a4e1aec3f18553120613b4063806f0456215410a814f0d9640c203fc7e312f23a6c35c829a804f01fc4a58027014f141c4a7402780fe009c05387e28537253c053c55312fd01fe3f1854300fe009c3f18017014e0a6c28f8986853747b442b40a7804e01fc05386a70fc62144363881f0f461b14038806d02d608541e5831d074644fc090829b1035029e36089dc80ff1f8c01385790d2a009c2a5853d10a21a9c36388150f1e20cc00b807f014e0c9424e88f10a0e23ba24ec6c109fa4a22192c7e3004e005c2768bd300da23ec10ec4bb07ea10e2053c0270fc621442bb86a7002e1a541bb8341076245cc09084eb12221b14063851f04560e8c21890be80ff1f8c35386c7103e1e8c1e5831d102a1e04038806d00fe15442aa9289120634e4124829e80ff1f8c363881f0f460f2c19284a30a8e0bfc10088150f02005c038806f00c6301c98b92530696454495592932496467c053807f056245cc40d8341068e0f1c10e85530bd239fc20a904080ff018c10087c30e0e0d2c8cf8c0722a201fc038806f00da12740018005008e00ec0948d3923d209b4773449d840201c4037806d00fa12747718f111e120dec0838820893b1f8c2a380c700de01b4115822903a605ac24e8eb290a3009c3f1885111be0ee445e48518d8249b44644027804e2144038806f072e0e12428c017004e214428f88ee90a3214400b80270772147c4ce4851804e213e28f894a89fb0ed448b40278fc61a9c06980c700e201b41158873109e005c01384fd0d82253c2b8928489fb009c4398017018e08ac36283a3121613f4283885089fb13f4860490b929e0ee44784027909e031c11586c501a601bc03684ed0ae2009c1d188d3a09e3ed47a7402789da034c43985710d7e213c063822b0fc61a9c349869512162304013821511a6433a485c7e30d8e20543c7812b0c5e005c06984ed0ae201c4036928512ca150c31a863712ae14f44b9896b0c4a069c4858613054e35b2942c12b061a085485090cf1e2e220424485cd0885213e439884f076a212a439c6c5250a4a241d18873227e21b2439c1210d4e1b1c40a878110e6237a944c6c113754a16063822b0fc6034c03884ed250a1afc50b897f0ae221b410a90a10b9a433a942c4ed018e08ac36287e301a60e8c4bf857110da0854860528180da3d842e88f6a906718fc419527d868627964f29172a4f727941585277a25620543c0887313cb0484465c3f509d521ce1588944908f151c43940278fc6232446f855300e201bc0698571208a01b4799884702de05c480689e52142009c2a1853d1195234e03885cd11a649d62ed92738c5e04aa937c06f06f6413a936c55311bd49ae35386e706f6174447f86bf142527763f189dd0aa6153c4d0485590da154c42a50df8a3a2f4e4c28553133927de1fc90ea93e728d42a989b893db23c42a9890293d7141c4d2498f8bca263a4f2c07121be13c4870498b8d260e2a48fc3430dfd23ce3c083431db61bfa3f1c7e313d6247c93388f28fc72f4c4f98017131601b42f285e913ca1f8c4f6491f93ee0efc48f526988f610fa5e9c51d17a5499e038806f24c71afc92fcfcf0d420e3a92ec62b126e170a92cc62310b5495e70b82c28a5b08bc296821c82ab05b40aa520f8c36483a92ac0b1187949463118f548fcb18b43f2485f8c1a217a927c62b0fb1370e3148dc28e23037c3884e6f8c3e39ba90ac62b242947a603391e8878b07cc1e2415583e20552404c8090561493619b82590549492602780889bc30ea46f052478b7a3a0c1f652458752131a921c3a90dc148fe07f9282a47b0eb4263523b8686487609391729d9f0c4c9dc4e0d9c1a19e272bc59f1cad383e311921d075609842df86a11b45313e1ff86230dda12fc70786791d9e16f423685a1189d487691586231d060ffc8ec85c50b7a092434f86a10d2613ac0999239006a01bc918921ca473025404d8472a46b) (ReplayFast.packedGroup 6 0x272a06ec09b012a11c421b8e2c813f027c06e8a1b125e0ed44b440dd81ba0da42f188a71bca28c44bb83b512750da65058927076a258a06ec09f07860374066802b050a026404b8f291dfa0e940d9c90f1c36239a0d7c0cf019a026c04c8e5a81bb173447c8a1b077e24ba04fc3c300d6026c04a808b0132025c45388ab1c3a23d464d80dd1dc23acc7748ef71de614cc24383d308820c1429983a50f821efc0bf87690e924c5c38281b3013e003c34040dd915618640fe85c700d6026c04a808b0052026404b88fd1ece3b2c7838f3d09020e9418289010f5a487c91b91c7244633c40d780dd1e4e070c0e48f1706d23b7a480c09b1ece0f4c24080971e0e0254765806b018a104420e8f590a3214842748edf008208ac8f08f1691fb13c45a385190a12268a47ac5190136033c01691cd012e067230cc6b7019e00b48e680cd0136025404c80970d9e1b6c36e86eb0dd222bc484819d1072176c29f8e1d0d3e140c458828705e623d430c8949130630cc45d46198136025c47e8e5f1ece3c1c7b583a50c3123f65eb895291eb026479b48b1819a031404a8099054a0bd419e48ab8d6e0e6442248a79472250c1da897c90cb219451c489d8d7e2112432c901077225f2422c27f0bba1a841c3452791622874155893a8a1f3af478d82cd1e690f0e1e1850f012e3c0404c8f3b074a250a287c0971e02026479d809b1eba1c4c06780cd0d6e143c36786db0dd61ba44578909033a3d8c4b2853f137d143e04c8f3b012a0e841cf8527051a0a242878f4305da3c8c16388448a4f171c04b8f0101323cec00c802b1e5e08cc898875b246e149c7918269058a1a02293c0991e7608cc04b8f01012a3b1416586808a1f00a41cc83a102c23bc404c8f3b018a025414682891e860bb479182c7113a22ac0a785b7114e3d4c28788fd23110f0e06680c5005200ac432899b1366149c47a83a1073205841428ef11e5e0f0c47e8f1113ff38fc11548fd82da13a476c43c381323cec119802902c23bc404b83c31e0123d64d980cd005200ac47e83a10732058414289ff11e923f64d980cd005200ac2f183a10732058414288fd13ff3bc41bd8f2e8a4f025404d801900563d4c29385b71e460e7c61e82688a4f281c50a80291322149c289839910c205844d689ff11e928562f385eb1401281e312923893ff053c778499b940e179c2f1899b1452274e04d80950976189423849b3812e3c0404c8f3b01363d7438980cf019a26cc36786db0dd61ba4484819d0a7e3d8c30a8965137f17f44e949b3819e033401589bf0d76197c1428f630b963cba432ca1513fe0334014802b10ca26542f88a111bca0a1447c8f2f1e920e840b0837b1de1219601485270a2621940b189b31de2053c47c83991e91411636e86df190d4036019803106ad401e13f83370c4e0a7414f8397009a0bdc17686dd0d0619ec07d920d003a02226ecc6271bb124de1ff89371b85400e01884df200306e42a04c6ba00231ac2a38ad4a00315142a18ad69fff2c3c2a38d5a95d32ba42a3854519853fde1f7844f18793fd604c809b10510d761d4825905dd04961a3812506b93fbe07b8e049f6b456c5dd85e917793ec629b856a84e308bc138447d88fa10fa7cfc0f303d93e7635f838e8a6b0d0c15583a687bb0f7429a938c9f330e2c8dc8e7502c53cce314917c9d9f46dc01a4ea7892e3b3a750c29d053e021c1d1446b88d60f5274dc0390aa935b607280e901da3c525e9c6df03d10c9e19392be948b1b4c37049eda39a0f5c06149798b4e483a05bc9ed016e25e251fc6290b8928d61c8896e942f12fc23649f381320c5c91f49ed839a25e24f5c2fd1183173446049e58d7a375488c803493bb33ac62183bf17e5190624486409343036c03e4987862e0b0a0e2c987039207147d849879f3e0734831497f92fe3dfa4c2cff5038e3ffa4bfd001038e3fda4bccfaf038a3e7205bc1c920c1010e02182cd016e1c424b9c113028d25ae70b82ba92cb3d842998f5c864f4b14193494fa36a18e24a2c5cd078124fe048808f1f310fa611882c707d1245e019803106ae0f6247dc16d1ef523c65898a3f042a2bba46fc11502c5236607b822a9193172c3d487630ee217e2460cd65082222fe00688bd80261fea439c87319b229cc1058af690e721cc58c8209152521ce10a820f14891916245864483030604431c10d02c9215e09f837490ab0394801807c90a3017c134484f8286379a41dc34d21b920ce63c83bf183920862d385d88f4f017c8eb444385fa110a353c1d30372008c67645cf81da4e4200ad2930029155603293128a5b12041e9840e848b0afc15d82450c2113f60ff882089df42d485784f1205d10ce31085a10f4d0c6e072807c85370fd476d419b8d5a45d20a5c12112cd009e01388df117e0ed4460402789fa0a6c0698571004e1f8c0a5852d09de10cc0b5819b03420e5c4f6831b120510ce14d84fd004e052c29684ef0fc61b1406985710a52155421983a28aab1ab4038806f12060e3c351833f13c913be3f180d30ae213bc1cb91c50aaa499c50b4555802e1ab4038806d0aa604ac317855512ca4a1443144ef93da240c47b812b0c5e1552219d12b10261ab4038806f0aa604ac317838f067e3a84277431ba4e6005c038806f00da154c0958433208a4284799831b201910ce03785d12502)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dc40fa85cd12690616049847b00d6254c4bb87b3243e467c911826d03fe07ec1bb8f6d030a3dba4bbc3d30b9a10424b4c03d192d2596073807c92c71c847be83cf1f0e173c3318f79052a17e24afcf7905323dea255c0ed0cd212aa4adc5cd04dd254e211841b1d621c847be4329858e0ca23b0c3811ef517e62e48f7d0c3210746f487610bf11ef62e483d30bfa19ac70a87bd09e2487c7b68de9083a10947be8eb1031a06f21eec49307b924ee03493170ff605fc0098446925f02448a4492783463dea483c0ed0616108c32047c588b63df23dcc2971ef51e36000800b14551df60fc8f6e8e4b1e3413745cf8b92108423d87250822487c2e74725884211ec39285cf8f92173a392c013000e199c18080ed0efa0ca416285c9084211ec385927100fa09bc7588f7505163dcc1638f77038217ec39287b90f8a173a3bec42108f6241c3be49099ef20c0407684230c823dd4484890f85123dea484cf79084611ec0768f73007a01f438789078ece173a480c81711fb063c7bd48f9831e477a47ac0251efd0d76313833706b902de05b8e529003200467048ed93ba239e64a83b1185d238e61588d799c60ec464648d191a22fc446ac3bf188123461dc83b517b9233e4ee83b9076a2f7a466c8cd166e2cf41df8b54919b2cd459d88c787622d2a45dc87914ca29ca458c0a3054921e643c8a54915b46047f948aba25230aa453cbef077e30fa449c0e324c9223e44782cb058e3e3a447cf8b059240f2445c88b016e3ff2445c3c9016e404a444d1bd1e8d05660b881589107110417a48218c8e208243cca4b149921c61da83b917b5214e2b7843d01ad21062c080ff139d0f0e07d924886d30ee45ea426598d230441d88cc080432194010413189a239c204fc99f076a2452010c09f026200841b485f3013605f4445402190ca0f0c132851f0041149e13f82a282632d1c09843c3813e17cc2fa8a0084cb027c4cb85ef132104c6098809f013621940be89cb0be62622098c09f10f2275c2fa85e913123b744e84021878600840988b47119904c6010888910a6027c5a3888313ae17d42f4898911562742010c0211112214c04f893b0bea17a448a8edd125d008601088530786229a010c02111122104132809f10a63fd429385e9026218a472b4131812a025c0f2888f141a38f4456402190a60f0c4208021012a00b400c802b0a8a21c446b8131112521c62a288890786210404f85f50bd221c2441c261111121c604a8097110621c446a88c717a6216a441c1431106223c13088ab87f23f5a432c62910c9222642988b08a4f025404b81e51126149c71b485390820f0c4294885812a0264717485380420254016801900562d1c4558853026222142a1888890a723342a18e3f119d0f0e42989d30785222671f88888787214c1e1888b168e2622445c5431c7e26321e1c85306b2210404f80950052006404b85f311162d1c0a38bd31c7e21941e1488b812a025c0f288bb1116188c43248bb968e22ae2a385451c7e270a429c841013e214c2fa85e9116222ec04a8097115522ee45d85450a8e2d1c4e18517131122ee4418edd111d22c604f88530bea17bc4208991168e21e404a80970a8a222c5e983f5247122ae5e9886587fe48e2429c841168e275c04a80970a8a224c5e981e509d248e2420c09f10a622ac4208865132e17b476b8a1090832d1c42988ab13ae027c50085f3132e026c04a83f508de12e442048ab90a62d1c04f809b012a17bc2fa85e9115621e44c883f508de12e42a189e89157219476b899490cb18a443248a7813e235c2f785f50bd223444638edd11a921e672e809e90a703144ff4441803200ac22048458756050c72248418a8627ba220c33704d110f636980cf1cc50c9636e8f1883670b2c164900a83071884457409f813e1104453834d0722033c06680c50d76364c6f283890db61b74375916b030639dc2898e2c81b71a5c35085d6813f027c06d88a6833b025404c8e3a81bb242430a40db81b606cc06e80db864a004403980cf019a026c04c80970d76364c1cc8de5108a1b6c36e86eb121222c40ce86150a7e10f442080db125e0ed450d484192760ed451840db8bc617ac06d88e31292289450583430b3218c412e8e391175036e04d80950116026404b863520ea42247d4908b060a0ef424080db1d3510f604b898312ee25a44af895b0c6a153c84843258a420c9421e8e230dba364c220443d818a14641154325818a088c00c8029028e033c06680c5087a0c942848e76864b2d1c04a80970a3a23d419288411156214a192c09b02de05cc1929035206614cc476443d803200a40a3809b012a025c43c8769087a1094473851d10a5239e21288e70a3a2532473c0cd012a00ac1048f711ffa036c01c8399192e171c2e682851ff121e600c8029028e21e401488f902c2239a47cc09907320e9480848ed884a2622473c3a5013238dc7fd8fe702e22102455c4250ed1027e220809f114e364c6f286db0dd638b4432c3f724711f061ff85c48ed33e844bf450f8a1e1da475c82c71d7d1da616482cb1e391a062cf86b70bba3bd48f3444181ba06ce0d983b50762241a06ec90f1c6623b204fc09f01ba110443244a58d2e1292220c5210032031422046199ee616dc7be44418a3a022206ec09f114e37946c986db0dd603721e1c9e90a86) (ReplayFast.packedGroup 6 0x36c2eb869f023d14063c693b4830b06147ba448b80d23db40148101272e0dec7ba43e993ba1c7c7bb80910aa90cb69018f70856731c47be41ef8636001413641aba35e0de20c3c7711ee9045e3a39271046604561bd826c80d33dfc08b81871f0e0c647ba8069062e3ddc11989dd12b501a608b81871f0e0c647ba8069022a3dbc18b8f77074a08cc1898f7901ca07bc06a808f13ba0414018875b24e248dc8e39223056606d424085fb0355061e196875b022e061c7bc83111eea0c3c7bb823311e90cb608a8f6f022e061c7bc830f1eee0e941888f75046607bc06a89dd020a00c491b91c7056606d42fd85fd035714ac9c68f80830f3dfc0d58f75065a3ac403281151ede045c18a8f7701ca07bc064808f13ba0414244834b0e7a1dec0e183e907923dc40c38f7a87d30394464432d822a3dbc08b81ab1eea0c547bb83a500a23dc41e480e507d20a2c7b941ab81ca07bc08a8f6f011e06ac7c2848b065a3ac42e580e50a0114c607285d10a0345b44ca432d83de01a408a8f6f011e2774911921f0696467c7bf85d1004a1fd4009800506ee105c8e984ed02d6059a0d5c6f901ca07bc08a8f6f011e27747bf85d1035507be08a877c8363254c3208eb083571fd41bb890083131824217411988ee00bc24b84951efe3e147c0853307a6265a08bc1ef1eea01a408a8f6f011e2774082802f03f20624106832d0e92045c23b8497092a4c5c7bf8f851f0205fc299870507a60e940d88446822f0cb43a48189041a04547b781f903de3dd40478119022e27740178dd30356171c7bf85311eee0b0c28085fb0c1a3e147c084870a6624ea298c1f913ba04140188233074a24bc89881b509021d6c2958f81246e4e342fd82b28a030b0c305860d0d4a150428041ab8052008c06b832d0e92062410681151ede07e40f78f75020a00c401785610eba06ac7c086450586453c7bb852b137d06ae0c4875d1efe083408a8f6f011e27740fc81ef1eea01a408b81190052008c06b8561262e05fc1968749020a00bc1e981ab05863ddc1d28531036906ae0348dd30bf6111c29585010d4a182c0d545018a0215ca3aec189041a04547b7808f13ba07e40f78f7500d200c408c80290046035c2b0931702fe0cb43a48105005e3e143ae8f810a661c141d28f77058617ec22383d31efd1d767b7842f0c8b01a42fd860d035706ac7bb45619efe11ec7c184c30cb90cb60c4820d022a3dbc0fc81ef1eea01a404789dd180e268c0c481151ede07e404789dd03de3dd4034820d180e00a4011847701ae15847c287790ebe00bc7c18dff0f563dc47bc83c9065a19847bf84811f0219742e3913112ee3dda2b0c4871efd0836011802901b2039c06b84911f05062608a8f6f03f207bc7ba89dd020a008c014802f1f0e1eb406c80e701ae3e0c247848d1efe3e147c085d10dca14cc0c487ff0f7e191433581b18bf60b0c7bb418981ce3e0c2478f85091a3e0429980b90e921d740d88561038615d410681891ee11eb67c381151ede07e40f78f7500d2023c4ee86f92446487c3d684ed1efe174445e84168f5b1be47bf8f7b0f5a063c0b347ad83de3dd42e881151ede023c4ee81f913b11be62448f7e83df1d840f741fb8912067c75884230b921be20f7cf7f1ba6046408b802f050a174c7c385c7022a3dbc4ee81ef030a3ac43d68a0103f63e14249848f1f023e0c4b489088f5b122401780e71f0612342478f811f0a0f4c299842508221ef43d68f77088a265e4cb84469403374c2e981851d623e1c24485c7011e4bb20f7cdd30232045c01782850ba63e1c011802901ae07bc758819f01f63e0a0f7c0290046035c06c8dd30232045c01782850ba63e1c24485c7022a3dbc04789dd25da00a401180d703de3dc46ff93b912111ece27e815302b63e1427685710b0a1ecc7b849ff9f0637fc07d8f711d6205c421292c293bb27743b882ff1ef125a67bf8285050e171c7618f7312d23ac24f7c61f18bd27a60ad91530a59174e2e9922093bb0c247ba49b3861613c42e889b293af171c3e98f7e93a70c4c941496381220b1c8c840eba33e0de2073c0e701d6258a4e8c6730991273e2d3860d0bb1270e7c089778c1a0b0a072c0e901ca258e7b880511d61232618091d08f6705c40c28eb0864f1dc47bc42bd9d620f2417f80e3121e3dcc01e8327058a0b1c7bb823d0e3e0af47bf85c70c1a325c7c04771851a3dea30cc16b02a607c40d08f708bf303f449945f79efa0f3c2fc419f851e173c7bc405180a206161488f7a80a33dfc7ba85cd0e423df420e83cf12ee3e1424384110f66467c8988f7700a23dec14b82991ee606147bc40518e423e1c4e18f7d1eea172c0cf80511ee6186446487a90832109c3b18f830ee2162c2fb86c522f10146028914d1f06258c7bf49c38cca257a464cf730c3223220c2c317013203dc03689f31f06061406b49bf874a06d213ac1fd00ce0dec4df922324c249c40078274937f00240058fec85f30be41888f7504660dec4d9c275235e3a12401c6671005268e23d8f7e933f46a403e499b82d605c40b08f6c932f17ec16149958f723dca4c8c7c51f01263603680f901ad26260e181b883e707cc17f87c2860b0244182922293070f646f8497f9ef60e047b64977833e161446c4935831a4a7a0c2c22f05fa11ec0768497092a3e147c08093030a)) (q (ReplayFast.packedGroup 6 0x3e147bf84ed02a2039c07281191f063de406a858109160c4c187856b1f0e3ddc2e8837923b606aa0a8cf7f00d23db4276811d1eea00947c280131ede0414011802902fe07c40a88f7100a2161417c8eb1041a3e1c7c085d107a6067c3978f83120e1f4c7bc87b1277245443da86191ef5067e06a8e1282ff3dfc0348f6d09da04747ba837b02fe067c7c382330b9a277408e87f51ee9067e0bf811d1eea3dfc4ee85d10fea00947c280131ede008c01480931f02124c29b84c101ad05fe0128f8500263dbc06a817f01263e0429b857282ff04747ba80691eda019c4ee922324e205fc7c383170e6a3dda0bfcf7f13ba1744139411d804a3e1408e83151eee0c647c3809113ba0c447bc80e500d23db403381fd262e05fc0d5922323e60354082819f1ee249046f987d711f60a4475841ab80263dbc7bf852b0a6e19ac7c0419f823a0c547bb809113ba0c447bc80e500d23db403381fd262e05fc18c8f8701aa00947c280131ede3dfc0cf84ed0b0a08342b58f810a5619aa0cfc0511d6204741888f7901ca01a47b681fd062a3ddc04883191f0e03240128f8500263dbc7bf89dd020a37cc0b582a9121206dc2c38f82823b00947c280131ede047408d80691eda2774082802f1ba604640fb819f1f0e174c119828506ee07f4930419f8356067c7588f7f0ee224220fbc1ab004a3e1408c80131ede3dfc0348f6d13ba13b40fb814d03fe3e1c0cf8eb102e23dc42c2820d1f02024c0fd41ff80d23db40fb814d029e00947c281191efe019c4ee81050466125c60391510f6507de0d580251f0a04640098f6f023a046c0348f6d13ba04140178dd303ee3ac40288f7103e2067c7c385d304660a141bb91e8833f067c7bf41f79efe01a47b684ed035600947c2811913ba041401781ff03fa07da17cc4971c2508362498fb083ff3dfc21180251f0a004c7b7809300023e0403d84930a6e1c3c2b58767261d07de03391e9262e4adc1bb9293000e0a142e387d2835700947c2811900263dbc7bf80691eda019c4ee802300523e0c397848f1ee2035c0f880fb1d6205c40d584ed0b0215ac29585370e323e020d5cf7f00d23db44ee81051be612cc049841f13210466011802901b2039c06b848f1f0500960128f751efe008c01481ab0232036407380e51f063de44e983111f0e17242b0411982323dfc08280691eda06ac27e8739252647cc0128f7503fe13c40098f6f0236019c4ee802f24c20c140068f77082e0c542e38233050a3e1c6e586e5137904660d58f7f020a01a47b684fd0e724a4c0128f7503fe13c44ee828d02323de420780e5001a49820d5c0251eea01a47b681ff1efe13c44ee83770ee23de47bd80e505220a2408c8eb11ee600f403e870f07d2155494985c72359046614884251d6100960fb8f791efe08347c385d1035601a47b68025023106ae7bf80691eda04141878f7706f606ac27e420d83ee3de40348f6d03fe3dfc27889dd020a0c4c106852f046700bc048809313863dda103c5d1022d07de072811980d23db40ff8f7f09e2277401781170ba23e1c08c809101263ddc7c0831712ed04660348f6d13ba07fc5118f7e822f359445f84168027004c7bc83c51eea01a47b6837b022d004e0098f87078a3dd40348f6d03ee023c7bf89dd020a008c0148313041a046406b898d01fa04047588f711f0605c423d837b23d104660098f8700d23db40fb808f1efe019c4ee8477092a125c24893171f023e147c1929307a613c4210840e822f045c07280131f0e0f147ba80691eda07dc0478f7f00ce27740118029005e08cc92987dd040e111427684f11eee3e1408c82c301ae17ec3068f8107a6111c29584c084673dfc0348f6d004600a423b847b01ae3e0c07d8dff1d621f547b8411781ca004c7c383c51eea01a47b681f71efe277408283171eee0dec1d28117040e06d4243847b0a563e147c1858124fd004e1e28f7500d23db40098f7901ca0dec3044013802603547bf83c51eea17440348f6d03ee04141878f7704660be41d2837b136613b418386091f0a1d6c07391c71f0614940da40139efe0f147ba85d100d23db4009802586f61582009cf7f09120f147ba85d100d23db40fb808f00ce27741a59317233e4a4c30486451ef214c40128eb10026001420b814f23a519160348f6d078a3dd47bd8f7f091207dc4ee808f00ce0d2c8cf85d105261ea47b946099efe12240348f6d03ee277404783c51eea17443fa45619efe01a47b68105004600a406c80e701ae3e0c247848d1f0a1c9c7c043c59efe01a47b68105004600a40178561078a036407380e51f063de4188939713a61eac142848d1f0e3e141bb8f810b921c9a1e2c1a70ac20f140348f6d03ee023c7bf89dd0c123e1c7bd82911d6217249764609811e01a47b681f713ba019c0d38561078a301c8a88f7f020a00bc18c828506ee13f47c284970f650f167bf8069004600a401784770912121c7c38f8506320a1406b8355023e138426e84c0840f3dfc0348f6d011e07dc08289dd24c213c47c291e902d6019c92991c712560e940e183c5040e3dc22b0c1a71efe01a47b680230052158418c820d0c1211dc23d80d71f0637fc4ff810101f63dc43838f791d6247543fe817106ee0af2304c069034e158418c820d0b8e01a47b681f7011e3dfc4ee8f7b05224bb47584561a45a) (q (ReplayFast.packedGroup 6 0x45c7bc810101fa3e0c7b8842902e2386403d411781ca023c7b7800906ee001c7b6800300a23ac400981171bfe3dc41e4898919b9045e00180d900a23ac421481170e1e1d9c253411780a2001475840e586ee001c7b681fd000603640288eb100ca1f0c91187070e9e47cc07380e5000a3df2073c0071eda07f400180511d62004c7c18dff02023dc47bc87fd07923dbc4c4889281cb001c7b681fd00a23ac400180d9018e03140098dd31ef60dfc1c180e51ee600f4216855481cb08d44c140bf800e3db40fe800301b2014475891c306ee001c7b681fd000603640288eb102e23dc46ff80fd1ef23dfc21181850002002c4b8831a800f001c0c38003000e03f47b881011f0602fc27684ff1efe3e1423d81f50612045a003cf7f000e1c1c7bc80e71eea0bf405f84ed0b9a13fc0728f84800f004c00388fd02c1001e7bc80e71eea02fc2768377000e13fc7c2400785fa01447588003090e045c0fa8f711bfe254c08e81ef000e2afc3b141178006036408b40e7802623f43b0816081cb121c8e0800301b201447588065082a105c211800d1bfe05fc3e140bf80260392001c0031efd001601f842912c9000e0098003017e00140ac84ed01cb23f40b1400380a23ac407380e500063dd417e85cd033d0566002806f035612040ac8f808357039c0018f7505fa039408b415983563e0c0288eb123ea056420f87c482b3039c0018f7505fa014475880e50c823e1c18b85cd1eee44c43b191c925261c1c2098007063500160d58f8301ce000c7ba82fd00a23ac40728f6d1ef600142e381591f0e067c2438f85004a06ac4208f8282b3039c0018f751eda06ac7c182fd01ca122410384ed09e23e142c091f8800b3db407380031eea0bf40288eb101ca01940ac8f870ba21224103892d0ff61fd43e18005029e3b4a0accf6d03563e0c07380031eea0bf40288eb1063a1734212892d08861fcc3f88f811f0a00940d68f77226247243838158835b27cc1ed89930cde1bf20d5c0e700063dd417e80511d620394211847b1289061603287c3244615549b5870724e20014961814f04d9000e073831d00a23ac400183191f0e06147c189091efd061600183151eee0c647c380e701ca01447588665121e3dcc15781850bfa1ddc7c0870b02b3116c159400380e2000c7c191f51f023dfc0018f8300e205647c2848f0042035a0acc0031f0601c407380511d62008406b84911f0e172418082010fe5000e03880e700a23ac4010842d01ae06ac7bf85cf1f0e056424b8495050a3e147c08377040225fc27889e90a5a000c949870f023906ae7bf85c708ee0144758842d01ce19a407285cf1f0e125c24a8f851f024d0490f92930f921c3c2558675258615d47b8816b0455061617d832881cf039c7bc411d88462592075c99b1ee1039e0c380e70b9a3dfa073c0e700de01c47b68f7501d604741bd88f6823b039c0288eb11efe10940388f75023a0ddc0c28f7305263dea0c2c271007a267a075c0e700a23ac40388f751efe01bc08e8f6d0026499c18481fd033e470c23d816b13360cb47c140e7830e039c7c3802100a23ac4185818501ae03ac7bf8489033d061618580511d6211dc0c28f7f033f10941e0418580a2047475840e78042014475880b506263e0c06b80e708ee125424b8f7f1f023e149a08093243e325c01e8f73050e1cb47ba405192be06147c180fb004201447b8806d1efe067c0d58f870922035c18c83171eea3ddc89892710eee10244ca41ab9efe06147c186650f7217dc49381bc833f03ec010806d0b9a17247ba8f8706324a0a0c2c18503563db40cf8f7f05fa11ec21085cd09561f2490f927110f506ae17e80e500a23dc40f88f7f08f61084460419f80a23dc4009857b126a3e120bfc1f51ee105667c384971f0a01ac0738477046a08f47b98f7705f60804334896282a316842e1411d81c63dc408e81a11ef504760738f8301c60cb2075ceb101ca3de40738f8306260c441878f871eea3ddc2e591310ec64a4c7bf80eb07a60f3c4c841198c420bda075c4251bd102d608089d2804b3dc47588171004a02e405f807100d3470c7ba40258042009418987aa804b3dc47588f790faa3dd405a858106ee3dc41e48eb1004a02fc23b8dd30ae215bc03484ed0d8213647b78159047e1cdc0c587431eee0b0c3058e7306fe3dea05aceb1004a05c415e406983263e042408f7e804b0c643ea8f7480273dfc0098f6f004a121c240847b1f0a3e047c18581032500960098f6f00d23db44ee8105004600a40128f8502a202d40758f870466125c06b81191f0637fc0d680fb1ee23de475881710f99046605a80251f0a04640a8811d1eea3dfc0348f6d13ba05fc7b881f1022f173408b417f9efe04747ba89530052008c0758f87004a3e147538f7900a23ac42e6844281d702d40128f850046004c7b780eb1ef206b47c18f7f023a3dd42e8811902a201a47b689dd022e07c47b88051036103ae7bf811d1eea17440128f85016a04640a880691eda27740118029022e07c47b880510e5e3ac44838f82816b054408e8f751efe01a47b689dd016a05fc7c385d104e902d606a8151023a3dd47bf80691eda041405a80e701ca3e0c7bc848b06260c3c0ad8f871eee1cdc2e880ea82ff054408e8f7500d23db44ee8105062e3ddc0fe837b2519054608e8f75004a) (ReplayFast.packedGroup 6 0x83426c853d0a96389491a83bf1582114c8d191fb0e72047c0e840638e7e15a41d683a900c6151c557473f8ad21aa41d683a915d630fc3d48b908ad30ea42b4873f076a2e0239fc569075a0ea41da8547155915a626c87430a7a15a42a58e25075a48d43b88547076a21d42298add025618bc319873f15bd1dc61da887109b21d0c29e854b075a389421d845318fa38a463d850715ae1aa42858a5d024e04ac40d86330492401c63f4743875a36fc3b387710d520eb43a185470f1a1df461f87a98686142c90e8a668f1b0ea4396477d876a141c8c98c510be61d723a1c77d0a0e464c3a185f315d91df61da850723261dee3a185f315b11dc63b383ad1b7e1dc428391930ef32c0c3bbc5f316451dc62a38507232634442f98d7c8ecf0eb42848761075a14243af83b51d0d1d8e05780608ec32cc42a38d8e8ebf32042a38ae08ebb31e466883b51af91d561da83b1159d1cfe36e86df0e7d198e33190b30cca434a331c6690cc642da3a7cbb30a8e2ada3a1cb0315ca0ed4569473f9b6619ea39ccaf715e21ce4577473d99be32241da8d9c8e77183c35247398c6e04aa39bc75505d91cd65478a6f041e2902397c25d1f791cb65c08b91076a2ee2393c4ff188a377a38cc8d111c51c3e34b869d0d46495a279c4cd0ab213ca385c6af0d52304209ecd331ae504be097813d00691c162f98d728e031acc70f46fd889e400a37cc69f23ed11160808444894f18b425341ff8d7a07fa35ac625142d1a3e01c89a08ceb1af488c42e98d8a0ba2335c43704d9196630e89548c8b023449f46318da21a4434c85dd00b118661aa91b88c13186c8d245fd8c4e3fa22fbc47f21e9175636c91dc8b9f1acc89d45c78da639ca174c6a905d1170e3158c168b2b0d4c75d458799f2342c2a98d028afb22c4151456180b6458a2afd139221115560a0813303a114c631391328a5f18a41ff91d921d61a7c2d284eb136a27f2296c3ff249d1496268850289fb08dc4c344c1875a37621e2c3c5179512ce13d827f0cb112ae2cf8dc2894f0fdc3ec449386320a8a245c4d503564492244c6ed1b9911de23b8da50c6e36aa23bc6330c6a3682223cda91b6218c46d744458922274220fc5a70b560b0a20bc98705d910562d089f71c1d104e30b8611062e1972193c327111e3e3217cc14f05f1103e84c903f02e23caa1cac39512dd10261d5883a82a318740a843ed9672364c5ac43e98d52206a032c06700ca05e21edce4122c90f4e00985d8878b2e5c1da8b848727156c411435784fe17542e9823f06ad0e0e2f885ef1a550dfe0a084e91e150de60d585b122ba00740a3434b8b2a1ad4347432d89a6114c6e084ea86530fdc51f41b1892606c2193c09d111e40ec166904686370324111431598a2085461c430b87620efc659411d823a11ec813430780b6015c0f54305818a08a217ec2ab1e3d0be609381750e761cfa16ec39522d50af6376823c85670d448e686a4855f2f5c5f542759a66363a003c00705ba09d42f985ed1b2109d616e82751b350aa630f857c84eb16cc16e914484e300cc15d82c1062e055a136c1990785093e3128dc8847b1b446ed4235a48e3a0c6db83ed1ea908ce32588a2844b17042e286a10dbe0dca106c40109d504ee1a6839302760dc2103c27f0bb50806381881c83ff16a42eb41fb8d5207d46ad41f7866e189c9c941f58d521ab42828d3483df0ea412c8a3483630f5c9c641ad8dbe39ea0d5c031003e051a0cfc6630cca43f20c3c54d1a9d061669785531aa905fe6ab8d311ae105861fa852882b329d42a18a7682a70fd423a4117a0ba3dac0b79022822b237c29486bb0711040e1a0921c81eb18ac2e140eb824245d2073c3ab1b45039621884ea817f114c4b6407b84120c8485890b70bfa429203cd12f006901a636d805188da00f6239803781ea02ca012c62d2319004e3508693070d0036315825d23cd002643c88bb07720efc52b4007844a1c041278d26800b016432e84950c2d000e22689ee800327740008f7f000e3db4001805108f612242438f831bfe3e1c0128f848003001c7b6800301b2014475881fd00023de407e8f7102e201a41938001800603640288eb100ca001c7b681fd0002488c93891f30f861d3c38380051eea0dec8e181ef01ce01d40a940058012001c7b681fd00a23ac4032800301b200043e18707000a3df40068037007a3dcc11a80030192031c0288eb100260a142e391d71f021fcc7bf400d8012001c7b681fd00a23ac4032800301b200043e187070026474c4cd8f7102b237fa002c0511d6200fc00240018012001c7b68003018e004c04880930002002c7bb8f81001a3dcc11b87a71efa001438391c9022a243c7ba4005800603640288eb10026001403c8dff01d5003618e805104920a7c001800900f63dc46ff80511d6202447bb800d0002036438f842d00fa1c1c8e089d680f70144758808f1ede00040038f6d002605c44c4855e8013001c7b681fd0006036406380511d62004c1bb80bf1eea0394048809300123ddc7c0823d00f63df43d38f73020637fc7b88171022d040e0498f810006023c7b7800900020ddc0038f6d00a2126c3b8810302b21c1c8ea8e7f09da3dfc27e8f850b0a08320acc0511d62054e00180d9154d045e0a991ab257d01ee072800900020ddc0038f6d03fa000c06c80511d62)))) (q (q (ReplayFast.packedGroup 6 0x8ac10a909d1e1205bc7fc806f213e13a484d803f079e0474276807d8286009a037c893018e08ac038806d1e12427429187db076e005c218909b007e0f3c03787090eb212ec36283e70bca228c507406f9126031c11580710fb610c484d806d1e1201fc00b872301a21a3c6388fab212e120c33b845f24aa0cf2007c0a700fa148c05c86ab0d8e2074381807100de01b40078ee72082224c00b80c7205605d41159203007615d49349042817301c4037806d001e3b9c8208893002e031c05c84432056207411592030e0615d4821817508f600ec21f40b9814e01f640287da801f029c3ed8805040a02e4060817908fa01fc0e180170886205440e87810e0605d401d807d0e0e1c248e491a704e609bc007822f1a7204b2221c3b70a461f6c8958507135d08160bc847d0a46224c1bd8017018e01bc1028211045640cc221902f052640a41178501225644a4413450196a2029a108c5170fb50816053801704220814184850082f311f405387db100a148c3ed83b71126031c037806d02f23b8c3a0822b103e143489589ae88fb1f6c053847d100b085443c447d8a461aac363881d0e06224c00b80c700de05d40bc803b0b9a40cc11592030b0a15d423e45238fb60edc449837b014e031c038806f100a148c43485170a0e21c43f1822b13720e4410a88ff029e40ac2e6903288fb415c23e90588a471f6c291837a900b148c509407f8fb621c41bd83910a2e1f8c423807f014e0ec443a407f80fe1f6e3ed837b002e0e4444747f18d4613aa3edc3b7002e264c3ed88990fe2048400b89990d561b1c40a878112222ddc1248937002e263a3f8c017076e264c44c89990d561b1c40a87810fb60ac448843b786f60edc3f889a5073e2262291c39f0a451fc643c8507076e0dec2ba80270a8e21f41cf88950286232a1dbc3b7002e01c42ed862f0fe23ce4402854b0256141c4ce47f19376499c48543b7802e0edc45d899c876f01c42ed862f2256204c8969267076e1c0443c43b7814e44ac40e87030d5a13b444980d3018e01c4037886d107a240c0a783b70a2e1f8c1158571042a05e4815903320721fc444048bd842a15fa45dc017014e0ee493388ee91270dec1cb851f1125228e2f785e3142521f634f869500e21772425c3ad016218b417b437b90fa0dec74e484990920ec4425487d8a3e228a1bdc37b114621c62838870881f1bb443e437b82d6228c063837b0a2e08aa1bdc8a3014e3fc428b814300de1f8c10a903100da01c4207837b070a211a458c1430756229e27586a306dd228e038806f070a224a447c8ef014e005c44748998a3214240134893814e005c477888f87722672291c5230a26009a43ec627248521ee1fc865890f3145c3f140a790f6252c43c80a70fc6252c27680270286150c24e895690f7145c4a5487990fa252c03fc51700fd21c628b80268377134c0dd4841a26e184a18bc6110c2e0c5c4b5483b8c522702418c3f71bf1008e01880230f561d1451a482383da1b7c23a48039aee0aac63c47ff8eae0bba3fecc9d0be2316a3fdc09701ad03860708fd301da3f2a070c0df01c243e20c6c18d02cd1fd604680931f451fce8608fd5038e4202385c6ad0e151f7689384ea8faf20c476747d58da61a9426fc4e109be00d22b4c5a10ad2104a3e9cc9d0f9b33cc1da8db08f931c7c30947c5875239323e1c8351b09177e32b8386896b02642ef446388c60f521d2c4b5074a2b8a3dfce8d1af91ef62a7854d1a011ee623f8802836706cc00047b39b5236c42f18d9e88ef0404264444788ee111a3d8c091011a3f123d6c6ed097e1a0c23880f300891eae1c88de681cf1a8c26a84d72246039a3c6c6970d421762022c471008a11b23bbc3ad0ecf2bd457083b516611d961aa85668ec30fd400344178dba1b7c20b4739a3661ce220bc33704ba127c20b867a8eab151c5d944178dba1b7c12e87d91bae485420b406380c614143b3406380c61d843bb87550eca151c8ba854503f51d963c68505075a1d943bb87610eaa0ac43c4881f0a0a018c1d691650a863ffa3c6c063075a1e342a385070a862be23d4cb110a8a354a3c6c50500c60eb42838afb0a8a340a3bec36918b91dde2828063075a0ea455847618a0a018c1d483ad0ec22ac23b8d1a3006a16bc73a4761875a14143b0806315d11d8628387608ecb17cc2f68b11001a2c4a3b0c50b0eaa018c1d687610eca0ed474a47658a8e1d862828063075a1d84542854514751d8628283ad0242049c26884eb0ec20ffc5884761875a141409385f315f51d5603183ad0a0a31aa3a1c25d066e3ef433d9215093e375c20bc467082d1cfe15a86148e731a8434f868582be047a2fbcca50be633122b4c65318bd12d61d284b48767094412d8034874b1d5457b83bf1581018e2828062858b21c4453406380c613643a1853d0a96389428483ad07520b143b0850b0a0e0ecc2b48873044e10ec2a38c83152634441a18127243a0ac434287850f0e114c3d787031b12180c0bd83a5084a41921d9c87308762c6455e8ae31132226c57b8b0308a62cac1d9812123261dda1d9c2b1101245d43c287870d0a0ecc3d787bb0bfe17dc2bf45698a8e2ee2031c509075a018c74383ad0a120ed43af40638e7e15a41d680630a8e2b42031c73f0ad213643a18e25075a018c09084eb0e4e141c1eb85470eca) (q (ReplayFast.packedGroup 6 0x1fec09547db843a1f6c24e45738ae616423edd12b102a1fdc3c08023043a081c31786bf04fe20843ed85f31a4a31748378b77055609248038b568fb744ac40a87f70f02081c31786bf04fe20846cc8c8d16ee09248038b691f9e0aac3ed4869974217cc5e04855869a0e441c348538722214a405ccb70be6328a3eac03f0d8a0874294449d9a8a17cc68043d3953217cc53d4397824e48741048175067e1f5210ec03f04fe008488d821d01060bac7ce80850046081c326864f1ced087610e8022870732cc2f98ce28607134c181424d8a8e2b9a069c54715d900fe1cb889c804700fc2f785f3004632bc01f85f30d8a034c1c140238a0e008c01f85ef0be61b1428b8383195e034e1da80d283371e041a18b770b6a202a011c03f0bde17940118d810a8e00fc2f285ef00462c9c01f85e50bde008c6a3819b1b0103ae27580eb1921066e01f819b0a7e456a0cdc03f0bca17bc2a18d670d5a1b1400384d324fa3242011c6c5004614a401f85ef0be6008c68786c504fe33fc1c1839707a5008e01f85ef0a3e008c0cd8d3b0d5a17bc54785f319aa44ac104881d11021c0c17f889d07222ed4093881b02f6093412588548337151c011c023007e17bc8b28813225a081c317819b19aa1c0465e419b82560ed463f855318c9008e01f85ef165e00fc2f780231b1a353c5e78c9f0336048424e90828f57205440983f511e5140636885008e7b04d401a42818d3e3f3a01fc73d0bea1b144348517007d05e61da8c52807f00fc668803f1afa0ed463c408785023f3a011c6bf026e0eac1a680210f56008c1c88a3504fe05e41c5867502c500fe39e80870a7e00fa1e9c6bf0aa604ac31783d28df304cc01a43038da638c4408403f8bd2021c37c83031776336c43a8a95042a00fc6a086c50a0e001a01fc5e90d5a44ac4408815063a0c843c0803f16c921d6362851f000d12be25784ea90e3066c2a18121093a33123eec133001d1f560a48f9c8df317d404386c50dde22741cb87d50df21aa42a187dd18822e4c6629175024212723eed165103e1e8c2a183b514be31b410a86d3094648f45a146f9991a2f046718a99042a1be4356912b1102205418e83210f022da401fc03f16ed1f5636288688df3141c6a245df8c5e081a09dc547163d021e37c813b163e2b645888b1d0bea17a457e8b1b22361afc13f8aed0faa0d341c881ef07162aa42ef80870556089c51e8215214d1f565888ab50a860fd4583850709a62c143ee84ea827704ec2a38d790bd235d209dc13b0d8a17d43ea886981a60e0c401c3b519511f5613f86bf0df2446c2a38c7919a21f545d8834d072207bc1c58b5d0bbe021c40182271516082485347d58686141c69b851f0d5a4874545413b8a8e35e2043c021010e04ec3ea485384fe1afc1a683868fab1f540ae80348fab09dc12982a08277097c09d46f98d8a214c00388690df217d43ea46f98d7e169c13f85d90c5e3674095854b0a9e357c37c8dbc90d334342fa8d7890a7214c434486d8aa604aa434cb110a8a0fd41968d5290a7151c2a183f5065a2c1a26dc4db08f521262288068908f039c275483d8c4a4e4a413c5870a9e156467d4805875a2d3a3fdc54b09110e0e68c83831a511df6328865301ad0c2e3be8be90efa0c2c61c477d8efa0ec41b48c048fc7385c16047dd8242066a17cc20b05f11f6e2c986008faf134423d47d58a8e2bf23d3cac30a8e2ff23b8c2ab1ad51d6610680348e8b0cbc19a80d68e832c042a28d0885671a8c3509125041a0aca391c0cb04451c268bb81ea8e0f329c2a18ca48d7b0fbc01a468f894617f634587a08ad7378c6dc884a81a30eb406845618542155414e455b85420a74029855581f20222069c0d318b514fe0a187aa89270c4c249452f8d3e380a007c00f0fb912d600784b48a47003c3fd44df801e137a286c00f0fad14060078770895f003c2b040e7801e039a1d9c00f076504be007812e8907003c2aa447d801e14ba199c00f06650e4e007839286ff003c1bf41d1801e074223dc00f1fb50ace00782b28467003c1194443801e47d221fc00f130510c600787a6816b003c05a4079801e01e2206c00f232d0f9e0078db6879f003c42943b7801e279211ac00f0469087e007821e86f7003c8eb4351801e0d4219cc00f095d0bae00791a284e7003c4434221801e448a10cc00f043108460078cec840b003c1104179801e1d120a6c00f228d035e00780d6806b003c01a412d801e449a08ecb6f0a7d034e62985ef18b1034631680b105e9031e8f780f30679030635e852881731a94053c00f0ab501fe0078253224616b43ea407d8c421b82038c00f0162212c198833903d61fec2588025089a112c44685fc80df1bb48b0406d821a058a01fc2491095009e09f8528802f1fc41b9400f86f6029c449800f002e0e44424401790e21f6a007c7db0a2e1f6c2838017014e1f8c10a8893018e08ac007807f0fb6034c013807d01ca02e401f84d300e1005e05387e3042a224c063822b001e148c03f806f004e01f405c912b103a1eec01f84f1002e15fa01fc06d232a3c4200bc5230fc6029c10a806f1126009c05c912b103e1e8c007814d018e08ac01f801700da11ec1e58d6d13d502e601f800f06f60e4417540718ad613c4206406f8a0e1f6a01fc00f00fe224c00b80a7018e01c403682110fc6) (ReplayFast.packedGroup 6 0x12ba01fc81f0ef61b142f985ed007e08945dd8e0f0bda2adc2f98bbb05ca1d5201fc5ed0bea17cc3bd803f1b22167c354c3ff0d51167e01f877b0bea17b45938023185a1abc2f98d910c521d740818a9a807f00fc010847d0bda17cc3bd80230aff15fc613403f8ff600fc3bd883d0c4e167a41ec5ed0be62c6c14dc54705351fee43687fb05cb1bb431184bf07fe20f423a82e51f791fee436877b10e21abc1ff883b02421fea438c5ed00462b2c2a38c1e90db1dec2f985ed1636151c1dd829a90d3008c5ff85e9180115fe2f685f30ef632141d8857e8ef71dec40fc0230615203666f8c29077236721f9c3f3069e0872405d1a11e9a109488447db9ac615346a2477b9dae1dea3dcc7b90772235a3dcc8d519c51dee01185f30e3118c656485471839170e14385da8b7730ac5ee83b517e10e2e14582970715167e12e87c0872f167c01083970b79087e2d1821e898b16ec3dc42f181960cf212ac4170b85087e1f88df881d7087c0f64023804603ac12a83f90256382c17885e90a2e2ecc2a387e1156d0bc6011825507f204ac17880eb098a1f8455c44c58a2e151c5da425581d60bc4011825505d217d41f4cba1067f2df41da8b8c85d32e1c5e783b5173109561c882611b8e13a40954225844a17a45ce4225973e17b45e1412b84c20892075c02304aa03ac70582e90c6d03ae01183ff04aa03ac2fa85e90046196419f8cfd05d2348416b812b0ab234144b3812122ea315219fc02304aa03ac2fa82f104fe3bbc29784c50c6237b42758249067e0484781881b0d5a340212ac0eb0bea17a4011877b0a0e34841ff8023229628fc090824907d103ae01180eb07fe1962075c02304aa0bc407591690c6f0ca441d82491d25095612a83ff0045095607582f104aa17b46918cff1a5218dc8b2812b102a152c2ac87f71a0e36d421d8d1484ab0bc4075916904aa1f6c011880b164e1aa6314883b147e04cc25740eb8a0e008c07585ed0d560ffc17884d109d604848ba8c5881d7008c1ff82f10fb6369c35484d101d5202e09387fb9036092451f42558fb60bc43fd82550a3e2a8c54f8a9b150218dc4368517151d1f86010862904c720ec099823484ab1f6c3fd82f10fc2008c1ff82f122d2008c010880b0492098c12a881b0242003a405c0210b821a7c2d185a5025e13aa3fdc50705e2142c3f0ca9b0bda29e23edce0b00451dee36087d88e87098c12a8034844b00842e082250b23168c2d2821c898b167c35f80210b7e3f5c36b8397880a0fcc772839685070a0c32d43f78e461642178c0230c461dec3a182f1098a0fdc8298fbc895f476401085bd0d3e1a6434984ae8e87008c3bd86ed0c461d0c011877b0d8a383c70583bb093e0af413083ae8fb3167c689477b8ef6008c1fb862309763b74194865924561f643ed87d5004211f23edc62308e91f5605982e524011eee4788209041e2a323dcc4e30d491eb6233867c8ef71dec36280231c1e188c010852907fe20ec3608a3f0b7a016c39483e702be48c23bdc0230c461d723bccf410ae11d7601091d907fe20ec2de85a5025d1cf626184b101ad07de065822881a74574089402381a6145c011403f8dda07da011c023007e034c3bc873d0eba15fa3bcc0d3007e145c3bc475da2ca204c89686a90dda081c41e84bf0c5e0c743739143110115fe66d85ed19510eee37682070c4a12fc71087ac853717cc3f0419b9da211d20bcd15d231d034e0cd875d05361aac2f6819b01a6346436388150f02151c591853f1782150c6b184d324f63232069c77b053617b40cd80d302f215fc2a9912b076a21b440e881f124a248c52f83bb077a1eec3d18215117a1ee41e5417981a60a6c2f6819b0a0e05e2069c29b0bda066c6548c410a0e32dc06987d50a7e2e4a3eac5ed10e232a23d5c54716091dee3bd829b0bda066c1da851f18a51dee14d85ed0336147c654457f876a31821edd02500890a6e0cd803f190a066c01f8d95007e0ed466d419b8bca00fc0cd8c7b19a60ed46c1419b8fb61dec2f2803f07b6325428382e90d8e20540cd8bc70722213c2a38b2883371e0414d819a87b70f6c354803f0bca24b42f98023076a45944948a610976141c1fa881d042a1f5463191850f7622042a9886d168a15fc18f83bd0f710f6e2f2803f18860f6c5ca8391109e151c57743db8d520f6c8b285b50f551f6e28f877a8fab1f541da8c7a8fab0ed42a38ada8f7f0ed4631477b807e1de62f285f3195634841da8c548e7b34642f68d948c9b1efc6a945f786f225ca122c2450c29177e2698dc0896f186c3238678893b1b4c26986a487a71b7c9194397825a10321c1c6df23fd0a0603182f4843b051439e42078dda18946d642058dda20f201fc27f0bb600fc13f8205040e13fc7ce420784fe1292102c27f007e19d4011864d239a1344327864d04fe19d435f8021101a0edc06b833301020804257829e8403017c7c8403f843a00fc4298201226a2e4a100c03f043a214c43483b516fa17cc5c1403f843a08041c1827f007e08142ef9165102644b440586bf1dd617dc140853d11be497a102c27f0a9649d2100c21d04fe00fc1028201076a459440e87030d52081c1cb877a840f297c2f98a5884030f4c3bc849d0d5a44ac1008396840b008c3ea86ed040a193425b9158840b008c3ea8021040e18bc32782050fb6))) (q (ReplayFast.packedGroup 6 0x1bfe10e836e8df320dc694417f9a7636342ac817e830f34c40c3817e8d5f416c20d8f4684d709ac692468d8d6e0e7c367464190ca0ffc3aa46378dfa0baa1f2cdef03a210321e8cd6b20de0f4424283e48c6306dc01a416182c2259a2ffcac70a8a304a2dac93707fe4854133800e85eb026404a82f48b3b189c04c809511060bca29bc537242d005e00b836e8b3709241944591841213e21f3c14102660f9a2bfc9371b860504099886507cd0dee8c2837b004915e6377924484230c6c108455186220a1207ac62b04ba03d492e8f250b46050437c45039b8621942c8893689f32bcc10a8b148903120450187a519a1005e351801689ef1b4c3db4071875a01c2279c6b309e5062634f8188899f12fc88a437f811e1fd20f9c4e506fd040e357810281d303a40f9418987be062225cc165094f135c275448195da28f410a8b1088f718b405587508823007c057805d13990b0e17b82f5065e0b0a1e0c9870bb50d063558309809a0bda14dc6a309ae1354110837084df151c1d24213a3e20a720d8c6d31c4e136423d414b9ffe150c2a28b188277030c0d8850282571324237412384be01741ba40e78a86151c58340478d46449400b403f843a08841ba4017869e08741068350802b04ac011803f002e17bc00a804716ea145c2838c0b22562054754878109a60fd427581211459011e01f8517007e005c00a802107ea15fc2f780230c610056109829b0256005c2f7803f01ce0fd400a8a8b148e150c3f5814b150d005601f80170bde17a4095829b01ce12e41fa86af0d8e207438188130f9e44b420c813b0a8609bc0a7801502421fac0ba83c50af23be45e04015829e150c35784eb12ce132c5598d5d1392271427a8dbb09ee2d6c3f585510b3a166c208804702460052137cba30e1634b209dc6af0d8e204c5d889e313ce35dc69b834116b61fac02381230275039e01f8507007e0084073829b002e17bc095826f004644a4409912d06122c4458e8b2306fb18cc38043098a8e20cc6be426f8f5634da09dc78b029e0df4117830904de1d6c37a859b099e1bfa095c03f053604ac3f0813a8427147c01f4017807e147c00b803f004618dc1098c311852165c28386ad094e2de4363881510260fd44798be2842700fc283803f07ea1abc00b829b0d8e207438188130f9e1e2c40a87f70f02129c31b82130fd62d6c76d81211b76259c2da90691af1084e00b86af007e10641e28a49176a2ef45d285430bca165c0a78bab12ce04840ba8177042615e427c84f50d1a0df41848641078212042ff44a7804200fc25380e78286039c46546378d52129a095c03f07f204aa253c017094e2bcc00b8023159a0ee459744a7807e145c25344b98a0e00fa253c0170046129c3578017007e141c25c86c7103a1c0c2a38cd51a7608240a781750a8a0fd409089671aad12e600b8547151d129e610854715990a6e28b803e827700fc14d813b07f218a423a8439094e49e214dc4b90ff6005c01f80230eba17a42f7877b05363b743a7429b8a0e008c76e829b0c6d1d761fa875d101e2ed45af824904960ca46bc481f804630a42f28c2c901f203c3ae8b5b1769203e3ae8c208ff71fec25cc4b9007d1fee01f84a7027700fc011813b0bde1dee1fa85070ef62ec460e8b111812040c28f8a8a8ef7150c2a38b07156a1c2c564413b802e00fc1fa850700461ab400b80230d8e20543c0813b0eba30846c28bb50682165c833475d8a86151c5858acd15721c2e4b381210fd504ee09d8d788d5b1ab43578c0e87d7375409642ef86822f8a112ca99035329441dc8a6880e7124432d4017807e089400b8073066e0d7425d81a902f901ce01f8225002e008436280230c4e0cdc03990450d061dec177825b04a21fec36a83eb22ba141c1fa86c30226003a039c4bb007d005e1128627007e216c01183370976141c1fa817d208a19f428f870b230a10ec317875d04b2005c09086ab00e61b1c40a881d0fee1c0c38c83a50012455c0bb817b041229b23ffc54715251d7601f84bb044a0cdc0be80210c4e0fd423a80af0cfa18bc21d80230a0e1c2c822885b0d8a1b1c40a87f70eba09241288719001e455c090881b07890fae28f8147006a0fac00747fb8976009419b83fd035319f472581a88fab1794257477b866e189c006825d05df3a8438f82ee8ebb1ffc75046ab8ffe0a7a257c8cf11d90a6e355829a844b00fc11284af0c4600844fb83f924521d5634f8f2107cd06160c2854f101d12be2578755095e1d723aac7550046238c2f28ceb076232523aec0230e3217944674755804630ac2f28c2e80af015c3ea459f87f60fac1a844af844a00fc01083f5095e15fe0a18846895f00fc0be843b0046141c38592590d8e20543c087f7095e167c46b857f118e2d522bfc57f1bf635ac1558b8a8b3f008c01f84af24b20ee446a88cd077e37ec5bd44afa4b216ec283870b0d8e20543fb878107ea2334257857f878a092c5ad8b7717c112be25d862508da10e421d8e9722ad089601f819b897618941fa819a807f08943bd86c5000e00fc1cec26105cb0ffc51f422580460c2c01f877b05ca08942f685f300461b14707857e85cb008c1d4862706ba096419b871f05ee0a7c14e839d00990a6e35686af181908962f685f3007e1dec1128b1b05361dec1dd42258c4a0ffc41d8fbd026a) (q (ReplayFast.packedGroup 6 0x1a34130835d86161c642f988ac808f03042754027802e009c1b886df1c5a011a0fbc1f710850d4652d8472804f009c281817e826349e41e18474804f005c36e868d004e005c36e868d02610cd675a833d020211d2098c36302620b5a11dc0a7047602643ad420f841e466c14e432f8dd61a32178c7b51c250ace351870a84e316b401fc2710ff5005e01f8017116200fa157cc8319b20ec4612426588260354002424f8192032c32e423b80b2029c3058605019a08ea107c313067907fe249865d05e215f2091c265055e0efc5eb8c3a807f00fc091825910ad01be323806e824700fc28d8122838f0a942a882a0833b26a44fa4123807e048c29088ac824700fc09f836f0d42215c1298015033a0fcc09188a6833b1b1442d801482cb14443d940738416082466b403f807e145c03940c18d3e06bc0964073807e01cc06082590335030601f80c106de04d428e86ef00e6097c12988450f1a1e92060c03f0182167c21a81c6818301cc1b288a680f72a441078a7080e70db41a78375007e145c28e807301820cdc1ae819d053a08743ab845102f901ce1b6869d007e01cc21b871b054a040403d407386ea13a40b29279222a00fc28e85170dde01ca0b2c375007e13a421c407b85420a94188833c80e722b43c68014807f01cc357803f01f6013406286f902ca0db41b7825300f608720b2c0730d5e032c34b80c5056601cc35780fb009a03140408351007e1be403dc0cb0a0a13a437e8e690ae501ce01f851903fe01cc316888480e707fc062822302ca13a4066809b012a0264185824f0abe0cf43a88015144201cc435897d116e225c03d8a2883ff07fc01f830b0a320b5c3e284e91bc21a7431084690abd07fe0ff874f114d07fe01f851903fe162c2c682d7230e1c8c3de87b683ff00fc28c81ff057a0b5e00a88ac849f00fc127830a83ff0e7401f850510c613a409a8519061607fc110832f0abe160437e801505ad0cbe09a81ff044213a42728145014e1f6a0ffc03f0a320c2c28284e9028a0db41a881ff0dfa0054431855f0b020b5a0ffc1450c1100fe01f80c50d5e071e5a38e1d019e089c2b781c711a638d4490891d1291071e42e854310b1059670e8f0d001100fe01f87c51bc20d3c10e869d04b21a8c34b833509d20c2c2af8de10d3a09643518697066a493435084550549030634e8578807f0304129825f0c261f2c060825f007e13a40b292790166130c2af830a82cb03041b2825304be184c130803f044e05941e181c7061607fc48d852883ff00c426d8610838f253c321863b038e0e920b2c03f09d24452060c03f06ea13a406086af009a03ec88a40c186da0dd4274869d0e36445475a82a4807f00fc129825f0c2609843e5836502ca03040bfc6110615030635b80c082cb0e942a285471c92347c2ef90e315d100fe1b68165069e399c01f86a106ea051419786af1b8637ac1a7817f01920a142b0417f809a2f9c35181ff204a1fd411383a510da05fc3f9432f86da0d3c733803f06160dd41b682a50d4613a4350832f08ab09d423b432f89d2157a0b2c6d102ca378412c86a30d2e0cd4926832e866b1abc02680f901921faa197c1651bc20d3c3e281450c26188412c86d124861bbc2b0832f06120a92197c34f065e0cd422a82848c130d441388846830b25e4323920a82cb061412f82530c26059430d86088c2312bc2f387188c131b441f788490dc10fce30d86090c2105960c2825304be184c09683f304c2094c0b286af019216b440c416582ca1f2a22bc0311065059601881650b5a1b44113836508ae1a9429480090d6e15b441e88d287e70614129825f04c2184c3e586130b5a04b436883650eba1a9435c8006862f1eec535418586da0dd40c283f302a106161b68375069e087435086970d461b440c2861b062d06161b68375069e05140c280c90576211a436c7190be20c2a0c2c1850011216e377878d8da21eda0c2c85b0d5e0db41ba834f043a115c11388630ada234c294817f030a11563be868d0f1a1b6c22a485b8da2142437787b688af115c2ef48478d421fec1a848458dfa10f401a45118a2217a42f78d94907b06140bf48378b5a1fea002c2bb000920ce22b9000904f1a8c2cf84ea90330aec3fd450d835e143211dc5ad0eb608ec32e480f80462ea23fdc45112d91fd679f853c8fb711441f0464d8a86362a224cd7b0a8e2c820c2c449030a178c4e387da830b06146b4854d1a91112622485e30c9911260c28d8284eb11241f0413d9a6609d409e854d1aa11fae17682f70c42495a3f0c61f00091ef636b89ed08e904ae04a809b018a033c09547ab8c3e38b405347a5802a2ea23c5c46105e6183c459475d8da2169c3ae477b8c361a0a3aec81909b600d2098c6d10b4e04c237ccfef0df1005e4228143002d1c6e33b82a4849f093c25f871a8247048c04d83d70c251d4630f84728dff05bc82542d785ae1d4446942d7954217c454b426b85ae09aa309c3510dfd0c5e228831688ab1df413e8c5f08aa035a002c0050c251d6e30986150136029a37cc19106e9161e41385870f7a344216bc2d70df11d5614485dc8e371c6c386841b0e251d463a885f11a8635842ac8d9e8ea335346b785591b611abe7028089028a0dd22afc55f0d5e46c47a6474f89d2005e1f78016830f13c4886417f830e05fa385c6a107c1) (ReplayFast.packedGroup 6 0x58e06a856882c30c04254415da01a347a0a2c69f07ce13aa09fc01b02821c2209ac4a702c503e607c82f68263048c185840b095d011622982a90826093c248804481cf1bb4522406f8c3601ba05cc6d10171030668f9254814f0f6411c8b40810b196400a407f81ce1ea2034c16311be13843fa40478cca0b3a002c08510a600142848005008e10240424047810a011c00286bb069a07bc1cf8135028a04fc8e582771b261b542748068808f001404286bb073e45ac36e86ce807b1cf434140279556151c5b0401389be113c2a0853b03ae47e42384005800a14fc0424005800a004c0138021010a011c13d839d072207bc39e803c808f02143608854804f009c0a281350026142c04286c1000a0d341c88335014e088471f819c804f004c28580850d820d341c8833522d6371c0bc850522961b64129838d058a46cc113835d050e025444b888b12f9004e0098005010a0e440f780270a3605745a38228804f0214009800503de066c1dd8528802702140f7800503360e440098135028a04fc1d4825306d9004e0028085069a0e440f78dc704a6097c06080270572114c0b08dc507e6004c622898a804f0cd4013851b1751009e04283911b8e094c12f916b0dba07bc002862503360ea42948029097e19e432483330409005e9098d2a80270a1c1024005802602141c88145000a094c1b580170dfa2d1c3094017866a009c00b403f9d5e1b8200bc39d000d00160098005010a0d341c881ef002e1bf45a3821d04ee091c14e401780260cd400b80278a2e2ea200bc085146a1b7c0a2813f072207bc0984013810a0e446e382610ec2009a002c0850c3e001400986d1069a39d409a814506e9004e042861f0da20d341c88dc700fe094c12f850d0e7208ea002c0050c3e02141c881ef027e04d40a281af06ea0ea4129803e800b02141c88dc704be094c30f81ef0182009c1fa8013057237140028c450d26005a009c0850722371c129861f04be07bc013826500520fd41a68335008e14a4002869307b6004c13d833910161d02034c6db00d248e40ff4027a2d61b7c01343db85160e1a1b3c0c50111005e00b834d0711088600b84d3168e04fc22b813504420d9a0bcc017069a171c26c86d31b8e094c130807f02f2323c800407f802e389c6e3825f0d820d3403f815f1b95029e05386d11f321a9413b80c0878320046cf4005870a001406491ef22a90e1613b827b00090d961b28d9684530cd45d4418383062cb20e2c1c5130a00020d2ce991d5502ce1fd8966806f273402a8037016611b4065886680af06cc804403d834a04d40a2884f0d820d34114803307de00f488a8057146908a6360834d006a09dc1c341a58f9645ac6e386d902f2088201ec145026a00f20aec13f1b8e45ac36e87cb109e08840ae83c1098608a40d2828b07090f0631286791d12388402243a9835e083a1c6c34d07190dce143867a86db09dc2b043679b8e04d41a68a4f09a6115c10e8277100d083e053820e835f06bc0b19224848f47c40098246866b008c04242c58e72463a023c0c1109e0d3409f916b0dbe011c13291b30acd0ae65a384d308ae184c36f850b0a360db2098c56104f613a40988119866a0a9201ec6d90dbe00f42d880350d4a139c91c403f946a1b7c6e3813f028a213c1a6803f043a09dc123856105720fd419a829c807b1b7c1f78d1f007902161ce82c5010a046400b839f115a0054368840e858b021400b839f115a005438c826f830a1f5212cc31d1d91046600b839f05ae02141b38259066e046415780b104dd0abe16282ae86cf005c1cf88ad0e320dcc3ea407380e60d9c10a8b1686e70614042436794e201cc57a41658c4a12ec0a94085873a005c1cf88ad002e0e7c04281650bd21794406416582ca0d9c64883bf18590d9e2f78c27069f0efc6424085802e0e7c04282d684e71d5c1e041838a8e362a042c367069e021412c83a90306209c1b9408586ce0d3c1fa861f09d622bc34a83db0ca61df4139808508710f6e2d38df70cae17621b8c3b118d50d9e00b8367069e0e7c28b885a82330ea408c4327864e05bc287434f869e005c1cf88ac869f0c2c2fa85f310190a6e31682c280f701ec521417f80a613aa013d2390535005e1a783f5004e005c0bf82610e661a841b8435d887e0dc21a7c027002e0d3c8b3869509d50d3e00b834f06ba0b5a00bc4e9002e009c1d483ab0336005c1b58a3f02ff0d3c0bf436380a602221a7c0170dba1a341d48027030a0b5a132c43106ea0992013c34f07ea009a1a7c0270a3a0b5c1a7836306bb0d74275825304be03021b1c017069e009c1b186d90dbe141c0a2813509ca1b0c35283758b5e08ea1a7c2d7002e1b7c457834f06ea094c12f800e86eb0d741a7c0170752009c36f836b07560d3c93c843708e90d3e15282a106220cd2197d1ef067907fe68f8034804f07fc130832f004e146400341ff804e14640ff420f807e00d20ffc1ff05ae0cbc10784e906e1083e00b83a90dbe1a841a78005019247bc10787c9053907fe16b801706ba04fc09a8145065e0ea436f85610e3e1d6c127808903fd00f601e8ce486bb1fc41b8432f804e0cbc1ae82d685370a6c275435d86ba098424f435d804e0cbc1ae436f9902363c1df8c2286cb322c1558b66804f005c013836504c205fa1b6c4531b7a47e41ed43658dba))))) (q (q (q (ReplayFast.packedGroup 6 0x28c18c8372879f43a42e6912081d319b407487728787183424c43bb8a564e321d4c6e91cc10e9e0028146837f14ac0df419983324922183c30716b50e8e1678e430edd0a9e0f582a711210cd6158877f24b60d0c1d680d110960a9c18e83a71012069c1018b4e862f1aec8b840b585be0c4c05a42df909613f41fe41ad97ea0fdc0d6428f851e1cd212bc2df062d08a61d183a902660cd42d087e51fea095c1148034866b0fc419a43a987463fd42da43a381620eb4315921504ba0b0a1cfcc9319d236a20c3d113030e41421c8c8ad064f06bc38c40578d3e1a8408f4001864e000402b438d871a10942108f14871b43342168f108713005422343838a5615b21b3c1410259054620181511e890ce662c8d29076a32ba184c2ab0f320ac20e5c1cb07f90c1e12484aa8607169c41c43019a02328c1da8c4c84cf00641b341df83be0eba12bc26704ae00d217dcd2b19620ed462d42ef8d261a84913922485bf05ac47887bb0416334a16dc77b23390a3e27c820b0b22335213dc48309d5091e01181ae846f3d2c7a785331dfd006e147823723c6001415d8e090c960e0c20a827b10a2195400d8247060d0a3e3748237057638248f1864b0c3619ea070c0e1083a10ac788427b846e001413441639052058c703424f849624c20dcc24b06861e0a0b7c005074505662c5880a827f018c17b867708ed0466127822a822b16140dc853c81c343142128f0e817f1c540f640b78f6a210a040d0051e2a05bc81b406180c20ce4294406180c23794294406180c209fc29486bb04ee18b436786dd016e0204147828b061102de31685290d7602dc0a0813309d200d41bd9203071902de05886dd03d61f2c05f8d590229020629486bb0d9e1b7404084e909ca02dc03680e10e520e22070c62d04fe09ec152847b088a110c1a8805505b6051c30a8390816f14a435d862d08ea01540a3810d244a044a040c27f0916089c13b80bf0ada046424080811016038412d80b7001d038613f822704ee02fc2b6811901c204b4271876281c3202c2408227041a13ac05bc2eb08ce045405b85e711e102061138080817f14a435d80bf09a60e443ac40818ada04642c38f4f203605cc0ac40618a521aec36786db00c2013404080e101e72364904408180c2013429486bb0d9e1b6c04080e1878639f2040c061009a14a435d86cf0db609dc070800f08ea02041a840e184fe14a42458061009a0a2c14786bb0d9e1b6c13b8053037a138c01a82eb08e203841c886a50bf6183c0794119907a4302079c227022a02dc17d848111e2178c2f38afe80c314a435d86cf0db609ec13b806101e60bbc27482a5067a040405440f38d761b3c36e813f05bd018613d82770d761b3c36d806105de13a408c40618d761b3c36d827f0916089c13b806106020c0c32a88510d3e0e144e640618d7609fc13d8277054a0cf40798101204a0184405840109c600d40828391017e161c7a7901b218205cc1cf42fba15a424c8538faf05f61caa1cfd01b1faa155c860439d892219721c8c35522bd084e8f1821280c30184007438d875a02c492a801303d2356468f42ed87660bb21bac6bf22f50ae61aa82b886e31bac6c940458c521684022412f825e1694799412f843e04bc41d436d85d61312165c2cb21d90dae2d082a886bb1aec3ec413f8d761424181802f04d2195409f41b38d7e25e432b8820800300040d982cd201d0d5e30c8034867345fc796411d8aca112c08e40b3828202ca05fc4d3017e371435088df07110cd6228925486672f342f18bc4817f36f415480bf204a12d200bc0171b510cbe26987f4860308340ce42ef80b609a2122c44d04890b7e15082a504f60b1619e913d1f3d0ae626e8684856b026404a82f284df107c3ab8fce80e30924090807080fb1b4403e41f3906e0fbc22882df08e500be017835304ee472a0d7c1af03e609ba075c13901d509be13781af00de005419b83fd004a183433e41f3897607ca137c1af04de0052143c0ad0fd908a615b80d083ff0ad41fe41af835e07ce2f9830a835f145c0d786c500de0b1400a41af802a16cc362806f0c3e00140ff85a7050e0e8c2f9830b0bde008428383f50d5a0ae4363832f102a1e040d78249000a08a417441af87ea169c0d782a504f2020c007813303e60b9e2288034858b187c36886ef22650946128825b0fba0eca114c22906b50ae625e80a8850f17cc28f830a84c30984044426582823faa0f3c1e7243613aa05ac0b5107e0092130c0fb0151097e34886e0848f39bc8bb423b8a2e091a119c31d040901be037823b0bde08cc1d883b9193d08ce62383bf19e901be11d85f30616005411986470b4e01bc154837115d108ce2f9830b002a0e9411d85e504be08cc28b83b118de150c63d425f8bca15141198cc6847717bc11d879717ed08ee2f9830b002a05f42298517047508ce229817c8157114c21e861f09b2312c6de825f08e202ac1e782330e7d097e30f866f0e7e1cf2129ce3f097e1bb430f845309ee11c405582e7046619fa11dc5ff0a8e08ea123c4530c3e141c1fa87791b6908ee2a18ac4843b1bb410e86470b8508a61a182ee844309fc2d8421d8c3639620ffc5e50bde3ed440f8dfb16d5058e30e8162831312540c441f3826607ca0f7c00506ad06be0028ea081d73914075419d800a20420bcc34912d5) (ReplayFast.packedGroup 6 0x18c025804d08c2017c38b86e080bf1414284807a8097012c02e8281061e09ba025c01d09a20834296850900ba018c02f401d8c5a012c00e805d00c60154161404b8a5a016c02e86c109a2012c73a8099012a08fc1104095812a1b0402d838e8133012c02d86c11a3e13a400292550355012e04a8063017213a402e837709da1b8c386863d0096019c04c8033079a0b0c94885890c723a1408587310dea08bc11886f3239e1bea04cc6d30132453c06140998d82149204ac09509fe0264055405f80be001a055c5050162018c17b91990e2a07a204cc14102be14b402d805d0d821344369849d036214ec10d8c8f1d02385c140409580ba1c9c208815f074d017e313833701721aaa02dc50b012a017c1aa8353069a1a8402e862d2472016c8a58035028e32ec402844f1ab1025604c835306aa02ac04a86bc815714141a98099069a0174031850709d20a6c31691930f960bac7168441056902661a9805d00b5017e02e835300be016e03184d10c5a02bc106805b0585017e34e8063098e1414031809900be0baa04cc50b0db6017403182270f9607741158715019203c202fd21906090176002805f0d420d4c1aa80ab00ba188407c8617013200d428581ab07de495207cc09b05cd017605586210da2017402d80550a0a141c2398475089a04fa055c4d1041a017c1a9835500c6188405582f500f102e602680f9011102ae02f86a1000a02ac7fa83188157017c1a9835503e600d202fc0b90a12141c28580fd0a0a1b4473a85ad0b4216bc002862100c61344275807d00be02ac0ac91b3057200d42ce87aa82b31344275850500c602c48b78de300f2480c38a830108e102e6284850b01fa141431086c100c6134417a815901720ae403e80ab2366378c38a884a815702ac377415981fa134410640fd8da239d400280fd0a16141427485ad0b5e1884031811500b60154140860f1879045601a8f19028d03f609984e90a0a14240e4880e80f70cdc377407380e601ea078c70f05e5037606492a080af105c07e86dd0dbe1b64899831b0e46089c08a80dd1c7e1ad425f840109d211c4170821101e2185c1c9893300ad037608a80fd0dba1b7c36c913306361c8c19180dd05c211c208ac52d0dba1b7c36c9133044e06b407b811502de0564185411581fa045404d86dd0dbe1b64899831b0e46089c0bf8205000d05fe2fc82ef02fd06b608a809b0d3e03f436e86df0db244cc18d8723044e05fc10287e1056e0b8409684010b1611d20bfc6df05b20cdc420411581fa169c0bf82e3022a14bc1c84115822a3f3c0b782a10ab6269a0bfc0fd0b4e04547e7816f053a3fbc151411584fe0e4207bc19101ee05fc04440fd8dba1b7c36c9133044e06b4269811501fa161410d810f1b6a374428c85171fde162c171831b0d0620fc21982890bb6001a219c80b0866149c18544338dba1b7c341800681fb1b7436f86d922660c6c391822701fa06b42c2821a86471b7436f86d922660c8a0d6c6dd0dbe1b6489982270b1606b2111c5e30bce0ce20d6c2230dba1b7c36c9133035a089a111c0f10445105e36e86df0db244cc1fbc519044d088e36e86df0db244cc11140fd8a461a9c07e873687e70ac418343d7a0aa3d6c0b890c8872f17bc1cf438587ee13bc16490a9215613c4816436d8dd2189c6434357906a35fa108c21103a61c8a18ac3ad00f90c361cc80050a12147403042758b5209d20f9c62d03e5021e2d58086825f219409740038ca2000a009c03300250c06316878a84d70b3c186826b0659058e6c986db1d060e648c186bb0b423fd4219849f0cb20fcc1ae838502c60f5c1ab426b9b261b6c8c186bb23b209ac2d08ff5093e19641f9836c84d70e64290826b1b261b6c741918306e2105c296850906020ce41608397060e30e459f8c5714b20df419083150f8d0e5e35d8339087a0e5c1da8b4c887b0ed465643978c660aac879839700b109ae20b8c5d06ba0ffc799883b249e19642c9812116ae34941358308882f3794196c02305f509563118e8304ba1cbc12a8417066e0b0c4c387ac861b0b3c18683390d52313c3d3430d859e1aa4186866118063b5c434430d8a321e9a167cc5310063462162ce9100c101be011806e83f30ed418341c989a6259c737832d03ae371206fc6dd05890126125859706860aac5bb82410f061e1402484590f5e0b4c16786010c06037c0e4830d090a07e491744378b1602da183c43d060e111443d8c79086e10fa222c307002a1474640443d8046320421bc51d060f10dc640844518a210f45ed83070bda31ea183c005060e2e0221ec4370046320221bc4451dae10dc21e8c7e888b31e42228c810be63142228c711036a073a222c521000a0abc49083991b261b54221c50900c110fe0d78c80887b147462885eb18f510de6f282ae8423074c1084435802a0e7a112c51f0a3a08941fcca7114c60ed45524225810a008c28f82470449098e3118262810b0fe4042443189a614f44b38e3113550c0e3238302882739bc2698967054e3712207c5c50b7a168c3a140a39b26028a201cf1107f705b477843f79f6e3ecc2788f8887e747942df43f1819a033c32f43e796922dcc1da8b5287b31a4c799437387fe0212153c055021e075c0a340d1875a02c415380d0863300ac04c8019013609a43108616803f00cc00f82688147)) (q (ReplayFast.packedGroup 6 0x236c4a0863f04821e4c124824b08b21ebc50282d1144e127c3998ddd143d002e28c801b073200a400d800b011e024c0468fd120fe076c0eb82dd00f900a600d86bb001600a4049808d0122022c1cc8fd121de074c32b90bd070e0f2412191eb21ed022e0478093073241fa00dc01b011602e44a3408b803602ec1da801b921a029c4c0400b8036002c045801b00160ed405c400b803600a4002807d00160ed4450407d8052229448688c3011e0244040824104960484124893712c1002e085801b005201f432b800b0326023c04c879f1bca0ed449c83211f5a21341cd831720ee090c8f54099811a02443b682d1076a379449c401b805201f40468091130222e44a380bd01321e7c3b6878f05a218fc06088e100360eac1ca409993f202340488de5145e0c841688fad0ed621bc92d81370c7e238203ec00b032601f44c0894701de02ea03ec00b0326023c048807d01ae022e053890c80fb002c0c983b501de02e2005c10b012201f4045800b011a3f1c73c80290132024403e808b001602347e381d3215602ac4868215109a02bc05cc3b911c902be1cd90f08157022c048807d076a029c1cc90f0814f0efc475408b80fa002c01485090172029c4fc854d13be1b4c045809983b6075c04c40a78aa6042a045c9471302023404883b10116241204cc08f011a02444c088b9128e0ec448282dd11c218fc12087930496116450482d11dda030203ec00b005202341a48657078601f405381b70a721f8c35c86bb0d6e05a44968099015602bc37280bd9302251c05dc3b1120902be7ef8f9509e2048a04cc1db03ae074c23081e680fb00a41e1865700fa176c751892c80fb00a4005807d032a183c1e18349055237d435286b901e101f6307860700520f0c0058349021601f40ed81d308be347437080c7013215ec36691108133198c060407d801602bc35c802902160f0c046807d1fc615ec7dc8515237e06540bc407d801602bc046802902160264246860f0786144c03e84c901920aa4903407d860601f449640af805202bc30783c3055203e2057c0290216183c30383c30cae0d240ed81d308be347437080c7015e198c2bd86c9139e0f3c49640af945e154c4db40998786195c7e081d308be428c2bd90e8801700a408a83c30052045400582bf0582035401980fc80170454014808f011a181c307800b1f4e424422f908d1a3a031c83d86670181002e08a80290cae023c046809900160c3c080833d060624b422f8f970b963ea2005c5fb08be002c05e80bb011e02347cb8fa91f3620bc2e587248133045430786070052023c04680991f4a423c0858d1d015e031c3329078813304543078607005204ec08580990cf202ba09dc6e902160264057ca2f015e154c6ef89b6813315ec09d80991302153c1548958827722e4154854f11510266046809101310456047809120e60454048808f20ea04ec37289f88277023c048864508be15dc8384115811e02448398645005212540c481150dd2117c838813f0cb60c4c09d413f8dd21b6c322808f0122031c09dd06b0cd2030208ac6450b12023c048845f20e2042c2bd846320bd042e4ae81f913f103f6592842e81df024404780d7873241b2045c3991f8500a6049808b011a02c4014837f23323e4c0778fe10a1202e42788fd8811700a4045849501ae03f422680a68117042c045874507f9035e05880ef0052035c4fc854313bd042e07780290162023442f810b0d721aec35b892d0e3e03f405580f9a33203e2085c02910be03f46fa8195014e1b4439d40fd81de00a4058808f011a3e9c7d4850901e103e605c808d01e23f7c2788f9481e31b9405c89f90a9a277a077c029016218b494c856e81af02340488fc90dca3f1a014c6d3098202c41d6808b045218b4284851d1fee134c1978521136a06dc01a8029017e04840a180d701de24e449285f1122503be04083b51185035e4a3808111c103064ba8a2f076a24e205cc951137a0ed448c40af8a862752055cfbf1fca17447ee40a7916645da04cc2d121f6128a040ca190c7d01f604685cb0b9a3f7c30687b080f70354122406381f6035a02fc1c104250176312877480b70fcc396404b8a0a018c2838509000e0b5c03e86ef1c1e0e42016c721011203bc0f6402b834a0202014d29b05ed007601580290229001e283804b005a0074296805b00ba1b04268807b000e029c2ea84610185001e02f801d00ba1424296802d00960a4c04c86d70daa001c16f867a8133012c360805b003a01ec0318e230182094203dc05f005a0074296850900b6017436084d100f6029c36b86d50526001c341809588b6030a03dc05f0096142c00e805b0d82018c268850509d648648df81dd04a20a4c92a81cb1a3d017e025802d003a14b402d805d0d8213440188e750472029c6479254809700b4285801d0a5a142402d805d0d8213440258e75014e00141bc84ea80971b04282822700620a5c321802300e500c61ed82ac805b007412d827f005a1b0402d815f071d00b601680630c5a016c3eb92fb056a19dc2828e2c805b007428584d11c560174025802d0062017c1568289003a142c02e86750095017e14583b68097134402591cd0da61a6436080cb1c0a0ab42ee83810275012e34c86c109a213ac8e680cb24921d54156401d8a16141c31684d1003a13ac031805d0682) (q (ReplayFast.packedGroup 6 0x2f245c482fd0c020e7c31786bf04fe120c2ec414d80720fe20a1c24b0d1e3a1a01cc4d30242050c15887810f3e00e46d58d8716da421c677403982420ac43c387030f0a1ebc22c83430a5605345b88d8b19e60aac1af821505a60f4401c817a829b0484158877f225a0ddc02383ed16c20df45b940478b2e0ac43c284590496011a0a1cc9d060e31245a48321049617f47d6413f977e2d9c6cd8d7b19c20c8410a8809191503a628e8517002a18a475b80150c3e147402180050c5a145c312864d0a862d84396824b01d20c8466b41358c3e0014316851d0a2e0054314862507ea259c27586950d3e3adc09a862f22f6111a09ac0430a86361c5b089f10e5a165c18380370611005630f8014809f01b409a401d80b2065c027806d000a0a4488d801d05d63e72060c04d1c0a03ec060413b86e60c9a081ce2b033902368b288aa80ef1aec3674043811a010c03b92c917d902e62af801880cb3a2c030404380ee01941cc86bb22ce332c0218103198d010e03b806500860d74662404380ee019402183711985010e03285b3000a010c2ba80b88207040c04840b98a4202be6c983990a3a1b54192844280ef02bc03b808d076a040c05c80188207147403240b980ca17c46f28c72815f02341da83b917b102462f5801880ef01dc04880651b261b5429089cb061a0192048c6a9008501de28c8065811a01dc0328043012200540578415198a0ee460a40af848e0192048c02300c9023e0588165075a08f40968e6b01d60af4055407196ee01c415840298f1e1e045bb82b1049200a203bc065002a0194011808f00ee357c0d78064811f019403b80230bde33149668c1480ef019404780771995023e03292cd011e008c60c408f80ca01de2fa887b003101d62f8801880df024419a4043829a146c021806f029a14641fc406f80de0dcc0a6813b0087053409f815100860196666814318e9010e0aa808f024e05342ba81fb0be60564104881b11021b1c081923b243a0bfc40a8813103a0d141a3874d0f9e1c0c032817b02ea010c03a807703fa073c0da87470e961d248f980af031602e40ad8407078e15743434159829a331462785f51995023e0028b7f000a2e3c0a88bad076a023a0aac15502a22c340a685f30bea00545838b0b043a127a0aac151161a17b458441518a32053657489b10a8e2b540a1c3b5011904fe28b80188277146c54341378bd617d41cf41258b9a10d204fc5e3072d00c66508c9d0c66326200cc1250a3204ec09f8019195600c436980190e0d00c600c803106160494290894d061900c60a1830a803304fc04f8c55013e0064092830b0d760e642908143006224541864019861604dc092824923ce0e6400c409f86160ddc092809f04920e6413585b3029a00662908d9304fe1b542b080190619053609f814c813f04fc04f814d876a348204fc30b024a0e6435d8521028600c404f830c8297364c36a830c81230484048414386ba049209fc14b027e00145d08377024a37940a1414b827e301465983b118b9050e111826a827f052c0a18339027e178c135414b800a0cfa0a1c13f024a37941b48be8827f0ddc185413b800a0fa209bc30b0db6364c092412f87320182092c125059e0bec19681ae825b0cc40ff412586e60bea08ac28704d103c6645824b1711028e2a3872c8037006c3748c4f0c46142407e902523f20532028cf6120b205c4867401b8c46006c02882930f81014637483d90d9d006e374801b0c461a0c335883a8037014404d86230dd21a0405183a10d06116c3118e83000a14b4915812d003613aa028c6230dd21a041ff92510b7a19ec29680f1028a0142051c6e90546028c152410b879e172c2e490e481fb033c2b840f997a22e6c1da8b8881e33fd41f840ef99721efc6a440e98e5a361c5b080d787460c1a068c02b071a10b421083fb1db1031e13f8d4b11be3e72018c69d0062393a060c6292421002e00580e8817b002c0b040bb80161bc205cc00b180d02be00586f68157001c29440a78d7e3f3c14185d681431004096409987fe313c397812f0d52066c29440939cc21b6c8f3403d8c4a00f2048c0d10f3a15aa046c08f1ae6023428e8d0a811f02346858247010a358a046c08f1ae61484046408f800a2ebc2fa8023002a17b42f98d711836186c6b48d631a362d6a046cccf011a35cc0028baf0122052c047824916b6008c60d408f811e17cc6b14091800a2ebc0468d73151207d43638815103a1d343c0870301222c3c7238209024e049491d888102ea206c0fe82ff078e1e548e3924b08a102460468d73000a07d436388150f022ebc0488d63011e09245bb8c7681230234382408f82a219046e1408d999e023c6b88de50119023e0478d930a32278436a830d06ba17ac6b4408f999e023660d83b118ed022e27d901c81030b2416690d680fb0f7c2f04049801607c408381551be61cc48f9924b0ea6028418f8216808f011c184403780160122014c12101a1006e1ff86290b8a37e432c86a9043e10c401b400b8016008c00d400b801601f444d807d0052151c28c89f880fb01f401480810a322572040c029076a1464183407d8a8e002c43b83b510fd00a651b897b076a2502005c00b1282002c4bd800511b600a445a808f012218fc04082410f1e0484124879f0ad500a6005897b011e024c0468091000a) (ReplayFast.packedGroup 6 0x85432183ff0619052e0ff81fb00421474290809100ea0ffc0a58c2683ff003c048807507fe0d3c6ca41fb801e07ea0feca510106294a0fdc51903f30ffc0fac1af0106007a0c4c189021e153409241f180d200fa02ec62f063a017200cc407003107b620d801883d3108400c41e7884600620eec4290031076e216801883af109400c41cf884e00620e0c41d003106c621580188357128400c419d881600620b1c52b2365010e2a0804282bf114c0214137889e010a07bc6d3008503b600d8162817b03b405e409980360262074c00f01ed01ee30f807a81cf0a5c1ed40bd88fe02f2046c4692309020600780e9003101160d88045010200142a28043011a04dc31280e7040a0cdc1d74137805e066a08ec6ed097e12da040ced7003d011e0e780471f8a0b1c7e6404781020b2a022c00f003206bc02285e7003d011602381af011a313c0ce83ff02a203440af8545008601144b381ab010a04842cc800506120ba2023c047008615140d84047801e0064046811d008e070409b80d08383094c0e04047808e064a0e0c62d03ad011e023808d023a18b40e081d78dda12fc70641c1801e006409b81c0808f003c002808d09a6146c02381c8835718bc1b58388833b003c00c8ed7026d02360d5808d076a0672070c0e10031074e0cc84ea802b179c00a41cfa1ae3eec16490d8832b092c7088d1707c61e142678459013a08cc16a40a5832a0292046c10f0a8e0232038c255075a1674042801f00e2012c0c941b7836e010a025c085039e0c1c00780190162012c2a180430da6134c7fb832f136a0bac0db83e50bce06ba0e7c18b013f0ed404f418b801e012c1da834300de043c124878302ab150c1f1804309a63b02038c04b0b2e04f40ad816502d2008c3598553031600a441586b1035e01c4058804b0efe247c2a184cb008626d43698ff7065e165431840e98be21aa400f408582aa02141da80e8803f007c1e0401d803e0072018c01f006103c600f80f08397007c8dd41c9803e0fe20e0c01f0f9906d600f83e68363007c3b341af803e0e7a00bc01f002d06b600f8e008357007c3af419d803e3a1a0cdc01f0fa5065e00f87fc832b007c3bb4193803e22b20c5c01f2301062600f8eac8307007c46e417f803e28a20bec01f12f905e600f8a3882e3007c519416f803e319a0b4c01f1891059600f8cd682c3007c679415f803e2cb20adc01f1735056600f8b8882ab007c6774153803e2fe20a8c01f16e1053600f8b528287007c5b9413f803e362a09ec01f19ed04ee00f8db0826b007c6504125803e3542087c01f1b1d03e600f8c3681d3007c64c40d3803e2d22068c01f193902ce00f8be4815b007c4a140ab803e24f204fc01f17a1023600f8b30810b007c6d740838bce006203fc53d008501ce664804280d3134c021405d8dda017202fc9670085015613d86a4808f0064316841308a636d42a084e9015616042c28c4508e20134068403f8a76010a01cc21b0085009e100829f09c60672011c027197a008c61d8cc11bca0efc5f54027804e32dc017c00f00e9009e01180270a3232d2013c6a90499008e65f801f804604ea00ac019001f147400f8085001e145c00f81af004e005403f40278a2e1aa4112800f0a0e005402180270a860dba013c1af011a204c3e785431a6e30742e78d7c803b36c400e8ca0803f003c456401d97a2367c5b980471b5d005611d800f05ad004e4ed8272801f008c28b8005001e0fd428f8413008614742a18cd703f2363a007c51f001e145c28e8ba9000a003c28b848b0a3a0fe400a850700d201cc11380130d261afc41880f9003a066c013401d8a0e0fd44b384d3003a043c197401d87ea48e400288e90766020c02a816500b2111c84a83d70b6e0f02009c005001e145c28383f5002a48e436982270a3a01cc26989671b82112c034848b0026493c00e801f005e09fc3ab84b3088e034c176828d218500be9318059088e434409290a2803f0014369806900aa18dc72a85f6803b0fd492780050a0e005491c86d30a2e01a426989670976059419b80550cfa18dc2fb85d3071d004e002800f0a2e141c1fa851d00e6259c00981651d9a0a9c812821a8027147400280e8801f141c1fa8517001e0594009896703ae0cba009c51d07ea141c00a92390a2e003c25d918504c600140be856d027a10e4009805f21e2440c1b285b721b60a5400f91fc802704f4021843b0532392c9c6911b073e150c6c38e291b1d003e28e851707f20fd400a9239000a141c20c86ef001e1b4c4b384d3016648f40908133002608d401a813f0b2a00e4199400f8a2e147437783f907ea005491c8507008615b409e809f015a0074275800f09961a5434d869f04ee0f54017808700b100be2ec8447204643542a1816d1a7a0cac6c7401d8a2e147437785070ada04f400a8043013e00fc05683f5247204cc0f180350dc2097c017871d045a193414c801d033e3aba01fc0150a3a446c3e58059088e078c01f409f8a3a010c00a83f502a611cc4e684ad10ce446c4188eb7013e1932074cbb7004f147428b83f512ce04842698027030614740a180e90f3e128c74340e98a3a1e041b0859b08910056002851d0db618a4316861f0c4a145c00a8135024203a428f83f90a0e2d1c09f8419029a2ccc39683c505d22e6c2cb8547042a128c55d879f0fee)))) (q (q (ReplayFast.packedGroup 6 0x5c01487d109e603dc91e86ef011e01c200bc04500c6006405a806b0326003c1d6921906b2007c003806f076a012c0878031002d01be0078007004605940ce8543035e03dc001923d00e21bba035c04500320eb4003806b02f202340378517002e064c05889b50f9607ac17580c680df011400c806b016a04f40038063076203e40a0813302f2003c0378017010e1afc01a827f03e601f2046c007008a01ac0928179027a018c05a8343003e132c046812106ce0ac43c4834b076206bc04380f8811b011400c869b075a138c3168de30b1e4612035c06b016a011400c83ad00c6001c00780290c5a0ed43e8882b02fa008c1df86b3033a054c37381af0c5e021c05d84cd09ea0524053869b01420232053c0450032021c4da810500f200d41bd81d109d2055c13a84bf014d0416022800702660d54063811e817718b41d680f700d248f423489b50b0601cc1bd406b816a0114003854b001e02ec1da89b502fa008c1df8559033a054c03981af03a201aa05dc00700d215641da8022816b064c05a800702de06bc007819c816b1afc02280ad02d200641d6806306b2007c003862d016202ec0258087058609fc12d807d04a20bac27480c703d501f605884d507de16a41f0807d099e02d205dc01f008a003c00c81c30da202ec052819681770c1c018c543000500660038151026a05bc007819d035e02cc297804502a2018c00f81b5049604d4059800702de003c0ce81af015a26d43458019105a00c403540b382d20ee4059406b81ee1afc20686a507de04dc159403182d2001c0b78563077218bc1ba80b28033007c02281b500c6092c345882d02a226d409a800f000e05bc08d851b039215d40ce81af003202b40e1806b0d321a8434985a703a20154042810507c61e0c7088345025202ec2a485630c5e081c018411b808a05440b48135001e001c0b7819d035e02b418383b90166150c07b80691d8226d42ca83ef023600d42418529036e1d920a8c00f02a2018c1a1801f036a092c0ac8155010a07043c14159803e01d409d4155800e05440c2801682a30ed40da800f00c6007c1258007004606740d781c102970d0c3c18075010a06140b04147801e04740fa4063800a018a09fc1550371000e00180ea8237001c034840d012e03f401c41138706443a075c0070ae203960af81f081b7057c23840d58a86017a068c0db00a9027e0f386ff202d019e11b81e7221641f42999106804f075c0f48f4c804307b40ee8f48800f1424003819280173d942998f68800f1424005800702820112003c00b000e10148a5400b800e464c00581330089002e2858007000a1aa40a34007800a1424282801f004e04840228133028200840428007001e142c0e484d100c606d403a824b1a2e3844345878703621fe4381817702f6019c0058307042a05a2005c24b0b2e0c241d18771090a002a010c00704e20084280406382b2027c0ad40278a120114072850901a2134427583e30a0e14140038027003e1cb4183824b01a9009e28480d1003e039426884eb07c6141c282850b03921b0400389b50f9603ac8b7824b05d61a2c2a187a101ee1a942c985b90fde1e245bb81691f5a0c7403181f507a609fc016802681d71b040c182eb0a8603dc0fa8219036e0ae206ac3430f0603540fa40e58a12001c0da40d181a2007c283807481a31414268817f027e034415c8507008a150c4da807901ee16540fa40d18a0a04fc2a181a7000e05440bf801f09a2001417481ad0d1601143c881b7136a1f2c06885010a6a021206ac1b3010902be07585288087026c021408b811601fa04ac095202a405c0eb81e91daa406407d8362812b070480b4047808e43340eb8f14808f07a40ed8f108067076c0f48402805f41340b690be802b0ffc0178519007e148400a8409015d0056017803f0802058c29080150d6e06ec28c802100660354065849110721a642418467096208ac20f8de3067a011a019c02f007e10040b180150d6e06ec28c802100661a642d5848301ca119c0a58843099211dc0648de30576011e0728103008e2332019c02f007e10040b180150d6e00842ee803302960252023c50f03ae011a04ac52107de025435280350236044c28e843708ce0792019c033239a08fa0b1c015005e1adc01083ea807f003c0178519007e123c74f403f805e146401f8521044d00fe01f81630a4200ba0b1c02f0a3207e40fd403f805e142401f802f037600e422d8162837714840de41638376058c0eb90cb0a6641920b1cefb0a663c4a01fc163007d06ee78b81d7219d00fe01785190376116c01f41fb890201d4147403fa3f200fa0fcc02f002a00840a5c4651d8e1cf2017c3ff003e00bc0cd8063808a0054031827d00421cf2031c02108fa00542ed84910c9e19cc33792870a62018c01386bf0325006e0d38042802b005400781f8802b052c25d814b003600540fd87b883ff0ee466841fb81060ddc257414b801e0ffc0a581fb002a052c1ff800f077223120fdcce70106337a00ac14b040207ec1ff8c29002a07fa0fdc1fb0042148428480050a3a364c1cc86d507fe0182100cde5003616ec0ff84bb010507fe0a581fb03fe307c6168c2f0dd214240778553093614845298bf3117a1f7c3f3912d0f461c047d6846504b107fe0a581fb004214840de851d1bca360454d8ce7086e) (q (ReplayFast.packedGroup 6 0x1240e7802c8093003c0f4402da09643fc85d84e9004b05b480b401f801e3c34274801f1111004e0078013009200b40128083185500b6007806d001a00b4009406d801e004c046806d01063512024c00f002602040418a98805b02444624025833a053c82540138026003447340138026001c011401380260204539401397f600340a78ceb001e0674825400d801e016c02486dd00fa0034040802d0162029403a9185004a13a400980bf07f901d602d8049001a01f401680b10102027436e86d501ba02dc0458de31cca124441284e503dd00b6040805b00921b7436d809d000a01d406e80b7007e02941328269054a19ac016826080eb020402d80490dba1b5436d809d174e02a40448075067a19c418885da8153016c02486db174e020436e809d019202a4274802d01be01d602d80490db6001415182a504f2045201fc10106790036006809d00fa02b400c81f7010202d403a8481007d02d604081f7051e00fe85d803f0167070485c40ad83560204113828f03d242ea045c09d00b6012436d8e2d016e378c241808a801b01f4007800d015a02cc03a81fe8167003c03e8075183902b603e809d015902be00683570c6a1f0a056ccd507723082055d0ff06c63d22053c54d0ab20032052c05b1ba9017602e8f5703ae445a001c1bb000501de03b800281470c0c00140938126000a050c36d000502761d48002813303b4001408f9cc2000a046d1670005022e41c8002810f246c001407b8d96000a036c6b90005016e35b800280a71ba400140498d9e000a020c6cd000500c66a2854f1a6d00be0018399074223e440b808a8033000c28e80030a42006200ec04d10450066001806d000e1464017800300b6442428c800700da406400c8027003a013402983630e4215547e980d9204a42fc87c8041039a443c01c84870062237c0ce80492099016e001851900da1adc1d4805b0d9e0ffc8848027009a1c8407981fb217d016e0018519000e01b4017c05f003b006400e8112803300647a6800f00510066001851d0032016c017901900db13a488081c12211016e0018509000605ac46f805b003242fc74785190a3a099c0268167061a07946f2835d051e024412b405b800e01b200cc0030a3205ac46c4011801a08542a180690032151c0b58dcf0c520ffc20786a905ca3ccc088810d044e2b3c349838b01c100360018cd9001a1ba46c98c2507620c1a006c0051b1a003403a8d7c801b00343968d8d13f60ffc0a2801104522d8c32c85c11b12092406b401199b227ec19080f516c5003658c8cd90102089c001807b000e21cc04387ff024e151c69f8d831b1a27ec02d87870f021c0c3cf817b02ea128c008814f16c63094006812e80b7049c02d408790e601ec0038087033a151c69f4087810e02445514087800642ec0488d4f1b1a0e6417c8c34810b0fdc00140818a42000a03ec519000501ee0018519014501e61cc800280e33794001406f838a07043b4400b80de07a4005406f9ec23d742998f0080d71b5c1568e8f009a06f407d835080c7001c0c084b880bb06c40e08f5e8097076c0e781e91ea5002e0058f04808b01140ed81cf1eb101167b481b12239010e8a080b8807701e40e8823f0bb900de0138f490053009c01440359b4e339c1da8c9080632a3454e855301dd007600e918b152500762ac801c8053076c884401f838206c47a4401d8a9e29f200dc19d0ab2014200cc0970085005e003809880070114354804500c6003c00d8003003200740038016803b0394075849700f5005e00b83830312442c0e180070a5205ac09c9021034606840c78f61219e416401d80e3020e11e200cc0030036003c00383ad01620c5400e86ee8007000c00d801906b2003c042801f00e200c200fc01f0b2e0d6400b8007076a05bc06980f1060e072c2a180691d820f8c3c185b90fd21a1a001c01b0032003c00f8007026a043c0018085031604fc0a140038036000a00ec12d1cd602ba001c10f001e150c00181f48037003c0148035009607d400e811d003500760a1817106b2007c0428037032a0072025c035076a006201ac51b001e005c02586250dda12fc01a8ba708da133c13087130dc20f540f18489028e0f74275404b801e065c00f4035803e00a4069800702de04d4359835901e2189401a809d08c2012c24484e30a961a2c3b7882d05aa0174373404b8dda030c1ea4035897e1bb431283ef015a007c014813506b2034c07880b308020bac003816f003202ac00b80350dc2012c0ea82030aea138c2c2868b00721e8441685590796158c88f83bd0179012e25f862508e2001c24484e90a6e079201ac6910e26039c7284029802e007c0588029009600d400781968097003c058801f099e065a014c0b100320ed401484cf003500a60588017005200d608487130e421752014c019076a006e040813a8033070c00b8007004604f40b48019003600a43e884f301ee0294018c0810335006e0b48343027a001c011817d001e005c00f814d04960d6c3bf925b0f9e0efc279815301ee01a44da803107c613ac09981f50b2a083c01a8085026e006c29a403182d20d0c0a6824b06b61e143cd824f029606ba00cc169068604f40038023001e005c00f81650aa600640a6824b06b61e143bf85430f361f3c0348689210a3b0200cc193000e05a409e802306b2) (ReplayFast.packedGroup 5 0x4ac00d87bd003201a4068401b801a068402680108033003403c80050f7a11bc0ae83ba800300340d087b50ae246fc00b865b00f2003c21b804102ce3b5c02d84e90e4227b4271840122de48f4235812302061f8c01d913d00e6029c0048543022e00040cf8b5e802f003400781a10082028c21b878d0c3e078406d8543001a01e4157401380f20032008c04b00b9003603e800d113a001c040800f001a01c40098017003200442d9800d000a00940308027012e026c1338066802f003436a8076802700442d9800d000a126c035801308ca38b40304013801a126c03580110b66001409580608023006c00b80110042003c00981ab003210dc06e839d07fe013c8fc818700461aa4439863504ad008e85d90c109e240c2009c00f0042004400d80170052008c67a8da7042a06741ff90bb0026089c7f7857e8047003c008801b002e008c0ce8034804700440108553001e006c00b80228053003c01080110036005c54d8aa3033a154c011c3ff22160e0c812805f0332010a010c01b005a003c00d801700b202bc88681d703d207047a8801900064412008c01b002e03bc0088d3b001e0242008c02300422a0c0068377001e0042010c0ef0046005c0078021042a00a41da8c64805b02640064029835618d400c843701ba0e748614021801e03bc00b80911501006e007801b14fe218454c8a8b0aa6003400280250589006e010800d000a006c6a28a0b033a019200dc021001a001401280270036018474880a70061006e06280cd019e099c4d68e770456006a013c00d000a03dc01c809700c100960068005070603f407b80608043336c6ca83b51909003600380810019007e0ed800a801b059c0064013817202dc070400d801e0034009808f0db639b2009c081001a004c12e801700fa0094016802101ba007a010c0270032008401480aa805b0094006801304ba005c064857d007e00da012c01301820032009c00d012600940168e830b8a071c04080130ab500b6314800c804b0ca4006401f807e15f2009c28501920d8a006c081003e004c0d48081003e003c009800d03fa020c1dc8a6a803f003c009800d00fa007c012802d09d2064405c402d8032001c00780810f6a0bc48df809f005a04640248721039e4812024cea50dca3d42016c00f0102014c04682db0d2a0cec27583e306c6009c0554025810201f43da800705e246fc002800f016e03fc3128053011a148c12f869500fe015c0ef80e91d4a153c157401f8102003c00f802d0cd606f401280b30102003c00f802d0cd600940de804903824122024c081003e00b4335800f02da0252012d04b004a42ea016c00f0032))) (q (ReplayFast.packedGroup 4 0x160038081004e001427184e509ae01a4091854d008a013400b81bf00de0e9200bc081000a138c272801c800b001c04080270246002400b80470022082c27483a500160094011854d03ca1184002400b805a002c01540178102005c00480070246007c6ea80270032063400d804d04ce00842ed85dd094a00a434c85a700aa074c6f58273074a02841058385119900a6010826706c60324065803d1049005e0408027000e005c2758029008e04c4004802f1ebe05cc80f402f8af6002c0b98f60805b011c01981a48053001c040801f004e00640c6801b00520d8a00bc0070102007c0138019113e13a400b801b03a600a601080c901960b6c4128123095e04c4004810b1d4637f40a781ab0aa630d2013c07d055d0036031800c804b00bc006402391f20032010c2910019007e03d800c80370a6400640198082003200bc4390021000600681a100020212005c1e903b63b62000c07d000e0002002c00b003e075c88f4001801a003c0d080170f6a46fc020805b000218942b880191e62148c01c800500360f5422f80c2800b003403c800508ea11cc1dd87cb02ba08b438981c10e19006600681a10f6a00042b880790c4a010400b800500b627b448b84e308d6021c0ea842f002a11c2000c00d001e068421b80170f6a46fc02d865b0002) (q (ReplayFast.packedGroup 2 0x1e002801501020024070802704160e9400580070246009c00280110a9a0204006800900a2075c0e08f588023006407b803903e2017c0ec845c8017001c013857523f2001604080270aea001c0028383204a01a4005836303a5002e0038005004e15d41c18081102e409400884e9001201a427583630015) (ReplayFast.packedGroup 1 0x980270aea000c000871901021aa41134001800600040078083095d000e0078027000a001c001826d01a9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38608 : (runProg 6 (evenMask 217) (s38608,get4 s38608 0) p38608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h79 h84 h93 h96 h99 h102 h106 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s38608 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R Z7075 u99 99),(R u1 Z4 1)⟩,⟨(R u31 (R u7 Z725 7) 31),Z4684,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5451,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6168,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u84 Z179 84),Z4074,(R Z7359 u28 28),(R u84 Z179 84)⟩,⟨Z958,Z4873,Z958,Z958⟩,⟨(R u7 Z1990 7),(R Z5570 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2929 u116 116),(R Z6508 u99 99),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4364,(R Z7743 u28 28),(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),Z5000,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2234,(R Z5679 u127 127),Z2234,Z2234⟩,⟨Z3328,(R Z6772 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z575,(R (R Z4467 u96 96) u127 127),Z575,Z575⟩,⟨Z1375,(R Z5333 u93 93),Z1375,Z1375⟩,⟨(R u108 Z2485 108),Z5844,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3564,Z6895,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3866,(R Z7155 u99 99),(R u65 Z24 65)⟩,⟨Z799,Z4716,Z799,Z799⟩,⟨(R u52 Z1824 52),Z5491,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u126 Z2807 126),Z6248,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z268,(R Z4199 u93 93),Z7420,Z268⟩,⟨(R (R u84 Z1020 84) u116 116),Z4901,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2047,(R (R Z5586 u93 93) u127 127),Z2047,Z2047⟩,⟨(R u121 Z2962 121),(R Z6644 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,(R Z4396 u93 93),(R Z7826 u99 99),Z440⟩,⟨Z1197,Z5045,Z1197,Z1197⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5701 u127 127),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3386,Z6798,Z3386,Z3386⟩⟩,⟨⟨(R u108 Z591 108),Z4590,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u84 Z1440 84),(R Z5362 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2538 121),Z5864,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3616,(R Z6925 u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3976,(R Z7220 u99 99),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),Z4748,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1893 u38 38),(R (R Z5515 u93 93) u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2849,Z6328,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z316 7),(R Z4262 u96 96),(R Z7450 u28 28),(R u7 Z316 7)⟩,⟨(R Z1074 u93 93),(R Z4953 u96 96),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z2071 102),(R (R Z5624 u96 96) u127 127),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z3060 121),(R Z6721 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4415 u93 93),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 Z1239 57),(R Z5227 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2346 u110 110),Z5802,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3439,Z6831,Z3439,Z3439⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4622,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u31 Z1568 31),(R Z5407 u127 127),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5984,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3668,Z6970,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z87,Z4028,(R Z7297 u28 28),Z87⟩,⟨(R u84 Z905 84),(R Z4821 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1957 102),(R Z5553 u93 93),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2878,Z6420,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z338 7),(R Z4311 u127 127),(R Z7594 u28 28),(R u7 Z338 7)⟩,⟨Z1110,(R Z4977 u93 93),Z1110,Z1110⟩,⟨(R u121 Z2128 121),(R Z5641 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6748,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4447 u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5296,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2425,Z5826,Z2425,Z2425⟩,⟨Z3505,(R Z6866 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z692,(R Z4648 u127 127),Z692,Z692⟩,⟨(R Z1706 u99 99),(R Z5427 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2665 u99 99),Z6060,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3760,Z7024,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3833,Z7083,(R u1 Z12 1)⟩,⟨Z770,(R Z4691 u127 127),Z770,Z770⟩,⟨Z1770,Z5474,Z1770,Z1770⟩,⟨Z2757,Z6184,Z2757,Z2757⟩⟩,⟨⟨Z189,Z4096,(R Z7382 u99 99),Z189⟩,⟨(R u84 Z998 84),(R Z4882 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1996 7),(R Z5574 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6532,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4369 u93 93) u96 96),(R (R Z7749 u28 28) u99 99),(R u1 Z392 1)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5031,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5685,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3352,Z6780,Z3352,Z3352⟩⟩,⟨⟨(R u108 Z579 108),Z4484,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1390 u95 95),(R Z5338 u93 93),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u108 Z2497 108),(R Z5849 u127 127),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3570,Z6902,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,Z7188,(R u65 Z28 65)⟩,⟨(R (R Z808 u79 79) u96 96),Z4724,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1831,Z5496,Z1831,Z1831⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6268 u99 99),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u102 Z288 102),Z4223,(R Z7427 u99 99),(R u102 Z288 102)⟩,⟨Z1025,Z4931,Z1025,Z1025⟩,⟨(R Z2054 u38 38),(R Z5592 u96 96),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z3019 57),Z6672,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z454,(R Z4401 u93 93),Z454,Z454⟩,⟨(R Z1205 u20 20),(R Z5050 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2293 108),(R Z5706 u127 127),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3413,Z6806,Z3413,Z3413⟩⟩,⟨⟨Z609,Z4596,Z609,Z609⟩,⟨(R u126 Z1544 126),Z5391,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2547 121),(R Z5868 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,Z6931,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R Z7249 u28 28),(R u1 Z44 1)⟩,⟨Z864,Z4796,Z864,Z864⟩,⟨(R u102 Z1898 102),(R (R Z5519 u93 93) u96 96),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2854,Z6352,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z321 71),Z4278,Z7467,(R u71 Z321 71)⟩,⟨Z1079,Z4960,Z1079,Z1079⟩,⟨Z2081,(R Z5628 u96 96),Z2081,Z2081⟩,⟨(R u108 Z3103 108),Z6726,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨Z493,(R (R Z4420 u93 93) u127 127),Z493,Z493⟩,⟨(R u57 Z1248 57),(R Z5233 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z5810 u127 127),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3446,(R (R Z6841 u28 28) u99 99),Z3446,Z3446⟩⟩,⟨⟨Z657,Z4627,Z657,Z657⟩,⟨(R u31 Z1614 31),Z5413,(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u52 Z2619 52),(R Z6004 u99 99),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3691,Z6981,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4042,(R Z7325 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R Z4832 u96 96),Z915,Z915⟩,⟨(R u102 Z1966 102),(R (R Z5558 u93 93) u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u52 Z2897 52),Z6440,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4318 u96 96),Z7626,(R u7 Z342 7)⟩,⟨Z1118,(R Z4983 u96 96),Z1118,Z1118⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5645 u96 96),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u126 Z3301 126),Z6752,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4452 u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1328,(R Z5302 u127 127),Z1328,Z1328⟩,⟨Z2438,(R Z5831 u127 127),Z2438,Z2438⟩,⟨Z3524,Z6875,Z3524,Z3524⟩⟩,⟨⟨(R Z702 u110 110),Z4652,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u102 Z1739 102),(R Z5431 u96 96),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u52 Z2671 52),Z6092,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3776,(R Z7043 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z7108 u28 28),(R u1 Z16 1)⟩,⟨Z775,Z4700,Z775,Z775⟩,⟨Z1788,(R Z5480 u127 127),Z1788,Z1788⟩,⟨Z2766,(R Z6208 u99 99),Z2766,Z2766⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4110,Z7396,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1004 84),Z4887,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2013 71),(R Z5578 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2954 121),(R Z6560 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4374 u93 93),(R Z7762 u28 28),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),Z5036,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 Z2275 108),(R Z5692 u127 127),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3372,(R Z6786 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z583,Z4492,Z583,Z583⟩,⟨(R u84 Z1422 84),(R Z5345 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2504 u110 110),Z5854,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3593,(R Z6910 u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R Z7192 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R Z4728 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1855 108),Z5503,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2826,Z6292,Z2826,Z2826⟩⟩,⟨⟨(R u102 Z293 102),Z4244,Z7438,(R u102 Z293 102)⟩,⟨Z1047,Z4944,Z1047,Z1047⟩,⟨(R u102 Z2059 102),(R Z5596 u96 96),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z3029 57),Z6713,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z472,(R Z4405 u93 93),Z472,Z472⟩,⟨Z1212,(R Z5056 u127 127),Z1212,Z1212⟩,⟨(R u46 Z2304 46),Z5793,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3424,Z6813,Z3424,Z3424⟩⟩,⟨⟨Z621,Z4603,Z621,Z621⟩,⟨(R u31 Z1554 31),Z5397,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2556,(R Z5872 u127 127),Z2556,Z2556⟩,⟨Z3647,Z6938,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4002,(R Z7256 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z891 84),Z4807,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1903 102),(R Z5525 u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2863,(R Z6376 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z328 71),Z4292,(R Z7473 u99 99),(R u71 Z328 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4966 u93 93) u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5632 u96 96),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6732,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z512,(R Z4435 u96 96),Z512,Z512⟩,⟨(R u121 Z1271 121),(R Z5243 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2406,(R Z5816 u127 127),Z2406,Z2406⟩,⟨Z3470,(R Z6847 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z679,Z4632,Z679,Z679⟩,⟨(R u1 Z1666 1),(R Z5417 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z6028,Z2632,Z2632⟩,⟨Z3718,(R Z6995 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4060,Z7338,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z941 u20 20),(R Z4836 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5562 u93 93),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2913,Z6464,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z362 71),Z4334,(R Z7649 u28 28),(R u71 Z362 71)⟩,⟨Z1125,(R Z4987 u96 96),Z1125,Z1125⟩,⟨Z2207,(R (R Z5649 u96 96) u127 127),Z2207,Z2207⟩,⟨Z3317,(R Z6757 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z551,(R Z4457 u96 96),Z551,Z551⟩,⟨(R Z1338 u122 122),Z5310,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5836 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3531,Z6886,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),Z4665,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1744 102),(R Z5437 u96 96),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2678 52),Z6116,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3799,Z7056,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7132 u28 28),(R u65 Z20 65)⟩,⟨Z780,(R Z4707 u127 127),Z780,Z780⟩,⟨Z1818,Z5485,Z1818,Z1818⟩,⟨Z2771,Z6232,Z2771,Z2771⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4117 u127 127),(R Z7413 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1013 84),(R Z4893 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2024 u99 99),(R Z5582 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2958 121),Z6620,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4387 u93 93),(R Z7800 u99 99),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R Z5041 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5697 u127 127),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3380,Z6792,Z3380,Z3380⟩⟩,⟨⟨(R u108 Z587 108),Z4506,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u84 Z1429 84),(R Z5349 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2518 57),(R Z5859 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3611,Z6920,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3947,Z7199,(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z4732 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R Z5509 u93 93) u96 96),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2837,Z6308,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z306 7),(R Z4251 u127 127),(R Z7445 u28 28),(R u7 Z306 7)⟩,⟨Z1062,Z4949,Z1062,Z1062⟩,⟨(R u102 Z2067 102),(R Z5620 u96 96),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z3047 121),Z6717,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u106 Z479 106),(R Z4411 u93 93),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1224,Z5213,Z1224,Z1224⟩,⟨Z2339,Z5797,Z2339,Z2339⟩,⟨Z3430,Z6821,Z3430,Z3430⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4614,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u31 Z1560 31),(R Z5402 u127 127),(R u31 Z1560 31),(R u31 Z1560 31)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5968,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3661,Z6945,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4020,(R Z7275 u99 99),(R u65 Z68 65)⟩,⟨(R u84 Z901 84),(R Z4814 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1923,(R Z5529 u93 93),Z1923,Z1923⟩,⟨Z2874,Z6400,Z2874,Z2874⟩⟩,⟨⟨Z334,Z4306,(R Z7515 u99 99),Z334⟩,⟨Z1104,(R Z4973 u93 93),Z1104,Z1104⟩,⟨(R u121 Z2121 121),(R (R Z5637 u96 96) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3199 126),(R Z6741 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z518,(R Z4439 u96 96),Z518,Z518⟩,⟨Z1288,Z5283,Z1288,Z1288⟩,⟨Z2413,Z5821,Z2413,Z2413⟩,⟨Z3498,Z6860,Z3498,Z3498⟩⟩,⟨⟨Z684,Z4642,Z684,Z684⟩,⟨(R u65 Z1694 65),(R Z5423 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),Z6044,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3754,(R Z7016 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4068 u93 93),Z7348,(R Z162 u20 20)⟩,⟨(R u84 Z947 84),Z4846,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1981 7),(R Z5566 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2925 u116 116),Z6484,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4352,(R Z7692 u28 28),(R u71 Z366 71)⟩,⟨Z1129,Z4994,Z1129,Z1129⟩,⟨(R Z2214 u44 44),Z5672,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3322,Z6763,Z3322,Z3322⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4462 u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1355,Z5324,Z1355,Z1355⟩,⟨(R u46 Z2458 46),Z5840,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3548,Z6890,Z3548,Z3548⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z4671 u127 127),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R u106 Z1752 106),(R Z5441 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z6144 u99 99),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3805,Z7069,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,Z7076,(R u1 Z5 1)⟩,⟨Z758,Z4686,Z758,Z758⟩,⟨(R u102 Z1757 102),Z5452,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6172,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u84 Z183 84),Z4076,(R Z7370 u99 99),(R u84 Z183 84)⟩,⟨Z961,(R Z4875 u127 127),Z961,Z961⟩,⟨(R u7 Z1992 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2930 u116 116),Z6512,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z386,(R Z4366 u127 127),(R Z7745 u28 28),Z386⟩,⟨(R u7 Z1141 7),(R Z5001 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2241 u99 99),Z5680,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3337,Z6773,Z3337,Z3337⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4468 u96 96) u127 127),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1376,(R Z5334 u93 93),Z1376,Z1376⟩,⟨(R u108 Z2486 108),(R Z5846 u127 127),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3566,Z6896,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,Z7171,(R u65 Z25 65)⟩,⟨(R (R Z805 u79 79) u96 96),(R Z4719 u127 127),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1825,Z5492,Z1825,Z1825⟩,⟨(R u126 Z2809 126),Z6252,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4200 u93 93),Z7422,(R Z269 u38 38)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4902 u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2048,(R Z5589 u96 96),Z2048,Z2048⟩,⟨(R u121 Z2963 121),(R Z6652 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z443,(R Z4397 u93 93),(R Z7831 u99 99),Z443⟩,⟨Z1198,(R Z5046 u127 127),Z1198,Z1198⟩,⟨(R u108 Z2285 108),Z5702,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3388,(R Z6799 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u108 Z592 108),Z4592,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1443 u96 96),Z5384,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u121 Z2541 121),(R Z5865 u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,Z6926,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3982,Z7222,(R u1 Z41 1)⟩,⟨(R u65 Z854 65),Z4749,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u38 38),(R (R Z5516 u93 93) u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2850,Z6332,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z317 7),(R Z4263 u96 96),(R Z7452 u28 28),(R u7 Z317 7)⟩,⟨(R Z1075 u93 93),Z4954,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z2072 102),(R Z5625 u96 96),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z3069 u127 127),Z6723,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4416 u93 93),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1242 57),(R Z5229 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5805,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3441,(R Z6832 u99 99),Z3441,Z3441⟩⟩,⟨⟨Z652,Z4624,Z652,Z652⟩,⟨(R u31 Z1569 31),Z5409,(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨(R Z2611 u122 122),Z5988,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3670,(R Z6972 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z88,Z4030,Z7299,Z88⟩,⟨(R u84 Z906 84),(R Z4824 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1960 102),(R Z5554 u93 93),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u52 Z2884 52),(R Z6424 u99 99),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4312 u127 127),(R Z7605 u99 99),(R u7 Z339 7)⟩,⟨Z1113,(R (R Z4978 u93 93) u127 127),Z1113,Z1113⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5642 u96 96) u127 127),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u31 Z3230 31),Z6749,(R u31 Z3230 31),(R u31 Z3230 31)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4448 u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1320,(R Z5297 u127 127),Z1320,Z1320⟩,⟨Z2427,(R Z5827 u127 127),Z2427,Z2427⟩,⟨Z3506,(R Z6868 u99 99),Z3506,Z3506⟩⟩,⟨⟨Z695,Z4649,Z695,Z695⟩,⟨Z1712,(R Z5428 u93 93),Z1712,Z1712⟩,⟨(R u52 Z2667 52),(R Z6076 u99 99),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3762,Z7030,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,Z7084,(R u1 Z13 1)⟩,⟨Z771,(R Z4692 u127 127),Z771,Z771⟩,⟨Z1773,Z5475,Z1773,Z1773⟩,⟨Z2758,Z6188,Z2758,Z2758⟩⟩,⟨⟨Z194,Z4100,Z7387,Z194⟩,⟨(R u84 Z999 84),Z4883,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1997 7),(R Z5575 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4370 u93 93) u96 96),(R (R Z7751 u28 28) u99 99),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),Z5033,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5686 u127 127),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3353,Z6782,Z3353,Z3353⟩⟩,⟨⟨Z580,Z4486,Z580,Z580⟩,⟨Z1391,(R (R Z5339 u93 93) u127 127),Z1391,Z1391⟩,⟨(R u108 Z2498 108),Z5850,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3572,Z6903,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,Z7189,(R u65 Z29 65)⟩,⟨(R (R Z809 u79 79) u96 96),(R Z4725 u127 127),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u52 Z1834 52),(R Z5498 u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 Z2816 126),Z6272,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u102 Z289 102),Z4232,Z7431,(R u102 Z289 102)⟩,⟨Z1032,Z4935,Z1032,Z1032⟩,⟨Z2055,(R Z5593 u96 96),Z2055,Z2055⟩,⟨(R u57 Z3020 57),Z6680,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4402 u93 93),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1206,(R Z5053 u127 127),Z1206,Z1206⟩,⟨Z2295,(R Z5707 u127 127),Z2295,Z2295⟩,⟨Z3415,(R Z6808 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z615,Z4598,Z615,Z615⟩,⟨(R u126 Z1545 126),Z5394,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2548 121),Z5869,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,Z6933,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3994 u93 93),(R (R Z7250 u28 28) u99 99),(R u1 Z45 1)⟩,⟨Z882,(R Z4799 u93 93),Z882,Z882⟩,⟨(R u102 Z1899 102),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2855,Z6356,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z322 71),Z4282,(R Z7468 u99 99),(R u71 Z322 71)⟩,⟨Z1082,Z4961,Z1082,Z1082⟩,⟨Z2083,(R Z5629 u96 96),Z2083,Z2083⟩,⟨(R u108 Z3107 108),Z6728,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z497,(R Z4422 u96 96),Z497,Z497⟩,⟨(R u57 Z1253 57),(R (R Z5234 u93 93) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2401,(R Z5813 u127 127),Z2401,Z2401⟩,⟨Z3447,(R Z6842 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u46 Z661 46),Z4628,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5414 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2620 52),Z6008,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3694,(R Z6982 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4044,Z7332,(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,(R Z4833 u96 96),Z928,Z928⟩,⟨(R u102 Z1969 102),(R Z5559 u93 93),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2907,Z6448,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z343 7),(R Z4319 u96 96),Z7631,(R u7 Z343 7)⟩,⟨Z1119,(R Z4984 u96 96),Z1119,Z1119⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z5646 u96 96) u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3302 126),Z6753,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z546,(R Z4454 u96 96),Z546,Z546⟩,⟨Z1331,Z5304,Z1331,Z1331⟩,⟨(R Z2449 u79 79),Z5832,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3527,Z6882,Z3527,Z3527⟩⟩,⟨⟨(R Z703 u110 110),Z4654,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 Z1740 106),(R Z5434 u96 96),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u52 Z2672 52),Z6100,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3778,(R Z7046 u99 99),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,(R Z7118 u28 28),(R u1 Z17 1)⟩,⟨Z776,Z4702,Z776,Z776⟩,⟨Z1789,Z5481,Z1789,Z1789⟩,⟨Z2767,Z6212,Z2767,Z2767⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4112,(R Z7401 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4888 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2018 71),(R Z5579 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z6568 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4375 u93 93),(R Z7767 u28 28),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z5037,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2276 108),Z5693,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3373,Z6787,Z3373,Z3373⟩⟩,⟨⟨Z584,Z4494,Z584,Z584⟩,⟨Z1423,(R Z5346 u96 96),Z1423,Z1423⟩,⟨Z2507,Z5855,Z2507,Z2507⟩,⟨Z3594,Z6911,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3919 u93 93),(R Z7195 u99 99),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z4729 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1857,(R Z5505 u127 127),Z1857,Z1857⟩,⟨Z2827,Z6296,Z2827,Z2827⟩⟩,⟨⟨Z294,Z4246,Z7439,Z294⟩,⟨Z1049,Z4945,Z1049,Z1049⟩,⟨Z2061,(R (R Z5597 u96 96) u127 127),Z2061,Z2061⟩,⟨(R u57 Z3030 57),Z6714,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4407 u93 93),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1215 84),Z5206,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2310,Z5794,Z2310,Z2310⟩,⟨Z3425,Z6815,Z3425,Z3425⟩⟩,⟨⟨Z623,Z4604,Z623,Z623⟩,⟨(R u31 Z1556 31),Z5398,(R u31 Z1556 31),(R u31 Z1556 31)⟩,⟨Z2560,Z5956,Z2560,Z2560⟩,⟨Z3649,(R Z6939 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4004,(R Z7265 u99 99),(R u65 Z65 65)⟩,⟨(R u84 Z892 84),Z4808,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1905 102),(R Z5526 u93 93),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2864,Z6380,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z329 71),Z4294,Z7482,(R u71 Z329 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4967 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5633 u96 96),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6735,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z514,(R Z4436 u96 96),Z514,Z514⟩,⟨(R u121 Z1276 121),(R Z5245 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2407,Z5817,Z2407,Z2407⟩,⟨Z3471,(R Z6856 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z680,Z4636,Z680,Z680⟩,⟨(R u1 Z1672 1),(R (R Z5418 u93 93) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,Z6032,Z2652,Z2652⟩,⟨Z3722,(R Z6996 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,Z4062,Z7340,Z141⟩,⟨(R Z942 u20 20),(R (R Z4837 u96 96) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5563 u93 93),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2914,(R Z6468 u99 99),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z363 71),Z4342,(R Z7651 u28 28),(R u71 Z363 71)⟩,⟨Z1126,(R Z4988 u96 96),Z1126,Z1126⟩,⟨(R Z2210 u44 44),(R Z5650 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3318,Z6758,Z3318,Z3318⟩⟩,⟨⟨Z557,(R Z4458 u96 96),Z557,Z557⟩,⟨(R Z1339 u122 122),(R Z5312 u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5837 u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3545,Z6887,Z3545,Z3545⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4666,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R u106 Z1746 106),(R Z5438 u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u52 Z2680 52),Z6120,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3800,(R Z7058 u28 28),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R Z7134 u28 28),(R u65 Z21 65)⟩,⟨Z782,(R Z4708 u127 127),Z782,Z782⟩,⟨Z1819,(R Z5487 u127 127),Z1819,Z1819⟩,⟨(R u126 Z2800 126),Z6236,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4119 u127 127),Z7415,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1017 84),Z4895,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2030,(R (R Z5583 u93 93) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2959 121),Z6628,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4390 u93 93),(R Z7802 u99 99),(R u65 Z430 65)⟩,⟨(R Z1177 u95 95),Z5042,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5698,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3382,Z6794,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z588 108),Z4508,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1430,(R Z5350 u96 96),Z1430,Z1430⟩,⟨(R u57 Z2524 57),Z5860,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3613,Z6921,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3967,Z7203,(R u1 Z37 1)⟩,⟨(R u65 Z847 65),Z4744,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,(R (R Z5512 u93 93) u96 96),Z1871,Z1871⟩,⟨Z2839,(R Z6312 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z309 7),(R Z4252 u127 127),(R (R Z7446 u28 28) u99 99),(R u7 Z309 7)⟩,⟨(R Z1070 u93 93),Z4950,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z2068 102),(R Z5621 u96 96),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z3048 121),Z6718,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z480,(R Z4412 u93 93),Z480,Z480⟩,⟨(R u84 Z1227 84),(R Z5221 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2342 u110 110),Z5799,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3433,(R Z6822 u99 99),Z3433,Z3433⟩⟩,⟨⟨(R Z647 u79 79),(R Z4618 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u31 Z1562 31),Z5403,(R u31 Z1562 31),(R u31 Z1562 31)⟩,⟨Z2596,Z5972,Z2596,Z2596⟩,⟨Z3663,(R Z6952 u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,(R Z7277 u99 99),(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R Z4818 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1951 102),(R Z5530 u93 93),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2875 u127 127),Z6404,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4307,(R Z7528 u28 28),(R u7 Z335 7)⟩,⟨Z1105,(R Z4974 u93 93),Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R Z5638 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3201 126),Z6742,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z519,(R Z4440 u96 96),Z519,Z519⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5284 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2415,(R Z5822 u127 127),Z2415,Z2415⟩,⟨Z3500,Z6862,Z3500,Z3500⟩⟩,⟨⟨Z686,Z4644,Z686,Z686⟩,⟨(R u65 Z1695 65),(R Z5424 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6048,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3755,(R Z7017 u99 99),Z3755,Z3755⟩⟩⟩,⟨⟨⟨Z163,(R Z4069 u96 96),Z7350,Z163⟩,⟨(R u84 Z948 84),(R Z4848 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1984 7),(R Z5567 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2926 u116 116),Z6492,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4358,(R Z7713 u99 99),(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),Z4995,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2219 108),Z5673,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3325,Z6764,Z3325,Z3325⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4463 u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u31 Z1358 31),(R (R Z5327 u93 93) u96 96),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2463,Z5841,Z2463,Z2463⟩,⟨Z3550,(R Z6891 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R Z4672 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 Z1753 106),(R (R Z5442 u96 96) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2719,Z6148,Z2719,Z2719⟩,⟨Z3806,Z7070,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,Z7077,(R u1 Z6 1)⟩,⟨Z764,Z4687,Z764,Z764⟩,⟨(R u106 Z1758 106),(R Z5453 u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2746,Z6176,Z2746,Z2746⟩⟩,⟨⟨(R u84 Z186 84),Z4092,(R Z7377 u99 99),(R u84 Z186 84)⟩,⟨Z969,Z4876,Z969,Z969⟩,⟨(R u7 Z1993 7),(R Z5572 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),Z6516,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,(R Z4367 u127 127),(R Z7747 u28 28),Z387⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5023,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5682,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3341,Z6774,Z3341,Z3341⟩⟩,⟨⟨Z577,Z4478,Z577,Z577⟩,⟨(R Z1388 u95 95),(R Z5336 u93 93),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u108 Z2487 108),Z5847,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3568,Z6898,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R Z7181 u99 99),(R u65 Z26 65)⟩,⟨(R Z806 u79 79),(R Z4720 u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u52 Z1828 52),(R Z5493 u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6256 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4203 u96 96),Z7423,(R Z270 u38 38)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4903 u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2052 u38 38),(R Z5590 u96 96),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6656,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z446,(R Z4399 u93 93),Z446,Z446⟩,⟨Z1202,Z5047,Z1202,Z1202⟩,⟨(R u108 Z2287 108),(R Z5704 u127 127),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3390,Z6801,Z3390,Z3390⟩⟩,⟨⟨Z593,Z4594,Z593,Z593⟩,⟨(R u31 Z1461 31),Z5387,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u121 Z2542 121),Z5866,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z6927,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3984,Z7224,(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R Z4750 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1895 u38 38),(R (R Z5517 u93 93) u96 96),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2851,Z6340,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z318 71),Z4266,(R Z7461 u99 99),(R u71 Z318 71)⟩,⟨Z1076,Z4958,Z1076,Z1076⟩,⟨Z2073,(R Z5626 u96 96),Z2073,Z2073⟩,⟨Z3071,(R Z6724 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z486 106),(R (R Z4418 u93 93) u127 127),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 Z1244 57),(R Z5230 u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5806 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3443,Z6834,Z3443,Z3443⟩⟩,⟨⟨Z653,Z4625,Z653,Z653⟩,⟨(R u31 Z1574 31),Z5410,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5992 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3689,(R Z6975 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4032,(R Z7300 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨Z908,(R (R Z4825 u93 93) u127 127),Z908,Z908⟩,⟨(R u102 Z1962 102),(R Z5556 u93 93),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u52 Z2885 52),Z6428,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4315 u93 93),(R Z7613 u99 99),(R u7 Z340 7)⟩,⟨Z1114,(R Z4979 u96 96),Z1114,Z1114⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5643 u96 96),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u31 Z3231 31),Z6750,(R u31 Z3231 31),(R u31 Z3231 31)⟩⟩,⟨⟨Z543,(R Z4450 u96 96),Z543,Z543⟩,⟨Z1322,Z5298,Z1322,Z1322⟩,⟨Z2429,Z5828,Z2429,Z2429⟩,⟨Z3519,Z6869,Z3519,Z3519⟩⟩,⟨⟨(R Z700 u110 110),Z4650,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5429 u93 93),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u52 Z2668 52),Z6080,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3763,Z7035,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,Z7104,(R u1 Z14 1)⟩,⟨Z773,Z4696,Z773,Z773⟩,⟨Z1779,Z5476,Z1779,Z1779⟩,⟨Z2761,Z6192,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4102,Z7389,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1001 84),Z4884,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2007 71),(R (R Z5576 u93 93) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R Z6548 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4371 u93 93) u96 96),(R (R Z7753 u28 28) u99 99),(R u65 Z415 65)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5034,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u108 Z2273 108),Z5687,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3357,(R Z6783 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u108 Z581 108),Z4488,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1392 u95 95),(R Z5340 u96 96),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u108 Z2499 108),(R Z5851 u127 127),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3589,Z6905,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,Z7190,(R u65 Z30 65)⟩,⟨Z811,(R Z4726 u127 127),Z811,Z811⟩,⟨(R u52 Z1837 52),Z5500,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6276,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u102 Z291 102),Z4236,(R Z7434 u28 28),(R u102 Z291 102)⟩,⟨Z1044,(R Z4938 u93 93),Z1044,Z1044⟩,⟨(R u102 Z2057 102),(R Z5594 u96 96),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z3021 57),Z6688,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4403 u93 93),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1207 u20 20),Z5054,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2297 46),Z5790,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3417,Z6810,Z3417,Z3417⟩⟩,⟨⟨Z618,Z4600,Z618,Z618⟩,⟨(R u126 Z1546 126),Z5395,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2550 121),(R Z5870 u127 127),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3644,Z6934,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3995 u93 93),(R Z7252 u28 28),(R u65 Z62 65)⟩,⟨Z884,(R Z4800 u96 96),Z884,Z884⟩,⟨(R u102 Z1900 102),(R Z5523 u93 93),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2857,Z6360,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z325 71),Z4284,(R Z7469 u99 99),(R u71 Z325 71)⟩,⟨Z1088,Z4963,Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R Z5630 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u108 Z3116 108),Z6730,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z500,(R Z4424 u96 96),Z500,Z500⟩,⟨(R u121 Z1265 121),(R Z5235 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2402,Z5814,Z2402,Z2402⟩,⟨Z3452,(R Z6843 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z663,Z4630,Z663,Z663⟩,⟨Z1659,Z5415,Z1659,Z1659⟩,⟨(R u52 Z2623 52),Z6012,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3696,(R Z6985 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4046 u127 127),(R Z7333 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),(R Z4834 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5560 u93 93),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2908,Z6452,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z344 7),(R Z4320 u96 96),(R Z7636 u99 99),(R u7 Z344 7)⟩,⟨Z1123,(R Z4985 u96 96),Z1123,Z1123⟩,⟨Z2189,(R Z5647 u96 96),Z2189,Z2189⟩,⟨(R u126 Z3304 126),(R Z6754 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z547,(R Z4455 u96 96),Z547,Z547⟩,⟨(R Z1336 u122 122),Z5308,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5834 u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3528,Z6884,Z3528,Z3528⟩⟩,⟨⟨(R Z704 u110 110),Z4662,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1741,(R Z5435 u96 96),Z1741,Z1741⟩,⟨(R u52 Z2674 52),Z6104,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3780,Z7048,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R Z7129 u28 28),(R u1 Z18 1)⟩,⟨Z777,Z4704,Z777,Z777⟩,⟨Z1790,Z5482,Z1790,Z1790⟩,⟨Z2769,Z6216,Z2769,Z2769⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4114,Z7410,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),Z4889,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),(R (R Z5580 u93 93) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z6604 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4376 u93 93),(R Z7797 u99 99),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z5039,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2278 108),Z5695,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3375,Z6788,Z3375,Z3375⟩⟩,⟨⟨(R u108 Z585 108),Z4496,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1424,(R Z5347 u96 96),Z1424,Z1424⟩,⟨(R u57 Z2509 57),(R Z5856 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3608,Z6916,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3923 u96 96),Z7196,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z4730 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1859 108),(R Z5507 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2830,Z6300,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z304 7),Z4247,Z7441,(R u7 Z304 7)⟩,⟨Z1053,Z4946,Z1053,Z1053⟩,⟨Z2062,(R Z5618 u96 96),Z2062,Z2062⟩,⟨(R u57 Z3032 57),Z6715,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4408 u93 93),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u84 Z1220 84),(R Z5208 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2332,(R Z5795 u127 127),Z2332,Z2332⟩,⟨Z3427,Z6818,Z3427,Z3427⟩⟩,⟨⟨Z625,Z4610,Z625,Z625⟩,⟨(R u31 Z1557 31),Z5400,(R u31 Z1557 31),(R u31 Z1557 31)⟩,⟨(R u52 Z2564 52),Z5960,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3651,Z6940,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4014,Z7271,(R u65 Z66 65)⟩,⟨(R u84 Z894 84),(R Z4812 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1909,(R Z5527 u93 93),Z1909,Z1909⟩,⟨(R Z2872 u127 127),Z6384,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4296,Z7487,(R u71 Z332 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4971 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5635 u96 96),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3195 126),(R Z6738 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z515,(R Z4437 u96 96),Z515,Z515⟩,⟨(R u121 Z1277 121),(R (R Z5246 u96 96) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2409,Z5818,Z2409,Z2409⟩,⟨Z3472,Z6857,Z3472,Z3472⟩⟩,⟨⟨Z681,Z4639,Z681,Z681⟩,⟨(R u1 Z1678 1),(R Z5419 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2657,Z6036,Z2657,Z2657⟩,⟨Z3742,(R Z6998 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z156,(R Z4066 u93 93),Z7342,Z156⟩,⟨Z943,Z4841,Z943,Z943⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5564 u93 93),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2920,Z6472,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z364 71),Z4348,(R Z7668 u99 99),(R u71 Z364 71)⟩,⟨Z1127,(R Z4989 u96 96),Z1127,Z1127⟩,⟨(R Z2212 u44 44),(R (R Z5651 u96 96) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,Z6759,Z3319,Z3319⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4459 u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1340 u122 122),Z5321,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2454,Z5838,Z2454,Z2454⟩,⟨Z3546,Z6888,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z714 7),Z4668,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5439 u96 96),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u52 Z2683 52),Z6124,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3801,Z7060,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R Z7145 u99 99),(R u65 Z22 65)⟩,⟨Z783,Z4712,Z783,Z783⟩,⟨(R u52 Z1821 52),Z5488,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 Z2803 126),Z6240,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z247,Z4196,(R Z7416 u99 99),Z247⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4897 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2035,(R Z5584 u93 93),Z2035,Z2035⟩,⟨(R u121 Z2960 121),(R Z6632 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4392 u93 93),Z7809,(R u65 Z431 65)⟩,⟨Z1182,Z5043,Z1182,Z1182⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5699,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3384,Z6795,Z3384,Z3384⟩⟩,⟨⟨Z589,(R Z4510 u127 127),Z589,Z589⟩,⟨(R u84 Z1434 84),Z5358,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2525 57),(R Z5861 u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3614,(R Z6922 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3971 u127 127),Z7204,(R u1 Z38 1)⟩,⟨(R u65 Z849 65),Z4745,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,(R (R Z5513 u93 93) u96 96),Z1885,Z1885⟩,⟨Z2842,Z6320,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z310 7),Z4254,(R Z7447 u28 28),(R u7 Z310 7)⟩,⟨Z1072,(R Z4951 u127 127),Z1072,Z1072⟩,⟨(R u102 Z2069 102),(R Z5622 u96 96),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z3058 121),Z6719,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4413 u93 93),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1232 u96 96),(R (R Z5222 u93 93) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2344 u110 110),Z5800,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3434,Z6826,Z3434,Z3434⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4619 u127 127),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u31 Z1563 31),Z5405,(R u31 Z1563 31),(R u31 Z1563 31)⟩,⟨(R (R Z2607 u116 116) u122 122),Z5976,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3665,(R Z6964 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,Z7291,(R u65 Z70 65)⟩,⟨(R u84 Z903 84),(R Z4819 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1953 102),(R (R Z5531 u93 93) u127 127),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2876 u127 127),Z6408,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4308,(R Z7547 u99 99),(R u7 Z336 7)⟩,⟨Z1107,(R Z4975 u93 93),Z1107,Z1107⟩,⟨(R u121 Z2125 121),(R Z5639 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3203 126),Z6743,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z522,(R Z4443 u96 96),Z522,Z522⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5292,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2418,Z5824,Z2418,Z2418⟩,⟨Z3501,(R Z6863 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z689,(R Z4646 u127 127),Z689,Z689⟩,⟨(R u65 Z1703 65),(R Z5425 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6052,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3756,(R Z7019 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4070 u96 96),(R (R Z7355 u28 28) u99 99),(R Z164 u20 20)⟩,⟨(R u84 Z950 84),Z4869,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1986 7),(R Z5568 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2927 u116 116),(R Z6496 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4360,Z7724,(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),Z4996,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2221 108),Z5675,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3326,Z6766,Z3326,Z3326⟩⟩,⟨⟨Z573,(R Z4464 u96 96),Z573,Z573⟩,⟨(R Z1365 u28 28),(R Z5328 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2469 46),(R Z5842 u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3551,Z6893,Z3551,Z3551⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4674,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1754,Z5447,Z1754,Z1754⟩,⟨Z2735,Z6152,Z2735,Z2735⟩,⟨Z3818,(R Z7072 u28 28),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,Z7079,(R u1 Z7 1)⟩,⟨Z765,Z4688,Z765,Z765⟩,⟨Z1767,Z5473,Z1767,Z1767⟩,⟨Z2755,Z6180,Z2755,Z2755⟩⟩,⟨⟨(R u84 Z187 84),Z4094,(R Z7378 u99 99),(R u84 Z187 84)⟩,⟨(R u84 Z997 84),Z4877,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1995 7),(R Z5573 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z6524,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4368 u127 127),(R (R Z7748 u28 28) u99 99),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z5030,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5684,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3351,Z6776,Z3351,Z3351⟩⟩,⟨⟨Z578,Z4482,Z578,Z578⟩,⟨(R Z1389 u95 95),(R Z5337 u93 93),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2489,Z5848,Z2489,Z2489⟩,⟨Z3569,Z6900,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,Z7185,(R u65 Z27 65)⟩,⟨(R (R Z807 u79 79) u96 96),Z4723,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u52 Z1830 52),Z5494,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u126 Z2813 126),Z6264,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z271 u38 38),Z4220,(R Z7424 u28 28),(R Z271 u38 38)⟩,⟨Z1023,(R Z4923 u93 93),Z1023,Z1023⟩,⟨(R Z2053 u38 38),(R Z5591 u96 96),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨Z452,(R Z4400 u93 93),Z452,Z452⟩,⟨(R Z1203 u20 20),Z5048,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2288 108),Z5705,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3412,Z6803,Z3412,Z3412⟩⟩,⟨⟨Z599,Z4595,Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),Z5390,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),(R Z5867 u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3633,Z6929,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3986,Z7227,(R u1 Z43 1)⟩,⟨Z859,Z4793,Z859,Z859⟩,⟨Z1897,(R (R Z5518 u93 93) u96 96),Z1897,Z1897⟩,⟨Z2852,Z6348,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z319 71),Z4268,Z7465,(R u71 Z319 71)⟩,⟨Z1077,Z4959,Z1077,Z1077⟩,⟨Z2074,(R Z5627 u96 96),Z2074,Z2074⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6725,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z487,(R (R Z4419 u93 93) u127 127),Z487,Z487⟩,⟨(R u57 Z1245 57),(R Z5231 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5808,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3445,(R Z6840 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z654,Z4626,Z654,Z654⟩,⟨(R u31 Z1579 31),(R Z5411 u127 127),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨Z2613,Z6000,Z2613,Z2613⟩,⟨Z3690,Z6979,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4038,(R Z7313 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,(R Z4831 u96 96),Z909,Z909⟩,⟨(R u102 Z1963 102),(R Z5557 u93 93),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2888,Z6432,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z341 7),(R Z4316 u93 93),(R Z7615 u99 99),(R u7 Z341 7)⟩,⟨Z1116,(R Z4982 u96 96),Z1116,Z1116⟩,⟨(R u106 Z2171 106),(R Z5644 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6751,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4451 u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1326,Z5301,Z1326,Z1326⟩,⟨Z2432,Z5829,Z2432,Z2432⟩,⟨Z3521,Z6871,Z3521,Z3521⟩⟩,⟨⟨(R Z701 u110 110),Z4651,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1735 u38 38),(R (R Z5430 u93 93) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2669 52),Z6084,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3764,Z7041,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,Z7107,(R u1 Z15 1)⟩,⟨Z774,Z4698,Z774,Z774⟩,⟨Z1787,Z5478,Z1787,Z1787⟩,⟨Z2764,(R Z6196 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4104,Z7391,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1002 84),Z4886,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2012 71),(R Z5577 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6552 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4372 u93 93) u96 96),(R Z7760 u28 28),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R Z5035 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2274 108),Z5690,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3359,Z6785,Z3359,Z3359⟩⟩,⟨⟨(R u108 Z582 108),Z4490,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1393 u95 95),(R Z5344 u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2500,(R Z5852 u127 127),Z2500,Z2500⟩,⟨Z3591,Z6906,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,Z7191,(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z4727 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1840 u44 44),(R Z5502 u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2825,Z6284,Z2825,Z2825⟩⟩,⟨⟨(R u102 Z292 102),Z4240,(R Z7437 u99 99),(R u102 Z292 102)⟩,⟨Z1046,(R Z4939 u96 96),Z1046,Z1046⟩,⟨(R u102 Z2058 102),(R Z5595 u96 96),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z3022 57),Z6708,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4404 u93 93),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u84 Z1209 84),(R Z5055 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u46 Z2299 46),Z5791,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3422,(R Z6811 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z620,Z4602,Z620,Z620⟩,⟨(R (R Z1547 u93 93) u96 96),(R Z5396 u127 127),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u121 Z2551 121),(R Z5871 u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3645,(R Z6936 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3998 u96 96),(R Z7254 u28 28),(R u65 Z63 65)⟩,⟨(R Z887 u20 20),Z4801,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1902 102),(R Z5524 u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2858,(R Z6364 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z326 71),Z4288,(R Z7471 u99 99),(R u71 Z326 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4965 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2097 57),(R (R Z5631 u96 96) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6731,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z503,(R Z4434 u96 96),Z503,Z503⟩,⟨(R u121 Z1270 121),(R Z5241 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2404,(R Z5815 u127 127),Z2404,Z2404⟩,⟨Z3469,(R Z6845 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z673 u30 30),Z4631,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1663 1),(R Z5416 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2625,Z6020,Z2625,Z2625⟩,⟨Z3716,(R (R Z6994 u28 28) u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4047 u127 127),(R Z7336 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),(R Z4835 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5561 u93 93),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2912,(R Z6456 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u71 Z361 71),Z4322,(R Z7646 u28 28),(R u71 Z361 71)⟩,⟨Z1124,(R Z4986 u96 96),Z1124,Z1124⟩,⟨Z2204,(R Z5648 u96 96),Z2204,Z2204⟩,⟨(R (R Z3315 u96 96) u127 127),Z6756,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z548,(R Z4456 u96 96),Z548,Z548⟩,⟨(R Z1337 u122 122),(R Z5309 u127 127),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5835,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3530,Z6885,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z707 7),Z4664,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5436 u96 96),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u52 Z2677 52),Z6112,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3783,Z7050,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R (R Z7130 u28 28) u99 99),(R u65 Z19 65)⟩,⟨Z779,(R Z4706 u127 127),Z779,Z779⟩,⟨Z1791,Z5483,Z1791,Z1791⟩,⟨Z2770,Z6224,Z2770,Z2770⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4116,Z7412,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1010 84),Z4892,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2023 71),(R Z5581 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z6612,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4386 u93 93),(R Z7798 u99 99),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z5040,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5696,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3378,Z6790,Z3378,Z3378⟩⟩,⟨⟨Z586,Z4504,Z586,Z586⟩,⟨(R u84 Z1428 84),(R Z5348 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2512 57),Z5858,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,Z6919,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z35,Z3939,Z7197,Z35⟩,⟨(R u65 Z843 65),(R Z4731 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1862 108),(R Z5508 u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2836,Z6304,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z305 7),Z4248,Z7443,(R u7 Z305 7)⟩,⟨Z1056,Z4947,Z1056,Z1056⟩,⟨Z2064,(R Z5619 u96 96),Z2064,Z2064⟩,⟨(R u121 Z3046 121),Z6716,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z478,(R Z4409 u93 93),Z478,Z478⟩,⟨(R u84 Z1221 84),(R Z5209 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2336,Z5796,Z2336,Z2336⟩,⟨Z3428,(R Z6819 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z632,Z4611,Z632,Z632⟩,⟨(R u31 Z1559 31),Z5401,(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨(R u52 Z2576 52),Z5964,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3656,Z6943,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4018,(R Z7273 u99 99),(R u65 Z67 65)⟩,⟨Z897,(R (R Z4813 u93 93) u96 96),Z897,Z897⟩,⟨Z1914,(R Z5528 u93 93),Z1914,Z1914⟩,⟨(R Z2873 u127 127),Z6392,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4304,(R Z7505 u99 99),(R (R u71 Z333 71) u79 79)⟩,⟨Z1103,(R Z4972 u93 93),Z1103,Z1103⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5636 u96 96),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3197 126),Z6740,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z517,(R Z4438 u96 96),Z517,Z517⟩,⟨(R Z1282 u93 93),(R Z5257 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2412,Z5820,Z2412,Z2412⟩,⟨Z3491,Z6858,Z3491,Z3491⟩⟩,⟨⟨Z683,Z4640,Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5422 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6040,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3752,(R Z7009 u99 99),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z159,(R Z4067 u93 93),(R Z7343 u28 28),Z159⟩,⟨(R u84 Z945 84),Z4842,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1977,(R (R Z5565 u93 93) u127 127),Z1977,Z1977⟩,⟨Z2924,Z6476,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z365 71),Z4350,(R Z7691 u28 28),(R u71 Z365 71)⟩,⟨Z1128,(R (R Z4990 u96 96) u127 127),Z1128,Z1128⟩,⟨(R Z2213 u44 44),(R (R Z5652 u96 96) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3321,Z6761,Z3321,Z3321⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4460 u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1341,Z5323,Z1341,Z1341⟩,⟨(R u46 Z2456 46),Z5839,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3547,Z6889,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),(R Z4670 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1750 102),(R Z5440 u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 (R Z2688 u20 20) 52),Z6128,(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,⟨Z3803,(R Z7061 u99 99),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R Z7153 u99 99),(R u65 Z23 65)⟩,⟨Z795,Z4715,Z795,Z795⟩,⟨Z1822,Z5489,Z1822,Z1822⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6244,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z261,(R Z4197 u93 93),Z7418,Z261⟩,⟨(R (R u84 Z1019 84) u116 116),Z4898,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2036,(R (R Z5585 u93 93) u127 127),Z2036,Z2036⟩,⟨(R u121 Z2961 121),(R Z6636 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,(R Z4394 u93 93),(R Z7824 u99 99),Z436⟩,⟨Z1184,Z5044,Z1184,Z1184⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5700,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3385,(R Z6796 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u108 Z590 108),(R Z4512 u127 127),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u84 Z1435 84),Z5360,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2535 121),(R Z5862 u127 127),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,Z6924,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3974,(R Z7217 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),Z4746,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,(R (R Z5514 u93 93) u96 96),Z1888,Z1888⟩,⟨Z2848,(R Z6324 u99 99),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z315 7),(R Z4258 u93 93),(R Z7448 u28 28),(R u7 Z315 7)⟩,⟨(R Z1073 u93 93),(R Z4952 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z2070 102),(R Z5623 u96 96),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z3059 121),Z6720,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4414 u93 93),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1235,(R Z5223 u93 93),Z1235,Z1235⟩,⟨(R Z2345 u110 110),(R Z5801 u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3437,(R Z6829 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z650 u93 93),(R Z4620 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u31 Z1566 31),Z5406,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨(R (R Z2608 u116 116) u122 122),Z5980,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3666,Z6968,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,Z7295,(R u65 Z71 65)⟩,⟨(R u84 Z904 84),(R Z4820 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1954 102),(R Z5551 u93 93),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2877 u127 127),(R Z6412 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4310 u127 127),(R (R Z7590 u28 28) u99 99),(R u7 Z337 7)⟩,⟨Z1108,(R Z4976 u93 93),Z1108,Z1108⟩,⟨(R u121 Z2126 121),(R Z5640 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),Z6745,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z535,(R Z4444 u96 96),Z535,Z535⟩,⟨(R (R Z1312 u28 28) u58 58),Z5295,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2423,Z5825,Z2423,Z2423⟩,⟨Z3503,(R Z6864 u99 99),Z3503,Z3503⟩⟩,⟨⟨Z690,(R Z4647 u127 127),Z690,Z690⟩,⟨(R u65 Z1704 65),(R Z5426 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6056,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3758,(R Z7021 u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4071 u96 96),(R Z7356 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z952 84),Z4870,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),(R Z5569 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2928,Z6504,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z369 71),Z4362,(R (R Z7741 u28 28) u99 99),(R u71 Z369 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z4999,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u108 Z2222 108),Z5677,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3327,(R Z6769 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z574,(R (R Z4466 u96 96) u127 127),Z574,Z574⟩,⟨Z1369,(R Z5332 u93 93),Z1369,Z1369⟩,⟨(R (R Z2479 u44 44) u64 64),Z5843,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3563,(R Z6894 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z723 7),Z4676,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5449,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6160,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3822,Z7074,Z3822,Z3822⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38608 ok38608)
