import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s41073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 828753601236353050) (lf 57349)) (node (lf 1026915284114751620) (lf 1144019866924613656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502109321) (lf 1026937269984591924) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930564976683) (lf 137999716098084) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1663115) (lf 3375485) (lf 8560262135479863541828) (lf 1663115)) (node (lf 7449468971) (lf 15704342580) (lf 7449468971) (lf 7449468971)) (node (lf 102762974708232082422267924) (lf 8412724203990356328502) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007251) (lf 1130531059751780372) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 9328607284) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 139652607492186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868826) (lf 9371846814931498893376) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1711434936395595868) (lf 1130496976098770982) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214846487) (lf 1144039658134208523) (lf 2214846487) (lf 2214846487)) (node (lf 869298094524989600) (lf 9371900847131911159852) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504007363) (lf 1117009263874195540) (lf 15504007363) (lf 15504007363)) (node (lf 3211553) (lf 1103503968992739416) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3440987) (lf 972878685319921696) (lf 1335435)) (node (lf 126456052433063) (lf 1117009263874179096) (lf 126456052433063) (lf 126456052433063)) (node (lf 8634058124478159274122) (lf 1117015860944044084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742821) (lf 1130496974085505032) (lf 7315742821) (lf 7315742821))) (node (node (lf 385035) (lf 1138712) (lf 385035) (lf 385035)) (node (lf 35737416605713) (lf 13422362682) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777753) (lf 1116998268757737530) (lf 1777753) (lf 1777753)) (node (lf 958549) (lf 1130522263792844822) (lf 958549) (lf 958549))) (node (node (lf 84023517438318590189256710) (lf 954863182198259723) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559213) (lf 94561892728876) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 9371927879724791709760) (lf 69825364451407) (lf 69825364451407)) (node (lf 1148555360443547838) (lf 1130511270018580522) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12819095703) (lf 15435874328) (lf 12819095703) (lf 12819095703)) (node (lf 55531042054213) (lf 9150593961442522431532) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 9371972926716181774420) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326251) (lf 7969732104954111623176) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 882806693175001126) (lf 4630814725)) (node (lf 1053937981793255562) (lf 1117015860944044056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14966972619) (lf 7379562420672666271798) (lf 14966972619) (lf 14966972619)) (node (lf 16040911055) (lf 1130531058946473992) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 1138740) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 128655746220096) (lf 3557187603) (lf 3557187603)) (node (lf 66526426865689) (lf 1144030862041055290) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114800375) (lf 1130531060154433562) (lf 17114800375) (lf 17114800375))) (node (node (lf 48930482233365) (lf 136347495383051) (lf 48930482233365) (lf 48930482233365)) (node (lf 96114251527134608856825886) (lf 9371765739143089799212) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9371954918371161129118) (lf 8486457146985404858440) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227913) (lf 138001461477438) (lf 3227913) (lf 3227913))) (node (node (lf 15100813457) (lf 109955995041816) (lf 15100813457) (lf 15100813457)) (node (lf 15369674949) (lf 1026920777309929524) (lf 15369674949) (lf 15369674949)) (node (lf 131407277777063) (lf 1117018059967332438) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522869) (lf 1044909887320621064) (lf 3522869) (lf 3522869)))) (node (node (node (lf 79791760533807327459983364) (lf 3359091) (lf 999903583229689918) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 123156845821996) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 954863182332723254) (lf 5839151123) (lf 5839151123)) (node (lf 15973810352) (lf 1103503963892465676) (lf 15973810352) (lf 15973810352))) (node (node (lf 11879587985) (lf 16644137080) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 126458065109076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189259) (lf 1117015860944044090) (lf 52233044189259) (lf 52233044189259)) (node (lf 1121531563521933496) (lf 1103509462792863776) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805797005) (lf 119852807929867) (lf 10805797005) (lf 10805797005)) (node (lf 1581121) (lf 9371810775139363586092) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 8412724213885960978504) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195157) (lf 138001460625470) (lf 3195157) (lf 3195157))) (node (node (lf 15235080355) (lf 1144014369366392856) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 981890277923356724) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621353597059760200) (lf 9371999951612480929882) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3440961) (lf 972878683977744396) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548869) (lf 3375445) (lf 882790194729222170) (lf 548869)) (node (lf 56628540137507) (lf 1008916274136809496) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663051) (lf 119852807929908) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 138002266234954) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 9887652990688889487364) (lf 3473789) (lf 1044953867785797712) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 105565330604086) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 8634103147273783115830) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023635) (lf 1103472078725873686) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122323) (lf 116553870114827) (lf 46732801122323) (lf 46732801122323)) (node (lf 136352328261814) (lf 136354475212896) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 8412670166292385923136) (lf 6510321755) (lf 6510321755)) (node (lf 2089087) (lf 1130507971215212582) (lf 2089087) (lf 2089087))) (node (node (lf 4228112411) (lf 1144050653250650123) (lf 4228112411) (lf 4228112411)) (node (lf 6644342851) (lf 1053936877918928940) (lf 6644342851) (lf 6644342851)) (node (lf 1876069) (lf 8486484175180238897236) (lf 1876069) (lf 1876069)) (node (lf 3326241) (lf 1130531064717836382) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597603) (lf 3178845) (lf 828753601907441700) (lf 1597603)) (node (lf 58827831877675) (lf 125351037157400) (lf 58827831877675) (lf 58827831877675)) (node (lf 13557596300) (lf 1117019159478976564) (lf 13557596300) (lf 13557596300)) (node (lf 69826438324327) (lf 138001058430984) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 116557561364504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369129474381430800) (lf 15301640250) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 48934106603545) (lf 981894675969933370) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007253) (lf 1130491477735243802) (lf 2007253) (lf 2007253))) (node (node (lf 100066162565266) (lf 1026920777309929483) (lf 100066162565266) (lf 100066162565266)) (node (lf 35738356244535) (lf 94563771777068) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 9150593972437638709312) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3219847) (lf 1103509463463952426) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 94561490010136) (lf 1318945) (lf 1318945)) (node (lf 13490495683) (lf 9150611975841031946284) (lf 13490495683) (lf 13490495683)) (node (lf 1099005867797004484) (lf 9150639019429028773972) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3457325) (lf 882806691161735176) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3408231) (lf 999900283486847014) (lf 13221568645)) (node (lf 59926672416811) (lf 1144039658134208536) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040845519) (lf 8486367065097252634678) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485287) (lf 1130488178260787212) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5435957261) (lf 14227767303) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 13422477384) (lf 12282388643) (lf 12282388643)) (node (lf 66526426767385) (lf 128649974693946) (lf 66526426767385) (lf 66526426767385)) (node (lf 17114783927) (lf 1130494776672829472) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 105558888153099) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 94563771826220) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690051161) (lf 1008916274136924232) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178765) (lf 16443179088) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 125351036878872) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 116553870164020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 1117021358502264918) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359035) (lf 6272586616372495335436) (lf 3359035) (lf 3359035)))) (node (node (node (lf 109960827576452) (lf 3506547) (lf 972888582535184458) (lf 109960827576452)) (node (lf 103915460010125) (lf 136350985551916) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 9150539923744552026166) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 1130485979774369812) (lf 974931) (lf 974931))) (node (node (lf 5570207763) (lf 94561892663307) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091751) (lf 14630469718) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905947) (lf 1144039658134208570) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056315) (lf 1130496975964553252) (lf 2056315) (lf 2056315))) (node (node (lf 12684845197) (lf 1026940568519524363) (lf 12684845197) (lf 12684845197)) (node (lf 175926222913568) (lf 8265042159511796252716) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709958062240) (lf 8486529204579442917448) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211543) (lf 1130531062570352702) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 119852807700504) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 1116998268757737524) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608659657) (lf 9150612004428334268512) (lf 128108608659657) (lf 128108608659657)) (node (lf 3195205) (lf 828753600833699860) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 738678305187987488) (lf 548883)) (node (lf 10847144912192639614982) (lf 1117002666804314136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12175328513094792527882) (lf 139646433148980) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411962059) (lf 1130484879457419272) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187981) (lf 3383707) (lf 1187981) (lf 1187981)) (node (lf 11745452199) (lf 119858981978166) (lf 11745452199) (lf 11745452199)) (node (lf 1098997070630109332) (lf 9371999931821271629878) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056371) (lf 134702523662358) (lf 2056371) (lf 2056371))) (node (node (lf 14295408787) (lf 119856096297012) (lf 14295408787) (lf 14295408787)) (node (lf 16644571321) (lf 136354743648356) (lf 16644571321) (lf 16644571321)) (node (lf 1826911) (lf 9371900858127027437632) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529086) (lf 1130525563401519142) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375858207) (lf 475160) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 8412697176895033917484) (lf 15235326147) (lf 15235326147)) (node (lf 59930430971973) (lf 8412724220483030745172) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227943) (lf 6051207670890045292552) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 101166076264484) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 139646433148952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 900819985864540214) (lf 1695823) (lf 1695823)) (node (lf 69826438291503) (lf 1130511267736879112) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1695889) (lf 123154631229464) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 17046683706) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882121) (lf 1144024264971190330) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147479) (lf 1130500273828397082) (lf 8121147479) (lf 8121147479))) (node (node (lf 100066162565266) (lf 5771837451) (lf 100066162565266) (lf 100066162565266)) (node (lf 35738356211759) (lf 1144008871808237612) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195679) (lf 9371972915721065496640) (lf 123710025195679) (lf 123710025195679)) (node (lf 3285391) (lf 1103492971191943216) (lf 3285391) (lf 3285391))) (node (node (lf 10625612834976808763408) (lf 94563771711512) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 15369543875) (lf 9150638997438796218412) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 1026940568519524438) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 882780299124572168) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3359083) (lf 855785095679164458) (lf 11074183301)) (node (lf 59926672416805) (lf 11543150636) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256791076880) (lf 7822320307239519846454) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140203773485231) (lf 1130494775330652172) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288604689) (lf 14630871130) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703188) (lf 126457259802696) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136904298930377) (lf 1026940568519524410) (lf 136904298930377) (lf 136904298930377)) (node (lf 1693419988264583272) (lf 138001058627616) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10404368998033136959498) (lf 1026930675532202056) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 140200551833775) (lf 1053936877918699564) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018337) (lf 1117002666804428872) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293453) (lf 134705074077790) (lf 3293453) (lf 3293453))) (node (node (lf 2886000675) (lf 900819985864507416) (lf 2886000675) (lf 2886000675)) (node (lf 126457663258818) (lf 125351036928052) (lf 126457663258818) (lf 126457663258818)) (node (lf 16040911015) (lf 8634085152666482901082) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 8781343810401557757964) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 3408249) (lf 999917876880851032) (lf 1138699)) (node (lf 846773498580074636) (lf 12885426228) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132995625029) (lf 1053942375477067830) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007667) (lf 1130494775867523092) (lf 1007667) (lf 1007667))) (node (node (lf 5570256915) (lf 981879286095626284) (lf 5570256915) (lf 5570256915)) (node (lf 105015642841239) (lf 15704342614) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357961242) (lf 1144042956669141050) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007675) (lf 1130507971080994852) (lf 1007675) (lf 1007675))) (node (node (lf 12684796045) (lf 1117012563684425818) (lf 12684796045) (lf 12684796045)) (node (lf 106115691323553) (lf 9150485875051465343020) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181475939) (lf 9150639012831959007304) (lf 7181475939) (lf 7181475939)) (node (lf 3408153) (lf 138002265931850) (lf 3408153) (lf 3408153))) (node (node (lf 55528894341157) (lf 136347495383064) (lf 55528894341157) (lf 55528894341157)) (node (lf 12101532535098123517960) (lf 1008916274136809524) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16712016101) (lf 9150639026026098540640) (lf 16712016101) (lf 16712016101)) (node (lf 3457353) (lf 828750302432985110) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 828755800662294560) (lf 1204357)) (node (lf 127005875298467) (lf 1008922871206674456) (lf 127005875298467) (lf 127005875298467)) (node (lf 15772278987) (lf 1117012562409111604) (lf 15772278987) (lf 15772278987)) (node (lf 1126030764498763978) (lf 1130491476527284232) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 11610988677) (lf 3506559) (lf 11610988677) (lf 11610988677)) (node (lf 16040452263) (lf 128655075131446) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 981890277923356730) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056518695862450) (lf 1130514567211335702) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 30238247673875) (lf 139646432870411) (lf 30238247673875) (lf 30238247673875)) (node (lf 11585104751532957909034) (lf 139653412798566) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701911) (lf 1116998268757917760) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204310257855) (lf 1130500274902138922) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14966595743) (lf 704536) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 9371927868729675431980) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280644) (lf 9371954912317672259668) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162411) (lf 8559982879317617229832) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 999889283538616356) (lf 2483134469)) (node (lf 783720904639398026) (lf 1144034160575987736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1035927976698921014) (lf 6375989323) (lf 6375989323)) (node (lf 17114718443) (lf 1103500665089097736) (lf 17114718443) (lf 17114718443))) (node (node (lf 1433759) (lf 136348770959384) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 119859653066816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 1026937269984591930) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800631) (lf 1130514567479771162) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619768329) (lf 125351036928007) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216705583) (lf 8043600165833586163756) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612319) (lf 954873077937373256) (lf 140202699612319) (lf 140202699612319)) (node (lf 3547567) (lf 1103500667773452336) (lf 3547567) (lf 3547567))) (node (node (lf 12953329823) (lf 1035922479140667416) (lf 12953329823) (lf 12953329823)) (node (lf 13490495621) (lf 900819985864507444) (lf 13490495621) (lf 13490495621)) (node (lf 13208400238713586335782) (lf 1053965465221333078) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3391797) (lf 909801896888844296) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3285391) (lf 101166881570864) (lf 188423)) (node (lf 11068532859376786243596) (lf 109962706092076) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5839167571) (lf 8412616117599299239990) (lf 5839167571) (lf 5839167571)) (node (lf 16040927409) (lf 1130507969470382092) (lf 16040927409) (lf 16040927409))) (node (node (lf 10805715085) (lf 15301959780) (lf 10805715085) (lf 10805715085)) (node (lf 34638307680295) (lf 14227783764) (lf 34638307680295) (lf 34638307680295)) (node (lf 136354006204616) (lf 1144034160575987770) (lf 136354006204616) (lf 136354006204616)) (node (lf 136905775456441) (lf 137999447359520) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698143899) (lf 116554004594699) (lf 14698143899) (lf 14698143899)) (node (lf 1144019871287656606) (lf 8043645201829859950636) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 53332287299617) (lf 8486484168583169130568) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244303) (lf 134706147819630) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 1008906378532012056) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 139646432919604) (lf 1646665) (lf 1646665)) (node (lf 66527500755045) (lf 8634103167064992415834) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309887) (lf 7969759128750899150860) (lf 3309887) (lf 3309887)))) (node (node (node (lf 614411) (lf 3506553) (lf 972885277557784644) (lf 614411)) (node (lf 4228259887) (lf 14630469684) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 8412697182392592056374) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395718072385586) (lf 1130507970007253012) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 1116987274916986924) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 125358956118106) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 8043681241621995257920) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007725) (lf 1103500666968145956) (lf 1007725) (lf 1007725))) (node (node (lf 103364428988556) (lf 1117015860944044039) (lf 103364428988556) (lf 103364428988556)) (node (lf 869299194305118384) (lf 8265096202707324796972) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772459235) (lf 1008922871206690900) (lf 15772459235) (lf 15772459235)) (node (lf 3277083) (lf 1130534361910591562) (lf 3277083) (lf 3277083))) (node (node (lf 125905692565667) (lf 105558888153112) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143177) (lf 1144024264971190324) (lf 15638143177) (lf 15638143177)) (node (lf 1117020816129425608) (lf 9150639028225121796196) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260747) (lf 101165136740374) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 90117) (lf 3260753) (lf 7453250302382673575962) (lf 90117)) (node (lf 125355399856260) (lf 954873077803057176) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595131529) (lf 1035944469373550644) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076801067) (lf 138000521404464) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1155085) (lf 3391869) (lf 8560289157077627813956) (lf 1155085)) (node (lf 4228243495) (lf 16643981364) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726246480931749908) (lf 9150593966940080570422) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007219) (lf 1130534358286712852) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 105557411659787) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 125359358771296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331803290) (lf 954868679890862144) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056381) (lf 1130500274633703462) (lf 2056381) (lf 2056381))) (node (node (lf 4228128799) (lf 1117021358502264843) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 981879282807259180) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1144030862041071700) (lf 15504007331) (lf 15504007331)) (node (lf 3244321) (lf 1130525566756962392) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3473755) (lf 7969876233336327274528) (lf 1597579)) (node (lf 1035927981531652258) (lf 1144030862041055256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13624713357) (lf 1144037459110920244) (lf 13624713357) (lf 13624713357)) (node (lf 7315742765) (lf 1103478674856214536) (lf 7315742765) (lf 7315742765))) (node (node (lf 253959) (lf 94560952975371) (lf 253959) (lf 253959)) (node (lf 11215908654132681342992) (lf 14227767354) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348821) (lf 1144019866924613690) (lf 53332287348821) (lf 53332287348821)) (node (lf 958517) (lf 1130525562327777302) (lf 958517) (lf 958517))) (node (node (lf 84023517546408279848181766) (lf 100061329932299) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1581245) (lf 864785690750517292) (lf 1581245) (lf 1581245)) (node (lf 69825364451359) (lf 8412724209487914467392) (lf 69825364451359) (lf 69825364451359)) (node (lf 1148555359906676926) (lf 1130514568553513002) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 14966579351) (lf 15704342552) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 9371954890327439704108) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076773038304034852) (lf 8634112170965712289876) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375405) (lf 828753600028393480) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9463472261) (lf 3506533) (lf 909828290939273254) (lf 9463472261)) (node (lf 1417261) (lf 1144037459110920216) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 8043645207327418089526) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 1130534357481406472) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 475147) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 136352327729216) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 119852807929914) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130791) (lf 1130534358689366042) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945329673) (lf 136348770959418) (lf 48929945329673) (lf 48929945329673)) (node (lf 96114251527134608588390430) (lf 864785690750566444) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1144037465621381278) (lf 9150539933640156676168) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260681) (lf 134703329247300) (lf 3260681) (lf 3260681))) (node (node (lf 15101075617) (lf 116553870114840) (lf 15101075617) (lf 15101075617)) (node (lf 14295801989) (lf 1144014369366392884) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 1144039658134208598) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 8191327221019652587528) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205138888510980100) (lf 3391859) (lf 1044939579503476798) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 125355869110316) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107586627) (lf 8043735279319965663286) (lf 6107586627) (lf 6107586627)) (node (lf 1900720) (lf 1130525561656688652) (lf 1900720) (lf 1900720))) (node (node (lf 1204243) (lf 17046683655) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 128657088397396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52233044189211) (lf 1144037459110920250) (lf 52233044189211) (lf 52233044189211)) (node (lf 1121531563521802424) (lf 1130531060557086752) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12684894363) (lf 136348770959446) (lf 12684894363) (lf 12684894363)) (node (lf 35738356162593) (lf 7822320301741961707564) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101313240) (lf 8634085142770878251080) (lf 15101313240) (lf 15101313240)) (node (lf 3227925) (lf 1103500668712976446) (lf 3227925) (lf 3227925))) (node (node (lf 12013887651) (lf 105557411708952) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 1008911876090232884) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621361843598311496) (lf 9372063002007264231514) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3506497) (lf 828744804740546580) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155655) (lf 3391829) (lf 8560172040397571784730) (lf 155655)) (node (lf 56628540203047) (lf 1026930672914726936) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 123151745466420) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261609002) (lf 138003608412254) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1206988890464952330) (lf 3506557) (lf 1044957166320730192) (lf 1206988890464952330)) (node (lf 11879702695) (lf 109963377180726) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 9150611981338590085174) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023603) (lf 1130494776001740822) (lf 2023603) (lf 2023603))) (node (node (lf 46732801155093) (lf 5771788299) (lf 46732801155093) (lf 46732801155093)) (node (lf 136352328261814) (lf 139653010145376) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869909) (lf 8486457142587358347328) (lf 6241869909) (lf 6241869909)) (node (lf 69826975096895) (lf 1130514568285077542) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 6375596059) (lf 11543085080) (lf 6375596059) (lf 6375596059)) (node (lf 1614019) (lf 1116987273641639980) (lf 1614019) (lf 1614019)) (node (lf 57731139264549) (lf 8634058127770183745620) (lf 57731139264549) (lf 57731139264549)) (node (lf 3178789) (lf 1130534363252768862) (lf 3178789) (lf 3178789)))) (node (node (node (lf 873787397950750852) (lf 3211615) (lf 7969759141945038684196) (lf 873787397950750852)) (node (lf 58827831894059) (lf 126450683002904) (lf 58827831894059) (lf 58827831894059)) (node (lf 1654924) (lf 1144040757645852724) (lf 1654924) (lf 1654924)) (node (lf 61030076833871) (lf 1103486371437723656) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187979) (lf 5771558923) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 15435874362) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348809) (lf 1008916274136809530) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 1130493676758532122) (lf 2023543) (lf 2023543))) (node (node (lf 10604437650) (lf 105557411708939) (lf 10604437650) (lf 10604437650)) (node (lf 35738356244527) (lf 981879282806980652) (lf 35738356244527) (lf 35738356244527)) (node (lf 105785658228184424664121374) (lf 9371954901322555981888) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227907) (lf 1130531061228175402) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293663) (lf 94561892663320) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111478853827) (lf 9371972904725949218860) (lf 117111478853827) (lf 117111478853827)) (node (lf 1099005867797004452) (lf 9371999948313946046548) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3522861) (lf 101164197216264) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000375941) (lf 3424615) (lf 1044936279760633894) (lf 10000375941)) (node (lf 24741897609229) (lf 1117019159478976536) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 8633941017687197483062) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407411994831) (lf 1103469879031496716) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731785) (lf 14227767307) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 119860189937736) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 136347495612474) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577781943) (lf 1130496975696117792) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738740763) (lf 1116998270033264704) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117047) (lf 981879282807029804) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690051153) (lf 1026930672914841672) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195149) (lf 16845832272) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 136347495333912) (lf 2617548835) (lf 2617548835)) (node (lf 15503794371) (lf 5771837492) (lf 15503794371) (lf 15503794371)) (node (lf 15504007335) (lf 1144050653250650198) (lf 15504007335) (lf 15504007335)) (node (lf 3391803) (lf 7010456379322219577356) (lf 3391803) (lf 3391803)))) (node (node (node (lf 109960827576452) (lf 3539315) (lf 1071967774337515594) (lf 109960827576452)) (node (lf 846773498580123812) (lf 139649520484396) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569923) (lf 981884780365398070) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 1130491477332590612) (lf 974899) (lf 974899))) (node (node (lf 1812127763) (lf 94567328596012) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 15033172054) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 1117019159478976570) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040507) (lf 1130500274499485732) (lf 1040507) (lf 1040507))) (node (node (lf 10805747853) (lf 1053962166686400523) (lf 10805747853) (lf 10805747853)) (node (lf 106115691421873) (lf 8412616112101741101100) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101264032) (lf 8634103157169387765832) (lf 15101264032) (lf 15101264032)) (node (lf 3227927) (lf 1130534361105285182) (lf 3227927) (lf 3227927))) (node (node (lf 29140078338083) (lf 123151745237016) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729796874249) (lf 954873077803057204) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016103) (lf 9371972933313251541088) (lf 16712016103) (lf 16712016103)) (node (lf 3227973) (lf 855785094202769428) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3539285) (lf 8191093047033168429088) (lf 548899)) (node (lf 10847144912193109417990) (lf 1144024264971190296) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175328519692063694858) (lf 1008926169741606964) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407411962027) (lf 1130485978969063432) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11611021453) (lf 3408255) (lf 11611021453) (lf 11611021453)) (node (lf 12819226795) (lf 123157516910646) (lf 12819226795) (lf 12819226795)) (node (lf 9002984002601856041108) (lf 9372062982216054931510) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1859795) (lf 138001058545686) (lf 1859795) (lf 1859795))) (node (node (lf 14295408773) (lf 125351036878859) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115755) (lf 139653278580836) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690034775) (lf 981890277923536960) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544902398014) (lf 1103509463195516966) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805829787) (lf 12885426200) (lf 10805829787) (lf 10805829787)) (node (lf 1663171) (lf 8486484153190006341676) (lf 1663171) (lf 1663171)) (node (lf 59930430971941) (lf 8486511196778003169364) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260711) (lf 828744803935240200) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 972878685588357156) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 1008926169741606936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 100061329965110) (lf 5436465227) (lf 5436465227)) (node (lf 13503516619794991923246) (lf 1130514566271811592) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 125351036649479) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 109964048269376) (lf 12953460909) (lf 12953460909)) (node (lf 48934106505241) (lf 116554004594746) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121147447) (lf 134702523695130) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768341) (lf 119852807700491) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956087) (lf 819749694074175532) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862863) (lf 9371981922920320254016) (lf 140202833862863) (lf 140202833862863)) (node (lf 3318163) (lf 1130514568956166192) (lf 3318163) (lf 3318163))) (node (node (lf 10625756950164884619280) (lf 981879282806915096) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377182403) (lf 9371999926323713490988) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365607) (lf 1117012562409111638) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260721) (lf 7969876220142187741192) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221666949) (lf 3391851) (lf 972878685991010346) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 100067101294636) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644407632502259728) (lf 900819986804178998) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140203773452495) (lf 1130496974353940492) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436088337) (lf 15033171975) (lf 5436088337) (lf 5436088337)) (node (lf 11363716796102272647188) (lf 128656283091016) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1117015867454554312) (lf 1035947767908483130) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1693419988264583256) (lf 1130507970812559392) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10404369013426501148682) (lf 1117002666804314119) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 140200551833759) (lf 1116987273641410604) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332689952801) (lf 1144024264971305032) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326221) (lf 138003608961118) (lf 3326221) (lf 3326221))) (node (node (lf 3422904355) (lf 954863182198259736) (lf 3422904355) (lf 3422904355)) (node (lf 15436677314) (lf 126450682773556) (lf 15436677314) (lf 15436677314)) (node (lf 16577781927) (lf 9150593986731289870426) (lf 16577781927) (lf 16577781927)) (node (lf 3211583) (lf 7969732107153134878732) (lf 3211583) (lf 3211583)))) (node (node (node (lf 106507) (lf 3424633) (lf 1071975470918910040) (lf 106507)) (node (lf 1433647) (lf 13422362676) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 1116992771199778870) (lf 51132995624981) (lf 51132995624981)) (node (lf 811091) (lf 1130496974890811412) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 1053936877918584839) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 16643981398) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 1144050653250650170) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089211) (lf 1103489671851704356) (lf 2089211) (lf 2089211))) (node (node (lf 87971266199692) (lf 1144034160575987723) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115557171377) (lf 9371846803936382615596) (lf 106115557171377) (lf 106115557171377)) (node (lf 7181492323) (lf 9371999941716876279880) (lf 7181492323) (lf 7181492323)) (node (lf 3162395) (lf 1103500669518282826) (lf 3162395) (lf 3162395))) (node (node (lf 55528357404677) (lf 139646432919576) (lf 55528357404677) (lf 55528357404677)) (node (lf 14564270277) (lf 1026930672914726964) (lf 14564270277) (lf 14564270277)) (node (lf 15638241481) (lf 9371999954911015813216) (lf 15638241481) (lf 15638241481)) (node (lf 3162443) (lf 7969732112650693017622) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 828759099197227040) (lf 1335429)) (node (lf 127005875364007) (lf 1026937269984591896) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504387) (lf 1144034160575987764) (lf 14698504387) (lf 14698504387)) (node (lf 1126030764498763946) (lf 1103472077786349576) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 1417357) (lf 3539327) (lf 1417357) (lf 1417357)) (node (lf 16040583343) (lf 136351656640566) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856315822162) (lf 1026926274868150330) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2007157) (lf 134700241387542) (lf 2007157) (lf 2007157))) (node (node (lf 47830836387863) (lf 139647305891892) (lf 47830836387863) (lf 47830836387863)) (node (lf 11585104751532957909018) (lf 136355146301546) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701903) (lf 8265123235300205346880) (lf 69825498701903) (lf 69825498701903)) (node (lf 140203773386943) (lf 134702523826218) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671579287) (lf 14630469656) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 8412724198492798189612) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 8486529211176512684116) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195179) (lf 828750301493461000) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3375461) (lf 828755801064947750) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 1026943867054456856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 1053942375476838454) (lf 7449731147) (lf 7449731147)) (node (lf 16040943823) (lf 1130522262853320712) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695903) (lf 11543085063) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 123158187999296) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1035944469373550650) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986798679) (lf 137999044706330) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233367) (lf 125351036928011) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216672815) (lf 8264961094718503436332) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144037465621479630) (lf 8043735289215570313288) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3383707) (lf 1130525564072607792) (lf 3383707) (lf 3383707))) (node (node (lf 15100813471) (lf 1053936877918584856) (lf 15100813471) (lf 15100813471)) (node (lf 125908377215173) (lf 100061329932340) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257891) (lf 1117015860944044118) (lf 15638257891) (lf 15638257891)) (node (lf 3424565) (lf 8560199052099731406856) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3309935) (lf 882809992917844030) (lf 319495)) (node (lf 97318390292645) (lf 116559775957036) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 8486403093894271664182) (lf 6107603027) (lf 6107603027)) (node (lf 1949928) (lf 1130514566540247052) (lf 1949928) (lf 1949928))) (node (node (lf 11879456909) (lf 15435874315) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 119860995244116) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354476007624) (lf 1026943867054456890) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905775325369) (lf 1103500666699710496) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698111123) (lf 981901273039798283) (lf 14698111123) (lf 14698111123)) (node (lf 1144019871287591070) (lf 8412580083304722071596) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12986944728738600517712) (lf 8634058121173113978952) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260687) (lf 138004682702958) (lf 3260687) (lf 3260687))) (node (node (lf 15235063971) (lf 1026920777309929496) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 900825483422728244) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498697) (lf 9150612001129799385178) (lf 57731273498697) (lf 57731273498697)) (node (lf 3350935) (lf 7969786150348663422988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155211) (lf 3539321) (lf 999906875724660804) (lf 1155211)) (node (lf 7449485359) (lf 15033172020) (lf 7449485359) (lf 7449485359)) (node (lf 51132995510293) (lf 8486484158687564480566) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023669) (lf 1130514567077117972) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 1144008871808172043) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 126458467762266) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 8265042170506912530496) (lf 122610245001371) (lf 122610245001371)) (node (lf 1007709) (lf 1130525563267301412) (lf 1007709) (lf 1007709))) (node (node (lf 103364831641740) (lf 1117015862219309152) (lf 103364831641740) (lf 103364831641740)) (node (lf 869299194305118368) (lf 8412670155297269645356) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789635) (lf 1026937269984608340) (lf 15369789635) (lf 15369789635)) (node (lf 3293467) (lf 134704670638160) (lf 3293467) (lf 3293467))) (node (node (lf 125905692565637) (lf 981890277923356696) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270217) (lf 116554004594740) (lf 14564270217) (lf 14564270217)) (node (lf 1925227) (lf 9371999957110039068772) (lf 1925227) (lf 1925227)) (node (lf 3342667) (lf 972878684648833046) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 101165405175834) (lf 155653)) (node (lf 125355869642884) (lf 109956934729752) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107668906121) (lf 1117009263874179124) (lf 128107668906121) (lf 128107668906121)) (node (lf 61030076604459) (lf 138001460928574) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 1044946171204337738) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 17046683700) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400518164) (lf 9371954895824997842998) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056439) (lf 1130488178931875862) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 105562444922932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 126458870415456) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126020317460381850) (lf 8043735284817523802176) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2007229) (lf 134702523793446) (lf 2007229) (lf 2007229))) (node (node (lf 6375612447) (lf 1144042956669141003) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 1008900880974135340) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 8265123246295321624660) (lf 15772442819) (lf 15772442819)) (node (lf 3277089) (lf 1103509466550960216) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3490139) (lf 8191237162221244547104) (lf 1335443)) (node (lf 1400875) (lf 119852807929880) (lf 1400875) (lf 1400875)) (node (lf 1654980) (lf 1117018059967332404) (lf 1654980) (lf 1654980)) (node (lf 7315693613) (lf 1130500272620437512) (lf 7315693613) (lf 7315693613))) (node (node (lf 385055) (lf 9328558104) (lf 385055) (lf 385055)) (node (lf 1369121227842879504) (lf 14630469690) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48934106603593) (lf 954873077803057210) (lf 48934106603593) (lf 48934106603593)) (node (lf 2040053) (lf 1103509462121775126) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279781031942) (lf 981884783653765174) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548461) (lf 900814488306352172) (lf 1548461) (lf 1548461)) (node (lf 69825364418639) (lf 8486511185782886891584) (lf 69825364418639) (lf 69825364418639)) (node (lf 3187075) (lf 138000118448170) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 16643981336) (lf 14966841503) (lf 14966841503)) (node (lf 11953868501719538221060) (lf 8486529189186280128556) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108474425541) (lf 9150621005030519259220) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391789) (lf 6494019600652427411464) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3539301) (lf 101166210482214) (lf 10000343173)) (node (lf 26941055131685) (lf 1053967664244621336) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827023) (lf 8265006136212335362102) (lf 1827023) (lf 1827023)) (node (lf 17114718415) (lf 1130484879725854732) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731789) (lf 12885426183) (lf 2214731789) (lf 2214731789)) (node (lf 3959840803) (lf 139650862661696) (lf 3959840803) (lf 3959840803)) (node (lf 53332287234073) (lf 123151745466426) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712130743) (lf 1103472079396962336) (lf 16712130743) (lf 16712130743))) (node (node (lf 48930482233353) (lf 139646432919563) (lf 48930482233353) (lf 48930482233353)) (node (lf 96114251522628260181950494) (lf 900814488306401324) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144036915530023070) (lf 9371900862525073948744) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293449) (lf 134703731900490) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454609) (lf 5771788312) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369543813) (lf 105557411708980) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 1117019159478976598) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 8560262102494514708488) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205143287027277830) (lf 3424627) (lf 972885284000301124) (lf 9740205143287027277830)) (node (lf 97318390243469) (lf 126455380754476) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 8265096208204882935862) (lf 14698586323) (lf 14698586323)) (node (lf 1007735) (lf 1130534357749841932) (lf 1007735) (lf 1007735))) (node (node (lf 1543675923) (lf 17046683659) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 136353669906516) (lf 105015777091763) (lf 105015777091763)) (node (lf 51133398212635) (lf 1035953265466703930) (lf 51133398212635) (lf 51133398212635)) (node (lf 9187586568371679461560) (lf 1130534359092019232) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10403094669) (lf 139646433148939) (lf 10403094669) (lf 10403094669)) (node (lf 175926223028272) (lf 900814489246040108) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709958062240) (lf 9150593976835685220424) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277077) (lf 1130525565012131902) (lf 3277077) (lf 3277077))) (node (node (lf 15235113123) (lf 109955995090968) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 1026926274868150324) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257893) (lf 8486529217773582450784) (lf 15638257893) (lf 15638257893)) (node (lf 3522881) (lf 828750302298767380) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548871) (lf 3424597) (lf 1044919782925271066) (lf 548871)) (node (lf 10846928735012479320070) (lf 1035937872303685656) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 125351037157428) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288167125515646877738) (lf 138004682154094) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1206988890464952324) (lf 3539325) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 12819243183) (lf 116560447045686) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 9371972910223507357750) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056419) (lf 1130496975025029142) (lf 2056419) (lf 2056419))) (node (node (lf 46732801122309) (lf 9328836660) (lf 46732801122309) (lf 46732801122309)) (node (lf 16644513974) (lf 126459138850916) (lf 16644513974) (lf 16644513974)) (node (lf 6510321749) (lf 8634031095177303195712) (lf 6510321749) (lf 6510321749)) (node (lf 69826438225983) (lf 134701315129382) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112407) (lf 426008) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 1144008871808516140) (lf 13624713411) (lf 13624713411)) (node (lf 59930162520101) (lf 9150566961834990714964) (lf 59930162520101) (lf 59930162520101)) (node (lf 3227941) (lf 1130534363923857512) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3277151) (lf 7969786163542802956324) (lf 1089541)) (node (lf 58827831861283) (lf 128649974693912) (lf 58827831861283) (lf 58827831861283)) (node (lf 13557596300) (lf 1144050653250650164) (lf 13557596300) (lf 13557596300)) (node (lf 69826438324303) (lf 1130507969201946632) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302673) (lf 9328836632) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 15704342586) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769431) (lf 1026930672914726970) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523817079) (lf 1130494776270176282) (lf 8523817079) (lf 8523817079))) (node (node (lf 12215050386) (lf 109955995090955) (lf 12215050386) (lf 12215050386)) (node (lf 35738356244511) (lf 1026915279751774252) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195727) (lf 8486529200181396406336) (lf 123710025195727) (lf 123710025195727)) (node (lf 3252619) (lf 1130534359763107882) (lf 3252619) (lf 3252619))) (node (node (lf 53328528744465) (lf 900814488306286616) (lf 53328528744465) (lf 53328528744465)) (node (lf 125907571876035) (lf 8634112148975479734316) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099004218327990436) (lf 9372062998708729348180) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3178801) (lf 972878683709308936) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 1071957877524906022) (lf 11074117765)) (node (lf 59926403964965) (lf 1117021358502264856) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396644407632502259728) (lf 9150449851752004452406) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 131407411994799) (lf 1130491476795719692) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473609) (lf 704523) (lf 3288473609) (lf 3288473609)) (node (lf 100067571941522) (lf 123158724870216) (lf 100067571941522) (lf 100067571941522)) (node (lf 136904298930389) (lf 139646433148986) (lf 136904298930389) (lf 136904298930389)) (node (lf 2039929) (lf 1130500274231050272) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707987) (lf 1144019866924613643) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200686117039) (lf 1026915279751823404) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690051105) (lf 1035937872303800392) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244301) (lf 134704671424600) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 100059450884120) (lf 2885984291) (lf 2885984291)) (node (lf 15503843529) (lf 119852807700532) (lf 15503843529) (lf 15503843529)) (node (lf 16577847527) (lf 8412724223781565628506) (lf 16577847527) (lf 16577847527)) (node (lf 3440955) (lf 7453178237092054122508) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13422895236) (lf 3252619) (lf 118759604551760) (lf 13422895236)) (node (lf 846773498580123788) (lf 12214255668) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569875) (lf 1008906378532274230) (lf 14698569875) (lf 14698569875)) (node (lf 1007715) (lf 1103472078591655956) (lf 1007715) (lf 1007715))) (node (node (lf 5570224147) (lf 954857684640038919) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 15301640278) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 1144040757645852730) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007723) (lf 134702523777060) (lf 1007723) (lf 1007723))) (node (node (lf 12684894357) (lf 1053962168901124186) (lf 12684894357) (lf 12684894357)) (node (lf 106115691389105) (lf 8486403088396713525292) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 9150611991234194735176) (lf 1859683) (lf 1859683)) (node (lf 3277079) (lf 1130514570298343492) (lf 3277079) (lf 3277079))) (node (node (lf 55528894275619) (lf 125351036928024) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333745161) (lf 109956934729780) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257865) (lf 8634112177562782056544) (lf 15638257865) (lf 15638257865)) (node (lf 3260741) (lf 101165002522644) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 828753601639006240) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 116554004594712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 1026940568519524404) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411765419) (lf 1130488177992351752) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 11610988677) (lf 3441023) (lf 11610988677) (lf 11610988677)) (node (lf 16040452267) (lf 125356540198966) (lf 16040452267) (lf 16040452267)) (node (lf 1098995421161226388) (lf 900825483422728250) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1859763) (lf 1130507970141470742) (lf 1859763) (lf 1859763))) (node (node (lf 116558232961156) (lf 136347495333899) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 128658296356966) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 1008911876090413120) (lf 53332690034767) (lf 53332690034767)) (node (lf 14093884496544365527102) (lf 1130531060959739942) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805829783) (lf 13422362648) (lf 10805829783) (lf 10805829783)) (node (lf 1728707) (lf 8634058105779951190060) (lf 1728707) (lf 1728707)) (node (lf 57731139018789) (lf 8634085149367948017748) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 7231817306008113594376) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 999900283352629284) (lf 4630585349)) (node (lf 129204361732267) (lf 1026940568519524376) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 981884780365168694) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 134699301863432) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 125351036649483) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 116561118134336) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882073) (lf 981901273039798330) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800679) (lf 138001058578458) (lf 8523800679) (lf 8523800679))) (node (node (lf 13745439023113) (lf 119856096297018) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576148527) (lf 7084369473998944649260) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862815) (lf 9371999937318829768768) (lf 140202833862815) (lf 140202833862815)) (node (lf 3449251) (lf 134701986218032) (lf 3449251) (lf 3449251))) (node (node (lf 10625756967207516225552) (lf 1008900880973791256) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14295834821) (lf 9372062976718496792620) (lf 14295834821) (lf 14295834821)) (node (lf 65428391780391) (lf 1026943867054456918) (lf 65428391780391) (lf 65428391780391)) (node (lf 3309873) (lf 8191237149027105013768) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3441003) (lf 8560199070791429079082) (lf 13221798021)) (node (lf 11068532859376786292748) (lf 11543199788) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1513262256791027728) (lf 8043681236124437119030) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 140203773452463) (lf 1130500272888872972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436219409) (lf 15033171979) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461588500) (lf 136352864600136) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123159866671304) (lf 1053962166686400570) (lf 123159866671304) (lf 123159866671304)) (node (lf 1693419988130267224) (lf 1130514567882424352) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 85232590957989897410068490) (lf 1117002666804314123) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144030826654) (lf 1144008871808286764) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332555800609) (lf 8265123239698251857992) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162383) (lf 134705745166440) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 100061329932312) (lf 11208532131) (lf 11208532131)) (node (lf 15436726472) (lf 128649974464564) (lf 15436726472) (lf 15436726472)) (node (lf 9076870068535266394278) (lf 9371954915616207143002) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244351) (lf 828753600296828940) (lf 3244351) (lf 3244351)))) (node (node (node (lf 221195) (lf 3449251) (lf 909834882237677636) (lf 221195)) (node (lf 3288719403) (lf 14227767348) (lf 3288719403) (lf 3288719403)) (node (lf 51133264076869) (lf 1144014369366655030) (lf 51133264076869) (lf 51133264076869)) (node (lf 811059) (lf 134702523645972) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 1116987273641295879) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 17046683734) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584816600607743361050) (lf 7822320312737077985344) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056427) (lf 1130514568150859812) (lf 2056427) (lf 2056427))) (node (node (lf 103364831690900) (lf 1144034161448697946) (lf 103364831690900) (lf 103364831690900)) (node (lf 106115557105825) (lf 954857684774584364) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024067) (lf 9372062992111659581512) (lf 6913024067) (lf 6913024067)) (node (lf 3195163) (lf 1130525565817438282) (lf 3195163) (lf 3195163))) (node (node (lf 55528894275589) (lf 900825483422728216) (lf 55528894275589) (lf 55528894275589)) (node (lf 15638012101) (lf 1035937872303685684) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899593) (lf 9372063005305799114848) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195211) (lf 828753600967917590) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 855785095008075808) (lf 1597573)) (node (lf 100067236438178) (lf 1035944469373550616) (lf 100067236438178) (lf 100067236438178)) (node (lf 15772246211) (lf 1026943867054456884) (lf 15772246211) (lf 15772246211)) (node (lf 1126030764498567338) (lf 1130493675550572552) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 253969) (lf 196615) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 139650191573046) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1035933474257109050) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991349) (lf 137998776270870) (lf 991349) (lf 991349))) (node (node (lf 47832447000599) (lf 100059450884107) (lf 47832447000599) (lf 47832447000599)) (node (lf 11585104751532957843482) (lf 139653681234026) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52232909938767) (lf 8412697187890150195264) (lf 52232909938767) (lf 52232909938767)) (node (lf 1148555360443678942) (lf 138001058709546) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12819095707) (lf 15033171992) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 8486511174787770613804) (lf 1613893) (lf 1613893)) (node (lf 107598382910851810972958756) (lf 8634103163766457532500) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3244331) (lf 828752500516749320) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3391845) (lf 828759099599880230) (lf 2483200005)) (node (lf 1053937981860438154) (lf 1035951066443415576) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7449862223) (lf 1116992771199549494) (lf 7449862223) (lf 7449862223)) (node (lf 16040943791) (lf 1130525561388253192) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695919) (lf 11543085067) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 125357211287616) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 1053958868151468090) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986798647) (lf 1130525562596212762) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346057) (lf 128649974464519) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823216672799) (lf 8412535047308448284716) (lf 69823216672799) (lf 69823216672799)) (node (lf 1008928926708908190) (lf 8265096218100487585864) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178761) (lf 1130534360165761072) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454623) (lf 1116987273641295896) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 981884780365135924) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643239) (lf 1144037459110920278) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473717) (lf 972852292208951304) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122313) (lf 3342703) (lf 104465953325118) (lf 1122313)) (node (lf 103915728511147) (lf 11543429164) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107619411) (lf 9150485880549023481910) (lf 6107619411) (lf 6107619411)) (node (lf 15973810352) (lf 134699570298892) (lf 15973810352) (lf 15973810352))) (node (node (lf 10805715081) (lf 15704612970) (lf 10805715081) (lf 10805715081)) (node (lf 65425170161703) (lf 123159530176596) (lf 65425170161703) (lf 65425170161703)) (node (lf 1117015867454554312) (lf 1035951066443415610) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136904835801273) (lf 1130522264463933472) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 981871590588432522) (lf 1026937269984591879) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9371810785588483047582) (lf 8633941012189639344172) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12986944728738600517664) (lf 9150566955237920948296) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293455) (lf 1130511271360757822) (lf 3293455) (lf 3293455))) (node (node (lf 11476983971) (lf 1053942375476805656) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 954868679756480564) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 9371972930014716657754) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375425) (lf 855785093665898508) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1269899) (lf 3187075) (lf 1044942872669454404) (lf 1269899)) (node (lf 3154468903) (lf 15301640244) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400632900) (lf 9150566945342316298294) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056437) (lf 1130525562193559572) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 100059182432267) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 128657491050586) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 8412616123096857378880) (lf 120410684874907) (lf 120410684874907)) (node (lf 958557) (lf 1103509463061299236) (lf 958557) (lf 958557))) (node (node (lf 1302559) (lf 1144037459110920203) (lf 1302559) (lf 1302559)) (node (lf 869299194305052832) (lf 8634031084182186917932) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15369789603) (lf 1035944469373567060) (lf 15369789603) (lf 15369789603)) (node (lf 3326235) (lf 138003608223824) (lf 3326235) (lf 3326235))) (node (node (lf 94569074278532) (lf 1026926274868150296) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638012041) (lf 981901273039798324) (lf 15638012041) (lf 15638012041)) (node (lf 61030211084363) (lf 137997837049864) (lf 61030211084363) (lf 61030211084363)) (node (lf 3178833) (lf 1044936278686892054) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 972878684917268506) (lf 286725)) (node (lf 1368103) (lf 981894675969933336) (lf 1368103) (lf 1368103)) (node (lf 1044953874296242312) (lf 1144030862041055284) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 58830516477995) (lf 138001863581764) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1206973497100812292) (lf 3441021) (lf 999917870841004112) (lf 1206973497100812292)) (node (lf 7449600047) (lf 12214288438) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 8486529194683838267446) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023651) (lf 1130491477466808342) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 109955995041803) (lf 1220629) (lf 1220629)) (node (lf 12886417590) (lf 128657893703776) (lf 12886417590) (lf 12886417590)) (node (lf 9224371956382669815962) (lf 8265096213702441074752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16779215036) (lf 138001058676774) (lf 16779215036) (lf 16779215036))) (node (node (lf 2080595991) (lf 1144050653250650119) (lf 2080595991) (lf 2080595991)) (node (lf 5570601027) (lf 1026915279752052780) (lf 5570601027) (lf 5570601027)) (node (lf 15772442787) (lf 8412697198885266473044) (lf 15772442787) (lf 15772442787)) (node (lf 3293473) (lf 1130534362850115672) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597587) (lf 3539291) (lf 8191327234213792120864) (lf 1597587)) (node (lf 58827026571307) (lf 123151745466392) (lf 58827026571307) (lf 58827026571307)) (node (lf 13557596300) (lf 1144039658134208564) (lf 13557596300) (lf 13557596300)) (node (lf 1957999) (lf 134702523547656) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 3892510731) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 15033172026) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882133) (lf 109956934729786) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007269) (lf 1130534358420930582) (lf 2007269) (lf 2007269))) (node (node (lf 100615985488019) (lf 1026920777309929479) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 954857684640104492) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 8634085138372831739968) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195139) (lf 1130525563669954602) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627843104918) (lf 17046683672) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940565910847266820) (lf 8634103141776224976940) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 128108474179749) (lf 9371981933915436531796) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440941) (lf 855785093397463048) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 972878685722574886) (lf 11074084997)) (node (lf 26941055131661) (lf 1117018059967332376) (lf 26941055131661) (lf 26941055131661)) (node (lf 1958095) (lf 8412580088802280210486) (lf 1958095) (lf 1958095)) (node (lf 17114718383) (lf 1130485979237498892) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 12885426187) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 116561655005256) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769369) (lf 125351037157434) (lf 66526963769369) (lf 66526963769369)) (node (lf 17114783975) (lf 1130493677161185312) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573015638421438472) (lf 139647305891898) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691372719) (lf 954857684640153644) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 981894675970048072) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 138002266783818) (lf 3326217) (lf 3326217))) (node (node (lf 1008911880453079184) (lf 123151745187864) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182341) (lf 109955995090996) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911075) (lf 1144040757645852758) (lf 16040911075) (lf 16040911075)) (node (lf 3522871) (lf 8560289124092278980616) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9664798852) (lf 3473779) (lf 111063023091786) (lf 9664798852)) (node (lf 103915728511117) (lf 128654404042796) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 8412670160794827784246) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 1103464382010146836) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 94561892663303) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 139652204838996) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905995) (lf 1053967664244621370) (lf 52232909905995) (lf 52232909905995)) (node (lf 1121530463204868280) (lf 1103475378200330276) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12684845205) (lf 1008926172627337306) (lf 12684845205) (lf 12684845205)) (node (lf 175926223028256) (lf 8043681230626878980140) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101313184) (lf 9371954905720602493000) (lf 15101313184) (lf 15101313184)) (node (lf 3162391) (lf 1103509464806129726) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 5771837464) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333810761) (lf 1035933474257109044) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835916005) (lf 8634103170363527299168) (lf 136904835916005) (lf 136904835916005)) (node (lf 3547567) (lf 828752501322055700) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286739) (lf 3473749) (lf 828752502127362080) (lf 286739)) (node (lf 10847144907794593103878) (lf 1053952271081603096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256455500754599946) (lf 136347495612468) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 109412288176132714901618730) (lf 1130480481410842632) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 11611021453) (lf 3359103) (lf 11611021453) (lf 11611021453)) (node (lf 16040468655) (lf 12214517814) (lf 16040468655) (lf 16040468655)) (node (lf 1098997070630109380) (lf 9371981917422762115126) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056403) (lf 1130500273559961622) (lf 2056403) (lf 2056403))) (node (node (lf 10182981044251920580612) (lf 119852807651339) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136352328261814) (lf 128658162139236) (lf 136352328261814) (lf 136352328261814)) (node (lf 1567305453124927572) (lf 9150539929242110165056) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 14093884496544902529118) (lf 137999850012710) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375596055) (lf 12214255640) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 8265123224305089069100) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 9371927890719907987540) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162407) (lf 828743704423596040) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3318163) (lf 855785095276511268) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 136347495612440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1605772) (lf 864791188308705334) (lf 1605772) (lf 1605772)) (node (lf 69826438291535) (lf 1103489669972656136) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433745) (lf 119852807421963) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 16643981370) (lf 12953460911) (lf 12953460911)) (node (lf 53332287348761) (lf 1117002666804314170) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147495) (lf 1130496975293464602) (lf 8121147495) (lf 8121147495))) (node (node (lf 12215107735) (lf 116553870163979) (lf 12215107735) (lf 12215107735)) (node (lf 69823350956091) (lf 1116987273641361452) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862875) (lf 8634103152771341254720) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260675) (lf 1130507971886301232) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293657) (lf 954857684640038936) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295802051) (lf 9371981911925203976236) (lf 14295802051) (lf 14295802051)) (node (lf 1099005867796758692) (lf 1008926169741606998) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211569) (lf 7453367386077380771848) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 7969786166841337839658) (lf 13221601413)) (node (lf 26941055082509) (lf 1144050653250650136) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513254010252492816) (lf 9371810780636921724982) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 140203773485263) (lf 1130493675819008012) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5435957257) (lf 14630469643) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461703204) (lf 125357748158536) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136903762026697) (lf 1008926169741606970) (lf 136903762026697) (lf 136903762026697)) (node (lf 13872496543863466164312) (lf 134702523744288) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10404224882845061103626) (lf 109960491614280) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200686117023) (lf 1035922479140782124) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018385) (lf 1053952271081717832) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260685) (lf 138003206307928) (lf 3260685) (lf 3260685))) (node (node (lf 6644080675) (lf 864791188308672536) (lf 6644080675) (lf 6644080675)) (node (lf 13826064578) (lf 123151745237044) (lf 13826064578) (lf 13826064578)) (node (lf 135805726941351) (lf 8486511200076538052698) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473723) (lf 8191048000041778364428) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13422952585) (lf 3375481) (lf 122058139484240) (lf 13422952585)) (node (lf 846771849111306380) (lf 475188) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 1026920777310191670) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 1130493676355878932) (lf 1007699) (lf 1007699))) (node (node (lf 3422773267) (lf 981879282806915079) (lf 3422773267) (lf 3422773267)) (node (lf 105015642841255) (lf 15435874390) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961290) (lf 1117021358502264890) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007707) (lf 138001058660388) (lf 1007707) (lf 1007707))) (node (node (lf 12684894349) (lf 1117012562409111563) (lf 12684894349) (lf 12684894349)) (node (lf 106115691389089) (lf 8633977040986658373676) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 9371972920119112007752) (lf 6913040483) (lf 6913040483)) (node (lf 3293463) (lf 134703328395332) (lf 3293463) (lf 3293463))) (node (node (lf 29140078338053) (lf 128649974464536) (lf 29140078338053) (lf 29140078338053)) (node (lf 12101532535098593321028) (lf 981894675969933364) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 136904835915977) (lf 9371981940512506298464) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342661) (lf 972878684514615316) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 747685504442744864) (lf 1138821)) (node (lf 100617059360931) (lf 981901273039798296) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698537163) (lf 1035947767908483124) (lf 14698537163) (lf 14698537163)) (node (lf 129207851638955) (lf 1103469878763061256) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1155205) (lf 3473791) (lf 1155205) (lf 1155205)) (node (lf 12819226791) (lf 126456051843126) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070629994644) (lf 105558888153146) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1728691) (lf 1103492969447112726) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 136348770959412) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 136354877866086) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 1026926274868330560) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204310388959) (lf 1130534359494672422) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12819112095) (lf 14227767320) (lf 12819112095) (lf 12819112095)) (node (lf 1859779) (lf 9150566939844758159404) (lf 1859779) (lf 1859779)) (node (lf 59930162274341) (lf 9150593983432754987092) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326247) (lf 693629114774667272) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 7969849213937586257956) (lf 1409392645)) (node (lf 129204227498147) (lf 1117012562409111576) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449747535) (lf 1026920777309962294) (lf 7449747535) (lf 7449747535)) (node (lf 16040943847) (lf 137997836746760) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695883) (lf 136347495104523) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 12885606464) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 1008922871206674490) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523800663) (lf 1130507970409906202) (lf 8523800663) (lf 8523800663))) (node (node (lf 48929945346069) (lf 123154631229498) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823216705591) (lf 7379517379178834346028) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612367) (lf 9372062987713613070400) (lf 140202699612367) (lf 140202699612367)) (node (lf 3514795) (lf 138000521101360) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919787536) (lf 1026915279751708696) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15369576645) (lf 864791188308672564) (lf 15369576645) (lf 15369576645)) (node (lf 13208400242012188368994) (lf 1035951066443415638) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3375413) (lf 8560172030501967134728) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73735) (lf 3457387) (lf 855785096081817648) (lf 73735)) (node (lf 11068532857727317475340) (lf 105564659515436) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728595) (lf 8265042165009354391606) (lf 1728595) (lf 1728595)) (node (lf 9372022478413690945710) (lf 134702523580428) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9731940489) (lf 15301640203) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 139651399532616) (lf 1499191) (lf 1499191)) (node (lf 136354476007636) (lf 1117012562409111610) (lf 136354476007636) (lf 136354476007636)) (node (lf 136905775456473) (lf 134700912476192) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10671579283) (lf 1117002668079775816) (lf 10671579283) (lf 10671579283)) (node (lf 1144019871287656622) (lf 7379562415175108132908) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 53332555735073) (lf 8412697192288196706376) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211535) (lf 138004280049768) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 981884780365135896) (lf 11476967587) (lf 11476967587)) (node (lf 15436726466) (lf 136347495383092) (lf 15436726466) (lf 15436726466)) (node (lf 1908841) (lf 8486529214475047567450) (lf 1908841) (lf 1908841)) (node (lf 3277119) (lf 7453250294686092181516) (lf 3277119) (lf 3277119)))) (node (node (node (lf 352267) (lf 3473785) (lf 8560199085085080240196) (lf 352267)) (node (lf 3288719399) (lf 704564) (lf 3288719399) (lf 3288719399)) (node (lf 51133264076821) (lf 8265123229802647207990) (lf 51133264076821) (lf 51133264076821)) (node (lf 679987) (lf 138001058529300) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 1116987273641295883) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 123159932829786) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066955) (lf 900825484362317888) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056411) (lf 134701180911652) (lf 2056411) (lf 2056411))) (node (node (lf 103364831690892) (lf 1026943867054456839) (lf 103364831690892) (lf 103364831690892)) (node (lf 106115288670369) (lf 8043735273822407524396) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 981901273039814740) (lf 15504023779) (lf 15504023779)) (node (lf 3244315) (lf 1130531063375659082) (lf 3244315) (lf 3244315))) (node (node (lf 10773348923200854310916) (lf 954868679756480536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495625) (lf 1117002666804314164) (lf 13490495625) (lf 13490495625)) (node (lf 16712016073) (lf 9371981942711529554020) (lf 16712016073) (lf 16712016073)) (node (lf 3244363) (lf 855785094336987158) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 101165807829024) (lf 1204363)) (node (lf 126455515504802) (lf 1053958868151468056) (lf 126455515504802) (lf 126455515504802)) (node (lf 15772377291) (lf 1035951066443415604) (lf 15772377291) (lf 15772377291)) (node (lf 1126029114627145898) (lf 1130494775062216712) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 253963) (lf 196619) (lf 253963) (lf 253963)) (node (lf 35737416622125) (lf 12885426234) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104419557713788950) (lf 1053947873035026490) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 958565) (lf 1103500666028621846) (lf 958565) (lf 958565))) (node (node (lf 84022336846697872777953286) (lf 864791188308672523) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104749883086422042) (lf 139654620758136) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451415) (lf 9150566950839874437184) (lf 69825364451415) (lf 69825364451415)) (node (lf 1148555360443678910) (lf 1130507971483648042) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14966579355) (lf 15301640216) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 8634085127377715462188) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678058756990325784612) (lf 9150611997831264501844) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309867) (lf 7010501413119470108680) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 855785095410728998) (lf 4630683653)) (node (lf 1053936882281627786) (lf 1053965465221333016) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695947) (lf 1144014369366425654) (lf 1695947) (lf 1695947)) (node (lf 17114718439) (lf 1103509461182251016) (lf 17114718439) (lf 17114718439))) (node (node (lf 927837191354318986) (lf 11543863340) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3959857203) (lf 126456722931776) (lf 3959857203) (lf 3959857203)) (node (lf 48933972287513) (lf 1117009263874179130) (lf 48933972287513) (lf 48933972287513)) (node (lf 7986667575) (lf 1103509462390210586) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 128649974464523) (lf 18143619751945) (lf 18143619751945)) (node (lf 96111964126363120197550110) (lf 8633895976193365557292) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144037465621479582) (lf 8412670170690432434248) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211529) (lf 134702926594110) (lf 3211529) (lf 3211529))) (node (node (lf 12953329809) (lf 3892740120) (lf 12953329809) (lf 12953329809)) (node (lf 125907571875973) (lf 1008906378532012084) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 1035953265466703958) (lf 16040927463) (lf 16040927463)) (node (lf 3506485) (lf 999873890375827464) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 972881985465417790) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 119858310889516) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 9371846809433940754486) (lf 5839151171) (lf 5839151171)) (node (lf 1949872) (lf 137998105182220) (lf 1949872) (lf 1949872))) (node (node (lf 11879456905) (lf 16643981323) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 125358553464916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 1053965465221333050) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933528) (lf 1130525562998865952) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805797013) (lf 1117009263874179083) (lf 10805797013) (lf 10805797013)) (node (lf 1144019320927797406) (lf 9150449846254446313516) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12986944728738600452128) (lf 9371927884122838220872) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326223) (lf 1130514569895690302) (lf 3326223) (lf 3326223))) (node (node (lf 12013854883) (lf 1116992771199516696) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 105558888153140) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 9150639022727563657306) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408193) (lf 101164465651724) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1400971) (lf 3219847) (lf 8191327254005001420868) (lf 1400971)) (node (lf 4228243499) (lf 15435874356) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726248130400632852) (lf 9371927874227233570870) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007267) (lf 1103509461987557396) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 3892740107) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 136354072559706) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331868874) (lf 9150485886046581620800) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 893021) (lf 1130534359360454692) (lf 893021) (lf 893021))) (node (node (lf 2214846491) (lf 1117018059967332363) (lf 2214846491) (lf 2214846491)) (node (lf 869299194036617376) (lf 9150539918246993887276) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772475619) (lf 1053958868151484500) (lf 15772475619) (lf 15772475619)) (node (lf 3178785) (lf 138004682096720) (lf 3178785) (lf 3178785))) (node (node (lf 125355869642914) (lf 1116998268757737496) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107668906181) (lf 1008922871206674484) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030211084331) (lf 137999045009434) (lf 61030211084331) (lf 61030211084331)) (node (lf 3211601) (lf 8191327228716233981974) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p41073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d6439287290e5a1dfc3ba876b036605442898120a35309d4379835f06b60bac1b08ea7027246a28d8c04d235f035c03351ad833a455a8cfc09f0b523cb437980af017209cc1468f3d048a091c77f8e65009a467c1ab836106de3b948d291aba35204fc09c8e831d4e03cc09451a981a246240d887850e621ecc154519f815e16a4796809f051a3cf41228eff048e399414b8f1703a209cc05c82d705d6467c75351a780b608343c787250e7a03348c491a30272001402f519f809a07f401291571d86061c075919f02d63b948d191a580ce390a8d1c05b0272047c10691a18eda21643c9519f9d8603ac0c3805b0e063a0c0ba90c51c8604d401880cd233b047c02f919b8ece465643e873c8ec31e0443f8760a31b3b948bac36f1eb545c64488860a19f0db47ad45a98dea081603f8204845b0204867409f8dee1bcc5358a5f013e06948b88f8a813f1bd45338a55117e4634796822b045a16a453186210ae222ec45e86f714be1bcc535809f064e45d41ab835b05ae02bc14b828d1e2e3cf410687910e5a1d648ca80a9018e033473291999c86465e0218066a32b1ba48a9840b0e2a18248c9c89310a7221442951759eb60d8437a8a6714aa22fc8c68f2d045622ec45e809f06de0db47728f3d01a245fc2189174a3230bac094518f8f2a02a4399875ca3031bdc8c0518d8dea0816149823c813f4624772809f1d86061c75391831eb507fe0ff801b0409460e37982eb06de0d5a04fd1891dca027c04e815f02c23a0c7328037010a1d2c39487af2305462e200806ca3074624772817d014a0274379918306b60d841b882a31e7946260be86f702fe06047618ea7230f01f48c040a3814a028c8c2c1d10419460e0be86f70de602d405e91830a8a3e2a1acc3591d4d460e37b818f03163a9c761918181f605728bfc2a322fb02a43d6917b90fa1d528bcc6f70dea035415187ad0e4a1d5405484331c1945d637b86f301a20a8c3d687b30e4a1cc43aa87850152454c7c585410a8e06d28a9c6f70dea10e4706d0e11ef116a68a98e0d0de61ba419385a9051a29a4535909d0bae19722d4c5a90de60d7c0d291751f1545de8b28efea2eb1bdc379917394d6297c8b8c51f14b945be3799167815a02bc1af516583aa08728a9c6f30b520d5c8a9916522ce390c7ad86dd06de3e1c7728145131545968a985f50b521bcc1ab8f5b0dba0dbc7c38ee5131601b40a28e42a2a71bcc2d483570d0a19f4370836d0cb916a6346867d22a64594721916700da101420085a8a2cb45948a9868d0d0a19f48b785ab0b521b8402a82eb1d4e07f4012898b026a3a0c2468114a2df45948a986dd1eb5459632d916514d145b62888566a2d702bc06f916987020d6a8b3c68d0cfa011c02485aca2cb0c9c37491530942175c8b086f314d5458e024806aa2c31ab4388915fa1361b3a8aec38b07a5456e00e802903f91cee447873b22b32204380515386b2454a8abc6f722ab01f40ae51539f0e3a9c37b86f314ba12647c581a522a311142a2509d8d5a42728a7c4450ac545361748f5a86b30bac7ad435786b202e41ab514b8dea1bcc14d8657229302ec1ad511d8c7e1c7a3e3c6a9076a123a39cc7390f8d078688e87c883bf077c0f08698a1f70c8c87d514788fe204436987378e6e21e28a2c32322871aa43835141812210ba89fc6ad2241443e88787c8a27b21c43dcc8850f711cd643987350fc20d9289dc29d06c944e639287fd089d44de35d849aa24b02f42a1455f8e02157c8928882a26b1b1435283050dc54436352910ca267076c01551318e761f72897c6b90e2544b60d78366a2571f743e1c8910f8544a62fb865aa24f202c892c8851065448e0d789b6a2431bac38947bb8f760d9c39a87e0a23f223c88ec8910f6d446e16890d58e0243543dd51198d3a1b4a88bc6a50e0d445608e82e090cb219433c480d90ea2032889c6f30d821c7a888c809103b224440e510f912221ba886c5eb0dbd442e07082b8a2131a942fb86dea20f070c2b547c58e6a1f1417051058936440e404881591222052880c8750f7543fe15b82af017d43f60f28295047543ee0df809102ed43e635f84af21ef047424e50f58d1a19fc85650f3852608e2878c3c1084943be20f8424a1db156c41ac87310ea20d2875c6a70b5143a635c833305bd439e35084a508b211f2864c4452191439606f8066a1c7101403650e1810210fc1c98420a1bf0a9486ec78f10fa1eb286dc6f306421c1a034c0dd00d1436642c876ca1af1c0441f90d590ea221a0edc1d903b61a62869c43f079d434604086f51c7a433e2208420a19b196c331828f2197112405f50c9833214f2372c6c30dc9431e2198450a18b037403350c381ba100403446e789a21b9a860c6a50dcd42fe35286c10dc542f637986f519e142ee06f806aa173100c03550b790fa1ff229fce3309d638f229dc53f017614ea85ac70106ca220c44287dea1671a3c34090b1864a1c1a857c68f0d0242b61918706a15713bc380881d2153224444050a7852a08f2852c1dd0471428e34e86d10b364286438883d910a20f284fc50909e142763688711213721bc84cc891111d425e34e86b1096a1b4a84ac69d0d661b4a849c46708d200aa848c6f105860ca418c508f8a121bbc289845d09dd42368468c53098631b2846c4ad0962315a367c69d0d9d) (ReplayFast.packedGroup 6 0x49068d8870302e9148614e865f053646c4381922f0a42012c0bb522f81ea46b2290c29d0cbe0a6c8d891912446041c45d88bd0dee297c52a86f314d6189c19386e914a21a8c15f82d10f821edc3f3889111361f2418c831b04ea052c8be85210e294666351922e8147028c928829b23620a7492091918de61bd4033806d0162195c2f6866281474664051914d83424642051c5a9233246b48ea9251053646c491180a321be45328f4d1e90cad45367108ecb1d1a04e44c550df853609dc02d86f30dea07448a684310cae16c486f91f8a333494414d91b12446028c2d486f30dea495c05d86570b62007c01386f70dea02ec2108277040e016c0ab91d514be299c8be840b2331495e013801f24a20a6c8d89223014609dc103805b0b521bdc37986f506b60d8452f8a67117a45fc218840b0cae10842d89199a4123c8a051d251053646c413b85a90de605f404e925306be0d6c16b83612332028a92aced503023a62917c2bf245d487e90f8e8502fe3a1a929c17d1d9605fc0c08eaf23023a32928c29d0cbd48de02d875b0f2602a431782148e6308c405487310f351e6643e87989c9f490c7278e52a1c7011c871472d8dee1bd48708f228e4b016c13d80a90eb21cb43c887550e4a1eb491b524f80fe0a4c37a823d0482090c0e4914ca46f1bcc91b9184a49b00bc043524b90da1e42924ce8d1ce63884923c135023d491606680c71c1d490e12782471dd149063818019008646b40bb523f83420bac097523d8f0648ee4368740a4731bdc37a90e11c65486602d9218a46f0b5c1ab8361055148d609c81b0a4674384785522981c603ac914523181aa02a2917c2cf03c20c6a916c8910f9148ae1c6842ea45346b4756522781760d7a912c6f70dea4382911c0d1019a3862910c6a3059e44f436851e5a3ca1d2a90fc181030e3aa290ec79b23cb47941524e4f848a393a90dc04500d14866018805ea42f1bcc3488685032e46c417f835ea42b21fc3a5517da2fa0a92909c2d7230942a633c87012152218239dc73b0e2548469058f7ca41f166c8b8c67922e220ea906c1c30701482e22291f6a4133c2c71991f9019a437a903c17f240b02a404392038eaa21f43a45201818e093c15251ff8e06010c0228178a3fb1d6405451fb839209028fcc1d1041d47de37b86f30a8947d60128240a3e70a4c12051f182c23b328c0c07d230147be3b5811ea3db438475c51eb80be001408f51e9886245fa8f3c74b23cb21fc3d751e3808a019a8f0d1dd01511ed63da80a8a3bf21b43b551dd8ed621b43ac47b58eb6436408f47338e661ed28edd1d91d7a063c74251d9830e062c75151d78c0a3a628eac07500ee3aba8e8c87d0ecd46d602c91b4a387016401980cb027246ae02f917b815245ec39e5169852e0ba410e477990b21de21acc7030de602b406c9168813f1c0c37a809f23a201ec1ac90cf052e46ac13581dd048146ae86791891eb5469e1b081b0a3131bcc1b682e906ad433e1ac8eff1e2e072c02d809f04861c0c37990cf013a02940be91891dca46f479e826b05260d7c1ad91a585ae0d848e95199a1ba0a8a867c3591dfe3c5c0e5805b23a201ec8e1809f0de6469479e828d04be3cb403b827d2332433c1af82d7041a1e444368759017e10c405450cf813e474412f8f2d04fa01dc02d86f3034a3e2c8a980a90eb21cb43c8918505ae433a8ccd1d1234a3cf48de8ee52386032c8cc50cfa19e0d5a8d2c3591dfe3c5c0e591d100f6027c12187030dea0a741358293048200948d68ec300ea46948a680d11dca46c47ad51a58526474403d91c30862454c05f81a51f15453613b805b0de602a48bf875906c21cb41ab879105ae08321acd1d1013e090c379826104ca3cb479e807704ea0d640be81a50342065c7c58ea71dca454c02c80d101521d643968791229a3c5c8bf9185232b0d8416b8356a31b46543c75179a2f23dfa8a6c29703aa453410e5175830e047a1acd17505ae474404f82651e7a469472180cd00ae0d6477282611e5a09d4379918d06b60a5c0b58f171d064614018878f0e4a1cf402f8f5b026a0bac753518d86b246328bac3591dca1bcc8ba8356a34b0d6477291d1009a43121acc35923aa390a1acd1d1013e098479691a5052e3c5c1328f3d04ea1bcc1ac835706c246aa1acd1d1013e099479e82611e5a074413a82d7234e0d628ead1d1009a470c03351d38546437410651a990fa1e3a8d2c1a923a2027c1328f3d04c23cb402691c30e061bcc1ad8381235246928e8c09f239646f438191d1033a05da8e8c09f23960a3437990cf06b546fe27591bea39f21fc3ba51cd81d613ac0a851cb8e061bd48e4c26d04e201fc14991c4a387027c38186f50de602ac05680af06b60ac48e1826d238f09c48e2c1d70481470e049809ea38311042a251bf82a202a43fcc7750e6321fc3ab472982a21dd43bc87290e621d5c3fc80a9001a103a8dec1970de60a341b8835a813f027c7ad51bb8efe06ca8d9c0eb00b246ca8b5c7030de645aa8dcc6f306b602fc1b08431036202a48bd877ea33f0d7c1468380813f1bcc8cf91b1013e3cf41b6835b236f02b415c51b18de6065c1b7835a813f16a4796809f048a3bfc1238e65233e3b948d88e432353015c068918904ea01dc8d481a5034206747c58ea71d86454c09c91b581d602a48d9c7550eae)) (q (ReplayFast.packedGroup 6 0xbea775c6f51dd63c6403f91c4a61b0bac930530b81e64c1a984c28f0cad4c169828ec2a5bb075c96e5307834604aa982c3151e594be60c4807525f14c0e07992fc8fd721b43f5530183fe080c97fc1d704d94536079914ca5fb065409552fb80f61bd412f823ca5f30cfc0a787d9105e1dea97bd20301510986026826125eb075c0fe52f390fe4bc63ab80a8a5df0c543fcc0a90ff2053a976c377062142de0548453216e1d52975c28f0cb54ba606580c31d92058472852e781ce039475691811d154b9678c83151e5d4b8e03f9296a5c34a641b452df81b60ae296ec6f500fe096c11f52a9826a4aa291ed23d036145a6159826c9dbb07548b44ea19dba3a8296dc0eb25b304e495652d78d9a0c3296ac1a102514b4602b80c325a14b4e09a8e76a5a3021403092cfa4761d32966c0eb023d4b2e18a822ea593142422e851309e14b1e2898deaa587038496152c58de60674146835aa587064c8ab8025230201f43488685237a0c0c145821f257a02fa960c09b04dd4afe03b822ea4b31a7492c52bd8c82196a95dc70305160ae405680db22ae03d40bd52b980fa1c0c37b801900a201340ae819302f54ade1978364a56b1c0c37a827104de0a2412052978dea4a5a959c82f0eba02a421c92251da94ac644992af910a1f2a956c057019606040d8811f2557477c3c14e458e06455c07a817b010646047228e69255304fc74352a7808a4312952c04521c94a8e2298073010a4a8640387db0ea54a7e1c583ce8f3f1e7c3a8c82f0ea14a7606d826505714a6e8de8eb0a53321cc3f0529783ba0a441205295809a05e2949c5470a754a46145821ca51f1b44946c70110e22214441528b808605ea76ecedd1d0e05147094edd827a04ec70c4ea19d423b7409c8e3aa5131b741865283815a478a938c0f30259451e34e845b0982142c8a347378e6e204241ac8350ab94986379836d06ad496635686d0a13f46f48d68161004a00648e581fc91bb1714110481f910a207a389c29d0bae1b4e313865c8cfb1bd492c8aad0cfa2b043798b1d065e06a41b392710fbd19f692c86d30cfa3adc1b78eb48cfb1b4c33e925903521bdc37a8afd0de62c7446e86e90326057400c80f5038606fc4d18b0700ce145c28487130aba04f409b8e108e27145c4198837110a20e440f8899213e19a438946d38cfa045c92c81a90dea2ab437b8afd0de62c743488685064e0cdc54c82fd060a268c58d869d0d5a070c58385170a12131c2ae88350da521ce43a8872a3071d74054467d8dea19f454047c99d6e460474a467da4b21bd455686f715fa1bcc58e92870cfa46048c18eb7065e2b040e19261160d19f637a8aad057e1a8c3e4928705a2041c16781e924b21c0c33e868f1d0a058472389a302162b8c248928306ee3a3c138824f14cd4a0e25086f5155a1bdc57e86f3163a1ba4560832f25062bc293dd1bd23951f263e49286a4c314ec93047c98dea1bcc58e8aad057e1ba43db88910f920c6c1978ac124b62a643e087e710f61a8c92c83051636268c35686d3098e070c58352598dea2ab43798b1d0e064964193832f066e2b0454c837d06f60c1458d8a8113461a7435682bf251249ec94582d10f821f9c43d86d30942131c2b58b06a5171bd44d187030cfa1a3c083810b027e2b8c24a817502f6013c8c080db00ce384a93dc30516361a744d18a8124f644f493f52898dea2ab43798b1d24b20cdc54c8703064e0cbc560837b15020afc1828b1b0d5a1a7437b8afd1d524604743928b1cd60b4407a87c122ae1f9c0cf887b1dbe1b4c28b84a125114a2e37a89a30e0619f43478107021604d45718e19092a05ec02486f5134646bc09a8e18a513159458352879d264a168c08eb4a5071adc22e851f093a1c4c940c81b1072226292cc6f5155a1bdc57e86f3163a1ba457886b70a3e1c4c44988850f964962405c885101549c644287cb24e149fe351813305a149f635182bf05a149ee1828b1b13461ab409d86d2a4e31bd455686e924b142f61208f1e9a6b0d8437a8d3524e242f264fc6f5193d49e637986f516a22ecc1978b5c993f34d464f527780b61bd48c2820d23f63aba93ac36d1d6934d637986f524ea0ca419b8d34a4eb1bcc37a8c91065e312a939c365226344c43e45271866630ea937d18506660aa2936c6b70a321c4a935c2bf059d49a67af843b1ed5499603e86f524c9499e0ce835ea4cb08fc11e80250172455a931c5d92145498628b8ebca303066c8c0525f805e00c472c81651cf1496e16183370635391609c81351cd60584722525986360afc54051739122223c89f40a3853a028c32f516b8d3a0afc18d87c9112221bc36848bf9d5e181475c48bb815a03748b5453f8a7e3852051c5a922e61a1434886f305360d7c051925905fe46048ea92410e060a741ad838106c21bdc5358a5514be22fc45d925b24bb06fc05f525b8862110c224852322fe03547be8f7109d63aea291c14b0a463af292cc29b0de645cc1af80a30b521bd417a92590cae087c2188449004a46b48ea91db0de60d7c17a835b06c23a4c02c8f1d1e9609d406a917ea4b30a7492bc5c10cc545ce05186f70de606948b98f52a48309d413b8f00a32310e491945218de60684175835e81470a74051865f053646c4379898b0a4249040ce91ad06be460400c82e923223a2c76481391c3d) (q (ReplayFast.packedGroup 6 0x4e49a192e903624ab43c292e710b239c43a78165010a3942091c0bb01721bcc37a92e322ee39a499f81229cd301dc03c872c82474b8c111891f032606740be805702463c7c76580cb027239ac05487591cd221b400291ee9cd74b8c05d80b90de61bd414392b31e5939a648f819325c63b2c09c80cb033a3c7c8bb80ad01721d5443e87490efe39a41b083631e320ae49a782430109048e48f8193033a46040be8057269a048c95481391da639ac13f802f01521d5443e8749010a090c12592b91d8d048e9a68223123e06740be80570246001492f811f04fe4782091c19300ba469c989819d234e4d448bb8223123e052433e819302fa015c05487550eb21d6c9a7887d10da21648e1877f0ed61f5c123822902463b3479781b30a320d129a8c27f04ea3cba8d3d177033a05f405d80b900ae1bcc37a91a7269a4d3c054827f05024acc7b5534f8446247c0c9817d00ae1bdc37987550eb21d6c43e886d10b21dfc3b5811f02460394735932d0366146451c4e6b9c9a0594735534d83264cca8d3d2e3029219f40c9817d00ae020c06191c30486089c12580a90eaa21f43bf91a72573075495c81fca387030c0ce817d0176015c04292d10e960f6443f8757015209fc1408f6b0ba20f528bbd2e30446247c0c9819f033a05f405680b900ae3d9476f8f27019604e403b827f22ee02a43aa875910fa21b43a4877f0ed639a408f836106c600140728f3b1cfa0ae40b28243010a398a8bbc19f0dee1bd49a44223923e02840c9819f033a05f437b86f505ae088c7888f651dbe4b8c793807704fe45dc77d91c326934d249a5d0e11ee94d2605d80b90de61bd421d92b31f150cc63028f748447247c0508193033a05f405d80b90166015c37b86f504464ba47848ec9027246449a193451e0249941208243005210847858079066221fc3a580851ca24bec7818363268f09e48bf43318eae1e04054833103614d1605093432322247c0c98ec90272067478492e902fa015c03b827f23554d0e01780311ca20594738534180ae00d41f28060a3231bdc37a9190844702ec05c86f30dea088c99fc43d2566454a99ec2871e594cce0659165819e3b62774c3630551088e16b80b904463ba48b286f70dea438477a4ee984464b8c16b891f032606740be80bb017202cc37b86f5043a00a42108ed51ebe3c8c03b933284474b8c16b891f029219f40c9819d02fa01e411186051e3e3b2c143917723863ba28bbc0b922c9088e16b933d0446174416b80b922ed088e05d80b90de61bd4111865703aa3bfa99ec07925c6247c0c9819d02fa02ec05c86f30dea4acc7b58ee51e5a4cce13f91c2923f46040cf8ea32632067474a80a11d164b8c746827f03263a1c065817d00ae01dc054875d105e216c0a4867d017602e405986f70dea4c9475386051d321084014891f0b62087a992c0bb01724c7e37986f52567174432b51fb8aa6114a48fc70d0c69081e05d80b90de61bd42e086568143064c0cf819d230205f405c805701424acc7438e951d46032c1419319040e4c7c054875910da1e4405c80b30dea461410691fb1d19081e8c0819d25663a5414181931d0e032c05086910d0a081c18180570e060df47478363123e4c92959c19300ba4ccc95993138196488c76652b38142064c0cf918102fa015c9898283233a4aa409c8e6b1dbe0594726807326764acc3ca533b817202cc37a9185041a4cde8fd8ecaa33b015c8f5882f0f2a0834007800723394cce0508193033e05f405c80b300ae1bd49898283266e4ccc76f813923d620bc3ca9185041a4ce68fd8f26a3d7015c3a2876f23d54cde98982830142064c0be80b900ae032c0618e4d02ca4bec7358ecb026a03948c291a1023d4cd621e9152a66702848c0819d0d221a1410383030de64ccc54e80a1230206743488685040e0c0c0c9819f0a3e145c2b38c6ca66702848c0819d0d221a1410383030dee2a42989c0a1230206743488685040e0c0c0c9819f02fa015c37b86f324be3b4c7b280cb0272017c39e87410e8621f443688590ece1e0c996812318fe14640d94ee3a6263b8a998c6f70de631fc1978c34a65f438476a532d8f0a1db40be80570272048c28981b2a65702a41a193298eb621643eb53279d964b7476353138cb23b92734c17d246924ae98988590f0a06c2050c0a1032606748c080570e061bcc7438e9501960a0c734837d262a0d8c992892b066e2532992d18103263a1c0ce8e9506c6067c751931902fa4c8e054924d8eaa21f43d682a89cd346040cf8ea32632067474a828303263a1c065817d0172015c98f80a90eaa21f43a48e69249a391a990c243057139a68c0819f1d464c640ce8e950506064c74380cb02fa015c05c931f01521d5443e873d02ca39a4018813f00bd4c7e03b80731d1a4c7697d8e46a6331bdc37a843921c23a62050c193033a02e402b82db24be3b4c065813900be1cf439f887d10fe1d543a59319014209dc13e8f2f1e3e499497d931b8486021472c5319833a064c76980cb033e3d940be80570dee1bd48708f5f00f210e40545317887248947af53159e5e0b6c74751a782fa02b405c870304de3b1c8d382b8a62709f40e880770de61bd43ad8793015208542d8862b0cae454c7c553118de60a34933530fa3be1dda8e2c6910d0a04fc09c8e771d2603cc095812d0342) (ReplayFast.packedGroup 6 0x3946032812324661ec416d81170d221a141938303192e0a0c02b829d019a3b048bc8c4b24ee3e2a625c2db192e0c9c38186f503320df43c98e51189549de03a828324ee3c9c18a8a86a4ef05f405d80b901661bdc37a8241047a00a4121842122fe10ec7ba517980ae0a0c16d80cd1d82325c03a80a102fa02e40598c3322f21c3421e932aa46b4ca405451798dea45e4982824304793b0605d80b90de61bd432b85b121ba084a64bc283014205f405c80b3192e49dc3ca878f0f2220bc43e886d0eba1d143d687d506861c347618ec11d6203341544ec1814205f402b86591d763b04067843507d602a400180629ddf02e43798c33062a3bac77783770f26313c28b81bb18893bbe78e92dd1ddd30ce37b8c3318691ec605087b11d6e0194769811701724acc91a923303721bdc37a90e11ebe13ac55c52a9850a015c0669322a47b09dc05d80b90de61bd432b85b1041e437686e82a88f6302e408b8065256648d491981230142485c754923d0f6209dc13e8ecd1d960acc2d447b181423aa403a817d017602e405980570de61bd4768836d1d9a03349548ee50cae16c415487b110da1e4410791f9266d4c4e1208ecaa5533b3421e924f0e4a3b2a919c065022e028405c923325664aa475b92171d514ace0cc81a51da54aa605c811700ca48cc91a8361024602ec05986f70dea48f4959931304ee09f49549314a62742f403a817d0176015c37b86f51ec2033c21a80a90eaa1d5c3ac887d10fe21b439e87f50f22083c2d890e11ebe13ac207838300124ba61e883d900c54b9e44292b990c619e2959d0bd00ea05f402b86f70dea4acc1068795105e1d748708f5f087202a40678f60a56702ec05c80b30dee1bd413b827d1e5e4aa678f824125f600a4210842aa47b048c032811701721bcc90b835705ae489491e827704fa3b3476592fb085548f602b80eb244a3b54275807502fa4cec3ca882f0ef6054291acf65242e3b7a919c123022e1a44342832705b60c0c914475180ea0a0c05c80b300ae1bd418a8f27048208f497d81c90486398c10680c3005e02143a88794a4531bcc54e91b3865e2a1a728c2db0506066403a817d00ae1bdc37a90e11daa102c76c80cf01521d6443687912675325e75e81991d5130ce3798c3f0a3e30ca091c065022e028405c86f70d221a1437a8ead1d92485c0cc83031e123c44091892b09d648ca495c6f70de64cc4194833319b1048e0328ec903323c448c880b9022e485c78486910d0a0c0c0508ead00ea05f405d80b300ae1bdc37a81231e02090411e80290486108478584eb0f260acc78180cd268d1e4e37b86f31886348419b8c988247019476481991e2202e408b92171e12028475686f70de60c540918ca319321d0628f8c96824701940dc8ec880cb048c72880650e821e4c16b92611e0d1e4e0918e5100ca48a496c4741817602e437986f50cbe084632b85bf0cc50196108879312561e0c3c2886d10b21d043c887b30272032c05d80b900ae01941ec91b31dd609f48fc85b107a946ce0658277055124ae0be80cb24691e4e09c80cb02fa48f4949421184220b5c0d28139019605f49308f530f263bbc949874110da1e0c0db85531e951e4e0508eb500ea04e4065817d00ae4b7478e91b304fa02a421c92251e8d08460d28139019602840be80bb0172015c3c992db0cfa08447588eab25ba24ac757529380ae00cc02f4e51824604e40508e5125524a4c75b52a982fa3944954813901960a0c8ce52ad85660df2954ce510142048c09c8ead252703ac9564e69862a0cfa728c1a9022e02840d381231cd2394478451efa4761ec2728d1ef1ca2028475681230272032c0be80b901661bd40d88ec70f0a0cd418a88591e021ecc11e92fb04860a8c78151ef81423ab403a81230272032c0be80b901661bd40d88ec70f0a0c5442c8f010e9e478611e91c38486247a763c0eb00ea3b1c0a74e698352045c05081a70272032c0be80bb00ae1c0c37b86f305b63adc85e807501d605dc0d887830f0a21b442c872b0e82200c29d85471cd2018400a83d907060f3a734c0351eba108c7b090c71ebd048e1b08123238639a285ec0b901661bd40e481d12179470e37982d706ae0b6c09c80cb02fa47840d9878310da1d048e18f6107b202ec1ef929f1eb947860d480a10de60b5c1ab8117034e1bdc94951c38272469e065917780ae0192763c6f70de61dd443f87811cd74a4c0d94e6986c21bcc09182d706ae04e47848329066627ca48fc02f0109084609c80cb014205f405d80b900ae1bcc37a81cb233a47ac142882f1d861e5410847938272032c13b919c842308443b3c5b10cad088e79692dd1dfd048e0918703035202840bb8057027205f411192cd0ece21f439e876d10b21e4c09c80cb02fa02ec05c80570de61bd48ce805f04ee09f4142800700663bac10892fb0b62195c79642238272032c050817d0172467413b827d1d624bec7574123814204e4065811702fa015c37b86f51d5a01d407592cd0eda1dac42c886d0eb61ddc0a78151246601d40be86910d0a13ac78881a506063c2469a832b081602a2050c17d017602e405986f70d221a1437a9181033a067c0c980a1123e088c091830325d23c247888ec926864d1478092650482090c01484211e1601e4734836326623c0c99692fb10b239443a780849cd3)))) (q (q (ReplayFast.packedGroup 6 0x1bdc7be8eefa1c210cc7ba4eeb82fa02a43ac886d0f2202e405986f5186647e499c4d21929a02ec05c86f30dea1d4432b85b100ca0654050817d0166015c37b8d211d52032c7238e85048200a40e48421186601e475c4e85a3aa3abc726c1d11865391e37b86f5087247b2690c94d017602e437986f50ea2195c2d88065032a05f402b86f700ea34847239165186610e49974e47817202cc37a81c903a24c4a690c075129a02ec05c86f30dea1d4432b85b102fa02cc02b86f70196438469081c9001e0744120872d087246fa6f0c75710fe1dd40a84d21986610d464fc4391ee1325e05483632499312e18a8cce929b02e4032819503420284381894d050609dc13e8f1f192e3cba4a6c0b900ca06540d080a10e063c2413f82791e02325c781475180ca06843a8878b8f160a141438f088f173c5c1418f6a8ea31d4403281950342048c050817d017202cc02b86f5129a3c5c7618ee51ed63e2c8a9807501521d543ac887d10da1cf43c5879118963cb4120823d0392075c1218eff00664a4c619820d00c607dc0a282d70bb63d6c7c392891f19312e0508ec300ea05f402b915301521d5c43f87750dee1bd418a815309d638324a6c75100ca068409180a10dee1bd44a68f111eca3af46258f27062a327c21d934a993f312c79381d101423af403a817d00ae1bdc37a80a90eae21fc3cd8233189f18149a54c4b81423af403a817d017602e405980570dee1bd412080290392075c2108efb1eea00cc21d8de0929b1d44032819503421c0c37b86f3193e0df4625894d189e391c7648f091e163c0c3868d209c8f391c38181a1032a0df405c80b30dee1bcc37a81c9039642f41208eeb0e1a3b2c7918d2186c613ac6904e47887a05f402b807501521d6443687910e0606840ca837d1866083416b8e850e1a391c7268ed509d624aa742c5b1017602e405986f51e3e0904728c02907ad391e3868e4d06c6391c4954e4d80ea10f437b86f31a424aa4723c4eb1e6525363818065034206541be843d014205f43798ead1d6e3aa4758870d06c625349544c4b80ca06840ca8c9f087a02840be807718963ab475b8ea91d620d8c9544c9f887a1d4405086f70dea327c33e8ead1c8e438445f4e47814205f405d80b90166015c37a824125f600a40e48e4900e600bc6f0c0a91a6b30cc3aa85b110fa1cf49744c9f887a1d44032819502fa02e405980570dea01d4054875910da1e446258c9f1d923b2c120802526760b5c0964c9f887a1d440be805700ea02a46258c4f0eb62164416875510fa1d2403281a1017202cc37a8d350e1a327c2758f23047a4bec121891f1cb534d603a80b901661bd478f823d25f6090c48f8e58993f01940ca817d0a56154c79280a101721c0c64bd2fb02ed313e05d80b901661bdc37a8409084200a4120872c989710f43a8817d00ae01d4054875b10b21f5c3ab887f0fea01940d086f70dea438403a843d02fa17fc7af84eb0fab181420945ff8dee1ba437986f50e1a0c5466c834519e213ac27484e30c0617fc7858e0905bb0b7416c90a88f63181466a475180ca0654999406582460194050817d017202cc02b86f51d0a3a2c75180750f624c643a88e8d048200a43ea8ea7050a312c61980cd01864c747474c4b817616c41eb47d580ca028474281231d4602cc05d86f70dea02e43a88e8d048200a42108e9909d63a2c98c87b100ea05f402b86f30cae16c43ea8c3305063a5490b8e871d3a159c2a98af69867463c107475180ca048c75193191d161ec40508e8500ea05f405d80b900ae1bcc37a827d0ea23a9c32b85b1041e1e54417875d01521f560678e9c8ea30194745827d02463a8c98c80a11d0a01d40be80b900ae1bdc37986f5244a3a6427586051bc21c3474a92171d0e032c054875710fe1fd4209412380ca068c74581a51d2a066474386910d0a0c0c0918d3512561ec40508e8500ea0a0c065817d00ae1d443ca882f0eba02a420592251d311d4614186f3041a0ca41998ab0824701940d18e8b0f6202847428075034a3a5414181991d0e032c3488685060605f405d80b900ae1bdc37986f50ea2083c2d887d50cae3a3c75390e11d3210ec05487550eae21f443f87490f36048c74683150c0a08ca3eac7b101423a1403a8e8701963a540be80570e060a741be8c9f247a3a9c31592a88f6302e405986f5039207441208e8c8ea3068c03281991d0e032c0508e8500ea3a2c0d28e95050605f402b8795105e1d7405486f70dea3a7487084331d31048e05081a31d0a01d40cc8e87019602e405986f5047a4bec121891f1c8d01960be80b900ae1a44342811700ca048c91987b1064e0a0c16d8303192e394477780c30ea20664625933b1c9a1e4497d886d1d961f54734475185b60c9c08b80a1034e1d4407582db050602ec05c80b300ae1bcc37a8c33062a49dc109820d0b62072432b82411e5a1c340dc8c4ea4ef05f437b87950f2220bc436876f0faa04941a185190a3e1e4c0de8c769ddf0b6c64b80eb00ea0a0c1938117014205f402b9277034e1d4477781cb041a1e543c8882f10da1d743b787d5015204942928342a4ef05f416d8283192e01d402b819918964cec3ca8791105e21b43ae87450faa02a419f8315264e45e40198ed900c60fac77151798dee1bd421d932e8ea30c9c05081a71ea63cec1bb8751185d) (q (ReplayFast.packedGroup 6 0x111c32b814b029a0d64275818b00ca3d7c9348f7106b639ac07587f9237a43fc2b38ed5126f154c49b47f980ca1bcc1af82d70cc63ccc2e082751e16485c0e891a31da90d66275818b00ea0d6403286f30dea3d7c7b88f2306b6033c21a807f252e08f478582b3249e3cca290d1bd02ed053637b86f521c2053413f852109d6062c0a5807500ae39ac7b880eb019e10d43fc452182961bdc37a814d04fe438403a84eb1ee2033c0c58057086a02a43ab887f0eea01940a780e302550536275818b00ea05341accf8d0e59053637a8f2300fe4a5c12081c91d8d052e0a5814d06b214848d8829b26323d928d8cea300ca1bcc98c8f6506be0d6c16b836125b23b7c8d88f52a32b4bdc0424521a32a148414d93228a431bd429080810dee110c210838d255210ba992c245014514868ca84eb06b2053403286f31cd63d7c14d835f06b60b5c1b092d91daa46c47a3435982960d6498c8f65053614847a9531980ea1bd418a8f2700fe4a5c14a8f8d04823c447ba81c905063df402b86f30dea033c2198c33262b16c4223865686b34654991829b00ca1bcc1ad852109d61bdc37a92690102110c21080bf071a0adc1ac842ea553019404880bea4d33d7c14d85211e8d4656275814b00ea1bd418a931d00fe4a5c14a824103923b1c7c6c07f0dea0a5412080290dee110c2104ec780ae1bcc37a8f711e16111c067843505060d0632b82078b6230ca050c7592476018a032c0a1040e033c75d8065017602e437b86f50682065c0cc92251d8e4c7c7c691951eca3dd47c583150f6146567c68ec7244a0d040cb86f70de61bd48ca8cd519b249a43869318a4d302e405d8065040e033c98f8f7ea32b0d040cb8207019e3e3418a8f609f1b019410380cf1dff4b8c7924ec7840e033c9128f71068213ac10380cf03323df21a0d333040f019405d80b90dee1bd410390e1263e4aa2103c0a100ca4b8c8ea817d017602e402b8341040e06540cb819923ae4c9c054875710fe1dd43cd87f5263e1bd437b90e11f1a3b1c99580eb02aa0c5477f4ec79d4e3b1c7b54f8d8e5a3a348e68f269d8f03ac18a8154840f0d04050806525c647540be80bb0172015c37b86f30dea081c0d281a323ae4c948708ec7232a1dd443f875701524c54934831519b233547c6862d1dc946560a8815301d60c5474a4ec7817202ec03281a523ae028497191d502fa015c8ca8ec701514cae74a8e99081a1052103c06525c64cac99280b90176475c04f8281040e462478e532ba64a019410393270682028497191d502fa015c054932b2312068404f932f1da21bd437b90e10142019497191d502fa015c054875710fe1fd43aa887d0e7a0d047498139266210547a353318176015c1c18009079e0f64030532f80ca4cb69718f1ca6571d5c43f87f50eea47540be86f70dea054c0a8801126520c547b590e1082a3d7a994c75710fe1fd4959c40f0e593e1e8708eff8faa3d7a198c70d06611d7e3af80a88683028403292e323aa05f405d80b900ae1bdc37a8341032a065c0cc932323ae4c74993831501521d5c43f877521c23e1c735cea309d63a621a0c06502fa02ec05c86f70dea0d040d281a323ae39ac95990e1263e49a418a93151f1a3bfa98acea708763a62959d2e3263e46528ebd1d704fe0a0498f8f6aa3af4b8c78f931f249939ae1a081a30142019497191d502fa02ec05c80570dee1bd4054875710fe1dd43cd90e1263e3b1c735814f001e03ac11991d71d4d39ae1a08ec70eaa21f43bf81a50a2205f437b86f3062a39ac7694ec78eb221b43b5875510fa1dfc0d2806525c63c7c7638eca9dff3bfc77251958e5a10ec7965153a49a4c52627c40d22a50d06050806525c647540be80570de64c749938341034e4c9404f828101521d543ac887d10da1dfc3b58c4f1d46465476f4c4f80ca4b8c98e80a10682069c992809f05024c9c8ea817d0dee1bd427590e11daa3a6409c91b48683019499392e3263a02848ea817d00ae1bdc37a81a126460c5413f80a90eae21fc3ba879b264a053c007822f0466090c1a08c4f1f150d06050806525c647540be805701521d6c42c87d7040e02b405c84eb1c1a1c349598340a64f02ec05c86f70dea4c7c99a93489c1b1bdc37a8e0ca64b4c9403253238dee1bd47b290e109d63d7a98ec72d09d63c9a98cc6051ebd4c5678f82811ed539ae4a681391cd5465609c81b1232a4b32989c48d09b94ba611082b905ae0d8419f52b386c20ae2954c06525c60284944c67d117e3b0a20ac60508293b1e050806525c63abc0be805703463a3409c92cd1d8e0ca40d8524d84fe4cf2919c70302ed46fe16b821ca31f154c85b5179a3123d4a8b2d23b1001454e3028410881b09fc18a80110026055420682329f1b04e47634eff88761bdc37a9179087a3bfa7c3c0eb029d3bfe0cc934a9dd7004c2084207840e197a690c139259925367b281a31d29081e10380648ea31d540544207840e198a091d35104f23c7a032c0a102fa015c0918065034206544a68d211d5a3b247848f11232201d406580a90eaa21f43d687511dd23c0a3a8c065032a348476480cb01423ab403a894d02fa015c0918f11232202a43aa887d0ffa1d4432c8f151e1e154c1f584529a43253405d80b90de61bd43a886570b6201940ca81230142015c6908ebd1dbe01d40658eeb0dea) (ReplayFast.packedGroup 6 0x21fc3ba87f50c6a103a959c065051e19647648f691e3e0fac13e87d49ddf1bdc37a84351ddd004e20a80130f1601d40c4805701521d5c43f87750312052c03a931925664c6e18a8152a5671d5c43f87f5029601d40328f1525654c663ab887f0eea062431a4f1585123b22009c189029601d403280570dee1bcc37a828f0cae438432c85b11d92004c98c8f111e2a3c041f5827f062a02a466c875510fa330c3fe851908a54c660c4814b00ea015c14180a90eae21fc3fa87d507d6103c7bb47d580ae1fe2009c18900ea015c00880131e021f5413f80a89d931bd403f823d1bc30ad405f47d5829601d46f040138026062403a8057050630ca20ac14b00ea015c37b86f5016e02f421884151eca062c87084471ebe1e2c2ff80a90eaa1d5c43e887f0e921fd420780091d921f5478f4ec98dea139498d823c8c6b052c03a9318882b10c40a5807500ae1bdc37986f50312111c3c580a90eae21fc3fa90e125f618d47648315082a33643868f749d93103c96d872c8c6b015c0a58447086201d40c4878b01524bec032875710fe1dd43ad8859105a1bd437b90e11d924cac1ec875d105e216c3ac886d0f220e0c008801302aa0f4c2d88215066e18d297dc75710fe1e6c3ba818900ea3834111840d264d3b260c4843100ea3c447858f170e1a14ac2a38553239a3b2497d8e8aa6571d5443e87fd0862113a993c75710fe1fd4218814b00ea103c7064c4b8ace052c37b8f8b1dca088c2a98c4aa63300440a852fb81621a44342812f038e0ddc17d52db89ca10aa954c12b031201d4934c0e302a1495e05491dd0241484637986f5053608428ecc1490de605fc90f8ed305ea0d7a8e1d1bd1ec146c637b86f50843020421051a384f60a14781517985b6181461d51398a22484286ec28b017d3e3672f84e51e49313e3ba879b0fea313a72ac2991ca93dae1ef844c9e8f020437b86f51df710841c6828b19c602fa731c299263d081e02b82068683015c37986f50681313e0c48075189d395692b86569c9b11247bf4e0b80ca47da0a5c14b1c13019490542238eb221b43c88f2d00fe4a5c78b83270f16019402b86f504460a240e58241041a009416b82db02523a9a3c7c27905063c0a2dac6f30dea0a5410845238dee1bcc03282dc89db1bdc37982dd889215120a5c6f70dea438416e814b019e3df2272c28925f5052e0a582dd1f163dd421d84e51eca13b479386050a463c448bc865e8a47052c16e8f8b09da3c9c03a81490de61bd42da8f3b163a1c942918aac8b6b0194379828d1caa0d6a276c07500ca015c37986f500fe4a5c14985a91e2209041af835b04860a140e482d706c208343ca878f105e21f43ae87ad01520a8c0bf8f3b237a3b7a272c14b05ba3e2c21d807500ae062414380a90eae21fc3ba879b0fea13949718c4f1e4d13960a582dd1f1610ec03a818900ae0a1c054875710fe1e6c78884e51e4e181418a81d10465139616e8f1102963e2c21d80750312015c14380a909ca13b47048f3b00fe0a1c054875910da1e4470586e90dea45f4121823f0392075c619820d1df616d42d982d904a242a2704c07f0eaa21f43a482dd00ea1bd414492fb047a470c7314d35851a197a671c0db085d251e74692db1d9517fe04f8f6a85bb1bd437b90e105b913a6054875d105e216c31a42dd829613ac7bc9335031601d402b8f71019e0b7413980a90eb621643eb84e91e4617fc7af8297051a3c2c3928f328bff17fc46ec28b0cbd17fe27585ff1ef113a6144865e85bb13ac7b880cf02963de427184e9266a062c03a806500ae1bcc46e8d351e460a0405487570eb21d6c43f886d10b21e6c3b587910fae0b744a38f5f06be197c16b82f5237a39ac6908ed4928f3de437983150e1a251c05f860301c2197a301cf710de6159c76a855319c50b7614080650de63c2c16e8f5f06be0b5c7c642dd9e1607441408e09031601d437483150e1a08bc11983450c46180c16e4d3580ae1bd403f929704823c2c01481c903ae0a1477a80a9006634d246ec4eb1ee2033c0a58f79266a062c03a806500ae1bcc7268f23050202a43ac875b10da21643c887d711ba4c8c1af82d71f1a3c2c1748f469f1b015c8c248dd89d63de4140818b062a1c341a282d70bfe237432d45ff83160a042ff4e4d816e052c2758f79266a062c03a806500ae1bcc37a929704823c2c01281c9050a02a43ac886d0f22083416b812906be39ac16d8f5e82971bdc37a90e10295053691d879c829705347ba84e509da382c0a5807500ae1ba47be80cf08663934139828f05320a6c14a8f3b1e223d9479381d1031202a43ab875910fe21b43cd879122fa08cc8c282490c0e0b72726c14d1efa033c03280570de6111c7c68f271c9a02940c491d902fe3d9476f835f06b646f416b82f506c23cec7638f109c9b1bcc37a86570b6205347ba8433019e01d402b931f1e2209f47264f8d8dea0194381807f047a09040eb80bf056a023c1384ec7a1ba461272ac36d1ea51fe605491390ea90d6606680c31ca905360a6829b2646053414c828f04e6138c27484eb0316052c03a86f70dea0d6487087f88143028405447f980ae1ba47048f711e663c2c067843503a202a461987550eae1d6443e887f10da1eb43cd8791054a08cc10686230ae60b721acc14d052a13ac396414d8dee1bd487086f30dea))) (q (ReplayFast.packedGroup 6 0x30c0678f8c814f001403286f70dea3ae47918013a3ea0572003c18d03223a8c8c08ebc800b001406680cf1e6e001c00280cb0681001e00280cf018603340a586f71e6e3d8419c8f8c800b334c0098005000e148c12486f50862029c0a580750dee3cdc6908f0f21be2a941148afc8493092479b4e0b86c63262291c0070862019437b86f30a464c5c704c5451ec9148e291831502961bdc552479392561e4a291c52319a5381e1b187929c031bdc37a934a91e343847b84523800e004c2ce872d0872148c793459d886216d2003c013000e197a124cf25052623c2003c005002609240038f0e84931674700827500ca1bcc1248e0385360d7c16b835b06c2015c7634e0184920a6c2ce800511e30194379835f05ae0d6c1b080570dea3c9403f92970b5209047878243039209dc8e94249800a23c403a80570b3a004c12492e3024602a43ab887f0eea3bfc7b0814b00ea4c6a669c0130cbd054e03a81528493004c124865e8f5b015c054875910da1e443aa887d0f5a49ba478c1891ec10926124800502961bdc19c8f608493167400286f51e1e3c947b0828300fe0a54120823d0312072412182488b3b00140098f36800b001421b84331dde148c7064413862a0b6c61a40058026001432f424980ea015c054875910da1e440a5917f041a0b5c4954005800a004c078c447242100160098005000f111c690400580ca1bdc379844711e2380c2238013029601d402b86f70dea001478490e10b6a09dc7af8f1f01521d5c43f87750fea45f4209822902a5001670186270026052c03a80570dee1ba437986f504f202a43aa875710fa21fc39e87750f36198c2eb8007062a335466c800502aa0f7c00780f101de08bc12482450b7e334c2b986b50b6e211c4248891110a20ec431859d0cf2334470085a71c0d001e00986631c0609e422385b5000e16fc1ec83df07a20e2c7904e038c4e004c0a5807500ae1bdc37486f30dea3cbc701818921c2111c2da8f331cc63c649728f030f1e074466a8cd9040e02a43038cd30eae198c35a887f0bae16dc3ba884902aa221407880ef2571348637986f51ca900160a5807500ae05540028062800f01d402b80a90eb221b43c8875710fe1dd43aa887d0f5a1cf40a58f011e3e018c002800702aa083419482a892eb1e2c8d190ce928f490413e8f0286730c54552401380ca004c971828b067210c44a3931f1a4217fc21d89749a434cd40a5806522721ec24bacf471ee1251e21884370866398c706433980260a2c0328339128e06248e191d8928f0ce4009828b25c601d403280570de625d48de835b06be0d8416b82f51c124c7c04f8d21128d382603a80571e4a14ac690c28101521d64436876b00ae3b646908e9c92eb0ce4009828b25c6052c625931f1ec225d4792896d1efd312e22284471e4a14ac7b087b112db1bdc37983150e1a3362295c4471efd0ce6009828b00ca1bdc37983390a5606248ec91bd11e31514198452b8a56004c19c88f12312382c7a948f18a56471400980650de60a2c1ad91bd0672052c37b86f50a22159c7c390ff056625b411488f08a570ce400980650a56398c4ba920b1ec925d6971814b00ca1bdc37985450f631bdc37a8f271f16438418a87b11ee914ae03a80570672004c14591d701521d5c43f87f525c6052c37b86f512ea14ac70449758672398c009452b8672004c14592e30296052403286f70de614ac07080bf126a25d438693048a571d6c42c882d0a22004c971814b0dee1bcc625870d19b214ac18a85531d953b4605f8e9380f6020421542238a22088c8c7433980260a2c97180650de60ce419391bd06be46248ec82d705ea111c04f807500ae3c7414080a90eb221b43b58e93259a04e476851c5802646249964f878dee1bcc66c8ccf0a32330a19cc339088a0cc219cc01325c6111c8a9814b00ea015c37b86f501521d5c43f87f50672382678f8f870bfd0ce600992e3088e454c03a805701521d5c43f87750296019437b86f30dea4bec19c840d062a335466c862919a6327e2e2865a881b11147934339a5c601d437b86f30e1a336418a872d239a3a34934812a866306240c58f64844706a42a985670dee1bcc37a8ccf1baa374411583391e3d004e03280130446482c1984223886247dc77740138446004c14680650de60d6c0a586f711a243fa1a0c0650de60a341ad836d237a3b42111c01300ca1bcc146835b06da46f4111817f1da1088e2238013013e0a3403286f306b60db478380650de6004c146835b06da0d848de807500ae0a14054875510fa3b443bf91c50361004e0098f610026019437b86f3044610c42a283318dee1bd48708c9f1ef9088e704818900ea004c8f083410f16052c37b86f30dea4384111840d062a33541988cd8881b3df40a580650dee1bcc3868975081a02fc1448f24881b052438180db01c205da111c18900ea015c054875710fe1fd43cd87750296088c2068e0c868301941478ec91e1e3c9414181d1068147860c48013029601d402b86f70de61bd405b80bd088e1e2c054875510fa1d247be8f7f0e1a336418a8f2523c23e32206c40d081d4c663fe8452882b21fc3fa40138026019437b86f3082a1512959c07f051202fa31ac315126910562228013829601d402b86f70dea105477780131eca3c240c590e11ebe4acc3c580a90eae) (q (ReplayFast.packedGroup 6 0x1bcc1af82d706b60d84002867d237a391464f822b044e0acc4d5414b80260194379835b000a19f42958eaf04ea08ac1138eb1088e43fc15988ea814f004c04480650de60a5c1af82e906b6015c38186f7029601f40ae922f01c6139c1c081bf017e10c42da80a900ee01e405345b580260194379829706be0ba416b80570eb221b43b585b525a6047a2dac01300ca1bcc14b835f05d2001494344e78dee01f4032815d01c6009400986f3052e0d7c17a82d706b60d849718057237a148c7228c9f016210c403b91b9015216d4743414b8026022403286f3052e0d7c17480051d69022600986910d0a02242739181029618ae962931106da0bfa273c0cd0196004c002929b1d51022600980650dee1a4434286f30dea0224139835b06be0d8416b84e700fa46040ae921705fe0094071836d0482251c64f44e780260194379827306b60014756827724ea3ac2044c01300ca1bdc37a84e700fa057401291f30112081c00980050cfa015c02e86f30e4a027c16c843b0c5618b43968ab104524822392c0890862004c10392108113139c009876d0526022403b80791e450226002867d040e004c273876d05260a6c16c809f00ae02a43aa887d0e7a022430287251e151db637b807d00ca057407180252302004c02b86f30dea0d6c1af921704820d8416b8e45193e01dc05487550eb221f4436877f0ed606c408f8e8689cf081c0028eb11d723ab427384331d75139e0028eb900f2004c03280570de602a492787590a563abc436829b0f22484c1af42078026001403286910d0a1bcc146835b06be0db494282fe80271bdc37a82070eda001410387c91d6e1bdc03e806502ba03d473c813501c60094009814b0cfa01e42738f0925c63c7c09186050bfe0a643d687d5031e3d9445fc4491a411f5602b85b501511eb62188e628b6b015c3ac886d0ed646fc08f44e780f2001410387c91d6e1bdc03e806502ba03d473c81350026052c92f92190e7e21fc3a584e703023b4c0b080871cb1139e00982071e5e00143e48eb70dee01f4032815d01ea39e409a814b24321cf443e875504ee01e402b86f3015210c421c8e08840f1bd437b90e1040d0d667068ea685b33ccc78c86051e79081e10380130cbd081e00984471a42111c1ac844700ca1bdc3798545040d084652b8a55065e29aa103c013088e0b6403e918100ca052c37b815d01ea084414a878f00ae081c78093431d1639c47888077026a46448d542078026111c16c807d230201940a586f702ba03d41088295004e1e3c27383d7117e074403b80570b62081c8fc84390f2a3a8c73e882f05b604d48f542118de61bd410844e79ce61f5474642d98f1e001403286f70de63ae47568545000a16d475781d10cfa180430380791d6203346ff80570dee1ba437980071d7a391c61980a90f5a1d64436879122fa461411486bd05b23364270c4e709c242a245fce991cf61f5616d813523390d6600280650dee1bcc2a280068297032c06691f106b1022637b807d00ca057407a91811ce63a340448f0082474d440918f18811304d490c4013800a19f437b86f5029602242ff80130c0a1db68708f5e8027022400982891e3d02260a580650dee1bd4044876d25c60a2c291852b01023bea3b6c6f70dea43840a5878b0112019437b86910d0a1bcc45f91810a460c0c2a282892302001433e86f3000e1f543b6872d1c023c2c74c870d05b630fc11482ad16811db637b807d00ca057407a80e32302001433e805700f210ec3028f011ce63a3409a82db023e1db442c875b0152032c0618ecb02c2394a3eac005000e1bdc03e806502ba03d4071918100ae3cb47c58e5500ee4cd43b688590eb61f5405448bf80ca3c5429547d58196030c3ea45238e061bdc291452b800a4a22044c0050cfa1bdc37a8089117e4b8c2958f250c0a23c264fce8d25b23b2a45fc0050112327c00380bd016e052c03286f70dea1e2c75d918102ba009407180f50482438419c88be993f02f405b80050cfa019437b86f51c9a110475d8f7102ba181401282411e49022605e80b70296001403286f7088a001c66992e3249a02240ae8025193e087a669c005088a001c0a5878b019e02f405b80650dee1bd4044918102ba009407180f50482438445fc431000a19f402b88bf00ee02a43ac886d0ed639543028f0b1d32334c73d4e5580ae3a9c7418cd31e2d22fe21880bd016e015c02e80a71e023a3403c82db015247749244089819e10c405e80b7000a19f402b86f70dea3b0c87088bf1d724b74272823d00f23aac7248243015200cc90180889c1b18147464cd385b6491a3eacee502c23992124c2831e01052e147800500ca1c0c37b814b1d6e01f40ae80f5088e09220a5c28f000a019438186f7088e052c75d852380fa057407a8249849202fa0a5c6f50dee43840a5834180f610aa0a5c6f50dee0ce422390e1051e19640a5827f00ee00140328057241602fc0038eef01c202a43aa887d0ffa0d047bb83eb0fa90d0632c83390c4e431c22783eb1f12154c7714339800a032c06180cf1db2397c0b08eba8297001403287030dee052c9718eaf00fa057407a844721ba092606d80e102f5004e00280650dee1bd475b8f1f00fa004a0a5c14b051e001403286f30dea111c32b85bf1d921cb47928f011e5601e4219828307d6482c00387d48297) (ReplayFast.packedGroup 6 0x19405382231d2a03ac0098f611ebe001471693230662396419cc043015a0c4a198c43300ea05f406487288447029c7af8f610866004c32c8f6900ea045c0ca81a3129a3b4c051932325b63c2402d80051c5a05f4056822307b20f748b18f5c814f004c05c80b30d221a14198878b014e3c2c20683031d320b6c2918f0b00b63de403a817d0de61bd418a81d1187e30ec386862d0c523dd410a81990f2a20bc0529182814f004c05c86f501660ce4120823d0486139496e833100ea05f4053433980261a44342840d06060cc419c80ad045710ac02180f10cb5029e11580a686b300143818e430a7e38f44b683591c41103600981a3032a0cc429580bb015a1032295c567000a1bdc3798e430a7e38f471b8e190e1a154c6ea440d8d1a1a14033806f003a0ff42ea83d6866301d4009817d017602e405986910d0a1bcc37a86590cae16c41988f0b1eee016c141840d06063a6407582db0a460c540e882150f2a20bc3bd814e8a471bd4791823d056648a4544412585b603ac141805b0dee1bcc18a81d1186a30fc10a851f024a1e52206cf7102fa02ec0ca81a31daa02947ba8eef01521d5443e87fd23f60f641ee929f1ed90cc696d86910d0a0cc4181801300ea02b40028065081a10ac27383150a46387c02183128a47066405680050a460b6c8cb8e128a47074402d80b901761bcc37a86570b6205f437b8c3b186a0854212840b0f2a013c417875d0152027c1fb90ba89cf02b400291971c411036348868506620c0c00980bb000a069c0dc87930a7e10941fb929e8663004c37a80b9015a02cc0ca81a3081a4b7427282410036019c03a80051c3e383c71e8e19013e387402d828308720cc2270c567000a1bdc29f8e3d1c6e38642a98cce881b004c0d181950ace02b42068413a32e10aa206c0050a7e38f471083151f0d0d66272817686730014710831506710cc601c92068457196c103c0df003603c61fe806a814f0014721843b1c3e016c0534013a5b6004a053c0051c3e38dc70e8e0f050600e406491948027004c0538eb72416001a053d20b0661004e8ea80050026029c94480f1040e08ac7164341a6460922103c6910d0a0c0c37b86f3062a081c7858e991ef20b6c61f870d22a23dd2092c82f0ede0492103c3150d221a1418186f70dea0d04103840d19aa0d6430282db1e2d10361a086f70de6151420642078d221a141818445040e10343d8879312da0ddc7ad440d89d639ac16d8f1086830c5437b86f30dea30d461d84eb0c0a45447c54339800a1bd470f8e1322f2390a078c0a725121a44342801306061bdc3798f1f1e023a3479682db22a203c2189c42507ee01aa078c6f70de63c9c98e870d18fd029e002828f014e03c20a5c70b06261382053c0130296111c905828f05b2037c05342d98d221a1418180050dee387c7098e2d0a7e104a0a5c28f000a388406f8447014f0d0405f40138026029c0a5928884933d9476986f70dea159c7b085531ba1052e0a5822b81be47fc0334207840e3d7c7ba8f79062a1c3430142078ace10c403282071eca3c447c58edf1efa016c06992f3189d081e37b86f509d6312c1038ed30bfe154c3028dd0840f1bdc18a896d199e154c772414b800a1bdc37a8e2d1c66390c18a860519aa482c29f40a78026001414780a701c2111c05f920b040e385400286f70a7e18d47164129829604a2103c12b0297006486240a7851e001405380f19c2a037c2238ed0814f0a3c0098005088e482c0538e3d01be02fc00b800500ce38f2053d20b0ace0a3c00280a70a7e4c8c27580df062a3dc476a8937017d029e9058567051e001437b8f87062a38b47b08ed301be154c4b380be814b3dc40698ed481473d840698ed2813f001470c80d31c6d004e00980051c4202768ff90c480273c8c04e8f2d08763c0402d8eaf00ca47547658013013e1bdc37985450eae21fc3ba8f2d08763c9c275815100224ca2009cecb1e463cb421d8f0100b60194009809f8152034c7924013881a1d5c43f877500263c7a04ec0051c42037c1478447017e007c0954089808646ba032c06504fe09f4784406584923c7a009c4eb25510016379806500260224002829706b60d7c1b082d705ea027407891bd243e02942208522813b004c00280650de60a5c1af82e906b64b8c381809d013e0e040b091cb014e028c84f8e4e814f0014009809f0cbe019404e807d052e1bcc1ad870306be0ba41c081bf017e112417a80891d1e063c79d409f813a004c00280650de60a5c1af82f505ae0d6c1b092e3237a148c0a580a50892027a04ec013000a0194379829706be0bd49718089243e476c29591bd117d001637a86f721c2004c03286f70dea027403e815d004a47cc37b809d00fa01940ae8019004a46041038013000a19f4053809f05b2052c0b091cb014607f4727422790b21d920a5c089000a19f4929860524a9029e009806523021bdc379829b06b60d7c90b836105ae0b74052c6f700fa01940ae80e32302022405292d9031e3b7a052ce87030a3a8a04ec207011202740528013000a019402b86f30dea3ab475880a700fe16a4149824104860d6c1af81c92349029e0028089013a029400980650de614ac7018eae8113489419c801301120194379829706be0bd497180a7029603c632f80f10025052e37b814b00fa01940ae80e30026))))) (q (q (q (ReplayFast.packedGroup 6 0x38640c182d706c20d0c3868e3d033e482a04ec007013a084e0b0842a84230014714409d813a072600280a51c590496022870325150276003809d014b037c3818067232e01140bd409d829219f48c0807d000a387c7198e191c26016c141807903060b6c0168e4308761814710926525ba13941218e1d1c1e031401c9194805b01e402d80050dea0a3c71b809f086602a43ac886d0f2200b410a81c903a20904710402d851e1bcc37a9314800f001c971802d00264a22016c02d014a00141118e2c805b029404e8125062a00b400386f70cbe2a9400288bf0a7d0496052800725c600141118e20805b029400392e30e060384016821101e204948cb826e824b038414586910d0a0ae409283770036005c948821f05fa065486e806f0bda4af2108d2e3000a390c11781992415081e0ca80be824b038403340a5800e0294009865e814f02b40588544814b029401680051c5a037c11540a5814e049410980051c66037c003802d1ef24b8c791818922a60a2c8ea8f71014a196c21b80a9040e0842109c05904923a62108c0df05161d5c3ad887f10b21e6c3eb92cb04224c82103d2e31e46001471981c9039a087c77a804705b9049600392e323aa00b4103812484230c5406f818905160d841598e6925d20b5c16e801b2521081e145865b040e083e2e2821e824b06249719153000a1bd47218e210876181418a893d189e21fc3ab809f0151029e00392e3014e3d7c78f80130bfe18141a040a7805a0d64381817700cb037c8cb402d800e004e2238e62800f00b40328007014e4a24002820f1c29001e032802d1d7201e40098eb71d5a1e3c0038eb1000a385438186f301e2083c7558eaf04d6091410840079d6e001c758805b1d7a391c0028e1506c203c4755821301123922032c02d1d5a016c75c807900263adc3c78eb10e060df4754818301a201940928ec30876325a124c1a3241504960688eb706c63ab402d867d024a102c70382d71d82482a092c07901a2060c02d8c96811b01fc8534065802600b475b8ead0f1e3ac475480d11d7201e40c1805b1d7a391c64b402d802601947af802d0cbe0234053c19909d902367b284eb000a38b4078820f1e5e3bc438186f71e3e09ac1228a5e805b01940098f5f0cbe3c2412484491e5e3b4c068817f1e1209dc02d80051c5a01d437986f51ec2029c3aa887d0e9247dc05c80ad0cae198c29182dd1cb200b4023808d024a490a124ced302fe01d479780d100b609dc7b2843901521d6c42c882d0eaa21f441484eb0c4e381437b86e90de63d842b382490aa6333c6ea85290d6e1c4444788931122221444087cb10c60b6418c82bf18250b663008607062e1c0433c84590a1d083e06e807f0dea03c41078066845f0014710853f12da38f2109c24f018e45fa107c01b00864ad411f412580fe1c0c37a91c704790196009865f04261c0c00986f500ca01fc14a823d0482075c138812501b207243c786910d0a1bcc05d81950cae0c0c2d885b5033206540028e1f0a7e38f4709805b1256083c07582db24ed084e38180130dea019403f8295047a09040eb8271024a036422380be824b019414a86f500fe08f412180130f1e062403a81251e163ccc76a805b06c603442ce917e824b004c37a806500fe0a5412081c900361bcc09280ad0176195c1178213000a387c70c922300b60d8c91e422f80360014712821385ba198a092c7030dea01fc14a823d0482075c138801b04861e3c0c48075000a16740928449017e035c1098e24824b1c0c1be878f031201d409291af0427001470f8e192446016c1b1917e824b1bdc3798ecd1e7613ac2b38f370aa6346c667832f1ba901960c480130d221a1437986f500ca02e405d86570b62084c7858f23045e06540cc83031d3204947ba422f9e46074402d8f331daa0d8c068923c84271bd43798065017602e432b80ad00261a44342822f032a0664181842b042616d416c4213833206542d8878f1e023c9c746805b09d603ac16d892b24ee084a117c6f50de6019405d80b90cae02b400987030d221a141be822f03460c0c91984e7062a14ac2dac5230cc514ae0028e1f1c4a3864709836305b630ba291c04305bb17b40354065802600140328e3304463c8c18a8f330e061bdc379837d1daa0d8c16e86f719321bcc65187411ee913863ad80a8845f1c0c009837d045e10360449232845f001437b8e211c4a386429f83151c150196009822f00c90ce62199230845f022421542238856010c86240f1808e4312053c433015203540698ecc80cb1e3c0c48075000a387c71b8e211c4a016c06a8433062a0744054875710fe1dd43cd822f048e383c032816b1c22028e073814e80cb0c5437b86f305ba1382009c6f5002602cc05c817d00ca3adc75c8ead00f2016c14180a325123b0c96e84e5047a10ec7558e49048600e48ca80c91d75028e756828300b63ae403c817d017602e405986f30dea195c75d85b10866029c27282411c92072405140a79d723aec21980b901761bcc37a86570b623ab40028e1502fa029c06483391c91029e141805b1d09028e0648c3280cb004c05380650d0a001471680bb015a1a34215804301e210942ea838b07ee0f42032d2db014e3d7c7b08433002602e405d86f30dea195c2d88f09217a016c03a817d00ca088c0cc80a318650cc602390e48447) (q (ReplayFast.packedGroup 6 0x2216113801491070e2c1eb488190da1cb243fd23b00c521f6223838b07a121d606683e910b921b639787b690d70a6c3704869864605d2433d0d70b4121961db90f521d5218e3d8875490c30e2c1e4414d829a018a1c8c7010faa0d9a1c7c391071e1a6242fc18b0ea1217621b844e90b71f0c3db485984ea09140e6921d04611e363c6879c90af05b438348518eba1f2c2ad484f81e64a0c095484d81e604aa425c73f242a021a423c0c723ca0212420c1710e0d20fe0b787068603009c09542f985f21a2c1804839831646d2394c0790e5120de02d8c328e771bac39d482f8d6645aa416c285246d20a603b92ca904b033c7b5481b886a47ea40cc2791dd1204603992d0900f1bac84e409d830202723fdc073123d1fd637891988fe71bc492d453f800a14fa3f8c6eb22c11fbe375912e8fd31bdc86846e78d4a1b9a031c05700c5017e02b805e80c3015c030460f8dda183a306c6ed0c19182e376860a8c131bb430444f38dde13ca277c6ef09dd167e34f859e8b431a7c2d0414f80ea053a106c05b041908c603b823082a301d40a8415580ea0552042c0730109104603c8410842b016c10a412180b2048208fc059023d103e03c840e810f01cc043408b80e6022a169c6a305a50b4635182d085ab1a8c16a44818d421202242c6a10909120e350848288ff1a8423f42cf8d460b3a119c07704651b4634e86d08e1f1bac38743198de20c6227ac6ef09e913c637784f0863f1bc418f431d8de20c7218dc6f106351b5634e86d488fb1a8423e47118dd61c4238ac6eb0e29168e34f85a28b331a7c2cc459b8d3e166a0a5c6f302951f9e43a88648fcb21d442547db90ea20623ecc875107d1d6e442875a8f4b22143d2472b90da1caa3c6c86d0f191d8e43687628ea321f43a847d790fa1fca3eac7e70fc91f463f387d08f831f9c3e047ab8fce1eaa3e5c839106d1f2641c88248f6320e440d47ad907220423d4c85f10ad1e6e42f884c8f2b217c3f8479190be2102397c8910e5d1e3e44888508f17224442347858fb621723bac7db100d1dce3ed87ee8edf20bc42d476d905e213a3b5c8590f091c9e43f87268ecb21fc3f44701911a1c023aec88b0e011d6e44187008eb322243804757910e1c0233cc86b0cf11d5643486788e97219c33c472f90c219e200ac72f00291cae39580148e4f1c9c00a474181d601648ba40a382fe028a396c6a324d51c9637792c88e471bac93647218de6447238fc07f21f91c7603f90f28dcb1a9437245ab8d4e16aa30dc6f50c35090603f8240847301fc11c423b80fe08ea11ec07f04791c2e03f90a4847f01fc11f46e98de61c8a371c6f30e3d1b86379871c8dbf1bcc39046358d4a1b7a248c6a90921140637b85008c3f1bd430f45038dee140a282c6f70a0913fe37b84fe8b5f1a9c2d745ad8d4e16b224bc6a9092d124e3548492891f1aa424744958d52125230ec6f50c39186637a86188c5b1a94370462b8d4a1b8a283c6f70a0d004e20480128c0f001491c46038d864432300c39321a517fe02490c28b6b0014721459d800a38f2295c0051c75148e0028e368a430014719450f800a38c2276c0051c49139e0028e2089cb001470f4413800a3872206c0051c31102e0028e1286b300147084343800a38521a0c0051c590ce60028e40862f05140d940a380ea028a189c58500550b6642f87a885470c841354249832a04ba117c27901a20d8c1514129832a04a2115c18900b60b6c96642138ffa11420e4c51f0a3a48d41a241b7833215120d8c56102bb06642a1414b8c721c8a092c82f0fb1004e00386910d0a004c8c0862a8027001c009926104220494021916f062504963818521000d048e28c8b828027004c00391bd081902a63ed87fa80270844003828d0de60db41ad80ad08260b5c0098007051a1bcc1b6835b034a001429f86f70dea2bf2009d2db002500b643e87728027001c14686f306da0d6c05691bd261a487c05980130572465c381833104dd004e0028e1f1c4209f4302802d1c85001e0038213002608440928223000e01f437b815d01ea0722052c073018e093c01c80848027004c003807d000a1bdc052819302ba00648628e331c5a01e40af8161230200147128e13248a383c708827900b2063401b80a9010a1d2c43f8757067238da054c0050486091c9328e20814b001c0028249000e0014117801304564b8c091870306fa001c05280792302001471292231c26386402c818d06c6052c70880e5026606c40cf8e3d087202a43aa875910fa21b43bf876b036e047c09082d70a261e4a0d8c0052302384c02c80790dee1bcc0d8878510b21d6c05484310872151471e414b800a38847128dfd0e061bdc37486f302ca03d4707826d22ae091c93c8b59033e2d845a186010c0e052c71e4249814a38b2117c0a51c6508ae00391810d221a14181870300260df418340a5814a07260928703235e05ea052c0f52506455a04ec0e50266047a009c09d0516001c03e86f70026064c0ae80252522087c2e292c280270724003809d014a4a440129157029219f4009801b044702b40334013813a4b8c0028e331c42004c3028e42814b029404e8007000a38cc0098e43000a4b8c7108605087609fc8c08e1300b238640c18079013e02a43ab887f0f361fd411192bb04863bac11842238eb621643eb827f000a) (ReplayFast.packedGroup 6 0x3c2c24086730cee16848ec82d09e17203c40987910f823c2a924c3a1248f15c42cc46698cd219ac8d152458d920d2c36f5243832e3db291ec6ad0d9d3c962868f24a473107c21645e98aee17a291bc5090a2e13ba91ac325013609b21d6c3ad077e00aa919c33306cd435635190d4a46340ec8218605209948ae3ab9101059d48a6404921d902a12722f4c5e921d5486619387218d8e1c8290bc08100fa140a904c07b003e005c03e91992411484e361862ca41f17dc3164f719ee215728ddd1bb228a483a3aac75524231eb423e520f8646482e03d801f002e01f4904c11502f1481e0f8872ca4070c8c8cd51ff8a7a052a8fdc53d0dd147e63138710a3ef189c19386e2a3eb21c43dc927ca3e7042c8f8c2d123d71f0443d9118a3cb01ec00b807f0042080c13751e18996123a8eec59b23b31e443de5169864245a28ebc2bd05a146e6191807b00fa46e28eac43b09d1474e880872ca39b1a7419b8806a1ab435439651c78d4e1c1a8e2c8710f721cb28e1c5710b3546fe040807d0a5e140a8ddc0b501660204379835f000d46e60e18176a36b08a430551af897646ae22d847ea333020403e9198a22b1afc88a51a588b212a423f51a388fe4686168919d8f82204a8cdc07b00fa05da8ccc4650a09465e00b802103f94656190807b002e01fc01090db1c6609ba8c8c7a90f9d463e3ac87910b3146363d4860aa31309bc8c2c0170042080a73dce7b0c1545ae170916b0da145a603d807f22d14606378875aa2f3020403f8ca2a1a31bc486851738d6645ca3e2c7c5112945d68b582e0a1e71f04879517385c244648b5c73910f5458615f911aa2a700bc03092cf0ff544e642d82e0a25f1f9c44a4ead9d5a1d5a88ecef508f9443631c865ea1fb20f43ad866d0b3543ce43d86d0a1bf0a440ee821ea1bb4d048cd811ea1a70a2c83f50d18c4608a48ac922d0631433e0f181e50d3141fe0ea821ea04b03841bb82b8a047408c2a785592049408e83f85532045432e35a8710a187038485ec197017d42ee07090b9833202fa853c44707a942968b9886ea13f4284368509d8ae21682835c69d251a42527c6c3070c553e2e275840e9f13014408a4f878c0a10427bfc18701d6053a7bec28d06a93de614682b89eef45942274f75a59e02127b8c7cb0eb9222601f88889edb01fc14980be9ed70a5c10e4f69820245527b2c05924ad3d860c3814f261e04827afc05500553d762c086cb0d313d6e13a81cd048a08c2098c19b01f604c278bc43f1e2d3d1e0ce829306a93cf688087e09e770cdc84a909b22413cde04d817a9e670a341af4f2f8ade166a796c459094611fa3c5c78b10753c9622c8f249e5715bc9074f278f962262792c4a30e4611fc40688949e470ed424b4f21873a11f278fc4650f8d3c76232848e9e3313347774f1787260f4278ac6f70e0d3c462f886349e1f1f6442a4f0b85a619d42d04f098d4a42c2781c68d0e0d3c0631a86870b553bfe2f88e729df70af43e082ce9deb1eb43ae456583521592778c5170a121572777c465092139663108e589dd7119424a4ee9865e0c72772c6f50e0d3b8e2f990ea9dbf0f0424a4ed98776125a76ac2bd06660b823d1c78f0f453b4e20f85049da315b4766c3c10b593b2e3e6910124f93b262bc86189d8f070c1bd4ec3883e13fa760c39d091d3af61dd90ea9d7715f40154eb98d5a446443790991d6f1c3c75ac6270cb513ce28b84f29d6321e488c4eaf80ea01e4723845b10423ab6406847e9d571ab488c4ea9876e10ba753c29306b53a8e43891189d3b044c24a4e998afa15ec0154e9588ca13fa6f0c2ad1bc1391e2858e469d1f191c3228e8d9d0a159a745c647017d3a1e94c83669d0b07040dd80be9d0706a42b34e7d894e395273dc7a90eb139e63808665223139ce2bc85aa9ce34a343674e6b8566197a734c6390dc5399615f831e9cc7133c8844e5f83ae08ea72cc07900ee392272ad28d2231393e39288211c9b21cc88c4e498ae21832723c45b09e9391614992669c8701ec06c80be9c8300640fe4e3d82fe03ac27587289c770e2c1f983ce8e971e6c3a54345862a0d1271bd22b084138ce35382029c6300d406683e500c538b62bf86189c53012485c4e25834204aa189c5870625388626f853c8b8f009c07b80f907ae171c2e686988f3300bc3cc4e1f811205ca70ec6c90dc138661cb83950d31385603b827f25dd08ae16d822b23420832709c3750e0d384632286e09c1f116c2774e0d8e9e021a705c28d032e0d52704c1cb252646341064e0787f601aa702c43720d616fc1fa83d09c0710d43a84e01834202fa6ffc3730e0d31fe01783df18fd37f61f480610e8e1dd42294d21805e021a669c57921d5328e31c861c993f14243ab4c97851e0ae263fc84b00c1313e2b785a08f331d240434233862a09fc0168799189e003c1194c4f862a06240a74c4b84ce1c1a3c6c1a512cd07de0e682310f1a07da61fc63b017d30ee2d883d09867021c90a878092db11141eb49678536432a4a6c44507a9251e2bc861e927b1d8c3a6493783422132495c38b123f11141e748f1857e0c6222ac77508a923ae39681e1063122fe16787b90fbe0d92448c5590365223e2df83d684d309a4383488da2ca11522a8c551093206cc955812091171d448dd488988f2043a443c121261e0542435c86b06a9))) (q (ReplayFast.packedGroup 6 0x3932a1ac321222d3b062508ec0a8671a7434f8c24a8630ca49e5542f86664f2a9cfc6b1273d50b60128027048202f42105403817202eca01542b8d7642a23f1c7e306d139960a48e64a85300948aa5427820e0b42a12c3b72619508e08582d0a5c34b8488c54218216451a724c6211c91507e0d481071e6d50761888eeca8371ae41998710a8331acc3685417804e007408a5415820e05240bc541387361082a08cde10cbd503e0f088f0a2c31bc43519160a81b0cbc92c940ba21e23c2a04d27d227a4962a03c443052a500aa02c1e503ae16aa9c3c627270d500e120802908414f1e9e38894a803447c38853ff876e17a29d3d11910e21ee440593a6a7fb19dc23f53fba60a1b529dec6eb27794fe643886d0a7ef21c436a53318eb61d5c438910126621b429a8c5e726a13bd677a8482a78307a49e053f5a2020b529f9c5170a3235da9d6c4bb27594fc69908870a46f116c91b53ef8aa64cd29f6c6c11c21444622d91111c8d4fae84c8722a223444423e53e99e7a0da23fcc0d50ff14f9e00e8202a7cb19ec38353e38886197a9f0c0b9038d4f7e73281e10e594f768529118a7b717c42d553d98ae618a430747e78fce215430650e78742439a9ebc5f70cc54f562688562a7a70edc2d653d180aa10ba9e7c3b9085d4f363e082d0a65f4cbc84a48978f52225c38853cb9d0e42529e4c1fb0b594f1e4399258a78b1a743508c04a787064c05f53c1853a09c29dfc1e905a94ef63ad887124b14eee19787f4a77312dc25c8d6ca76f12149dad19d05a94ece0ee829104814ec636086dea75f12dc25c84a31aa14eb625b84a314094eae2568a14a7534ac438853a788fe19dc16853a58dd61ab472a528da51a1b525e1c6ad0d662f0a5eac6f10dda2f529d1c3091e994e8625b84b917ed4e7e2568e54a73b12e425d89caa4db131c9364f3b8d723cea2a8c1850aa138560c48e14905f1bc4417525b8bb2496a9cdc0dd00dd0c5e0658316868b09fc1a2422b850608aa2e3c4470b8d259e03d8966a553143495451af8a1646ba924c62124914df60648086a1870a348614f6181d63d82279c50909e531fe0648c7e905309fc414481b81a6206a40cc0d1103120460178810900f1a74403537788664df284ec62121394a5e07d9296a3db0ccc3f74f2d8a1a3cb2757c50b1d5d027602c809c8ff7030c3fd47e9800a1fa238fc0750dea1bdc03c91ec89f3067c27c45bd8b7a4dda309c6130e3d1c2e148870aa73301d403b8e64a72f112414a80bea72b111471d53938dd61d629c8c1f104ad4e3e2658562a71b070c2b3538b821646929c4c34b25094e1e1939284a70b009400c8202a61f036c98748dd84420a6446e52758892069438d8540915b074493a48a9917222a425388ac89f3040c27c496781ae259a106c1cb050608329c1c4650a014e0634c838f26ff160c015515f8d5a457c387537d870a103a27ec10309fa455270ec35b1c3a0d529bdc585083a18629afc0e126bd4de69bc8d07094e34a29bcc4a3095a343a9bbc6870cfe1a3434981df0516087a9bac4a9095e12d46cb537380de01b4058801d079d496e357856f24b61b429b8c3d909b14dbe285845b08f94db62808420a6d70db433153698e1e426c88c529b83964a6a878d0f109b14d9e39a86d4a69706cc9a587889ecb06040688f64a6cb07f42d647e38f961f8a9b1c6890d2e0c0a9b0c1630e0d4d7e85882b8823f063c08f535d907e10ba9add31d22a93ac6358849b0f623ac29acc037018a021a3bbc7630eed24f601b80c512794d5e3498494a6ab0f049a84fa584ee09f47d25353a15e1252741c5111d054d462bb90eaa69f21dc36a534d901612029a5c77508a14d260e5820ca68f08a484853458f820b529a1c6b122314d06368913d05a120de0e88836a67f18940f882d5267b47642d1533ba14a496299cc6c10c694cde37b8544a66b1d441095325a64a139a009c0130a414cce28591aaa3d747ac93e53318cd60b42997c8710f72475a996c72f10dd4cae2b886210b354ca62bb85aaa64f1c1c1b98310a64715bc2cc53218f720b5298fd23b00bd4c7627d842aa63713ec2118172a62f496c36a53158d5a1c3a988c41f0c314c3e13382b8a61b026c217513f865e44fa982c87125f71ee416751f5a3ea1b52979c1f10c4a168a49ec087127a043a977c80b10664ba6286855ca5cb1b0431652e386420acc1c052dd8a121cea96dc6a521594b6636283050c594b4e0858484a5a3116423e48bf857a22fa436c86d059d4b3e8ec82cea59b47bc15252cb86463c52964cfad02763e4a962c1331f253f967f28139027e3f8a7f2cfe5026a3fc2881c50d22054b0e362862ca5771f5444d52b9864a026c1384f37864a3cda95ac7b905a14aae8ce927c90c71aec4319136a2071164954910321f14aa60858f2ca53709dc41b512ba2560d9a94bc19b02554a4e43f8800a4df010c937518b8092462a249c01d004600a48498492a517103c1d287eb0fed4a2622383d0a50f02ec05881c6a50b1b2437144f989f2455293cc1df043949de1cd8698a4eb09f410a4887830e03ac0998886a4df035c035478584621e843c28632a4db06bc74386d4a4d705ec07a9154a4d338dc21552678f1e1eda92fc12b0605496e438883d0b31495e31f92558d8e1b82929c6af0d9d493e022806ca49b133c3e34f0b8742) (q (ReplayFast.packedGroup 6 0x20349fe53458a1a042c9a255a5873a1682ad1c50d2991048e28b8122ab4347b488fd11f28e1567e28b85191449225e44b93f58ae2182a12bc1f127ea095a86bc6ed21ad1eae3d58844ab3b14342848d86ab3714342848d3a97fb14342848bfcab3307c496791c2ab2f03740bd518d8eb215c48c65595a25a564e79e82d0ab23444c22493b0a8871424a21558f888214f293bc44324ee1082915c1f1245556362ed8f2eab170b3c2eb91dcab1347642d054538d3e514a8d0c10b2341561e0ba81772b0b012c08a5583857a558aac0d0eb00aa07f2914c459245155feab48d39095e280aabed56b1a9212a4504557ba232426c3885579898a350a727c6b11c9d55de05e829523f526ce0d789b2aaeb03fc09655738d8e1b8aa81d503211d55c6099855ca74b1a749d24eb791263adaab7c409073a1092ab6c1af1ee155ae25284bf144d55a625584c51429559e26a90c0aacb2084406936e9d6f1adc28c8eb6a1f3117428990f8aac7042c8d091aeaa6354c4282548582165212ab0c2a1053e1382aafc0b10a8555763ad88930e1d556e0838174aab3042c8d752bf8c8a196a3cec1cd0e561e7495f551b83ae546aaabc4c1295539f63588e7caaab144436f5553857a0b82aa8c1af06d143b628892569cf343b488c4e559cf21f0416786710cd63952aa7cae10bba2b1aaa6d53f097612fc6b2554b9b32131c5115549857a1acc16f55478a1a142c6e953a1a7422fdc61084b718094e86aa393a109862faaaa3cbf1097a2ffaaa2c50d0a16346aa9fca41142212dc510553d882e1092888c50b22214ebea9e93af2a4628849ba8d80aa7b54fca46953caa8714246c655418a32440aa9fcd791b2e12c469e553d9aca12946dd553b82163fbaa9cc6ad0d661abc647553782560be2a9ac4ad17d954ce26d848eaa6311042a1552faa5e306c2898c10aa5f146428b8c08aa5b54ac4e384b5181554ae26384ad138954a60cb8174a51b1a749465527937a12bc5c55525946e12bc6d95523898e12b42618a04aa43548425a84c91a91548650484b1144d446e351911aaa3f05d40bc80d9038d547637786ed1bbd39e643d8e78aa370a2411d5519817a14f2a8bc10f0ec206caa8ac6ad23e1544e0df837ca84f115c33b9426aa231ac425892eeaa1f1a242438634a77f041c9df550d8baa111c1e7515f8a3212b48af5427a84e12520edc1db03f94fd69fa87a6aa171acc97754b58dde52d2a84c75b0fbe0da2796c4a31e59541e28685091b15541692d8bacaa071f6c4104c918d5a1acc6485501a4b24bee85188710cea4beaa7fc66b259d36e66dc84b5147d53f68ec8f2ea9f712b42618d4ea9f3189492d4efb8c4a3beaa7bc1f1172553760f894dca873145ca1c54f586661c8a984d3090cb553ce0f88a60a9e30a2c32e4efb83e23beaa77c6cb0b061a62a76c1f114d153ae28f85171b7553a660f8509182d539e04b83c3085d5396640850918f1538e34e8e54a9c3177c55954df83e2297a738c69d1ce120d641a9118a9bb1d5ca68d1010fb20b4ca6885a0a9b71f942db54d9a1421b3aa6bc10723ad53562bb85e521d5534ea4c909ca94b1884a5254d1873a041c24a54cfa3ba0b522aac333299e15542a4836725761fbaa67c333212a50bc437854d21321fbaa66c1071ddd4e063659380a997119402a805109293bee3518efaa32718a4a349193219553265bb850916f1531e0f88ade8e6b1cd436854c3a986364aa62c62724a1427e310909f248d530e2568d7ca9070a74a4154c188ba3602924c6250eb548461d092492422210aa5fc4591b6552f60f88a56a1af435c92354bb821611fa6e8c50b0a1a3742a5cc6af25dd52de31486b50e1d52d622d911c9d470af49738ea2a967147c6da54b18c4e51daa57c50b0a1a304a6eac50b0a1a3752a56c4a71b7952ae0858668a95317dc86054a789723202a52c62316b551669759458a9471a8c9154485a3421212a50c5190e1d527e26c8562a93b07c4931c56f0d5e498a35ec2bd0d7a1cba614c6210c462cb2612cc250bb630a275dc5af0b560f1475d513b864e44eaa4dc62728f152668ec82d4a92f1bac35692eea92b12b45fd52eba5d6198a984d3090cc5524e3d886b708b2146424d54918d960bfaa47c5f10d8a135431a548d894e12f46a4511d8d424472a43c6a1290e1d72a45c1f1260b4c1484a5489a23221c441e87b9213a11ec16a54878f5a4e2aa42d1a12715520e0d48368a903177c924547f89822722a3ec6c10dc151ee2689108a8c31abca305479853a1982a3bc5ed0cb551d625c92eea8e707c4a38c2bd059d49de1cc9276a68b4d14380546f8be2196aa36c1e928c551ae0f882d4873700a400e839aa8d315cc31486089df73bec3805365853a198a1cdc39b071a4d92a33c4b90cd14e9e2ec9252a6f34de468a46698cd24e9a89ed13d0d9d51961938364a8c715dc2f285aaa8c31764368545f8f7e1f043d687010cde120aa2ec6c90dbd4bbe3518e549e5b14649778f2ca8b714647b854598886195aa2bc6210eb5515622d84591b61514e37685710c42514686b859aa60b0af4982544f8536197aa26c4b11415512e2ee8b0ca893097432f53f1a7e24462a23c1110055511689e86d4a887144c7b854418d6e147c39d543fa8763584a1ec4c9147550ee26184c7141550e628c8db0a86f0f0c74e4e4d8d5a) (ReplayFast.packedGroup 6 0x492c3a8821508621d9a1a1c4950b4e198a04fc26109ce01dc02686f70dea1034971838103fa00a40ea91ad09ca004c1a1805b04fa10843f4817f0a46027c21893ee8aa3594c3538323011e1c1c37b926f042247a41b6836f09da10349118edf068605d426d914d0a5649442058ea124ea03ac2a8859c9dbf1a3c0b28edea3d31a9c191870712eb001c2048606811f594c8f4808e8f0f0a4c12042a7aa7239c2047d46306460d84937807b0d4e1c1c3468211082616b4211800706da0dbc276840d2446578c0ba8343229a05fc20580eb2626151c0da87810f0e473c39981510a7e4c94121808f04d60a9c3c690df12e94c9637a820526494c4e9899670abc7108c00386f5235a026c11f9324a3d3594c191836124de1a9c02682612ce6070c3839675081a1bd410884e729aa578c03b8165068605fc1868f89004a03cc0fe840b04860acc02c84ed06fa09d49119251068e47a2118c605046159d62d3842306461a9c383821126d6001ab39d653064649bc353870709ba59c69d7852aabc7098402683230d4e1c1c10884e72bc6026c0fe55e386b20c8c1b081d509ca09f48d6817506860dbc186834105ae578a8d6c029004a1bdc8aa91ad017659be8d880069c4b0bfc71282fa9e071a9c78185acacdb1194a9954eba9d636cc28c8dd28f771eec16753c58d464f12b35c297043d594eb2994d52cd33c5c21255e3862a578ab33c44507a104160ab8175032a041276ac6b91da9324e6798329192559961978366acc7106c21256618c462c72a60d05f20e21c3483954bfa98252fc6c6485ba8e2216c76a565f82b21402b2ecc5118ae12e462e51758d5a45d475556238452588ab29c09b2ca61794a31804f03fa0244b2e82b90cc5597601480bd079d596e344950cacb31b2cb088698ac830cbc618557b81b6198aa91d57b153546ce54e8ab106522b12544d57b23662a22a90d5232a413666b208add098632926c7cd8f1b31595e17f965581fe1a62b29c3b107a5594605780ad06b5593e30f863d047159360b48706ac230b24b26553f96e22e8425b8b7e974702bc058865697335844a9f4b8d97462e642898b8cac9b0b2c015557b86660cdc54f55798532087a8a5d14b000d4fce356957aa6d31ab49b44d85a7e63612aa6c51109fd54feaa6953f2af2365ab25c15b0a095926197912125620c72b0ac1a106b533ae677862919d527de4fb9614ac8f117428f9136ac8b2a4428b8a92ac87424c01581110921590625e84b9195558fe2ee8a72ac7b14449e3563b857e4feab1cc09b085558de34b82faa7530cbc9d4831cac6b0cbc18c49f3865227ca6c2cd790a3e3612acfd59f1466147c513557fa75a55fab19ca392c63144c518562f8a32145c574562d80a60452b15c1590a0958a6362962681f303dc07c86989e5b042c796562785960beab12c19706b5588e396832f281d58863539616ac3f471492c511fa23e506ab0ec08f02ed586e2368500ac330cbc5375537862254dab0bc3251dc94f1e9e39314ac2b585468749f793ee129c4fb84c113f1583eb0784a709822892a67c6ad0d3e427c23a93bc9a0707c4a674a1f943e129c2608a2c93ef340c25a89f6ac1f285c25a8d76ac1b583cb0684bf09523542b0acd19095227faafad5f50855285625e84c9142926c6b0a8b65099226c2b0ac4b1096a26b2436c6b310d9584eb0984a7098226c2b09cb75096a26ba50fcd7f096a287ab08d611097a129c5b2561196ea12c45b144279e3e109ab07cd81144212cc6a1560d94221294517560b96fe2e2c25489bca67b4cf41674427876a1f1c24b84670ad6158c0b5822d084d54060f89500ac130894204860cac0f0c4417c435d815e02b41ae56058ac615ac2998e848c1315c430455af888656ba87bc51f21ed580e08e8ffaac031b2c2ea55ff86660d9287bc45d21ed57f6183862cabf707c452d55f9a5421142afbc6c528f54a0635b92810e1d1eae3d58258abeb110471b55f3a5761c42af8c4150ffd57be36184d12bdb17bc31a55eb89a215aaaf4c5330dd1579e74786e0a983116ca6055e58ae6182aaeec2bd2bba542a9cfc69d273d578e07392f8abc343fc1c055dd8942577424854dd8d3e5372915c69f2455577e1939172abbb041c88d54ffa9fe166a9bfc58126fd576e1da8424abb312d452155d7875e1252940d2810939575626384ad1361572634f95c8ab5356a439253dd8d5a4f72ae9d34f0b353b062868ada9c9b1c8c726889490db07c4312869f10da115c0f886b3057a0b3c3de87c10f2221ec2d08ec122314b3e967909cab4b1f6488082d5059e041c33a95a5092957461ce8496ab731884adc4e4f895a393aae7c4ad098e2892ae6c40908492ec6312862117614fde25c850d0d3e39543ad94b50b2a4fdaae5c0d5089d57260f88e54ab8f18fc32d55c58fae1d229a7c791269d470e8e186d4ab87035413d917cab8317645824ea38d663a8aadfc62117295226a44847508ee534aaadc1492ab556f631f9476ab7718943108b7cab731b3c8e1d0a1238556de26084a7144d56d62048e48ab671b0c2f5862c8907467424155b18c8e43fcac5d513017d3756ac5933890db0af44364d999baa3662ac8d3b12b2214f2ad7c081017d56b618392e4a8470af4a1155ab83e229aa6c7c50d0a12363aad4c14902e9569e2678634a7fb12ec08587572236)))) (q (q (ReplayFast.packedGroup 6 0x28a2bb3c6a50d52266456c84c115e55d9638d865eac67567cb198a42aec71b2c1815761857e08a418f575f8c72196abaec57f0c92186abadc6a9216123ae15f88ea89ef0d4c0954399873213dc210575981f200aaa22c10728895d5e17d82ff0342595c0955445a4fa1284a22575583e24beaba9c5eb2b8d5d461e0848eae9f18fc2f2865aad6b1124b5a574d8d8e19242ea574b8e0609acb0d41b58aa606d2a80c6ad0c4a5402ba4c6a91e295d1e28b9314aa2f03940c09516ae8b59bc1c68006aceb1ab484f5481a90212f4a6c563780a6123a882d2d108b244126e2c33705860c626d2c57f2ce934ce31b8e2c9497371452584a91b4932763449636989334cc64e833718915d0e06180628ebf060c069875eae830a541205273a1220ca4939573fad661b7ab9ed2bb24655cee2668634ae73007403552c9962253b45414ff3806601823d9c1b50ed61eca7d0d2c9028a04e47fd4f919f2205147f94f919f4204ec7c8412181d60482b9bc32302ed5cd686782388e3b433c38e5733805e0182b98d4e30d661ac4629572f881213fab96c6b129c50c6e161831aae57068c09747738ee61d4a448c0dd032a071a148c0d3112107760ee82910439547ea8f819502e95ca60228114ae4f03740e35725825e04b4056801900d51cae21f839307ad156e21e84370ab50b8e02c805b05c508568ef872b08be0852b91c52f0a0153fe08592b4a5f74bec33394fea5f74bec36852cd819a4b340314ea38d463a8ab90c433089d584e10c81fc9c9b12b4726470f8d5e18a4387512fa25e44825bcc6f7222d204e40987d526ca0da24d7cb79136a12e44d7560b96fe2e8425d89bc96f3131c2608b789057584cb0545298a5205448e7882aae3f1bd488b474b8e9616dab8ec57f0ba95c6e849848eae3314942705717a7c618ec30c57158f821cb2a6dd4db11294ab619092acae270154130571189a218d28c6c69f2319216e35c885a8143015c050570f84ba1c1ab4ec03101ce032c0a8969d00c15c360c7849904295c2e073817f02a1079611e823903ca1862b84c5790c355c1e31c865cadef5bdc3ef57058c72186ab81c34b06193fce09c8ff2aaab0c9caaa5701819a018ab7fc6b123d51f1635b87c50e45519e2869466adfb4aecb3256fb876a136ab7cc32727b95bde95796f2adeb0c341bd56f3857e0c6ab78c3b509295bbe1dd8ee2906b143425c8834addb1bc415f872eadd71ee437882bf284e1cbab74c3ff09295b9e161832905bd3b2631c8ec8a8cb519494256e585661972b71c87110164b429abd3570b595b861dd85e8adbf433c12056dd8ba255e21a2c18906895b5609996d4adb7026c21646098c4218229fac62127e95b6637991c6a80f1854a0352478c42491a4b3c1a512cd5b5e3758cd8acf71bacb3d54338d4650ca8eac07923a91ed602c87b49c7b10e471e4e058866381241cc07510715b560c08214ada70f7c01a8060ada3011c89953e9a7d249f2924c69f24913c9e2ad8f27224143f634f90fcad9f0ac415580bea3434e2c15f91a0ad9b0244afa56cb8b020f3ab64c4d91e995b1e022806a8cab1b1c32a86e2ad8b3d3438356c3a1fe197ab60c5350acd5afe37990b09d0f3a1c36856bd8bae196ab5dc6f30e0d3a2e3228e8aa89f0a34a2756b9882e13fab5bc5331c215ad614790baad670d3c1a680bead6307141be56af8a5e159aac9d5932cc95ab67f78fad026a3fea852d0a524795aae28b87eead53013c0298172ad4f01ecb52c08108595a8e03e80810a095a8615f832f0f755a7e3218660876715ec1d990eaa96b142ca5a494f896a13244a7569da39e1cfab4dc4c1097a28122e7c5cf0d315a6619181c302f5273619789ccad2f06941ad569588ca11a48aa56938afa07e42d55691a7665a442ea5405a80a0902b48c6370c8609029f0c0af27c15a3e0c99154ad1b05ec0bb80f51f11324e6498d36aacb09bc13882ad0481214628c8850a46f559491b51b58ae646d2a00c32f28021cb2b45d5f50ac55a261148ee8aa4f18f4971865e84a708a412945658a2215941b352c5aa4e2e827f2cfe51f364b147c756879746198a933d2670c155a1615f9652ad034534b405683844a052418e56819d0a59fe2a28566acfb09141b2567b8de21bb467856798de22f6266cc6ef0de23362b3bc3c129a959d631b861aace71cb4b38c24511e11c5631385110e2950a60cb9651038d413e2868ae4a05b3b7432f502ba85208e2130c08104c1023e04795809fb714345734fd39fa6413c7ed824b20593f662868aa29fa73f4c122824f1fb13f4e7e9824720552cce199832f1665594e197831aac3713b400393250825578e1ce842eab031804215548d81c2071a9f7c15b2c354df6144823ca627150c2814edd817a3b72971c289051e186a93ac289047149061148318a43f012403651e980aa43aa8dbd54f097252328a6c0b9236d3b7eb288f7897472e8c64b4edd81620ae2750d0e1000d39061cd84208ecf00ec9be45518d2a0764ac04347833a45521a1c0251c8109861c6802a842b0394090409f856609c2047d65306461a9c04787070d1a3b34b2986a70646023c383926f0aa2070c8f4809f24de594c35383230e0e070c206854704c2139c03b86f50d1e0d841b68edd09da1394920922300b607441a18165229a0c3490f82d7068e49440da87830efe) (q (ReplayFast.packedGroup 6 0x507606780a0a6e30384103529388660e14208518987f601ba152c2750549461607e9654a2c7037c05f4f5f80ee09fc8fe438f871e3d7a8a9c0d508a50a9612282a49fe70f64300478585021e121ccc44107313fc61fb9162906f01dc41b47b389f64382117c22f06c6060c3d94f599d16197a7a1c4c1098e364276bcae7065e2a8a647cd09065e32e2624cc4919da0ca46474e61991a34c41948ce896672ccc623833719352cce199832f186d28066248333065e30e24f9c9f3166a2d0c19b8b6093e72ccc5a0832916a927864e689f3140127364e689e09cbb40847cd813d1fe1324ea918c929ca342546464e2b9c460d8c71549af935e582a42cc0cf25265c82109c0d110b1007e1598213003e5ea270ac5f90cb5007e72886a50566007c1848ecf1c2a39749d14e1585661a9400f83091ca23b3c0948e912ece12647a881991c29007e35282b306223944767801f1e9a39762ff8e57811210ba00fce511d9e007cbb392fd1ca23b3c33d86831d220bf424c81971ea238562228e149ca3394410982b310fe5ea2728c1a90566395a2e8c4472dba17447284e578d4a0c447a6856b2ef121fe0448605a31610ba227c0e50f69084e35282b30622181412f807b089e007c35286a9055a0acc43f816b2f6a3c6c97e8e9104265de4725c4d71e99084e7258f49019e084c85d85629c97151c09a803308623d240678dfd1e9a084e02b85470ac23d4421a82131ea2063c03b875104fe0a0479f8f59088e430a43fc87f0ad61aa400f86052b0a0acc3528ecf2f6a113c43f85471e924dc409f80cb111a3fca43fd7791e9a1a9435484d68c0b392c22780330566090c30280c310fd392e35282b31cae1a941ec86a905660fa418896c8889f5074bd88e61283a0acc3028e5d283a5ec435391851c96007c15a82ad0566090c21780cf0d4a1aa48a987fb0ea60c44b1697b50eea04d42278e910862081a72ec2b30d4a395e1888f488c0b1a941888e56882b5c8430287ff082a1042725c2ad0566397406580c31d8a4a747254e5dabc639741ec8ed704ca21847794ed787b25602730c3d92f3a10ba72ec01f055a0acc1218e611dee3b5c94e918922a63972730c2b3283a492c35282b31e86007c15991890e0a090c0bb88111cc2200491d91769cc3206c2278e610862067c70a57b18566492abd5c4331eed578eaf1941d85660994925c6a528394626354813f1f125ed27a1c3111d9d38563538705056a3784959807b231121fe3fd887f0e99007e35282b30622007a0e5cac701f712e4566401faf56007c0678f48803f007c70a8de1086203ec0798e9101ea3acc0c380752f561a9c9c28eed0066038c0128705056a0ab415982431e863b3c09c81cb02ee097c78d835b06aa191416b8f5905021ed27a1c027003210c435386a902d6071c72b8547010a3d243a9877508a60f641ef83c91e853856bd586a7270a3bb401980fb01e63a4400f80250cf61a0c15682430176385409c8ecf218605ac17e8f3f1cae087406180851e0a1d3416d924b0419385605d80fb01e603d475986a7270a3bb400f8025055a072c86187050457026c0bb41cb9d2219ec34182fd1e7e087478281cb045503ee00f86830e0a1a0415a82ad2f6603ecbd582b30d4a0c4435393851dda3d24067802700321aa4bdb83c92f7103eebd582b30d4a0c44bda97b11e9a3d24067805701c6007c33d8705056a0ab409a813f1d223b3c07d8207032a3acc21892870ac2579c0bc825f1e360d6c70a8f3eaf7310fc21257b7af5600cc21883d91eee01829d1c6a527455ed635283111ce95ec615697b0af67041405f57b18942007cbbc856b0ac642ec22096389bfb033c6fe5779aef25d9abd5c019056a0accbd557798d4a5ec4bbc84a716115ec635286a9094612b457257af888e0f5abd6c6a50612389abd5c0672f514a86950844eaf531a941888e2690c3013c430579d8d4e1aa402a979cae3b18dcb8e49cd939a273a2a0c541262602fab20c3332c815e9e53894bd15795e96971863d0cb95e8e67182b8af432fc493e8caa8fc706bc3f1855caf3f196c31b894caf3b0f241c6842aaf37107c215579983e2588a887d095221e4242bcbc4cb0ad5045608a8172af2b0f04b53579389963b62b9ed73d23d95e46040807b076e10a2989c0b70166020403e9312a8831424a205139a03a04e47fb4feb826a3faa35fc6bf023a44e2ac9c2bf2b25466e192919a816b02d405991bb06a95e3e040807f0c3d195e05b80b52672180c32b578d899e3c8aa24c63928925c12bc5c5770af60f5a166c029004e0b32bc4c3232db14d5e1e09356a79b491c84f88450cd64f32137c26f256609c2a6cd4d9248d52062ef9480ab170c94ac55787875e106c216452d882e14b427f4cd58dee33524a3c07f0102251a9e4c3c727915e162be81f91d9957ce19795f32cc916f686f85bd0c355df6353977caf070a6c30d459fa142167abc0c4190c315dfe06780cd1e6943ce35990f328e153cea798b02aefb09940ff577b8cea0b3aa63d4c70d52296aa63c6a70d52531abbcc6a915b9562eb67958aaeab1894baa5171a2e21662bbbd21526b15b4e06796d2a1af188486b57758d663a1abb9cd9f277237a2bb7c4bd2edd5dc66b093b91a7d5dbe2618d9090c31a9c35488609397272c0f88a46aedb12e42608a3caed75ad432d57698982) (ReplayFast.packedGroup 6 0x6ca435c19710d5513ea27835aa5330d9c94c9258b0df61bc87554e1a9c22af2c37ce9903f616ba955d2ab266561b6194831ab0d70cbc5564d0b9a1618a46865869955218845565833b0663aaa30bc6170d314eee141827f20750a5e1888296a33b07a49dd42d3a33a0b4a730c32f27b92cce5998e60b0cf1a2c34186910d2e5b7a96ac0fd25a95a4634a868b0d221a5c86796908937117428f849ab0cb0cdc39158058d661ab463a4de3a9d6378aaf8c17f2be1524e2529492afbf06bcc02569d82fe5a72a50c6b72941544e191951284a7188c1295177819a45daae5c4372b95573e34995ce884f132c2135577817255daba6c67f2fbd5d0e2bf974cae671bd4784570d81865cca151c2b30545596e0179742acaf04dcb864cd58dea33528c3c19b230d537631294dca99f1884a674e7d8d4239f23aac6a10ea958361659656912f188444b4e558d4639529fbc6ef27ed570e21b95c2a8bf1a84a2f4e0588623812ae7c46b2cb543de35b90f6ab33188cacc53918c4a4e4212bc62504ad55de1a69576aa4b573ca92409f8642027a50aca152c1956de25c95b6ab47151cad15569896e55a2ab5c4b72ad553be16494eea897177ca25558587165612c31cd471abe14646aa4fe389f63f8a899c051226557c606281b28243061c09053778872154c9bb95f110490bde013812d05e60bdc70c518380b206348c1532d857e4cb2c30c2950c2a397a274c1910e1a13a2befc6870d2a1a34bef585f822604449bf585d876e1092c02d66525326012c2dd5cd09dd3c9e28c8f268da71adc36994a0b0b30ca488a5857a49a1a2473158558782511e1d990eb0d2615f424a9437288d614e89484d4a1a7087c869857d0b5561462f98662b09f18fc9c4583f823a60fac26d789011d612e0eb9740b09314dc708584785664c0404f58459106101ac21c5ef242561061919748b07f0cdc16187c4b07b06bc25d92e8b07708640f351158586445295dc6b7065e4adc95d9120b073133424851ab88b646acaad84f0b06f5a3413853bd8d3a4ef2b01c4b52c0560d60d4829d25c160ce94c9664b0630d44942582f8be6023ac16c0db2be960ae2b785db0b6d60a604995f4b04f14d429990ff0e363a2c0e2837eb04b17ccc11d57d2fde0edc2be81fd009a10ba7d0c3211f41013e1e4804f0855608692d839d28c221c4b75886eb03f07c47975139a2723e9ac0ec6210c4a2d7227bc6c905f613dc17f576b8d3e1a8469f557f8af2023cabec3b71dc5360e6c184c11461285650184b11429280e50184b5098234e2501ca03094e28126bcd76b0cc52866abf957d1a7a28642598d78afd71234bf5473180ee1cc2c0dc2cd1c31606615f82d2b02f1b142f587210c7e4b9417485d48ff310dc3fc429785fa0bfc14b81deb02b40547fa81391f45604e26690c0b0231a8475657edafda1b7ac07c5110fc56036359928f8d3a4a3ac05c6f105864b9a3b9c03b074a1dcc043577b8c4a07c441e87b92ef6166ac04c56d0cce47e430d5807aa8e1a4c7695803865e4e9475593dd10f61534c015805898e3aaac01c7d52cc94d163519344b003471475554758a1a51d29fec50d0d464ff2bffc4ad26855ff61978722aff735d46b384ad1aa55fe6b4a8172afeb43fc3be57f38626187a98ec29b0e360694bf997f5263a029abfbc18103655fd638d81a505361e3403e97f3ae6e0d6ab4ec13f2d3919e62b786bb0cf14cf615f933cafe31b1c29986530dc15fbe1db85aea44317643579220afdb0dec1bc96b50dc55ab622096ac9f0f10ec7c357eb80a6505c1e457e99c320f3abf3c63927115f9636386de90d721ac36f57e386520cdc680476182820a443b088889f1710e47c5529580a24a52336c7570cda16628c8c60b23220c62bf0c3212e915f7e70c83d2afbb53ac6fa57db8a62597abecc029047208fc14a937aafaf1b1c36085f89947107c65157d5897239c2be9c5872a8d5f46012801904015f3e023806c8f571eac2cd560ba1c2582c6d257cd8d4642d2be5c2b30cc530fe31e8c3eaf9318dca3b576d864a05d2b56c38d08414dd63588ae89b034dd46c084c1098e35e2a61d76d298542e60408441217136069ba8dbb26ea12ec6c053ab9ff23fb409a8faa94434eac5208a21094628ba7f1c19f2b1d3e4e0cf91549f1f5ab47c78fe302863e4a7c7c13d026e3e3a9d5d3ab2b6e28629d5c4b927555f1e344869705f93b1e1918ec69f430acc1bc483784fa20da72ecfa11cb9464e0a483150a0a10248c957c58d263b8abe1c6272e111d8e3b1810eaf83189cb7257bf81a245f2bdec3370586047425a9174af7708a46e257b98c4e51e41b257b789b61242bd9d3ff011d5ec615e94ff10e2425aaebc1a50a85551e20f861eaa8700ac84995d69b2f551caa18d96a53b1a5485ec68705f5381e14d90bc93c742b415c49e1a15a4a724e6c9cd13c20ccc19b89e28efb0c8c1be440f808a381a004c435019213ac0a8877d0ef202a43a7840f0012021a701c0d31c053e1e1c28f86af3b1064716438f83aa0e3a42cc03507be21620efc1df043d578e2bc85ac82070a54af141018202040c2e745d381620f3a1ebc02707ad173e2e585d30d3117262e485ceadbb10cc22656c9819605140304231850208c2b2ac3fb0c010b6e05d83d4841b0b6c106560b8afe18542ea55e38c2a0902ac2c3950929))) (q (ReplayFast.packedGroup 6 0x21cc9d38e7d1d5a15c47a3902b96ca57245f64f47afca1164358872f2faa0afc2eb98709d5b5f949cf8d4e9cfb4d0c6a44d699ada358473e8b6b17e635ac28686231ad1328e31c841f19464c440f28687052639a271bc3230c7245e4772867b309239a46ccd6b3056e197a6acc63902961b8419386c9279631626a3c6c92bcd184631c852f311a18440a586890d925c147a397229a7f1434c4a4bf5845246425f5c365044a0a7491a4b63a4922d122c6c52f293d0b4e379858d25b60b4c56348819d2614d46f0865f0c7260a4745486b8d824ec4435856685a71634352976b0de65f9485882d315422b3c4408b671aaa2fbc31298d8910329cc5fa8a5885a71bcc35290b12fca5d4c55098d70f3e12841698b671a8e2fbc6ac81f108b21aec15f856f11011e7e36096b71d261bcc3528f8d0ad6158c41f8e852bea0d4473442d38de61a948588a73057e1e7c0f889950a16116c08582d329751e7ec3a89ac8b1b1e7c6ad858d194a34fc5b18e371a7a566c31297e5312a2faa2c6ca150b19316e6cc8cae8b1b1e7c6ad97e51c6e16346aa8d5716ce2fbc31281f1268a281a2c6c79f1ab65dac550858d1ada2dc45fb8bf583e2189428598d48b1b116cbf28ead17ea18949bd8b252fce2cdc751858d26092fd6285845b2fca1d743ab94b50f9221cc1ce93a717ea542cc2d851124ae491462d4e379d2638da756c6f306461c1c33d90f512a22dac5f98e371d5a188c6b586392e0a39a437086192aee0d3c22080bf205643ea756c50b08b65f94756810b141538de37983230e0e19ecb5b81c3271a14d487f97652fe91e7e3cf8ca51a8334fc6a18d5b16c62fac15f81f12eaa48842eb95c71a811e7e6ad879f1c6e355c6ae8bef16ce355431281f12b3612e472a4e37b1ba356c3cf976b2fca142c71b93a12a7e39f431298949cfb4ee46b04e379cfa43b43128b7116d238dc5b250ed8a165f948768bf7312a2dc2876c50b08b65f94a5a91590eae0e7440e8873274e2fd49fb98c897eb2fd4876985a9cfb35b46b08d4b1c6f142c22d93430a2621c4405881f26de0e74c2d4d69afca52e494698cf1ad1356e37990b10cf6007c95c923503ae356c120c2412e820a4c3714d5b8de642c400f910c8f3f6374bb597e51c6e382c73e937b0f3e35745f78b6726ea356c0f8948921a91e7e50a937b2fca142c22d911d073a1094204879f0a22527a73ed7e51aae35b45b58d6b0a16188c73e8d4aa6f718943108b6e9c1718e49bd865f1c1614cc1e74e0b8c72159c0a586e10d92382a71bc6f32162026cb1c801f27c6443471b58dd995e32a42858bc72aae2792c6dc3232e3d63660f8959b21a9635e6ab8bf31416142c8d08d4ab1ab5f9486a58d3894e314aa08d6b7282163462ec8ad0b19f175cae35077894e329a805d08320ee13ac805404f809e43bac66c57f0c924c42308c52f0d261a1c27f86113119632e4e081f114156326ae48b68b18f15e4b8258c5899a14bc2b1588d8a5e1b82c45d88d31155f0e11297c2b18742bc76157e58de22a82855c6c72fca1b841938627063219d43054829ad1e05ea3cfc6ef2155092e1d7848e839b00e412581cd010a1e7c41458c186e24d7ac5fc09b25720ab415a8f3702f24f0cb1c8419082e5594012968eac030864b005185a30a04aac5ec45930214836191920ca3d7042c8f55035a01e40d42a99030b17711643aa58b986960c0ab80d1a90e7a5c02c5bc51126d162d615e9484acfb0ca4b3e9090a4030af490051ab8a1646aac59c16d2d75487622c811d243962c6246962cb15f4c443498ec2ac3b06fcb0e58adad665fb2c55cad51622176c58b58678c32187c14a9734a8bf0a4cc334ef5a8be0b4433886771de9569e2fa95a6b153047442d58a78dfe4eda75ec6871d79626e2be81d50b5554be6f3822919b553cea798a7aa78701f49e14c13aa5e626c6095897815601aaa9fd8972a7d4ca699483c88ba70e2c1fb85d29f9b01cc03c8fccb00b1ac4c0252a388664a8a510d09309291f4e6c08a20868b06241a283150fa6473c0a958a58dee1a64235c46d08d600aac51c6e30a89628621b8452b13f15ac0cc8562b13b1bac3788cf2a72f161c11b861a9fd73fac7d3407f80fe4e5a42fc07510bd626e611851f181552cea598deaa137425484d941ab1334c1c1815897897a12e45b45759808a5d62c4ac1f121a95e0ead58a8498c30a4cbc149d39822129c60344a993a612a44ef84a713a912a625484c118e5274e4e98c61096a31a2c49c6e32d6a1b7ac48c3a92cc5623e01880cb027e017ac46d5211aca12bc508586f89722a321d6c5f330de5a4c1d6588baa4228bc6a884c51b7562260cf844122ae009c8d84bb18d161a542ea4ba997622ea43118df8ae131964b845887a8c617941318662b10b107c716588386a21952c40d7510d263b32443c149110d61fe255845d0a26218ac3ec6390dc161ee31a84a1255561e637786f1179961de112831ca1af1a7c86b587582164aaa900c6b3268144f689e927ca3cf02948f39200a6631a7499852b58cd64ad2c39d641196158feb1f8a7eb0e3571c5fa56f7865e4a627b2c8330fbe06bc7b2912cadab15b497355558a2e39827b2d5550ab9221eb7b83668a2b0ca41619095279645cc438887b0266061407296d5255e1f548ef909106360d943c1807704ea221c0688f650a2a) (q (ReplayFast.packedGroup 6 0x3cea5b1c255141a1e945dc8cad194a32546548c5b19564254286887116c62f1ca17941f28cd2d8ebf28b629953325483b942f1d064f725dcc25519622ee46a24c31864a08aa5dccbf90d66284c5b4c4c123d51e9612a8c5906ae283462f8c3116d21aa41858f4121621e925b4c6ad177231445b491eb13a12fd662b8e4d18a50c6e19b9099245a0c6c3f747c5823a1f1218dc51117ea0c6a620c51725b92fd60a493829073034441c4b6f83861df241bc2551aea0cdc16186b91ada350cbb597e508b6142c854875b22b215c4449922d1ae23714112980885bf0cdc16186ad21364254a18887110de21ec79d8185255e1f0c3ea843d1b8a0b7c95b80d1106d2da6c698c508c9b192c32680be941b28346208a0d2fc63252506d8730652590462f479f8c0238b212aca0d04a908fe867823e85a71a7c8c7425585a609545b7846516d21e7c5678ca315662a849bd8acd14e629644ca8ad3057e07c40d782290f76569419388552226189c9fa4b6f84aa2fd43cf8acf16d21b045b78ab315424dec5668a73159626545648509095e4e825b7c6c10c7245e4734947d06a62dba5fac25519522da46518bf499532da412a879f19522fd618392e50bae2fd2654c6c10c7239a4a8c947c8f3f0b4c12a98c5099a1e7a5fad53f14b12fce1948bf496d31bccbad82d296af21bc36747e784521f9a12ac255141b0b4c35fc6a90de642b212ac6bf04aa28424abc4452fd1253e2b786af0d3a6082440c53311011afe12a82d30de61afcbad89ac8d7f2704505862531965d5493185d72b8e283212ac255129e0b4c35f86f32eb6255c67f8b711ac62fdc6b28caf0e5a0afc0d785090f7a1eec6ae87a9064e57a465192851ae2189c5a2c22927e92c9662b850918a9255e379975b3116136c4ab8b25168a1f7c4389097274e39f46a68721064e44b467b4b458f72214c90386f32eb6470c2328ca31dde450c5408167045239242048504964b2f1c6558ca703e2142435893f1299a32a24abcb2516d22d945a285092dfe53345b346bf85a609544a78d6117e614246ab8cad287635b426d8d4b1dde041cb7f4255929e255c16b825505a61aa437990b116ae2dc45fb95e91aa251cc15e86be96af255c12a82d30d521bcc85897e516ae12d45f68e0b16ca353c2b8886c96af255c16b825505a61aa437990b1212a4b04438886f255e1f0c7058cfd16ae522c5ed4cfdb0b242445b282291a9d255e12a82d30d521bcc85887a51c16255a5b5c4b5194d255e749895684ab33f46b68bf32912352c12a82bd023a45cc1948cac92af1b24b5b8d470a6a14bcafa809112a33a2cc1880be8f4b2ee459b8c312e0607c48e2425585a61aa437990b10dfe25446b68b6b1a96316484b86c91a8e382c43896b70a6a14bc9348cad1ad61e940418091045209547459250929f253c16986f32eb6255c6ac926d287618945b884c716d149b6936862516ae2dc45b4902b168949b667e8d6d1ac232b4815c1af286135664ab988b0de60b4cbad94332fca3564380875b0f8221c484a8b7128e62fda6acd7e520d635b24abc6f305a65d6c4ab988b1ab218949bd8b57166e2dc45928b69168a18e43648f65250a1ee4193872d0b2649b26acccfd1ada31646b08bf316d632b436481af1eca188c3dc8d6b0e5a3564128980e92af622c169943312ae1bccbad97e50eb621c4bb298290d9240ac67f8bf727423592815d0972055255ebf28cfd18b23584364932c929f253c16986a90de642c4b8a973112ae5cb2b98c6a90de642c45f69731096a33fc5b894730f6e1f0cc2c8caeae635f9477d8b64ae5b1bcc85882d72eca5cb4bf297311aa1253e16986a90de642c4b8a894f12af382c9bd494f929e317462984b53051253eb8a82d30d521bcc85886c912ae1b8c323894e92af0d444a7d871094258144a78956b0e35d94b96902b1aa15cb6bf29871312a5f94b968bf6b0e35f94b968b70ae2b0b4c35486f3216252245b597150c46382c6b55829afca5cc462e5765afca32bcb968ca6ae2b5f946b6972d1a955c0e62e89d1212e314aa1dcd6d28763582b58c2291c9154660d2951906a957a66578cff06523172acdc6a90d3249dc2438424aaef1ba40cb8e1caa7f2b3c5398aa115a654a615f9598aa3f0dc4c4940b5869602d4b59550b8a6a1b7a414c82902f144ae8958a72a93f5c0c1c047f5995e358c3fa455f8a26157a5f6cbf7138212d45f654899ada282c25a8d4aa90751c48eb81e92857041c91053f7873a4ee6a138ea2a7431a7cbf290d5265a07c44d6532d8eb63d92895c1f114b1445619481af22564452960cc31168a522c5e352219e6e520c95c51c397e214245f750eda3862a026b1cd6317ed3d1e19292c09d5b04c4a8f42cd859a5fa26b4c6972fd1358e0f88b709a830674a944d3f8a6a34fcb588e8a9a7f0adc87f8e8b2bd11cde95487372ffd2dbe29e80b11dba3d625b6d3b5271521ae2cd971510890b4e56386f31a7e4b6c3798d3f05a63c24550976b10d62b3c5668d4126f614345b697e50a1a62545394b6da6f65f945b78b65164a5d4c2b88459057e50ac5b64d4185a634fc3798f09194521ae29791bf1a8e21aa69fcaa11a820b4c550976b2fca356c2c68ca31ad24dec6b18d6516e234fc5fb4d63afca4ebc756850d1a92358c5f88e7d08b21ac42b8932c9d5b4decbf2875722b2) (ReplayFast.packedGroup 6 0x41b421a85d70cc241cca60829d09d22b140698368813b17443658f4f1e9a175c2e5869908ae0864836907107b20b5c74986610796329c17a90c31ff6408440d880123be02747f780f92eb258b42034507994a1b3426b83110fa641b47a78f4d20e2495c15d83d90d9616c416b85d7208e141c2ea960d0c865d5cb489053115a1e5c3ba881b2042589417c81952a6d141e83886cb0d261a542c0929d05fe4a5c0d0900726da04ac834850701e613ac60996331fde042c56d4ca7a4ae316436582fd2982045c24f8af4994b5af42e88ca498b31ab462c4ca58d9a0c44b5e86430c7e32941658ca72d2e0be40d19536994f5af431f86430d9a0c4465282cb0ace589497e82f8994b1b3418896bd0c8618fc36582fb2c2a0bfa62cc6b115e9255e25884c9133123ae25a84c9194d0aee4ab86950d2e0aec47586cd1d260c4426d9533075e31625b9c53b0a86067c2824957857623ac36586cd16e6136c35486cd062254847a7895698af1a4cc2f849096e7495c15d88eb0d521b34749831109b654845b98f4f10b64fbc2328f1d18ae4e025b9c6cd0622136ca909070857723aca7086cd17ea128418896bd0c4e18fc3208c5d0d5a4fcc1978ca50d2e0aec5b991f1020e38ec24a4ca58c7e3174250862727e60c9c9b485110c8619043658e930bae0bf433193710acd2f6e7fc81391f55279618882fd03464cdc8c2485b98ba216c2ef9439160523ae5ed89e52d7a189c31f8c5d27e6538419788ea97b75af431389e50c7e31749b485110d5a53842eb8663306a159a503c5d5088a5b2a4f2cc51140523ae5ed8b7313ca281c4758cda992b177c5544c5d98ba2b5a647c50b0a1a333a62fc01f229931762ef8b12985330a45404c5bb05a198a62cc6a90922315c92782112cb1315eb1b8490839731440e54c55a6ca0d92628c5df17f312f456f4bf59d26175c5fa4bf7a21615aa5fac5631af215aa5f6c6ad0a12145c73c4bdb991e177c65249e593ca177c4f64bb9a26612525b9cbc70bbe2f425b8c4c91aa5270e5b889c3096a2fea5b8c4a7098227125b5cd831447129c25a8a2296cf3a142b54b6596ca36f42638a3096cb12b4aec4b638812576a59bc4c30bbe50f2503d5b7166e14344758a071462279ca4b859330012cdeadb8b63144e36f43568b3696c71ac459289eb0b171bc422c84a70d3a4d0c2c58870966f042c88c93f123e221c42ca86772699162e3dc82bf0e5a162c9734b2588b2042c358934310e2202c240859527e1281e9a188711016281a508d24508924e22505c6f12491281e96885910b2a3952502c6972c220ef474e49f5896a129c50d49ad89963c7a4aac72d1e7a4ada4a9cb69155123ae28694aa917f0444510486d8dda339a41cc519095a4da241bc1e91e8d20d609995168a5314a407d8d6d0d3e317465782551aea0cdc35c8323106a359441b86a91dca35c43108c412e92357241bcd6d17ee5f946a1850d106e2dc46b1862521a920de15982551aea0cdc91a92b9044a07a447548358a5209543fcc30d0231120e285845b090649f23fac6f52eb514a607d82551aea35b462e8caf066e0d5c3fa8bf719fe14a4508830b1e825d6c6b198a91aa11fd631086251ae22dc418586f50f4b3cfc858452981f62fdc12a8d7519fe32bc1ab8c5d05860cdc6b6895312aa20dc6ae86f706163cfc82e90b116e2358c3fa88bf223e1eec0bf829f0ff10a8e21e917c8233070c9068ec71e6606942b340fb81f6095408c852905465fec8468acd095a329c6a583230d523b94a7d85710c420cdc26386ad0d3a5f944e0886d188226b4bf08a0685470c8c3d28eab10de426441a8aa1066e20e456696ab06360cdc7558871255e2fbcc00948b11e207a41518b66906b3164ba48c571d5621bc84c88712fca315459297472492189c7358b368f4b0c8c3548ee50d3a0954bf28cb11ade317c6b38d730d6618842b8911910e2602c22b8bf9291657745b985092fc2357a294c119039604643d28529106a3aac4379099159a619456448399d5621bc84c8d6130ca352a41ac0fb02321e9429486b3195a32ac41a8839064e2daa41cd2ad258120d66558ca5035220d428c8ca68f4b046407d82552fca317c62c8c512cba315c755850d10e21e941939249166e4ab40d486ad18ae314441a851918a51e9612a8bf518bd046607d81c3151614a455081190f490a8e11282a28f4b070c62d452984aa2b5a08cc4a10ad503ee12a8a0d0f4a14a45b180fb0232622c41c485bb0c6145c28f8d4890730b0c84a9833107245cc43881332fbe1ee4bd040fb8f4a2d8c12a8a0d01f614a41ab885b13ea5ef467b485b941632a41858f412eb62fb45b289ad140a07c442d84992b412d9616197bd16ca07c46a24a0b94165ef46a54b6384aa28343d28b630a512dae7268ca696c732544f28b6b13ca425443787c3194e047476a8bc68a5309546808cb1142614a425a8d528a530b0c3599173286204cc8f88bf881f71e9412a8a0d17722d8c5ed80fb023333ec7268cf681f703ec69e8e4d1a7103ee07d82c30d66425479d909b306645cc41c8871087a061409997df2f7a046495791470a52594a5edcb630f4a2ee43598cfd19ea2f6c5b489f49a8b216c09d87ba90730b0c84a8f3b213660cc8b9887110f610f495787d51b8a594c95b8275107133f650a8ca99e763a0cc194c5ba2da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c14b4d3d8bae3a4cba785ab0afa33ec34a86c914220d2c92283033132049c87f8662852f1b2437998b9052d27862eb866313c210ba1a8c3510c8e4a1269cc5d70b5d3406a348cff8a225cba658cb050a1a2b8250ec5d7013a32c450e4cab8d9a023a625ce130acd2ee600c83c719560ece2eb83b30d4e3a4c87586930d1a1a1c5dc4a0399fe280a132c6a70cb6198c1328c4b08864c2473982631dc9312e159842b2296312a132c6630566196c35394d528c61904c4383b10e0e0994b374cff8bba12c45774cfd8222125267dc21f2af253c267accb3095a32da10dc6cb0c86086c2ea4ccfa282019a658c3b719a64ffc32d8447261132bebd7865a995b0134395842899573a4c2eb85af0b560f1c74c4c958d2a3252654cfad1fde04fc8104ca7932a17744d04ca5a8b2196a64ece930bae16bc1d88eba992b15442d54c59a04a198a592c5d72f95150ea9e8542943b1b34047809c84cb46c4a278663085609948a64a059af6142c6d849f58d920d4ca8549e59d5621ec3ea8871255e0cbcc009671256d21b64fa97691af521a64348d7d096a2872434c4c1094e28aa42dc5090a1a36222e4c6272509162e2eb975e86e718943108bac85f712845fa409d813a0dcc17d899f15522c3435781e517ea132c56f8b6914f90bee04e837303ca176455585d917ea132c17d8ae10d62162c53f450783ca175c2e486ad15522af419787110a0e226a2e4c6ad0bb22aac4d08abf065e4fccaf984c103525e5c5704373ad7a0dcc04e85c910b60f2c3238869133e2c0c2eb8abd161a06bc357936525c121a6ae085d913422afc0d7885b07961b342eb86631ab60c440ff8a7f14ca442c0f8900e90b7216c4cf8b0315525f7c55e485b8bb2570455589a12fbe2afa2e4c48b0bb2570426389a08917267c2638b0286e70dcc2458e930bae5af49c681c3263a55ec3c643738916027474985d72d7a172492298271a7e0dcc33145c98796189c5fa84a1316e4e321e5c3cb1625122e04e96bd0c4e172435f848a8e6f1bc443645c98b9257041e5883905f517265898aed10722c0a245c09d05eb0bd42458aed133e29f4581873715bd122e2ec82fb15c229fc59289a083bf5f1c0ef4483a96637321e5c5d916310bee2ec8aee85eb530c2ec82bb9e86267a10cc1b906f50796a2598d128962b3a0e5c1e50c3906f664a8aa0813b0aec2eb86cb013a27940e581bd020e613c9c691070a22128410c8531282e196c1168627084a4da41ce8ae715622c042418a848577175c365809d13ca0aec0de4219813a3a4c2eb865b0cc6190487f41cb813a175cbe581bd0d96279432d86410cc60adc0e582bb069207fc313984f0d9a1f4c10c83cb18b90aee2eb865b0c82198c15b81cb06923a4c15d84253082438215dc6a90d96014c24583af2e8a58446ff85c905f5072e74985d721fe5a7c05f41bd813a3a4c2eb92eb0cc6196c15b8641017e072c0de8567033e21a20e5c09d0bae4bac33182b71d26196c32080bf0c4e0aecc2782f518ba072c1e5d3690a22216c857965e85eb02742eb92eb0cc60adc749865b0c8202fc1a497cb03fe172c15d86cd04331b2c74985d709ae0f2c2e882f50772584410c8303024e00aa4f2cda50c6e5c74b72870a935b0c8c0bd48ada9be29e2243c0ad2abd0aee36585d705763bac24b84950cb61a3c34986970b96566a10cc58304310ef61909846875712c457642bb8d52027474985d72f96172c1d582bb2d5a4bac331865b056e1e341de42bb87560aec90f809d0d52613c2eb84870ac6216ca90859d20e237fc33144878756175c04e85cb2f960aecc278c5d0d5a1aa42508eab10de42641d792eb0cc6196c15b86270c821c442108327077b001c4f143ab8bae027415d984f18ba3bbc25083ab0a223ae21d5c09d271a1b3426d42198432580404681e685773c8c45682bb013a175cbe581ff0d521b2c4d683490d523a4c2eb83ab077a121c8c59659257a46c42d490ff2e9522b679182bb0d521b2c45689ad9dd6576c24a94770d1e1a5c31b9276915b1aa43658e930bae0eac1de84872c221a6495e974485771a4cb78409d85760274b5e863f0c8222b44d681a5013a5af431f86cd057622b432089ad03460c442e882f8935b15144d68542915b3a4c36582bb013a1b34b5e86410c8622b431f831107961744b288e01140a0bfa456d6bd0ba21b3415d809d2d7a18dc320831105f2327494b83cb26da576a3dac04509291e5e35490932cb1172e31b865a8a0f1f5462a42f3ab6e2b642568adc85df361498a409d85760f3404e8ca505761b3474985070fa6135c2e582f305ce0bbc7fd87210a8606640cf900700ea03ac83682e72042034c177905f05e63fec0c682d707961744b089073086e0a1c3da8e5d026601147f745cb994a1b3426b87d30a0e02742eb85cb06223d343cb86cb0e422792283c09d194a1b342eb85070f2f571caeb45078e42150c0d1960689d30d4405f409d85760f3404e42f59cae101a04ed25718b2329436684d70fa60aec36585b10bae0c447a691191e9e21bc43d88150faa13a46d286372e3a1984839821b013a1a5c17982ef2e6a3fec82f825f00b20a1c7f0807305e913a692b8c59194a1b343e9911910f61f54437881509ae0c447a682bb0b62175c283809d2d220bcc17790531ff6417c03b827f00b2174417ad05f20e2) (q (ReplayFast.packedGroup 6 0x1eae31287aa9b2b1434bea4d91af1655f26c2c28b21a519e634f867894970614701422f81a208ba004c18b001121a64348a4a8e3b16a438e46bd8d461af20dac1850369360e37890d49afb5e54c2a49bf876a4c324d4c9a9268e26fa6bacf472c125b6a6b9c6d510e21ee441e86ed0ae24fdc9234d71aba2491a5a4d2d1169135962648d649adf13242588a2c9adb3a140ba4d6ba0c6359e599862513e5359625889f89ac71a742b8909f08e21cba6b0cdf30a1a36aa6afcda10a1a37aa6abcc670a1a320269fcdd11a7d3536250856b0fa5352e6538d4b1ba208a46474d4b9a7e08a465bccb50a1232da6a2d59d1b2134fea838d94983f14345814c03983e14346014d3d825a49c423484908a0f61bc2834d2b94f612e4a4a4d118d621acc6374cfd9492276c19989fc999b1bccbad4ca58e56576a643c3bb0b5d319613b92cc97630ed421747a58d2e1a2c93c8bb0823304642eb8d5b013a5f2c1ab8d5f0d9a0c247a087a4890750e42414c498d661abc6434bbb8e5a51c461b4b2999a2144c6634a23aa9612e4a564a019446333217ac01f0e0d0a5e5008c48837b2a045ef8bcb16524d1c5dd4119852e06f42eb8119076a198c97597a28233046435f8297837a0a5c17a985101b63aa217ac5d702321bcc14b86a70cc64bac4f1429782320a5c17a43b38766319a14bcc650bae0a5a632ce930bae0c8c9c68bb90a6a14cc87f8660988b348c2868d0897731c6c69f4b258d2633f474c450793b213046324119823206f42eb98228233141c08c81bd0bae2c92283c11907960bd45dc81190bae3ad42834bb985ea02749c691070a221284366830d2df23b1a17ac11905e92cde55e85d9157d2c9665295da8233633c0de8119166e12845924b37823206f41da842f2282539caed85b1013a1b3403390e130823bac1ab8d5f061e49c40b59139166d04662eb95c70231280e35390ac823304642508a030ac615ac88385110352027436684a913ee5cf45b54a0385e6046608c809d1d26175c32d92eb0c4e190474698050a2244649b4886f15ce2bd45dc921d134d0bbe695850d1a21046608c82fb05de357c2eb93f31d5621c443d92af0faa5ee404e8a9f156e39345308c452f76349a17dcfdb16150bbe7498119037a175ca3b8663215e189c32090ff03720c8c04e86cd05de597caeb96f485df0274c02911910de42646c782ef27e6323c19b8d3c8233175cae381bd27fe280c17d81189773027454e411994060274366830d1d26175c32d92eb0c4e1904746851102324da46a28ac4962b02bc05680b1037e0d7cbfa4a038bae571c0de93ff28ee189c501967b162a2c2c57384b91a9641aa58ac5d72b8e06f49ff94770c4e0bcc501967b1aae41aa501d67b013a280c58a8bb9167e46346a64d45813a175cb3d8d45167e6014a714d458d6659eca71909510e221bc84c8d61053a1984313941b1a8a49243108bb29ac3425443d87d510e259ecaff83651a8a49244f94b3f9ac22cf43108b3e9ac3188c3128c889a5f6074a528d2e9abf02746af91b29aa7188c6fd4bb99aa6280c1148bb89abf02745444d59998a12d44f54d57a7e60cdcc344d53813a2a1a6a6cc8d190212e49d24d3d813a2a74b22931498bb56ec5bd86231b392ee604e8a52964b576c78f90e0962b02745464a03813a2a623f3c2c30fcd0a5e32d86470cc6442c15c85672d5e316a0dec2971d26175cc2a81bc852f0a5c36681bd0d4e5afc04741bd837a07922a8d6d9011d0a5e0de8a03037a154414b97e52c7e553c0f285d7260a07a42d5856d1d4611645644551837a553c0f2809d0d9a177425e8a65162a2aac54b8d43309a2afa14bc09d151506f62eb829726aa06f404e80fa871f190433042df814e159a0dec297013a1b3474985d7071e633c0de94d528c65a4c5dc81e921260c34592865b0c4e34f4246895706ae417c5448d4c837b0e3cc6785b1164a177c2a88c5d037a53841d582de9a7b12442508d3d1a992cde4c98991131e0b7c4d3438f8bae0e3c9aa8296871f0e3c2508bf5166d0e3e2ef8a7d1aa61acc88c8871255e177c5318b0f037a0e3c1148c5d243223c26a9c5df0aa1354635687109a9b2a749828a849a9759845354d3d95124fca14bc2972e9e32aa14bd8cf052d03ee36680fa852f34f414b8ace9a8b34c46fd8bab19d2350e114910e852f34f404e9805052e267a69ec09d0d9a177c07d4d39a12a21ec3ea909b087a50bcaff81852f7d314635982bd021613048f84a1da3ae3b54099942e8aa3027454a44f7a65e32321d9c50b18f10a5e2ef8c51052e29f456f82bd23e50e3e04e86cd01f6177c0de829714fa2c3c53183370452502c7554297813a2a2c2ef8a94813b0a5c50e86f32eb634e450e809d052e1b342eb83430aa21b2437986a71d265e2418883b3071e13da69cc297013a0f0469c4cfb8de21bb45a84ca7ab4653242858b8e993b5ebc4b686e093c30ec48754093812610aa028c04d00a205ea2bec5770716543214bc09d0afa0edc4f082968afb027450e857d052d278650e809d2e9e45742bec3510de61a9c4f04297813a175cbf78a1d013a5d3cb1f8a1d1d26175c1a8858b0d920a5c4fa96b7017e198c07080db2d5e49a214bc6cd09a6027450e8d3d2e9e175c501954f0b56327414b80f3194e0c44a9d42978d9a287404e974f0bae15f467d86950d26) (ReplayFast.packedGroup 6 0x546a5efc9a509662bca5e3cbc7098a12ac5174bc7948212cc6dd4b25929a429ca3e4a0f8bce484a506c0bd244d27de37b91c6878f0f1c0898eea93bb5e541e08b2493b322042b349d58ac61094c4f91c093a3158c2b585ed1af127362b986290b6d27169c7989f22a1270e41e8853248e55bc30449c19eba4dfcb2c4289a5723d1c14496de935339249fa838508764a2a486c6ff28d233fca5b48eb82b600aa452ceef2df63baa444c6b1095a39c2442d4a718cd19b6368887110e620f4336479d8ae2427c75c932a8d7b15ac0b5842e8a533514ace850b1b9912a672c86091c920a043ce43878d165d04a2f86e28617117435e42e1979214345e741fb8dda1a74a2b41f998b643320dec5131c0503a60de80e903f2277425a8c7083f303a40fc81bd145a287c6b784ad141e109c51f41f9837a130426484b501d21acc25081190d9a35fc6a78d3d0da221c43dc84a106162a048eb8107026e125c7c784031ff903a60de86cd01d212a40fc80e9037a275425689d90962109c4e841f9837a03a436684a9037a03a425a84c9098e31b42138c5281d31acc08c86d110e21ee407481f90dda06f4366882b0c4660340fd847723ae270a0fdc0e9132e07e407481bd023207ec26084b50d661b4443892af1d3907ee0de84c1156a03a60de82e101d204642c784a103f643cc0f4988081d30e1c17081f9037a0464486842701d2513451440e98d6604643688871255e03a44d4438793260b860de838702320b8447581bd0a52163e25083bb2f8a123a1c3c529037a131c26484b5023234543598cf72f26041c36888710f72475c5ef40e98d661b4443887b923ae43cc43787c3057a0b8c07441fb938212c44e241f9837a07e40fd89c30232163c4e640e9807a1b4443888530dda1a742b88e59213e07b497380e9070e2214444458f8d66163c36841fb8d66046436888710f72128436689f7114a28340fd89c8941b0464368887110a618842b8909f1d72428a4fbc6a923ae041c248868f21612436a9686b30da221c43dc883d0942475c08384972a4235c41dd848a83f306f40fc890c85c31acc368886f0f860b0c19482e102765dd2486c4c1096a2b620fcc1bd099212d43598119139a1b4443787c310e21ee419284a10d5214a44fb96bb03f22834bba81410276475c17082c3178d07e6bc981f9020e475c48641f987765e4c8f081130d265c6c0fc85ac93ef131c26484b51a92128476c94d72a5914a60de84c902321b344fb84270a5127de26384b50d661b4443887b9107a1284a968db523ae041c6b849cd8d9a06f46b989f70d9a0c2c3548ccd21620d5c4e68f409ae706f436689f7037a131c25a86cd1ae6345419284270aa135ce73d81bd099212d435981190d9a14a46b98e789cf70af47634e79837a131c25a8d149ae7345c36888710dda1a742b8909f25ce0e7473d41bd837a2a646b98e7902321acc367887b0faa21c495787b9037a2a04a388a672cfa2ab26b9c1bd150239e408c8d729cf32b040dec1bd131e3aec0de81191cf229b45438f3d151939e608c8f5702321b5443887b914da2a1c93e8e790e593d5e54a8a532eaa29b275dcebb0d9a3af619294250aa13aee08c81bd0daa21c4429883d152a18842b895d31cfb3ae49234e7b88ae47826a1c06f24de493cacb48bf89b662021d6c5f32fdd06f60de86b30d9a0c3c08c86cf10e21ee49578e7b075a07a4a388e7d14e10eb60de86cd02320c3c73d86b30d9e21c495787b9075a22fc6a18e7d2846296c9a38aa29cfb29449a38a6e9cf71a9c1928fe1216239f42a84e1f89b6387a6a1c9911a86262a45fc1190d661b3c43887b9075a2ad44c9942314e10eb60de93571d9a044c08897951d3107ee19285510be6321c1d683bb2d2607ec45f4d09a61a0984b1c41bd837a342408c86b30d9e21bc3e18ebb1cf6303275dcd09037a04646b986b30d9e21c49578a63268e2aa26b9c6b30d9e163e43887b910f61f54a4141bd9a12046435986cf10de1f0c43892af0b1e35cc0de8ebb1fb539f610884051ead06f631081bc9c3f1b3418796031cfa04c493888911c3d35ce35986cf10e220f499581e90f72475ca398ebd020e395c52d458f8232342435986cf10e220f492386ed0f72163c43787c3255e3f346b98fdb935261645374d0982321acc3678871107a34247ed4fe1a7463d3c8584fdb957a5e9c9954d0982321acc367886f0f863f6c68b8be513fa342408e82bd199a2ccc1704fdb82323aea7e6c6b31d771b3c43888531d7534266848d169e8708a431493f49e7b042c8fa4ec785862f1275ec621212a21bc37686b3057a358c9774ebb8c4256e42b894d91d7307a4754c39d1ae906f642992af023256e42b894d903d20e746ba81bc9d3b2dd49a38cb2906b034c41a4d099a125ec45f24e7dac0632a60979271032a32a273dc9c930b22f426b9c1191ae606f2082c12d025e03f40824e7983d2041c9ab458fa60a0e742c793b8872b0f4c1ca848e9cbb1a8cb764e57864a62fa440c52f11013956190961c83cb0794c5540d581aa628224dc6b7093506d606981b4990f17cc64349e18b0658022fac5f51d7915ee2bd89e09c5b01d47e64e0b85e24b52021c0190e061bdc02180451051380e284985a842b1a8cb7540ed81da08526f9c6ed1cf519b634f866c882b10cc20a4dd18dd644ba6d5c3232b61))) (q (ReplayFast.packedGroup 6 0xdc61918f2702f50a9e62986df033e4d6a13ec32304fa026c1538c7506e249ec91a92b9216239140eb92951c6531d613e86cd1d292df692c86d50da21acc63a42a7854e09f21afc3ff26190a9e04d973705664ab4722923484fb09f4909835f16fa32440df91bb054e28341b88e070cbd32463668cc5135e141c69582c32b310a9e0dc921323760c8c366830d229e0abc87f82a70c8251dc26e8f4f2d890a9e0dc921306be46ec5be8621037e59ec2c495390d9e21c441e8853248e0e742128e3d081234f41534b7d95023244baa89bb16fa2da45a84e3daa7a02fa629c68527c909f6366835f215e0c8c186837b070208145068f331a8206940ce81a1282e4a0c9b69587042200943838c531d9e3c6c7a88eb31d22389c7a28f0504fa032c71e521d883e0244215430b8dd6048c1854f27ae6e03d4b16923922a931860799586962b0c34af0435fa1ea5e3c3668b1506be31848a782af1e4e42e4b5a86189e4f484c87a835f18c25e3c58a90af244e067c769853a86bf43d4bc78b150b12484c0ff83231dca4874793835f03724b5c7a88ecf1dda53cc2a98f48a44f43d4bc78c3f2f025fd290ed0f52f1e2c54366914f243206e461f978121fd486619186cd2de931860d28c6106bd484e8dc81c30646159c90996c10a662ee4b6152138d9a1fe2906c02927cd09a6134968ca40f075c1204bad929e2eb2777d755168d32167f0978098eb32142568c748fe3283470392430c35024e19080928a871fc477790a483bb5d740ee974287933c7c2658542813302641e451f3a8363bbc8f651f18dea18dc6d2865f003e5c3a59acb35297a43ca5fbd14d1dba15ac2b18bf721861a1cc514bc3aef629c25a0c6ad0d662d045e150fd8c6e15fc699865f2a4e4c4420c914d221659fa59dc6271385024e20f8f150d0219fc27f85052622067c0498c3e86172e7459d8b8506162e3a5a0d75516813ef634f875b21fa61e40f88fbc9d2b0c347d04543883e11941da8e951da6067c2a151ef88ca47ae9888ec30c4e58f282ec3a120b9271626589c489531024254518f8d9227d431c9179282119b611296348ccb1a7433686670cca463a185c56f06154786570981f14b53c9e05c82931f1d2db699886650ce24d024e8c10b16d90e1e74989d083c7078c1c34d69a37a3c9a2c1c5831ad1477e3548ee48497119c12545f58bea569a8e6c6f530cd45c634f917081db016407651c58dde61fa20ac3850829470e3228daa9e4f0a34c604ed98d6e3c9a6dcc17b01ea0d1a442c88525192a1e15e82bf150d28b632495728a5b46e42968ed89113222460844c79b7212b42638a2ca383189caf249c993925ef4606518d813a496443886eb249145ae53185d914c945467728a80938b3c744e2514f864645228a5ca6b162651cc5425149861a0de28a3c5f91ea944be0f88a6493ef0c944fb512d8dee46642329658a23f0a749b34b7181924a8a509cb71096a12c45094b7196e228c286ac4591cb9434e05e9148a19f18e49424dbd898636f2851c019022620a26b4c2c9307508fe365823d047e02f46b45097ac4e4c1c17c4dbd896236f2846c34b0d925fb2844c3ff0ad5365653d8d9514e9420637b8a02a0fb32d408589e8a0f30b0c18f507787fe158a839c0df04e1302e3788ab097e32fc4261953483ef09f40fb4bf1981612c45f84bf7a5c62fda838c3ff09a541ae9e9808e9daf3b5c55a5069a5c64b7a82ec4bd26dd414e2eb8e730231408693a9708a00f29842868a5a9ffb2e7c3108b9a83cf1a640f390929f8b3f1496244e986a613a2201c0890bf2100c2174ffb9f82269457984af16113fbe31c95bd0f3d1c6638c871b28213fae87d80be9fc3194432780be9be708a486891f71be53f6e1a686549f9b1acc161916a9ab3356426384ad13cd3f16aea89b5096a2e127e0cfc1098e12b44cc4fc195d612d44ce47e78c461f9a7dec6ef0de22d2a669c5d719a604622d6c3c50b593eee222984490cf1a7c43342fd8d920bf498386de99df1bc43768cee9f6f023410286e29f67065c36f4fb18a72597a7c7cc3f0c3535261898d4900553dae36683ab29113d76201848e9b7f1ac43578dbe9eaf61b479e909099eb0894c034cc599ea129c25c8cc49e830ffc8774dcf85860ca48b94d938a1a336a42dc85b1b9e142c6c94f3d844a0524c034eef8a22189cc574ed9afb602fa763d37d0cb935ce78b83d1005235ca75dd2750cb93ae68a783d49d3b485c23585009cf70ea420e842499d733ac6794e798ade16dc3c5859a83634a1c0d84885b01a22122c2c5851a935f646a44d738b0a35ca738d7712ede5dca6f1c6eb2ab9377634f945087a30f449448f17017a072a6b9d64f0c3135c637786f119ad353e37786f119a1352e9638ddc9a93107430f4d45aa62140269fd4eb2fba378c2898dca9a7b14a46a58e491a7d34567f58ff698b75d1421743ed89d63eea1f0cd1518b60fb41f083e71f61345662d8d1507c60f6c7e04d159f6e0fa483e4cff804e0f2262dcc5b19fe0f741ef8fc499ff3ef41f2908897bf18046994bc7978e622a4abc95717bd2f1ea908bc699ef411c09e8ff48143507405080c31fbd31c600e83d2907329a45308a5d107229aa636c9a51322263c8e689a698b7420483c83eb1f65314e9488f6b06f90aa602983c880bf0aa48f7805e8b87170cbf4425b84b6) (q (ReplayFast.packedGroup 6 0x304e3448c12a27b5ba42484e29813a201a3dac06b1c521ed2893c70d0b3942ce25091070fa540b61ea90a72059428e1929836a0d30eeca234d6b864a5d6cba48d6aa0bf59acabc911283c30784c0c504f903e13ba81cc6932792424a819c6f7286940468088ef0a027064ca465011a24e4cca2afc6ef0abd3f9635296be992332449864fc19dba15127dec72b22ba109274cc6f5215932b69ff83b7075a55f41a18cad1d3115f69c3860a80ab1b2ca6a85e528c615f402a96129c070e7470141db88ca076a6dbc6b10d5e36da0edc6f70d52532c0ed4f8f8af24c427a7d74d22ba43aa7a4d7f909293d168d695869e7f1a8c53e4d419a82104a1d8c3b1078a5842799c6a10d463002326c6cb0c993cae61f865a9e4f226c3914df1873a48e26d4cda90a1a37c278dd04f161136963658da50e165c72760d30d2c720e7420492369d6707c49a24e259b7a2b742858af69b7b14247604b79864a2de21e1caf516320f0c58e42d3a23a19cc1694d6b8a7616726b3cab50a1a2aea2a0c6fb0dfe359c53d8add15d62c142a08aa69acf1bfc2868ae715b229d48f08ed727d620ea687cab507422aca605c58929e6143468790068aaf1bac6054541857e15022a5c5570a9a152c8084557a026155c81c4d0f83e229d2686ca8103e2299a0efc6c50d4a077c17c4d078dd6516a59acb3513150bf601282c905f9341605f8c3f27c6072a642ca110a7a4912636c53924890ee66fa850d1b590d261dc809724710866191834904310f461d083d093df1bc437689ee98271a4c34b97568787176c5be424b8496590c1e18113092d2fde610850d18092f0e687850d1a512cde3128b36977f224c8fc4b8d8a162df622c84a52421150622c854090a31bac4284b419c8609b21e8c6bb25a2441440785110f360f443704b3783e2377225bc4b70d6a14648824a9798424e74602463d88ca35122a0c6bb152d121e9888ed31d8618ec31e8159090e150259ac1f113192a5e34f8f2a93e708a44d449c78832072a326d49101e63892308d5451a09100e611850d180d0f46313982a879734342868d268617193430d430983d2041c72b4095812a428a14bc27d01f603a437a8589052e026c19292b91d2a4c0214bc01f216103ee13e80e90b1203ec2eb85d9052e2fd42e58a7f094245aca458a96852f03ec13e80e90bae5d7c2e585d90b1257041e58b3715565f7c4d040fb8d9a09f407480fb1d261624185829707a235cc2bf86371a66549c32f84192d010a5e13e80e901f61624366830b16823a4c14b84a10ad6627c36881a9038221c443d8c3f0faa197c14e836917862cd4591429781f609f407497c90b121b341858b4106123a4c3678871107a1ee414b86110806196c33192eb0c765a02201c6f50e0e5f2418583091d26100c4e386270c7a18ec5b38e8d1d0a0ffcb958c6d085e05c47f249c78cbe3b748a68e930dea2fdc2a283ff26ba159a308c3570b123cfc544914b15390c2e749910d0c725d7c3088fef229a3b745fb85f91efa0ffc73491410d0e4acc7c740fb8d9a09f418780e9177e2df42c4830b01f60f444e38bdf0d9a16242fc8b8c86171b3413e830f01d22efc5be8871107a27cc7e08297061527ce366827d061e03a45df857f0c6e17b44f9866120d22ec2185c30b16f90f462c2841f1a660f424f9c27d16fa21c4074857f0c6e17b49888c84852f0d5c2c490ef073a27cc83182971ace4c8a4f9c58903fe0d5c7a0905f20662a24bc1430b84fa0d5c437853b061627cc8304bbfa21a453476e8ca31efa47fa4e3c4c9098636f44e3950113692e3613e835713e6418a185cc132eaa0c2c5c649f3adae09f42c48d6713e6341c9469755177d321613e858906ae35ac6424e95812e4f42648c09b064a3cdc64881769c7b025c9e74235846a48d2027c41f009d341e946926325f653a2682cd050a12341a5e7c6a908ca107ca1b8ed31d86056c18993110e2e47325dfc87b0faa21c49578bbf0a122ef45e6967d17c12efe43d87d510e24abc5f18bbf2cfa2f3a642cfbd194e5d545ffd4af17fa2ffa3fcc3b526a51fc61fc85d484fb09f408c87f10bae1b34baf87f88fe309f408c86f50bb20c8c36691431dca0c3426b8f4d275e5f24a6143718646314c35f83712a3e06e40df8c85064643d43f88378990b0c8c87a8c53190a62b21b8d1bb06e138ce29b96b886e30c8c1bd90f506e131d68cf837a84fb162413e8c7501360c8c159809f2fc248d40eb90a3040531d613e83230d9a31d40e181bf228642bca1b8e33076a01ac108836f06ee001c9f197449c6712540b58bb12a6531d671e86cd0ff231d26a0d32509d931d690c827d0d520c8c77286cd064609f46a081071c7a601471986cf10e220f463a9841248e42bc1ce95331c8b4384aed4d4182ea35047229695076a5eda722c38102e938f635f827c9c671b346ac84c71f8a34f6a94952c87035a5424a427d84fa356c1c042a7864643d4859809b1e6e5cdc07a82a7068e4c4438d8ec2998b48d490392b8870309f41918381037206fc9058c532a3e3d6263aca812ef644f45a8438186461b3463a830d0701194e29b865324a931d62c481ff04fa4864379921306461b341b687071eaa3b3c77694f3056e31d2648c0f52c5931d61918c530de61c1c1b680b51c2211047a484250ab241c47a64371869e0dc40488c850169) (ReplayFast.packedGroup 6 0x4ae400f8f151c49168e37f92fb0b462ff217acdbd064a1bdc17a86ff25f634aa2d1c6d52142168a177cc8f1612323c8038cdb0136155437f8c230c22356c17786ad24b221c441e88530f3a349c20f92391a660e7492d8d2485eb07a417a92b898472a9c64790071ab6308a2d1c6ff0b4637c41d74c238aaa363c51188871845363e19292592dee0cbc438887b03524abc3ea822b23220d9266dcebd0aaa31146cf8d8f19b6460460e5191853a0524c3b9234a3033af415d8887857e1b548fa93fb110e21ea6c7c50d1ab6363a6cfcd9f0a1a37a22aac55517872f0c1928bf721963c2c6ad83b8a2ff49f43db922d057e0c947a392b9044a0a7418f93e9029206a411550cb997e14346704f5788d6592c015455582321554308809b2f35155604e85551d7a0a5c29445558232027475e8d5b052e355c6af855523e6336c44992af1ead3cf604e933a8dfb0afc19786fb0dfe1bf435a86290ae6432c8c88893255e4b9cb4284572325386699c97ef09a911b60ad846d1da5363e75e8325188a357c65c8f0b1801225e546850d1525071e70c81c68cd715c437f88970cd6464265bd2b9309648d2647c6a51e7a329c78486f71b1e323c65b4d8f9e121bdc5ff8f090de61bdc6c7861122df0cbc3c24ca79e2a329a79ec325200d382635c83370e22224c9578dc51e7a1fca680c1e920a51c3e37f8d010e1d2f8e09f8e08878b1b1435286f726a24ffc2bb83c507621a64c52989b2b9d2f765ee850d17c5459e3618634a2b7129cb4d51379eda01fcc51507f883210aa75ec3250d4e3af4b5d85f104c93e1e7c385f11d793e96a019156813f026c04f4f879f0e3e2e15992349f0f5884a0282952dc935160ad8d4487231a8c1c897cd0e0206a414e87c11e6e4efc95c4beb8622304a443c1e90faa50aa3c2c785020e49f43db87b9245a1f7c5f588f08f0b026c1928f3702f206a4443451b8a361e127a2d851011d3c2e197809b1e161f7c3dc92af24fa5054b794f0bacca4adc0d4829d04564ae40a4919c9deb1a8477a4d099c7a3422703c5f320d1380635c8337188137f63548e988483144c284875d1ee21f240d495a883c74ecc1a881e3142249141208fb70606068c0eb92ad1c86027a028c1c30646027c02883bc84d31a8c8c04203a70a01441348f450405354e08598a71e1509a613481fe90fb324c14b8b3287c321f41f042998b820a6483f47a1806237f23c3c4b3226d13b61c28f8b2b8a021a272c4df0a750d1e2248566846334ac15d9755135d087692e97f483a301440fe405ba9da2c42011cd531755004e00e8027004600a437a86f30dee00148b3821d09ca016c91280070a42004c1ab916f141a1e1c1a3807909da0d842738fa52e960744906915b048608c414d878d1c0e38042ce91db244610e48bf42318486139c2da865d0462169c3d0850f01523e1a10ed291043a0a6432f51678de649bc03580b122ce316a876d6710e694276a07927ca1270af419995948f8b0cdc3e24f2d835e3cb274ac50d021612ec7b28bf38f72202c5f94da5adfa5ff26b0c3212db12fce16886772975201e311822924ce49f2151c62317e50a0619785d92dee5034baa880726761cd4068818505020a8a66fc09d2a01315e08c93bc802f005cc4b486789961aa42b584271e4605b4772411f81ca047a420c3070d8a0c423cfc51925751e5e13b93488b531b7433140f582f605dc07a97288a9753cc0d797a6812f007404b842b1dba38f4a73842f1d2a10842c482a908124bac88596a9263605242b3839d0b52196c313879715023434b3d869f10821e7c33a82cf0f821c042a58b0690831894533479facf61684433883b1ac2152c9168d272d0a337a3cbc69f0c42182442a87a90fb2427460593932f0516a6ae3915c8b3f484404a43afa5f643b211fd85f0929080613e80e8812b025435482010dee1194c209199286e03a411f9659075e598a100c201047f1a4c2b68e9318ae617c2508495073a08fc72b81e90b3e1b5211fc4a1012a08fc3129316847f12849a7924714cd080611f9437012a162414b85a90f3e1e5c87085ed000e58e403682010422586c17480128f3f3a4c11f9437052e1aa4b2c83af2b0a210421747978672439433145a98d5253bc87080072c7216a43cb423f812a162414b90e12bb6539c74990930d1e1aa4b1c823f0f2f07fc2c14095852e18dc04a85ed0f3d0256699841d0afe18dc988978f0dea36944f08325012a1e5a908c09d052d352e69f827d0907352c2418dc2a40f3a5497a51ff82321ab494747a38452094c3d193f498d331a42868c828eb3188434f90d728a61d641ce81e90f5235d2336c6750cda60228d2c3b7011d226625185190a1a1164a5092811126226440587cb2ae2469259dc6630cbe175c59d4c4f83e2313a166c2cd079d47e60f882bf259d47860f882bf0ae20524b4a976129a21f328d9c4cb1e4527764ee8ecca33f26f411489f0a14f16fc853516b8866209280bc03500c25b4c06590169a97120c6a54223825a04bc00c82229c33065c0cc93b0993b386464e4a89951246ca1e1cb1307862b9a809c17b202605e267fc01919fd343e6878abc9e671a7c7995073811241cc037514bad0e51ba891c3d507a602c4b9c4207817e081c0cb97c68c571b143154f5d929a429c3704b5b96b6448c5cd4405880a3d724e5c9cb1379)))) (q (q (ReplayFast.packedGroup 6 0xaec17d86fd2c4651b4658426f811a0b5c10280ef01d217c478d4261840a359c046822b058603bc0ac82bb2b8e32c4114857324e6526c15140ef82b2090c0778ca31c4903be712808d04560bec20f83371c12189cc57861d0a2208943f792b11b8902360468896812f08141e5408d84de389417d9313055603bc362831902b2090c102808d078a452a046d313055603bc362831902b208142aa808d05de311460e96230c21023615580ef0d8a18d41bc9853040a03bc0ac8243229a0aac0ff93130d8a0c640468ba3192e160c0488097228210ac2358d4504c10de69eb84d4811b023476343198c6a05641218205083e0c641bc97a509aa4f5c96f842a86f3161c3098eba863311b420f95472fe61a4c1a4979f1d8503be077809d1e350b860f8886a85570aac2eb80ef82b2137c10282fb1e3608ac6b3832f24b25bdc79e8e2910e221ec288854d087a061431392af0faa235446998af256e2c1cab082292d121de4b1a80ef02a10aae2eb85eb0be215541bc8159048608142a0426f84de5af4313858b0bae571c04e8f1b05c232c40ac86ff04560aec11485730c162154880872d05550b860f48e190aa909be18c826f1e36389436498491b22523a137c26f05561bfc2aa83791e5e21143e0872d04550aae53d850d14e909be1378c030c2205641218bff18166334540932b107621143c782e084df056437f837903e20eb442d8b170d4a09bc15f872d267a1ef41ce82d902d2566415541699e2a48e4041816919ea4e421d6c22b0dfe05640f8872d0f7a1e442cd856d057e56641d698cd1c490eb6c0b8da8863305641218319075a32c431f947705e6015411585552c750eb60ac82431c4a328c18c9755040a1abc36888710f724abc1d68c45183a1cb42d1938721d90eb635786d110e24abc3dc815904860d447128ca3047a0c6436682051ace3a4c115872d24fa07a48768107075a0c9ca2e92850a723a2c3e984d3012245042158fd322164c6a20bc57d11e10c660ac824317fe0c646518a8086330c64438887b10a60b8218ccd2b0da90b863e887d502b22ffc170822909be08c437f8417064e0d941b38319063a0a7c0bf8675058e182c306843b05421ca220bc15905c208a437f8721250a4704601423197ba081610286cd1c4a0c8c0ac8243082e14a404e84871e2a07fc2aa8efd0bda08c426e8ef88aab05641218c0b29e6143456f4529840a09f42aa84171c4a056436686f70646471c60e8d571abe14a4313988502320bbcbdd922d28ee21bc738923c8aab105c7128159040a1bfcbc485551fb6194c08c861f237609f460e8d5705de1acc161822927f2194c7ed92af10a642ac18f853902923faa30fc32318da491490580bf037e43ec048815b09f626b4b168428882f389419184172f12155430f86812d75187e10281191c4a056437f861f04fa30746ab8c4905de0b0c368822910e24abc429831f02921414204860d0ae637942868d9a8c3f081408c9389045632c431385a28aab107c90e98c321ea42bc30c861f2c5601fa20bce25262643d48578417083e4874988962b187d105e7128205082e1bdc50181590df61bfc1158cb10d5e15542d18d950c525d5458945a382b21bfc35786d110e2214c8da855582b21bfc177949d150114a67128159183a0cdc1028d511c12224c17792af2f75105e85784170231121e8408e24840b08142438bf6840b389437b8a03040a367c243ce2507731bdc96d4379983e2b7a177cde70a1a3672102c3231c4a1bdc88b8159219607c487a90af040a175ca9483b91b51081671283230dee445c8578f1502b2090c86582ef082e36a4102822906f1105e87a83b99c6e121a177ce25064642bcb518c5321ea0bbc24383231c4a1bdc88b8f1502b2090c8658da904520ee432e937d06f10ee60ac8243219636a4114808d06f307fc77342efb0921b8c7d88daa85772c1c2868ae2855737b42868da284df32ec2868cdc84573f64553421984a6474c3d341e1813a5d520acce2503c2401c17782ab04324e242d18159196d086615581e105de401c04d8f8706464c4c15d86830cf608640ac92352572472485193b3270a06e492f415981360c8c158837704565a340ac9639082e09ba10cc09b064608641bc96cf082e58e21bcd1c906f10aee96582ee85570bbc15d900683c3401c17782ab03c20aee15d931301250aee15390db232a06fc0dc867f1fc24c42155c2ef200e3e1c2aa8d9704fa14a20f0d00705de078486d91950d0219ec7198fb12d9e33120f0c2ef200e3e1c2aa81e11abe09f41dc41e1a00e155417782bb04fa31a435c8da921960cdc15585d703c205243f987d111365f0438842ab8dfe401c155855505de09f46348dc5044a3e2a155c5710f9a1f3c3ec87a91cfa4caa0f0c55518d2401c04d82ef064608ac72a8179020e2ff45e182ab246a4ae411281e921962fdc0f08dc4978742e4b1c42bb85de401c7c385551b3e355c08c86ad05761b3c43892af178630766c98cb897fb0bbc857850097871bdc1918337214a14446e287f3044a052491a822b0a021a047094611983a143460045a38646482c84645558aaa0bbc3528323194d155617794350136155400382b31f424f5c9f18305002646c22aac2b323950bd60bc82251cc90bbe64782ef1786401a177c2ef191e401c66d809b0aaa0c9417a85a303d2) (q (ReplayFast.packedGroup 6 0x4bf47fa40c180020ff403740a18ee2051a045c437086a4134b5a904880730004033400380063e8c01c8fe90282411c1fd8068810b02247ea4069800201ba01cc003003b3e8c00091e2800706a402e813f302a3fa407982052092000c096812b252e193405d900111061cac820904309d64ddc822400380ba06a40a29047040a412409f8fe9302a03cc06586970d161a540018fd5005e007417882c9207e62c482080f31e0a3c1c095929701664004276904307261cac30091330fe240a408181cd2075007602e81a9027e3fa49389814800701740d48205027e3fa4c0a80cb00ae0564938819b2002068481f80b9009601ec824818505ae0b24b088e9d000640ec9dd8315003a330c27583932085007618a807503920c5403a8153068a1de4b8c4003a07e06a411c824304be40f41bf8363045e2ae42898ab6800300040348fd4800303bc8248003202a41142a98435003a0304039844d0ffe1ff440192150ed606d40438001007200bc52590291f460cc481e829f0115000e00180b1015a02bc72180e11faa40f411180a10e9a02b405780b11c863f5406e8fa3005e030404240a181423fa405680af0162390c7ea80dd1f46000c00e923b2e1a04d407e8ff4814303bc824815f2002062c001818103b202b405780b11c863f5403980dd1f4600bc070903d208a03bc8248435003a596c050873f04ea485481d823904861fea0c0c0ad015e02c47218fd501ba3e8c01780e1207a007406090292cb6093c7ba40fd81fa4bf20acd81501fa04aa034d04501de412421a80030182035c06d80d91f4640f480a805700d2382c81f836304f206d4115877e80d34114077904901b240542a980d701823fd4c0a97f70f0648ec03440efa28203bc9ca904681ef100492740ef84623e8c077838b01ed03be822826101de4054001818105221e0490a823102b23e8a0c0c183030240fc7058ff481ef035c7ea80030d161a5c0558f051e0e00e401b90291fd203dcb68426181de405400186950d1602b47828f07027646147fa423181de4054822805d046209847fa8181272a411c2ac80690e861dac18b4261800603f4983423181de000c34a868b015a3c147839185302903be05680af0162390c7ea80dd1f4602ac85d903d000603bc111c243049e091c814903b03b208e2077c01d0ff601643a640699f4600748d3400384464104077904704623e8c0348fd501b240540a290450ab2036c81e8003003a02c41c5896d079e16c41fa904b22ee1d143a387330eda1dd440c85e10bc6035481f809d04fa413438d835c844703bc82382311f4601a47ea80d9202a0514822855901b640f4001801d073a405c3a3877501aa45ac8269043072618044b685bf080d01a605580b1000602bc1119015217640f41188fa301de411c00e904504c25c3440887470486093c1238775205240ec43a8e5f209a18540348433208509861188fa301de411c67b81431fd202b4426422384623e8c01780ef208e0074b6482230e7d08c606b8fd5208a174c82080ef208e037480a8559003a03043b384550ea5056606b81591fa9088e90a8158840b40541028fa281df000c00e904501623c147839395208203bc82582231faa035c06d8fa3207a38c43a288590eda410c39585b10bc248442f1422380064e54041842e81df0fe42e1894c8007411405880ad015e412421a80030aa6405406e8e431f463f54034c01d208a03047bb965a801b4c0c7fa4003a09200340014059a476596a006d045086a0074056800d10021ffc91d921500b240f406d80e101be3f5480a8fa326b203bcb864059803a411413c903f00b23f543b390412cb6174c7d14059803a035c06c8fa3202a45dcc479815126e3fa2006c01d208a03042264003a08a412421a800d1faa035c06d80d9207a01647d18057202a411421a801d01821ff4001885f04466052001c05710021ff491d8a4b0006018202cc01d22a64112006d045209210d400e80c100e600347fa8059031e42da006d045209210d4060800d202a03747d1805700d208ae42f8223a52e4002006c073208a412421a801d015e06a403487d71496015c000800d1f46037c81e822320862dc42088243049e091c2fd90291cbe40ea111c0571f46180439583fb07fa15a4111904b0dca02744bc4069803a41140609318803b411405883d9003a411c1ed929f2081007682280b1003a412c1ee8068803b0f6485380b1209a0074034ce3b2081007600e9049208a10dc06083df1f46037c06b80dd207a3f5480a822b0aa657e200ed045086e0f6406080b1015a4e54300904120860f3c1ef8079004e00747d1806901be035c0959015207a3f547fa822b04f601640c092f6845702948719028840b605409f930b1fd10566060808681df60544268fe8812f3a0473f8706811b0234115820502b209849a38097045249cc07787d1113609bc14e82c30be21974313941b054615cc201863f1805081604b823081df023416b820501de03a478d426f845602340ac8261045249cc14e93470f9e1ea43e687d9012e1bfc308857127ea189c32e85d70aaa166a130c09701de2a0204bc0ef04de0984046822b058608140778159012e311411481f128e656643de85d705b21ea4129949b27e909be15d8261045602340ac93470f9a44042aa872c84c308146b38159045609bc13080ef1c4a) (ReplayFast.packedGroup 6 0xe405f90b9278605f40cb90492002437481f843510be0a1c9dd8335209a18540aa84df084100e60018081006e4114024843f0e5618041fc904b00d23fd402390411f465b4c91d80b9208a3e8c0678057000200e481f818d2d3e022c9598f5f207500e614d803880d30654097984302b101860048fe901c603940774049801a0212023c423001a3f5201bc00d1faa108c820806900123fa482380372002039c0bf8761208900de8229047001a3f54211904100123fa423c803f006e3fd40b090150ab220d201bc047006e4122023d045001a3f5482380030a9e058480a818501a606cc3c487751fe6206a01bc4fb230d00462228393084217ec04080010c0225b41ec801100b2067c0d2877f0f12400481f87750466411481d9407089a10dc82640118afe02fc2a2830b1eda1952006d045019200247f4803700060184823800d20820f6c23c87670ee61d340088762801b01848239045019200247f4803700020e2c00690430866021c023875307b20fa41f387751f46412c228804905ba153cb339048801b3fcc000800d00123fa401b800301f901860309045019200247f4803701060fec30090430866021c3a9877508a2040c2ff9395202a154c824410387f61804214406180123fa401b80031f4603f482280031f4631fc82080c907b20fac7f9838b2096381469087530eea11442a3915d0bd6136a00ec001003a3fc4822801d00c218048218fa3019e00247f480310a8e000c863931f100101868228fa3019e00247f480310a8e000c00083d907e6018439e87430e8e3a4c8e8876b0eea040c2298431086e220c05f86432099040e823854700123fa402c90490ad2595c0ca8ff480b3000c0d181991fea5fdc80a401d8a8e4114001904100b200740be81451f465b4c06787430ed6040c21a90490ac206cc80a4103800641147d196d30e8e1dd42a38824803b01648208547208a00040818561209210d400e91891f45040e02c90410a8e4114001901501a605147d196d302061d0c821876b0c0213441fc904b02b204bcbfb8ff482b302744d2414587f603da081d6d322ca45aa061c4450c021cac3d984fb07f25d0c2a24059a08241142a3800300b2030c07bc6010849030e1fe8bf5209501667d196d302061d1c203877522d6410c2f6872a807700d4b64401d80060562004c0091faa05c402c400d9fe23e8a004c0092002059c02c4009801a40540048fa3005e030c00e8547000630ccaf8400d801200ec820801d02be06ec0e19001001a3e8c061805700e6411407b904b02ba0514219904307ea18020aecfa301861e620a2c1870006474401687510e823dfc139833505ae0d5481f40f7805e000c1f580fc8013002400e803b208203dc0d4856902430fdc495403b8076030c06280091f4500ee000803b208e103c0018fa318fe411201dc00102423fd401d8145200200742a3800307c65c343a1876b2be24c0c80a403b82be40540908ff5007600742a38003010e1d3c3b581b3030624dc81f4121807600742a3800302421264824818102be05720c0c445007600742a380031e0a40040c380eb010e1d243a7802d0ed60544bfb84df202a62cc0db41218076383400e8547000643643b581212fee40040af901482bb405461997f682a734ac54b40fdae1a030c425401da08a054c0c090470ab2405400e904901fa11140ae90bf0fa5054e001899c803b03f40a98ff501e60074b16904082a70604823849902a641120acd6d30e8e1dd441241538a9e000c513401d803a4054953801d202a41140ac8fa2803b00748228181208e1564069815307b2000c44696d28303411400081450006060482080fd1e0e31fc7ea8171222e135a0c0c3f302a50566001816b18fe3f520a9c15301fa2864823415381fa13520a3c5f128de5e7c9728449141e4c2207ec003208a03f4823815302b228240a3838b208a03f482381530a9e247c824414783023e8c82280fd208e054c8208f1d028e040e00196d30e8e1dd48b581028303054c00096c682b300041ed83e920823e8c029806a82a703f4823904502a60ed48208f1d00060ff47d196d30e8e1dd40a3916b20861cac2df904d086e20920a9c0fd076a3c7465287c70d12582c21241478ab2153c80a90c9209104d60b896ba81fb41142378001091a1224820813501fa05168f18fa281fb03f40018f051e0e033c01a96d30e7e1d1c3b28775074a0e9c1c1838507f2410c82580810e5621742ca904d2052171c2e69132826b4114246904101fa11bc00180012d8e3e8c01a96d30e7e1d941d283850207180482140fd80020f7c2078fa2818334fc14b8482814b05b48a1400380064112004d2a72029000e004800300d340540b780599e0a3c1c3834039a1861982004c003202a00e40048ff51f4604d47f48f051e0e215a01cc039208200047f84009800640549818fe91faa4a5c80081950256038c01c904100120fcc1fb8059208d0026495860120920024821405982863e8a023c0c92542021a01cc00100720f641ef806f1f4500e67ea839d00725a940019015011603249508766807300e47d1903d1faa011c3a687f710021fec05295cb0486091c814904d2076075cc3082950476410c2fd9292808f01647d140399faa00e4023804520523fa4060904b0b2a01a401d80fd0fd60fec1d38479208d03f63a6876681df))) (q (ReplayFast.packedGroup 6 0x27c20dbc4cb099e06d45208a2f1172381c52381cd13fe26344e584652b4a22544f897fd149e3ec40db83b521de29320e6c9bd131a290435483231dca27c452689ef039a610451b41cd8ae20afc28486a30942090424494dc836f26344f882bf0ae211942c489bd233e272c8f094d10a0a2154ada41b5836e06d44cf9211036f07240db899e839317ccb7083bb011506de14b83b5036e128436a88710b3e4c344c6977b137626e44d58621129d06de0db84a10daa21c440f8dfd03920ed4aed8409083e450498681cd1462423c51c41cd86a20ae488641c99bfa06dc25086d50e12576c1e484090392279c4fc955514490726437909910e2207c84789e92ffa27ea0dbc4cb036e072451d92110942132c513934310e206dc0e48a3b1762026c4da977b131907262bc96ee836f132c0db8a3b1162381a0dbc4cb144e1ac425081190d9e21c451f81b7147a52c44e141b7899628fc08c8a270d6212843678871107a4cac9238597131a253c4f541b58776334a0d9c5f11af90686a3d85f710821b9a0c1c5e722cd060691c84651dd60594769417fa3d216aa0acc62318ad051e0ac81470ace15ac0bf89d92d5e06042f885f3030643c20c6c0db1ef1060e1cd822c830305640bf96af2d82159c749814703f105fe0ac856702fe17c4af5946f0af611241e7417fb05e023c8d297b3011505660ac817f030217cc2d3842f02de15420c0d2eb0cc63af40e1910a82ff17c40bf90eb028e51bc33181830302195c0c3cd790ac5060e8de800708865d120c0c5f10ac2198c070946f02b21a9c88b8c4b04c6325a0bfc5f102b21a34343862d0cc64bac88b8263204905660ac85f11e02198c07085610d4e4f6c3468c4b28de3c2464b417d8d6a1aec6e5415982b24bb40be81590cb617cc3538d6928c660bc4a686e882fb056432c85ab02fa1a3414786a726bd05f60be815901c23fc41ba8211238d05f60ac83751e0505660e1865f30a2051c7a286470c8a056407489f51c8610bc93483c10b1905667a286450c8e23847424147828e05620aec5f1305d051e3538ee50af2051ca24817c828f051c37a86a71c2615e4a93910a828f05642bc95270d4e3b9437a814704ce036c4f1414782b215e4a9386a7128e1bd483f815d017e5b040be82b91bfe051a0bec6a71dca15e4132825d0cb2186a0a3c5670af210bc1e0957d0ad6051c26c415d8856107c2b3856b085e0f042bc957d014e18e4a3784d882b3198c2f8910d305d05565368a5303e22a520a6d783162505169648eec82632cd44cf4121a1a247dc5a2411fa4e255d424a4105a4e255d4082410fa4524e2a069c6b70a32116425186eb0d42516cc5e88510eba378c39d818301a61ec421b8287089e1272081d26f01e903f6197854281df2a04073c119213d038e232846d23de50dc18940d587b254ca064c3d901ed0316114866a818751e495b408b9dc60e5c6574087b0ba0edc2f4872a810b00fc1c487270ed2047c24f407f8a3e3472034d8011d5607a44388061a55e0166192809b05ea3d1a024c0cd1eb600cc0a64047af9e41ca01dc6872bf900e618280378d8a483a018c32f1c5100b63578280803b0acc190834b1422491436483512fce4ab40cc81e316810046098972b2aea1402006c3f522b9002eb7197fe8007324c80e4001800240547828f07001a20fc7ea4001800241142a980d30022410c21c818500064d2a004c10f0eee5c2a000c01120860004219904480030074824803700724134016903f0306007482390490022410c03c80091fd200040058fa30062032cb64803b0e864eec3b5807f00b21564822400b80123fa48248039209a0004016903f008e002c02493bb00fe067c80080e70306007482390450ec20484820400b803a411c82480091fd2002c090904108f20182024c02d207e007482381830022410c03c87510efe000c14890448077015c01d4039803a412401c8037806e411201cc02d207e0a1c0c1801d208e0044821807900123fa401c8fa300ae00c4065803ba2f65b2201cc039208204848244039805a40fc1438183003a411c008904300f200247f4800308f200e47d1803b001624f47ea804900c30044821838500123fa401f8003074a1fb4113810e807700448218079003a411c016903f03060a1c01c8fa300123fa401d80491faa0314bbb92f080930f64937403b803a411c016903f0076011e069904480770044821807903060a1c1c280091fd211e401f91fd0fd60e9201cc05707c6032c8bd803a805b007482380091fd2000c8228559005a1e847d1402d801a3f5400e9047208a15640699049006e000403d878d209a06940089043088a00b405f8f6d04e60a3481d903d01aa201420a876f208218cc1c583f7187500de82383d907b624ac820401d803a4122016c0110002259c0d28f6d24610076008904300064e54820904501a600741ec83fb1f465eacb69401d888a0f3c0049585003a1352008c02d202a00448248185208a00e4008c02d202a4114069803700123fa4300804907b20fec1fc872b20023e8cb4e84df21c200442a397430a7500e6016901501a6000c8248039008d01260cf80c2808f154c0d94039808e410401b80030f0648ecb6996551f4500b60239041006e02040018001208a01247d18057019e5b4c39e802d00c210fc1c9872b0c020fe482580691fea) (q (ReplayFast.packedGroup 6 0x1284791895703b500b60da899f0c42268c4c68297013a5d544c5889f113a47c48c789a1005a269a030c0610d4a06d44cf82a70c4a18844c5961713450a9e4d38051132606d44c886eb131a0cbc6c18391026101864c681b5133e3f944c8898b026218946c14051931a06d44cf805131b6269414b809d00c25d544c54061836a267cc6d89a513220a5c04e898d11420a9c4d3806124b10a9e1539389069628440dc86512b1501464c681b5133e268c31080510262360c4c84051836a026c164805113390b260da899f134615c43768759036a267c4d186210d3e175c08c89a525b23f94819898f134e266c7008990836b051c0da82c9061602344cb81b5133a17c44cc8635267211642518687134e3adc875880b1e410c2e0da85f506161b0c2f88f4e861706d41648f10836b3fec4d2830b036a07a44d2830b131a0c5c43887b9062506d60da9880862f446436a86b3013a263a189c2d5020e0f0424b81b5836a136a185c313134e26941798997133a0c5c18581da862f3aac43c949313310c4e75e978906165d3c816430b91423af465642fbb0ae18047de85eb0c06109432d86411c750bc60ec899a85df526415542dd8c4a53f4a3941ab811a3ccc1778adf15ba2b9c28c81ab09420b7426a89970bee4d943f141ab8d8a44d430191090c6a2ad457081db0bae55a40d542ef811a1b1435282f1226a180c88481db2ad60bec177830b134e2c4c1e18a850dea274485895aa86170c2c4cf8f2d14f90c2e28c90e70742202c25b8833307a2682178c2f1011a0bee4ce8a7b05eb468455342f1811a0b7426a85f705e206bc17a8a8510264e2a17ac8990c4e44a2178c5f7134e1464331829d257626420d5c56f1192232c35b85190e120d845518ed725765ff46d28ed90e7622540d586250fca570c2db42ef83b62ad46878abd157e0f4425b8ac485bb135401c8993011a29c455a91a1153d0b2604581b309a90b0e0d78da485771accaa942b98dee3e92155c625189d024e8b4809285474f6c83542958d625202148c50b1c1d05f6357817c851f192cbce419382c249ec37b968f003243141a080272cde02f40588193000e56bc2da9889224d09d63768d6284e71ad44e6426f87b259a2132c6ed0fcd098e29a871884bf1aa489641db94e62b24550825f132a076c563808d2341076e564825f159a26545398aa1057e03ec0ed8ab30646350c1318ad70f8a2a2c1828211222d098e0ed82631565076e539899504be2b345508ac901f65f940d791151b4a2a2c56b86c504aa333452c826515960f1c0ed89dc84cb12bc35185090a263d94ab687e30f720944396425f84ca2a845648a7301f61adc12f81a903862654559832f2b265994083810b0fba2b1c84c8f192242147c565425f8ad6097c539899501f62a8435284a1099a2b1c08592ab1e2a2b2a12fd16d15420c8c559832f064a2b2435b8a732242224c0a387b9159e44ac3964253820e01a207dc25f04a62b3407d826595ae051c12a40fb95aa03ec75e8acf052e027404d83250d5a10bc1ce909f15a647c47728311228d03ee1298acd15aa29640a38acf01f6337c53942538a8e29cc56a826504de09ccb3b83c115a21abc368887110de1ee4a138253154109ce5668273095a2b22139c26504e62aca137cad504ca2acc56697e5158e023425c86d5251a21c443d87b9255e1f541378273959e5d5452c8887154109be56a8ab3011e3af4ba78a5915a22a8431186af0e5a2b4c876967d0c720c9c9428a8a84cb027408c8a8b052e2f7c1328ace84bf2b54539825f013a0464545827d17be2b3c0a3826599a6414c1e081e9236e4c1212fc25f15ae098ebc4825484bf1c2412f808f159d097e56a8a7324b221c4baa8a590566097a130c6210f39097e2c486631676197c2fc863715a5097601997010f2d094e3968e5d03d23b42123c09d24b1090604d805080c3587ca04887103d2041c030423b85664f5a11ccd330c6e44a4300423390a635d2118c6872af908be734913b221908aec178865011d0626c179069011d031eabf8a80807f07c42b88623057e08a439693df259e1ef43db803f05b21ea4916939104a6182c30688f1018e0a1c21d81892409089e5a291f72481088e3628e62840b52143389486811717c41db93ff011507660ec96ae83f34ed424041d98dee0764c4686890cf64d84b9141d9a37e14bc74741cd999627c408e8c3c8243133c2658b09099e132c0db81d903f208146b88ccd0a1206bc8ac8757103a1e3c880822312c6332c5c581cd1a32381c15f86c92fce37040908dc8844707645b1908e840b30840d786bf17d107e60ec84cf099635c425081f91842510c60741f983b2133c2658d71199a1bcc0fc8dbb12f633845d0845d1c0e37a40f89145057e34a439687bb0f820c9c33c8721162d07e626781b7094214243ad87571ee2440428885131716073436492451eca34620eccccd099e132c0db8dd312e236cc60c8b970d7e335c7038d1f057e376c0d7911503e231f43dd82cf0d920c9c3de92851cd21ea43138b451bbd07362678c73039a303a0ebd50321f10736267896328e6381c6e041b7899e06d445c8e07148e06dc31289bf137906de0da84cf131a28bc2658a41036e3334527851913e245bc4ff975b1ad61a3c20297ca836f06d426788b91c0e26342658a41139606dc51b85091b06) (ReplayFast.packedGroup 6 0x7cc0a993a483e71bac046862519be3bec28393a481ab0354908975481ab48441e286d510e221ec41e88530faa0f1c06a82970d9208bc14b8a810592491c1ce84250812392430482450c4e519206ac1e10a12143404683c304861b344828be108ca2f3c5e28a81059208a492381f313520e7406a43c7878a1b544388a0b0c4a4a343778bcd0c4a0f1494686ed1502090c65143c5aa5607821e1c27d013a5d54bf38a810dda0f0c36a887124921afc04643c3afce01820f0c29703c229ea1cbd3bd072e306c3778888872f3c74250928d0dda43bc540421d872e08721ddcc4d13be06bc6414271a5fe09c2001c35700050eb610888bb00d50e9e88d83a5857e2aba1cdc4b91b110e5e0dc877c872739d473b870687231a9437986c119390e2604492a701e90e1e7c483431d7a4e121c2ce8b22250e0e8ec932286f30f4c8ae849286eb487c92784968027180c96d80130d0a4422009d13525b6004c1e943639a8614aa1aad3851f110cd6861989286331c0cbad427390825cea119c69f1e7d039e009966e80c3018411980e70916163ca9040e780c2039c19a406180c235bc1ba84c701cf109c11940618c421bb411980e700c209cc66691ff16c909ce03086cd02323f1469e8d5880c31884376823300c2039c2508119277a435c947839d0d56123c2338273138a284a139d6b708421092119c06101ce0464b078a1f0dde08cc43682010c424a3c13986b109822b62139c6cd11521f4c25093bd251e2dac357886931065812119c6cd06a9018625083790942046436680611e3e2f1c0ec838480c31b343e98a1503b22dac030808710d90186376806101cf046418c80e703b20e0c1c2836309420c6408c80e703b20e0c1c28b6b24b221c4429883d0d9a285488380e90d5a0f6411984df0dfe427c995879d04e601045ba89f319650e1625084651e3a3c7cba8839d06ea284cb3a83aa8707039c2508379943e35bc78f8374846712f42538ac9010e08cc237886c84670c6423780e703b2046450f847708ea11bca6793cd13a5039e11980e706320464213837509920de41ce930d131a5d544d843798632039c119842706ea132425886ff24b6167c5154375805a12d4564423381ce128418c842704663daa073c0e706c71b344368355810e2852073ca1f0232039c23a850b26ea427a073cad906aa0c6425086b101ce0d761ce89d486ab04641aa835d096a00b21aecbfb2eaa2dd21aac6f3023242c4986839d213e1ac4bb343458962370a19ac1471ed509ce12388770f3621c418c86b1094e128408c80e704e60e747498563070e2cecc4f953d1386144465d829d21fe4aec68543198d9a2f1c04683190942046419a84b5076a3c8c986810714f62e145539755057e122c9a093ff1b6d0cd60468119144e1ac436888711e461ee4083898d24fa2a9a18cc4a10d9a142426184ad15923c7ca9240d981b20c642b387170cb60c641fc856a8633036433d86f306320cd483b935c866b3a4c33d86f30e0e1a1c0ec87170a6a14cc2b0865f21fe4d7c971816f2d150c6606c867b03b21bcc38392bf0cc65d7c975837524d2099c8854313815e5adc0ec8b6706425b3206cd6b71d260c4c18b81d906160c8418c856701b249a2190d75f221a0ffc6714319862e3a4c18581d92d990c5e29a8fb32d810c4e2b58563313e14cc74981c106173a2c05f8d350dc50bee1d08d5285e7042c77a42f18e5a2a9a164ca8102324caa153c56f166d094e36195ec84670f04ba88497085e1a3c0b891c6842b027436841dd8d66440443994711a021b420dac269042a02320b4c3050421018631091fe805b01844d3825300a21b0401686ff131a06d44cf88a102d213340ec85632e760a9c29a85330bae262c0989605132202bc15f91371baa56642b6856f1346186c32489a082d301844d3825300a21b0401686ff131a06d44cf88a1133a14244cd8fe508ca26444c58131179e0afc4d1857129a21f3442a822680c3014417d81b500a200b44cb86a50a16266c37b90b10262262c4c6899f13220afc37f82cf0f7a1edc3c882d9213248b403089a331b605a44c9839d065e19b42d04061931a00b44cb81b5133e01443528991057e142c4cd86f7216204c416787b7245a1ef43c8898b2656588cbdd85d713264b644c7405183ba269c02881b5131a267c01686ff134a07744d380611342253c4c841dd83ba269401686ff131a06d44cf8253036e076c2ef82c883bb269401686ff036a267c0ee89a10ade1abca30925b10e221bc1ce823304a601444d34233931a08544c8405180a2265a0eec9a5005a1bfc4c681b5133e07744d181190ae24bec0f4813105e2269c3569259213e21c41ce823285e306d44c6899f005a1bfc4d2811905934bec09882a7999a094e153802c83bb269401686ff131a06d44cf8061134e077497d813104a60a9e4cb808d0a160bc2129c649272e228412541dd8bae02740ee4061934a06d44cf80510b3e265a028c9a5131a06d44cf82971322027466f89992812262c2538252805b26340da899f00a2264c03089a5052e0274baa898b005a221c4c8402d80c226940da899f131a0a5c04e97551316026c192802d020e0a9c0bc8997029211e425390d72ece19f4383402d80a2264c03089a5036a267c4c68297013a5d544c5832516da18844d186f522860bcc0168990854f))))) (q (q (q (ReplayFast.packedGroup 6 0x4abc774893a80e301cc1e3836101d21b2c03886a70aee518c2f294d5043605fc2ea89e107626294107825b0cc10f9e03c80770ae64f6430689810c463af447d43e3878e0f2c438887b255e214c3ea83e311b60fcc19383d107ce189c928836487e70f8c46d83cb10e2214c9578073078e0d8407483d10b920f9e03c807707fd0f8e1e58871255e5d3c1f3420f80e6046403c807721c2083c82a43c780e60f8c20783f302320f1c201941912510f1e03983f3023210541f188c704fa0f1c123842713090fce20a88c707c601cc03a8077086209f412397e707e510c6207841500ea01dc48993df12751056463840f08621054039443187c6231c0398247080610c448c8427b09e109a201c07307c6091c04e840f118e100c4c0443183e201cc1f18247118e239400e88bc881f051c207807300ea233c46a8e4f119910a63588922884f518446d440f8dee231c0398a03081e105613e88d6881f0f8c039824711ca01cc04e83e3118e100ebf3984f00c2494c46d43f392324f7c4a243e3918e21c41f983e3255e0f9c039827d255e214c72c83d12fce027496586810cfe100c9cc91eb1289100e03991eb12310f8e1f1887087ef13cc55343e390a64abc1f183e71cb237f41e843e792264e6449d43e3903e4abc03a807907c60fdc9cc83e687ef207c957892f27320f8a1f9c8c310e24abc1f986a710a601e403b814707ee4e24bf3984f0c4e0f4446d83ff8ae6183a1fbc871255e4e6453d881f00ea01e448c84f32596243a1f9d2af00ea01dc461939920f223f21f3ce4712650f8e03a80791212391c48743d195024e6449f43cb80e604641e4c0610da90f1e9958f0f1cb1040e89892b681271f7c910407391be024c08180728573042c8494073918e235403982b91126230cbfe88cc857301d403b92af1dd2230a039c8e500e65d4c395429381220c2a039c6f305721a94039964d078e0ae4360807500f201dc8018fb70526072c03c807500ee400c15c86c10c723eda1e3c2b90d8201d403c8077078e400c7348fb6878f0ae403986f30d4a5932039c6c10d4a01e403980771fae38b47db83c72762444c27c861323990f1e360807300f201dc7eb8fb71c5a1a9438e8293033a13e431c8e1c8573026c15c807300f2396c78442b981360ae403980771ca63c2215cc2b90d861caa15cc3c916f2501ca3e86a507963a9c1e38f6909fa0ae437a8616878f0f24a3e8b79013601d40398fcf1fa20f1c7e543cb96f25ccca0143c78e1a0f1c4be851312e50f265bc809b00ea01cc03b83c9033e06947168fc9280e444c29d43c996f2111429e43c7929225941978930877305dc9c181990c79075e3e88f268207040cb9981d71e110ae6a01942d22a9075e03c807300ee1bdc38f809b1ca60ae472d41038126040c26880710ad64f54c4f81c10bee4332081c10303ad095e288856283af180c75c410389421334465807500f201dc0818903120e242c47f814712260e84888890f03b2246435b8ee92c924ea43e785110c4e1ea4c578e591501040e0eb810b079223a40a3810283af01cc03b88a3114e4e643e782d92722051c45a410380e601dc0858257079224ea049c09311be004c26884cd0646070c08181d700f201dcb998f090dee1c7c2738521057350b415c41d7a22e01dc38f926509cd024e04988d503ae22dc46a809303ae25bc03a8079122a0ee44af86bf131213cc41387d1273225021dcc10b09763aba0ebc075078e0f441f181d711561c9441387d10795075e1e883e30026075c1f384cf07710f9e03c807503ae423c279801309aa1afc4b241d79042209c3ed87d12732075c46d83e712621174289878712590f9e00984cf125d075e009807907e60f9c26785ef12b24b640eb892087cf0f9c56443f387b224c41f3c01300f2075c26a891d064645146a1816887c7004c03a8079131a2424267890b120e1174289872503ae208447e87db060a1e1cad988da87a3004c250807500f201dc723911110460e743d483d10646636c88b8a810de6396448c891327b24d4446d43d180f201d472388270fa22084406955907974e6445343c7878e25821e4cecb27310f1e457890f00ea01dc1e3895b12664e649ef87cd0f9e07a488087a924fa041c191971f26ae25ac72c8968878f14348d08932877301d403c8e47211e2562049c3b90dee2454049898312824e643e787a91cb2280c4bf4093a10225fc48a807300ee25049cc87cf05b24e4404988f6875f06bc77843978312023212fc4b5023a373a125c4ad247a21bc40a849a81ab07cc1e380d50c4a090c14b809d2eaa29ec125839d072e142460d8f1d03021284bc183ae84970a5c04e97551236090c354862529f21994615850918361bdc232943729de092c25086d510e220f42cc92470ada2a042c2825e878f0f1c13e809d0d5a1bac312928f07920f1c13e8cdf03e629ec191824710e2214c3548509179a45442848f430b3e305a1e4c3c7308207ca1e3c1f3078e0a5c04e8cdf048e21c4437885321320f2453d89050a122f84071846515021c3c2cf8be68793463414b43c7a4221ab4368886f213221c442986250dd64a3ca8081f314f614242cf83c512022f345e980e308ca243454043c5b006152489f43c3817a271a0f9c0d5011a18940f98a232b9203540f9808d0c4a29ec6089679273d07ce04686250d9a) (q (ReplayFast.packedGroup 6 0x3ca47b38ea51d7e09fc075831525f106ce0dc91c2830753cc178417b9b321b8a086c72d260a30da061c3230d9a030c08681bf293e544a086c0c30646482408685390a6e1b34b5980bf06a2453a061c3232412030c086c10d30fa04343448ec2821b043486d92170d0219ec71986df0dc25acc1588cb6821b4914bc490af1c660c8c8dd8119021a30a459f8c5324025cfc08381bf012205ea086d24504fa5e2439b811903b21bcc8a2808d1109022e086932e8077022c01d4055811a0bd456e403b836600ec2148012807700ec2218ebd0be2060c6c2989b00aa4d44a3183bf03f9060e01d8ebd068601540c19350868717c401d86c51d7a3254221914d08460f041a1812b1dbe0c0a1e0c4431d7a3b74211844c807717c41e0803b21d50f062f88147076e0f04218444d8be23bfc98444438be2198a21dc6bb21a90f361e68325028e1a9c78a853a879b0c94b6c4183879a38ec0c142f185e229ea1ffd03907fd10e629c945c886f33341cc439ba83647b421e8333057a1f543e0873906ca0d9ca3890e901a206141cd44338dde327a218c3072acd10a60a384d4808f0c9402344278d464cb2211c5f10829108688d867730211056c1281db2e9e0f647a7440fa57e02fc745865d051a1b8a1f0c3e103b5100ec1286c900aa3d721ccc1b307821094bca8cad0782100c08a81472a6611941cc8e111c81100e0a386890d0e1b04b7783ff878254ca08ac6391f1e3b242bc83ff2bc639cc2d68ecd2f12108c8869527221640848a6802522aa04521a6c0b9017a0d3432391fa87ff481cc6343f396922d1a1f3c21510e2027434e875b277a33621f1cc070a162c0210ac3e3013a1b5410a86af0d6249640308dc72f92284a1f1c3e7013a0f8c36a43e7813a1b541f39521042a1abc35895bd15dd0f9e04e86d524b22d921f1c6c92d6e1284030863922f239a432f90c30ad50f467778bc8810b2abc55480d514a901c6038808481a701c4069428180e20a021e5c0711a710f26038888a878f01c48c143b180e21d7a076c07101d90e6e038929a870b01c499a401580e200521bfc0710e4d0c7e03884e085fb01c497842fb80e247f2174c07110590b76038917c848f112438d95d6841f051c2fc407f80fe34c2058c0b11176316a0ebc1d711e107165ac89b3171d02d6a7b8c1681571c2407783d91fca02ac0e288ad0169071639085eb2b660bf417495ac816b2bec7f28a5f0c4a1c24077831314f23cbc42287c10e5a2a92059c4b315d102ae38480ef07b21b0417d80ab016602b405d894d2e7d02ae38482dd038a0bec36096b7041e02d405582b7048e5b0c38d8566848f004c2d4837e816b02d48dd8384838b004c18f81c50ac2091a18fc70905bb03bc17d83131fca22b46428a5f14f22bec16e8a9085f71c8417d95b28627176c57d4305833a067c9d842fd8d82495c31f85eb140d0bee00986dd26d5098e0098f8c841f0c141a5820e846312fc17d41f3899a004a077cb0101de07cc12a82310bee2bfa123d3ed016a4ec2118cb0101de07cc12a8aff0d82398cb88808d14f22ba456d899b23422a920f9c14703e608c46ae8cf90be235f46aa8bef0d8234ec74a802c846308c4bc8808b1a3e091c016425b8c460afc6f94247828e374c60c8e951c0e36320f9c1db1ac26092077c0ef2f12078446883230d9a07cc508834b271202741a886bf043a135cb0786591f0a5aea0f9c27d15f107863668323038646e49c68bb92d8214cc9c48b1481df096c12a824703c224445f08c152b7a07cc60b86c90d5e5184438887b107a1f541178a8101de0b241ce89c3084a189c94286e1115a0694131958e83c3091c0f095db2b7a219c17e8d1d19a236c46df8dcd057e5ffc189934110f60a7408387d52aa201ca17ec29706a2219c37991432bb62ec412382fd261e0c4e88693e300c210848fa81072b090bf606a82fc83c3091c0f08cd12eaa0bf66ad8b4a83c32ae43788d5b03c207ce14b8af883c356f412386c9056602340f082fd062612e494681f31722188c6ec41f383e656fa189cb7701aa361a17ece69221a0c9c14e873526ce1abc1cd42b386a21b2474989f51a8e5adc18980be83c337340f08b8e84b7076c2f9957d30ba4afcbaf9412848f175cbaf811880b301648989220841f1b0436f82fd20be425a0bfc10b17e5030e29b853921fd00fe038803e80f31a8c37882bf1cba1d5485487b70b2e1cb203bc10700b101d61598e6b1dca32da039c1b71e4501c6039807910e201c410a86b1119901c606188c300f221c40388073078e01dc03a86b324e61b4414e85d72e0e239203ac07910e201cc03a84290da101d647e807700ea4f7c0f4807320a605fa061c07910e201cc46192590bae01d403b83c700e61ab49d4862700f21f7c061407980f24abc9cc88c282ff01cc14b892880f34abc03883c700ea01dc47f8ee930da0c7448c88fd064e433a038c07100e604640bf80791cb105fe0bf8871079505fe95783d080e301c403a807707c626141e3807306c203a41238871255e3ba449f407180e60464038807990aa21cc1e4407180e60f1c1b080e907c60f9c46d807500ee01c43338675042a21c43dc92af00f2518c0f4831f059e23fa03cc3c700ee2604b1a893a80e301cc1e3836101d20f8c1f388db00f201dc307862700e226040bf8871048d05fe1e3807500ee) (ReplayFast.packedGroup 6 0x1ab42eb8127298e54045b48a54824f0854437881510e2207c405867b0d061c14354868114ee29d4528845901aa42249c691410a2212748d5811714f20c0c145852c812f0d7c79b8edb1c72049c09c8e9e803f1a9c04b8eed003e04c2070c7050d525df4b46409781c2025a093c7050d524a5c63040e19c4e3b3c38286a9062a04fc0cd8c610725025e76787051c4e0c5409f884d07250196352809725da025c03280e10d4a1aa47aa8119069a032e0e190b31c95025e093806501c2025c7aa8f2b0231025e09380650d4a0c3404e8ee102ae1a94188836d1ece0c3416b86a70e0a0bb4095884d1e2600649c280970506439477e8e3f01962f8a093c06518be06e40a286a5061a027477087050d52049cac3819b02af3a94190802c824f1a94186809d1dc21a9c9c28157024e30c477e8ea5064204c20a2c0bb01721aa408487051eaa0dec04e81a51d1a0672032c2b718be06e415b86a5005a1a9c38286a9003e07fc0a292c90686386c03280f486873b14352830d0e0a1aa41a1819b024e561a15bc6a50d4e0adc1a3c01f25910ade00f86a50d4e1aa40ff814524960ddc87f8d4d0cb60d1c26b8ef881c30adc070434f868604fc4268e6c81c3038406f80ad005a1a941888ecf2f5204fc18a884d2f690d3662f8f2a833b1c14340837b034a06747a885010d4e1a946a543438d4e1aa409f81391cce0d547444315862a3a42190c705027204cc71f92a5012d051635386a503fe051218ace2702723b3a0f0c6f51d7a0c948f291431dca078433f801f19225c5c74243098136106c1d4842c82d31a949b9816921590bd6310956c856318947594059820e0162156c323228a350c209427384e6604a140c2bf04e909febca978507fd099693e83090e5909560f48e56846b1ab410a886f213221c43dc809d0e5a44fca068031050207b428d420f88b6145c701936e83c30ab411a418b8d5a0a02090c4d50025042603081090316005431c8e690dc206947be910c8213356c0848121002a39a41a986390dc20d4431c81cb0882328c29e41cf8c9e271a090cd5b0d3a0184084808d042a21c409087b90806052c3ad8d2f18ba073c7fe84b903c218840fbcb5103d7343439641e1813a2d345d381e10e4218fc193911f0cbd078610a886f174a15cc21d8b86839f042406a8623161d052e67d80d50e6d04865ea875b080630a208ac9b70c462912086c32519fe58b404d88288213005408496b70d9a062c8bc807082133a4c1a889f5002a5adc36695e7017e022e0ec82b32d9a5d7c7f7820e80e318e432d865f062e0c2c19a856b1fde0c841074015802a1b04541867b01f65aec08a86ab011621c4084807122310426045887103c2005408a86c90d5618e432d85d7052e51fc367408b80c2078400a86c90d0e4abc0a59705052e08945f28bc121222f4200ac0fb028e0052038c4a122b615ac1db816f085d005633d86f3216203ec090811503b21b2414b8015140a555c51440158d9203ec0ec8121052e353c0908115094e1b2407d86ab03b20a5c9a1886f102a21c440f880b0f72515400a892707662cf463c95570cd211f4084839d021a30dc21281eb1cba10240388290802b048408a84a70d0e1b2407d81e10d561b1c0ec829704aa4d0c43d87d510de1f0c438881f255e51542fd82bd05c64c14751808b265e073c0848015029f443cb3e81f72dcd00562538ce519a215d428580150ef2053a12ac061188e5ec44fe412181f6051c090420b902a047424f41e18cf61bcc85886c10d8e1b2407d811503b2062ca5f814b03c22c5c132951d0d562ea4105825504fe0e842ed9171057a2a646398b8d18f909fe6458dc11bb60af428594850059082e06c80fa83c32a0c0c5c06101d1052e0a380fa822b03ec0a386c115ca1b2414b886d0d92018414b8c0118ce2ad43559119260a21c443d92af0faa32e4194967d0f0a2dea07dc6c9022a03ec03080e9052e052c56e82b11af607846c3851308ba3ac20a7c6392e0a18641128409221e13d4277818b029d052e36480fb052e01840748115011a1b1c355868704fe1bbc22d82b1223221c4437887b1016207c3e187d508fe18e430c840909ea13bc0c5851102960c9c17a8a7b1bca32044bb8db51a4652e49829549279614741b2820b01a2094416e42f5a11e30346378d170a2a560c15e8f6122e50ac607d86c900c2030c074427f8d92018407480c30d92018407481e10d0e51546e68db11a3a31e4b828eb1044a443c59442658ade15cc6fc41e18d0e1a2498887171d8503ee07d86c1150503ee07d86c115c903ee09086c10d8e2c5c08a93c50d921aac34480c31d7a33bc20a85f315360af45848af314d22c6c07d8aaf08b215cc13291c510c61024aa68afe824304843608b108243048415e86c10d8e2c5c2b7867b0de62bcc5728aaf08761edc16790b129d9048636086c91535045636087d281d7048426b40c39d7a0452030c0eb00c20d3c0dc921880c30c8c62983230de6450c06181e104fe0ac407591bb06461b341a696bb1d16196c7ac80bf0dc61b84030836d08823d34838842485630c8c0df90fb012249aa13fc0eb0d9a46ec186837083fb30dc5e88cd1197227b4359942083c70c8c6dc97368367067c61840eb8d7e49149c4834b14221b2404e82d706461bcc1b0920b03661df431c81e32fea1c1c32c81a3033e))) (q (ReplayFast.packedGroup 6 0x3c0778aff00ca17740048b01021233340ce806316b22f84621977b10e20852031c00f15fe00245808109199a10dc05a8063177a2444045c9f51a8e14cc0458950816b019400780ef15fe1abc2ee86d110f61f540048b010212333421b9755167206ac04bc6c9045d01960078b0115fe042466680ef00ca177c2cf8b932eaa305a032c009001e2c0457f8109199a10dc0ce8c151a3a31e45c88dd7042a1c84438887b064e1ee495787d506ca59cc668400995fe003c5808109086e019404b8009319e375a04bc065001e2c0457f8109199a03bc2ef859f016a43cc60b4065801e2bfc16b80ef0bba0a5c004c00f16022bfc084819d0d6633342378437182a34745c88cd1057e43cc1948fcd268207bc4178e8702660394004400f833a2bfc384800f01d20194abf8af880cb2bfc14b800f95fe019404b8cdf179a2bfc0328097001e0854438883d013a491c1ce88532b9a5ac204bc00f00ca1c2457f8057012e051c0ae8d7d0119025e032800f012e08a457f809d033a3474a068c14812f003c032862315fe1c241f38097126a0e5c668406580ca048c0a88ebd19a105460328aff042a21c43dc82650246019475e8c14824701940078aff042a21c4429883d013a1ab41304065969606745ac8aff042a21bc84c913f02462bfc00785fb171e051c0328b90801f2bfc10a887b0faa21bc84c88770f3621c4957809d05ae1ab40ce81b904562d644778b4b2dee4adc018913f030a09ec068843d04260bf439891cf001e074c0a8965284572bfc10a870915fa55fc115886f213202740ce80d519be2f345f096f71d0644fa115c8710f72067468e8cd1182a083639682bf022d06e600f81b919aa42c20dcc20d0371084e1979635063a19d416382c502a21dec3bc876f05d216e4319420d95fe085443882018f7209920dccaff013a06746c78be083572e5457f819d01d20854438883d02322e44923839d0ae21ee44378109284e2d2c9ba8e5c833b007c1918ee503562bfc0ce827d042a21c4429883d013a018458086ad04c22bf20d5c01f15fe067413e806116020c8c7728065842a21c441e809d0b1222b499580650591068e0f482a2833b2be457f80610455066e00f8e988323496443892af2812556cbb040c3818655fa03ac01f064601d20acc57103e200fca9482190e26201a02cc05922fd0516312922a82630ccc3db87b921321f7c2b291ec824f0e840ed411790f61f5443892af2cca4adc1099634819b00ec0d58ae88197414cc40944526ad025e0a38cd080cb2e5466f8dd880c72cac06a8c1480bf05fc41940578bf60562020c01f2d765d7c5d8913d221a1a4c971930e806b379406a8b9c803f007c01a80dd01123fc421740358d52007c382809680670f6c0ed401f806a0104288801f0d4e1c1435286a90066018c2eb85ed0cbe189c02f829921be386c13592c90212015a02fc033006a018c1fc8e391c6a007c38286a50d52017c70b856b0ab201941be8e2b26f1019601a806307f2017c2b5801f0cbe091c020405f803e197c02f8041088a0664032829b1c8610ba032c0410332007c01a80630cbe17b433d868300ca0c0c18097ae80cb00cc00f87050d4a4524bd64063803e198a02fc035003e0fd43314057a78e0532019c035003e198c1fa83f90bda5dfc32f805f07b21a9c35286a901c21744395920d0066018c3a3877500ca1f4c00f977f006a0f6401980630e8e1dd403285470ad606a406580572dba3dba02bc03507b2007cbbf80630e8e1dd439e91a90cc6175c35386a5022e5c847868ef71d3609dc632820d04ba04f402b82432eea4b22065ce97027a00b2032c03507b23decb908f7280bf010400f81a30cc6197c18080e080af033402f4041803e049cbbf805701960194353867b0d4a1a040988f391e9a158c7bd8f811d3e48fc21a92971ec61b7c280819104f234fc0208482826300d400f83f90cc5049e00f8663006a01941fc8e38822f007c79a8e2310b23cc2065c01f0cc6197c35380cb241a0386223888e819701940658117003e197c31386630bae1a94070812702622c5c35d856f028a443458d89c302af21242db41458d4a045c0708b17163e1bac35d86a90d4a2b9422c8a83003e197c31386630bae1a6c1d2874a8263007c33185d70d4e045c070865f0c4e1a942fc81270d52042400f865f0c4e1a9409880d5257220e2098c01f0cc60fe42b141278d4e1a943548b1115be29f45868dbf0d9e21c443b879b0b6e00b433a94fe81c3007c32f86270cc6175c35386a50c6e18fc32085ed0c8617040ed80e111b22c44589915f1d1a2c0a070c6a50d52038457288e116362df4746808c81c319ec34186a904020c0c19393f315ce0a5458e40cb8d4a007c33185d70d4e1aa45768af314ee042457a950125722972032c4a10ac65de2020c0d505b900ce0198e2f0082386a01ac60100ca5602019c03500663bca00fc01f2b02007c300806590c2109200fce93003e019406583fd0d4a0c44bd480e107f23d32070c02d0e0a04f40a18e9126060e4a065c6a50d520ddc065401f8e0a1aa400f8097811203d200fc0e1003e025c70d802d1d8a0d0c1a7409780ca1a94353834701c21a9400f8311005a0db418686a70d5204240a28097024e04c40a641458d4a1aa4250856b1b0104c635686a70d5229f44a98ade824f1a9c3548109029a) (q (ReplayFast.packedGroup 6 0x42544f2893901d903be5968b4d136e0af426497bd2a2a145473040ed857a0ccc438886f10f61ee484c87c30faa0e6ca0d91ed057657fc1b3862f0c6249fc0c782a10791018e07281db191a2cf45e08c3700c62792072c0a300721fd407440a9a65e4c1401e82bd0d660b8c3ea86eb285e426c19993dd22ea0e6caff90e9087a09ec0c285b30412034417d80ed1d45028e084803903b62fe40518c270072076c5fc80a3131a00e40ed8bf901462f0401c81db17f2028c08480cd10de4264054942f23da06a40d785110ace29ea054c03903b62fe45f280a38212033443787c310e21ee405186ad01ca090c07780a918ce287455a40ef819a21ec3ea886f0f8642644ed88b319fa27f48f695492bfe09dc1e540e58212028c35686eb019a21c43dc887b0faa21bc84c80e513b622cc67e8a1b136e27f48f6947106ca4fcc9e5818504a20a8414f843d28ea0f22072c6ad0212033443d87d510de1f0c43887b901522ad46338ed5246604cc8eb40a98212033443887b916d2508c61b40a38212039201cc1db00720154054827d00c2028c072cc8d149231446d040a3803e09f45fc83230dd61ab405189b701ca538c04681c31dca0464522819113d9039600f8ee50229028e356827d17f20184066887110f21f2c4379099103e02cc004942118ce2574997810701ca023456e80a32749039613e8c67064601840668871255e070c0ba81490fe607f2054c27d03b60eac07280a900aa00e400f827d00c233a45d580cd09ee21c419181c3215a041c95781750dea0524bb08dfa81cb00e402a80b3015209f4755887101ca4cbc083800910de20549578323038605d40a487f3198e43dc01640e584fa2cf419181c323be04646448191186d02a600f827d00c202cc02a943f01523234a7293a506463b9459f40a9803e076c13e803900aa02cc004943f01ca018406688790f9621bc3e1909910e2207c439869d0d660af417180a90866028c5d5862306463b946fd40a38a2e3cec05140a98f7251c49578deb17362a9c6e287f31e76093427182688147142428b96ab2e8e2fb4778833d0676156c22583b1063e02a43bc80a309e613c42fe846308210396030827d019a21c43dc927d265e09f461b40cd9d563942059c6f70157007c8564063896231ba02ac01f0d9a0c349b98211216100e613e8a7c801f00b454491388013003c55c80630012004c266801f0072002401d80130646015496d8d4304221b7419c80ab257a039c930836f00ea080c6a040ab801200ec01c81db06262be2031c03900c604840044063801200ec96d868f00c650dc04d83bc80c700e40ff83230012350c88b86bf055a2c0429d88ad29e650e42ce4055801200e40b4800f157100e6031800900721344a5480390012134400995f7060d00e61ec80ef007201546048a7b131a2ef4c1f8bcc80ab00240598013099e00e405583d901de1bac02a8c7718d6275c63188990562189c7358b3880ab00240598013099e02ac1ec80ef0dd601545128daf1aee0ac411d8b8280ab0334acf851900a9033635c808d0012004c25080cd15ba28cc08e810e819b0334aa0802c819b285cc1f8cb4816700e41ec80ef001e344c68d8c4313f660fc64c4039801e0024059803913f502ce1ec80ef001e033407280b30a32346a072c00f01ca0022066c00f00120334072c0391a2503361ec80ef001e00240598d1b17c203341118ab4819b12bc35b82d70a1a2264954810f02164684405811b1e4a20cc143855d0ab60cfc0d68125078d02ce01c80088157003c0048d1d1b62004c26884cf146a361c0468c1523423342032c1772d0609b2007ca7900ca00b400780b3035e02ac0f896a1154902ce0078af7019a01940f880ab005a002405995ef0472076c1188cb52c46362a059c0cd001201940f88625005a039405984d103b608c4ac68d88816700b4055806503e2002406680b315b608c40ed95f70bee57ac492818681cb21143e0872d20fa0b52066c00900ca07c431280ab0e1213340598603019a1b14111973b0bae039442287c105aa041c1bc40e5801213341ae92f2819b0024266860304c631ec344856f3072123c083839d2b120b52059c13128e5019603280b3064a02ac38480090a7603940868123019a58bc0a840cd81561c2400484cf019905467848d430b39048e016810d035e02ac09181e902a231ac6d28c3482a30af419987ba8247019408680b3064a02ac016836102a231ac849810702450546086802d035e02ac28c8da52e7a30d2086c06515ed03960328af701561c24032853b06c202cc192802d035e03940868c6b057a0ccc84987bb020e07a4091c09b20264ae2086c325001212bc28c8f83222d0396055870900ca002406680b3001200b43628325222e398c1b180b5898a076a059c06501560d845c781c5170636945a5406594be00240318361064a003c05a81db00ca350c88b85eb04e6043428783a115b5019601680ab001e076c00483250e12445c032831304220ce436e80b306c502d600495f7016a0d840d08008816b007c19280ab0e120d84858879306ae350c1a040ab80122c04055800e80cb01bc9cd82de80c700ec004400f801200ec57c400995fe00240078b01021210dc0318c79042a21ec3ea887110a64abc364819d1a3a33345c88c1500ca08bc6688dd90452188c2b9841680c7) (ReplayFast.packedGroup 6 0xfca053c04f01aa295402780d5052e02740538a7b16462fc4aaa80fd0011029e2c485fb052e08540c487b9030d013e2fd8297042a06243dc8589030a013c05380e3030f0afc39681172f4d038e14b81771645029e36682971d26022c535804f830a1b3414b8e930116029c0ed809d03125dec027859f131a13245428e93042a21bc40a809d01c600240bb8be72c8e2ada0bbc09d02ed013e0c481850de21b3414b8e9301160274bbd92490b0a029c0ed880b0b12013c00483e320ba2ad40bbc32f02ed061636682971d26022c2c280a703b602740c4858914aa1894bbd8bd9277a06141e8804f0a1600220c2c6cd1d26022c5ec821510de205404e859f01c600b45e980090992591c5e540a7852e0accbe482970312207c40586cd0006061c250818f0ace1444053819d0a6200240c2936f2ade0a420c2c297013a062455a83d11cc2301c0c28b80814f4874053419d9d2630fc795865f1e823f020c7ce930dea00a40dd81c102de15847959077085d061e7498e7b1c7a5844be4856b0ac6627c0e081871af2513c61f83112a4e197c2de90bc831321c410a8296830f06ec0e08e851dba34120c2c7b92ef607c4a39809d0bb21cb461c41818d3a1d6c9de967882ef4a64741933a81e32ad404e8109164e23b45c0823507a1027e078809e82d31bd4ab291ad02ed03c60b483310dee0c8c078837d0112078a0b4c2110dee1bd475086f706de026c0f141659d7a09020aac4a503b5054619180e4826b04541928ca3175101c6b5b80708207040cb42412588b22bd2048c6c102a202440578e930a6614d41854091826a13342688e9302a21584299853503b21b0437980bf0122450421595f5071a05540b981251ed213e42bc802082ab0aa4c58857900e50546a3e8e931d1d053e2238118826b4ce42fb8603164904c67ca84eb1f5d04960b98f9309f260e467f412383e20bba090c0090dee030203bc72d24fa07a403b411f886e062200fc01f3035047600f96168237007c1014119803e0b3208ac01f1e29044e00f82888223007c4e0410f803e1e92086c01f1895040600f918481f3007c17b40ef803e5fa2076c01f020103ae00f85ce819b007cb2c40c1803e42c203dc01f107d01ce00f80f880cf007ca774049803e4d7a020c01f1c2500a600f87068043007c34c4003b0ae000a008cc2d057e33ca001c3b50006132c35e91b2800707241da8011092a115c24b84a100e6000c0048049004200a403082971a224464438886f103e1f0c02081bd1a2e331c8158c6e80832a9c6918db530b23202014c02128660ed40088497000603ac35f80e5064a01045d4402180060044024853b01821fe40664011800601ec00880290042044c0248bb12bb6381c04881710182450c03387e8819b0d5c066407b803e04d45d840119762026c089811100f63524076800302e205ac0b28049076a047c00840cd861e21f48304011a2861bcc29d81a700220c3c07480cc81db05c4024800301ca14ec1ab914501da34fc14b848302ba35f2076c0890b39039600f96ba80070394ade89bf000500461868c7480073c7c26581b7076a3bac076804900222ec40b2984102d618f4074830f19260d5c00180b91fee0eec11e81cd023a41446e48229171503b61da818081cb11941da8eeb17621cac0b2850481c32bcc14b8aec80930ed498680488097007c7724049803e0ed4024919931223bac5d8804b2c22119437b811113823292026c4330305012672280ef021a2ec4044804d0ff20122026c3b5084a107492684cf0d26038430d40499762012400f83b501da1252024c10d076a109420e8bb101121a4c30d804909120382024c01f17620ed4b5386f50092013451081d517d501265d88693021a186c1da96a7084a107407284190dea17ec00f869327a601cc8d984690d122ec404483b52d4e0f648a08e3d2a86325c0f38311042e081c024854b1fce04fc7ce4049a032403c7cd804920350436077801f076a1254bc684250c2a1bd43858c13264e197a077cbb1003e03b60b88ee481c30384203407f80fe0c0a072c6972c22012c24a40cd9a7e3d4a054c03f100d028e004850914f62e6c5c28aa70ae21ac40da407f909a04ac234849480ab00f436680550212023a02ac03d0d9a01541cc808e80c74adc1229634807b0a5c01cc039007a345c01c803d188e076c0318d23098627f43668e1e80c700e401e8c4717ca0af405180e903b6018c0ec80091a2e27f46b2811d00fe34b4aef8a2c80ff117435985dd04162d5a031cc471666326c68b8d3109624d0c9ee886f063601fa01ec01f007203a40ed803d2c2e31bc5e084b1268621c43dc8155177500f601e80390146018c05480cd287e50c46668b5a819b02a401e80a3199a2d32054c02d0d6600e43668063287e446443d87d510e24abc18784db0152580c60693052cfa331a054d7251951018e0318c0d131a097c5e84063803e1acc01c81db007a03a4b0b83ab223221bc0ec800900c626dc5c3845d0415018e0ed83ab260a1acc88c887b0faa21c4957967d155100f601c80e903b6018c0548c27068a1acc2fd80cd260a4cbc438886f10f600f495787c30faa053c67440a980c60ccc07280ed057a50fc066942f265e45cc437887b026642643e180a881db0ccc53d8e4d1819039603180e503b603bc07689c917a103b62a3802d0992)))) (q (q (ReplayFast.packedGroup 6 0x386005894281ab002c61640cb80162aba064c00b1715031e0058b2e817f002c53440b380162a0a053c00b158502760058ae4812f610400440958bb6076a045c00b163501de0058403175101a6232800880c3000c2fc40579a665f243004055800609fa028cce70c462d3201ece93011500e62748439017d00c60018ae2801700c42a3800b00720144554803d0212023456f8b13097219a4755810710e2202c40f8069041e298c00489e50dee02ac55e403d80a2002c02a8b1300c22af401c8aa90062151c366869d0006076c01e84c3013a08548fa888710f621cc0838a630faa025c58786230866229400440558062015c04e803900160144554805510e21ee493e81070a8e1b3457688a50496002202bc00b00a22aa402a886f213200c454a986515d9015601886cd042a5ffc07040519d7a0144c128109195501463669795023d00e6366803900a2230408f4051801629f201cc00b14fa042454280310a8e02343668ebd14a2015c06340318072002c028805514fa01dc55e800b11b2085443887b90d9a00c42fd8aa90e5a0afc08b80948063002c46c821510e24abc3668b0f00620c945548a63057e08a4b1a809581162c4a018c00b01ca2aa40188b1280ef002c02a8a7d00a200e404e80610646070c0b28b1314c6066c5878191155101560a380518072085443887b9001629ec5818055157601445308aa705e20afc0f480cb021202345858057022d0146005805080ab002c5818ebd00aa2c1c0308b0b00162c0c01c8a7b042a21c43dc8a61154e1cb402b81e90196023202ac06100162c0c01c8a7b042a21c43dc8579154e068c3964039801601540308077007229ec5818a6115262a9c5858a87066e07743e68895248237146a897c3160d00e60a3800b0d9a00e203bc05500160594028cebd160500e601c8a7d152a000c56f8c5100a1015603b80e90af255f402a407780161b3455e8a9500a22aa412f8aec809b3bac0044021847e0082015c09f2eb5002e0268297042a21c4429883d013a002c01586ff25f607a40598571012900ae053804d052e085443892af0f72002c01580c900ee3322064c297042a07ec438402b8056076c02680b30dda1884a8840b3814e013414b821510e21ee40598297042a21c4053804d0f7203243968aac8193041c12a800a813310ac04c8424814f1bd4060800a80832f7c1e9402b8016000c0268297042a21c495787b900ee0c9404d887b0faa214c40f883d013a00b405386ad04c200ac990810702163cdc0bc8cbd0292064c02082711a1258e4236840903c20fdc004404183520a740208369156900ae14b821510e2214c04e800b0006013495787b900ee20f405386ad04c200b4192920b03d23d1c5568aa3284200241a48309046e11b401540a7809a0a5c10a8871255e1ee40058077005a000c08483252416214c405883d013a3304500810b256a4ccc130800919e20d24184841f014e3d5a059d27d155900c610a887b0faa4adca628030814f08dcbe9404d8016047402640959d52491a026c297013a0854438883d1502491c1ce82c903d2214c310800b0ae235d2005c04d001609f410a8871013a0254bbd819b15010256026800b04fa085443887b9012a07dc54040958336002a027c0b300110136005827d042a21c441e809d00c21624995814d001609f404e821510e220f4923839d10a60134bbd804e809b029c004800b04fa085443886210f7221cc2c4869d009a002c13e809d042a21c441e9247073a5a9c1918029014e17ec59d938d084a270c157822d088262243148d6d14ca0254a0b40a78166002a051c4ff001100d69c18008801716240c487b9052e027410a886f0016028c01a80c901aa029c3108c29176608345a840a78146032401a800b2cf60a5c10a886f013a0624429883d0d3a1d6c0538b5516a2239c5908b470d5a491c9958275073a0e7c1d182c109521092053c0350312028c064869d001659ec3ad808d052e027410a886f01aa1ee441e80a702ee49f45d98b8108f6491a06ad67b0d3a60745b08b4316462d7455a875b0d5a0a02064c189052e0274bbd800b10a620f45409247073a013e21284092d6229ba01ac00b052e02740c4883d0b3e000c0ed80352ef62a04923839d04dd00d600181db0b3e028c0058297013a062441e8035014e0354027839d0191029e0518b2101c62cc201ac0a30b3e002c14b821510de4264439809d0312162401a8b2116462cc46148181078a29ea01ac5890d3a0354053800908662a9c4a7803481ab162431083731a5e2ecc479818b16a1029e232967b10a620f434e804f0eb60e7478e8eeb0942041c8fa8b5516a21c3c5a740a39d260a5c084800b042a21cc04e8189107a1b3434e808b01aa028c5538b510c42491c219839d01fa0022051c00b0b121b3414b808b029606243dc80a30c4207ac61440a38d9a022c06a81090b3e0854437809d107a162434e875b009e0e7405380a301fb039477580f182e210ba053cbad1501013e92395048017002c02780d50b121b340538b61021218e4001859f1c29029e14b804f0016085443d87d5012e0354535400b8b12013c14b8189103e202c3dc80a70006060c0c2808d01aa17ec04e800b097203c2005c00b001255541078ab4801743bc07e8ab7073a002c55a4185811a03545538b470972083c00490ef073a) (q (ReplayFast.packedGroup 6 0x34a042c4050f69020e348810e80ef0474045407180ee01c404540778c4618840638ebd001501c637a80c30016189406080c680cf00540474061822a002202dc6ff1a05005602d8014803b01bc92780dd015a3d2200ac01d0bae019c01e81d5002a356c201800b0ade0184237808d00ee02140384077807a0184237808d003a020c00a8d5b08060d443648077026a18e4117987d0012072c3ef851108b610248274061803a00546ad84030016019c048862500c20612048cd5b003a005420181d3003a175c03381d5002a356c2018085007a002c2b78ddd00c20232042c6f10195020e37980c1003a005402d8083033a064c03381d50bae0604201800b0ade18941704083803a01d400a86c906a2100c1a5938914225f9c06d86590439016e03380e5003900e6059803b14f90076331975f007200240488067053a007401d8403079a358495f81d501160ad4a2e8573064e13a40d580e1037206b41b2845d0d7639743ee401d853a5d7c01c800901221b2401e8083003a021496c86350942453406c805b15be00b408580e930f62a9a074d5631d2a0afc64d405b811a1bbc02d8a67005a2c1c5608625084d016e310808d0dde00b407482bf00b6296cab18a6081d32a9c2138a9e81b30244baf803d25b23ccc046803900121bbc6149591064e42d45384085803a00f4041808d2ebe024403b806583a6019200ec0910d920ad495f801d030e378427483350366517200ec091056a4afc0428de1060a00f400e81c718610216048803d056a00740e3919a81075d7c666809101b201dc01c8009007a074c0c5850900cb0194059403981221b24033803d3092020c8cc975f007202b40748663053a43fc15a80850622088c7ae40e9812227dc20140398d9261241a8803881b7022c005817701c2016c0dc40838cb6198c04880fb2ebe00f4201829d0c4e020c04580770016074c08881910f46031a041c03d01221b243318e933092043429c835122c6196c074840f01b60cd426a8083007a05cc7f1842a821b024436498490cc63a4c19a80fb08063ccc14e975f007a0234033945d02260b941c8810c822707fc316818b03a640d2086c09128ba0c9c92281cd00ee044a042c62d010a022c0e980b3043202fa07dc66301223a4c15a86c9309213a421c8de081d3019c322984507c102460488015802a019c072c5f71649024600a86c1012218b206cc0670d82398c592409182a20c1a041c5f700ce505c657405b83e21cb43de87b70f5248b415f8226802b1bcc0608067007a005431c805b0d0e03ec30c80031e2d016e8bc863930fa39a40d2910d051a3df40e7817a802b02cc03381d5011615cc00a800307320794005805b0392477404140158d46019c0ea8573007a023400a80cb04b602fa041c72d0195019eade80672b0101c60e98ddc80cf18fc32f872101ca0a34133836b25bd00f60ec807100ce3a4c01e97f10c7e1c8436392690cbe05ec0c6403d81b2076c0ec8091007a01c4379814703ba03a404192692bea02f43228567021a55da041c147012200f406c81db03ba03a414e80710016022c03380c70ae2020c0e987aa81d3024401e80e9034100f60338091007a02fa074c0710122051c005808b0ae22cec32f88490c4e18fc0ea86bb0b6d00f60488147001607c4038808b007a0afc10c80e92b31056e0f8862129a651ac1ce87bd085e1e4416c808326560964074c5d726c900f6749807103b200f400a96b7062e0a4c934403d807a01c4048808b028e002c00181db01d20af4acc85d70bb6571c0ea40e9812203a2033c6f30052276444080670632005436f407182b618e40a380030cb65f5c8bc809100e100f6048803c82b745e4048801500e1044e85a80a680cf019c8de80c0822302340324067832e01d46ad8ea7246901966c180ca80ab026c02a832523ca00ac045800b0c4250cc0b8806700ca06f40a68aa7034606ec0c840678006076c04d8325011601940a68aa7034612ac0888833112652840e286cb03c6002437b84652f0e0ee40338113286e54cc0ad97131ead078e1d7802c8223000c0ed809b064a1884376883d0eb6142400486f708ca5e1c1dc94372a6658440ad839d0222491c2ed81d483771adc3918c41112a226c00487d508ca0d949e095a480cb026c192805901aa29ec0d0832f0f3e3694bfe829d0352224c957806480b3000c19286211e160afc02c811703d2360c967819b8a120e74b36800882e300ac2b8862102e2064c0cd819d156e1adc28c81e30376080444994b703aa099404d83250f6e440472e843308ae0024a1b86f72f0e0ee403388ea83c70afc28c86b70e46075c6e88895044a115c41b94d08017002c5884135801604d2008c00b0021078600583a680b7002c02d41dd801630920eac00b162d074e00592c8839b002c67741c980162ea20e2c00b19d50706005989c837b002c64941bb8016548a0dcc00b122d06de00588f4836b002c4bc41ad8016258a0d5c00b1295069e00589868347002c66541a18016303a0cec00b1941066e0058d288327002c5f4419180162f5a0c7c00b1809062e0058b088313002c58f4187801623820c2c00b16fd060e0058ba08303002c5af417980162ed20bbc00b11f105c60058d36829b002c679414b8016372a08bc00b1be904260058dac81fb002c5a940e9801630f2071c00b197d) (ReplayFast.packedGroup 6 0x14fc00391ad24c20dbc04f81d12c350086ad9800a803f002c00984cf0646023c96c80871a86007c05d803b0056445c0ff80e724c2350200fc00b0026133c03b808f0646021c6a1804d24061b6c96c8601013a053c00f8119123e0f4c05e807100c2020cb4a8020813b0ce4287810f0a45013600a800b03e601342728013099e0c8c6a1808f00ee1804030807702be0e02030c061012e0274050810d02ea3e5a050d07509d6402204ec111021e04c204bc0970222043c7da40979f7e043483d406182f6402c0898186809b002c03b81f300c20132047c00b00261b74043d14500160c8c00984cf010d01de00583230026133c88b807701171b74043cd43042101de00583230d7e445c00984cf25b2180471d8a0d000d01d6085817f0141019e2c893b680b30164b188a4280b3147c02c40658bd6002a02cc517144d0156301800a80631884018404f8bee002a025c03b0017012c0059795018d010630080708017002c059401180ee18ec1e1400b8096000c00580a30b0a0102005c011010e01940258003002a022c02a800b0196188434f832f009e5e6406494410305013e19782bf0ae21a7c02580692a660e748fc81b70192060c02792cf0d6e025c6d281d71ba207b40fa80d108c2117c1bf87af054900460438065002a0704025800300160534008811700ce022c02c807502f1019e00a8087002205340e0811d002a045c0258003001605e40478625028a1cb428487bd00ce1e4404e40878096000c00a800b0146032c0538179011e189439687bd0f220274043801502f2069c00581590115029e06580a300ca012c005832f014e032435b8097053a02e4045865f16762efa05cc04b00ca032c05180a70192025c14e86b7065e000c00a800b010e197c0ea81e50c4e15bca6d8710814f012c0018015001618940f896230e5a022c3de8791010e0272051c04b0006026cac0409d801607540f28f2e80cb01940534097a576040c288851f029200d2047c01502f2002c0f880d4810f019487e4075828a066c8fc406580ea01940a3804b03865e5c0ff81d305590186034815f037e00d406d80612171019e147807680cb019c025802b010e59dc001800b0c4a2f7c0458065011e29ec0da8159154d023e0258509012d021e025802b017d01de03480d916e60364038406780ea01dc0339197018e012a03bc067028e012c64388be80e301a40514067809637f4025802b0392022c0e981d5002a05f4005806703ca06243148e7880cf000c025404f809e060a030c0b92249013e28c80c880970274025807900c1012e00a8071038202349e2806701aa063c53d875d0f92054c025845b0a2e380ca5a404b809e012a030d3c500ce01c40468015038201dc3ae87ad14f6063c0258323005a46bc0304077802a01c40e0808d00ce0782038c147009601d40ff81d302ca0c8c0148e6f0712104a031c6eb0d42116435b872e809702cc053808700e201dc02593c500ce02343789159245a09a43ef82bf002a360c047810900c60612047c08d00ce360c9e286f10eba1eb48ac922d04d21f7c15f8015011e4b4425189af00c6045a047c14b00c60322038c0a7010e023402593c5002a019c0e080e3154e05343ad82f3112601c203bc0670096021c046807705e600b203bc0a700ee038a043c09d0166029c02593c500ce021c3de87b70f821ee43c890990fbe032c37887010a16035c060808f065e599495b81a9053a159c38a865e811f051c005801502f247e497982ab0116175c2e581d4810f032c93e8079821600b2025c0a70096027203bc01522de0422025c0b300960e74986404b873a4f1400a806700f201dc043800b03fe00b4188810b1fce012c16a808b0f7a15c40ad87910b3605e407e85d726ca2552025c0f10095021e0a3818a80f300540e093fd0a1a1d6c449839d00ee528c6c1801100e301c40d1407783d2074c06185ae80e353d4047406780ee033c03c801500e2019c00586210116189437f86f9030a05e45cc8183024e045469981d50ade1ad404398bb01910456204923701b1033e00a807100ce002c3128077030a05e406781550191033e00585470c42022c31286ff036e03245ef800b024e4b44407879b0f2a1adc0ea81e50ade44142dc85b7022a047c2928527050a033c1c2407980ce002c312807701f901c600a80670016189403b80c902f21adc07e862101165f240ea856f0c4a061406484590dfe01c4415807880ef019c005862100ed021e15f807080cf021c033418d8912057c0b480a2813318041c58098830f403484584eb210906067fc906d027a04ec7d5921b203d05d67dc84eb1f7d048e085812282d305a4833405b8ade016c1534165820e070c191817502ca5a649c6818116de00a40cf814722ae4994c4497d12e96259c32f418183860c8c0ba819f237243fc22484410156455c003865b00320db42129089075905ee7e383ed1f3105de7ef9059049e40c20b8cff90266407a0b4d06f09d640120aec069092105460f98272826b0664710411f87e2076a08ac3ef03b5044e1ef81da82230fac0ed410f87ba076a086c3e503b503ee25f81da81d30fa40ed40e58966076a070c4df22a90026280800881bb140c00440db8a0a002206cc41f0011035e37b800881a70c940b440b181ae02c2063c03b023d030e00a815c812314242af408f8a1a))) (q (ReplayFast.packedGroup 6 0x19400540178a56148c019850e80170004005812318b2002c0728015022e4c34ba280c08017012c063800b01ea4e6c00b8099013a030200bc055002e006c71d401780aa031c07a856101ce005c00d8e8d079e160410d401b81e60e3a00bc07d0102005c0044019810e0002006c0d1018a2b72000c015003600340688021003208441ea83d32e9a007c07c8000803f006c00680d100420064108801f07a9000600080c901760494012401b8042006a012c10105f10076937918b0039007e00080bd024a041200dc0010192040c00d80bd07a9006e00684d5003e000400d8105024a0f5200dc001004a0b6c0954019800201bc03680af015a006c00c821f025602cc17c401f80021a3c10880b1010a0422007c0e507a90006000812d004204bc05d83d68013018406e4001804200240068001018a0234007801f004e012405c8037007a440c016403d814602848d0808a804f0024000800f003e0034062808d094200b40d7855d1066202c0138a6d151e4e2c5464027801a128401681af0aba20c484c91ed005d003e0048001001e007e00680c515ba29ec046801e801f003400080c5005e1464024802d151e2b6415c8a768003009c1088015009603040ff88dd000203cc1ea4001800202ac108810d20ae40bc13b91e71fba01ec007402790fe0032004c00d01a20024937860480130024035800d005a0844068803d021a3e9c68a81110226418c013905a80d700f4055400d80aa01dc06a800d214e197a006c0d500ee002400680df18e201aa006c00d025200cc0748fa8825341940898fac81d7144c28f8b0a80570b9c0754013a82e0e1c015400f8026003a005c1510015049600990d28247004c9f0411f8026404a08cc2530015045e0099428822b004c64b410f80262d6a086c01315110426961800a820b077c0054103a41e002a07fd5f7001503f6b9d800a81eb5c4400540f380263b72078c0132ca1039e00580132bf90396009928681c757bc00540dbaa1e002a06cd10900150356860800a81a3134400540cf8c6a002a065c6d900150326362800a818f1b0c00540c5899e002a061c013157902fe00988c48173004c55a40b380260d6a055c01306ad02a60098ac0814f17bc00540a38026273a050c013176d027e0098abe81271b7400540918026295a047c4cd0015022e0098c2e8113004c54f40678b26019a043c013060d01ce00981b080bb586401b404980262ada014c167005100ee540800b007629f43108a7708b21bac0608a5114de44741978eb50189011631282d2806f004c53840258016004c16580250d8a087c17f96152c5100be00a8010801300240164027b162009cbf54009805e1804004402780161b5c2d28072801300dc80f802f001201149d58181004e15840af816901b9009e0098037203e00bc00480452756060426a9287091206340af813501b50026009800b006e407c0ca80451f5600bc94b930302563fb401380ff028641b400484cd250e0f3a004c037203e00bc26a8561001218040b44037805e01147d5813f17b63fb407993070c024a5c4268169017600d4a0b83ce805f002c0228fab006e00ba022c049203e0114836813b02823fe44278fec808b01248c5805d02e23fb40228cce80bb0224024884f252e05ca024c00b1e9601249cd805d09a2021a02ec01300164e6c9f097271122065c96185ef03bd0126953812927363fb47fc813707f641b2017c01300163d2c02e808f203e022c9f080911fbe00bc01d95b30442000404980130091024e7ef905904ee211c12181ff02ed0246009816b02de3ab49d5408b811609249d5408f80ba04fc5ed92711fd9022e005808709a23d2c938924f17b6407c0b69116810f002c836862b010e3fb49388ff9027604f47d592a7203d021e0a08143026e407c7d581291ff1020e495804080ef52a40054011801600ec5428b13005a0044573810b010e020c558927d0f7e01dc3d6812701f60494240407780162ac40088ae70216134403b80d70a164582041c08315e90046001801081072b9c046820480ef0304009800b15620afc5629783059e1edc3e187bd0f2229ac57a9859153a1b1431a85d72b323cbc58e805716310046009800b002209cc2eb84cd06ea2bd4072852b01822ac453582bf2b322c7411c8d728023002c585808700ee020c28480d71e122ac40088a6b057e2c748fc810f2b31021e00586250c4229acb998b1c8107004c5628ab122c2360c134810703d2024cbc1407780262b140d78af50d46024406b806900ee2b9c0058127018229ac558812323f22c6411c8b1c80ef004c0058077099a09cc24798390bae0e74083933f018229aa03bc00b1616238c7848ab10aae29acbc182bf028a189416787bb2b4a14243de832b065a1f8442a80110f22554458e932b054215c405496b1012a475202cd15d0729014e005833323da226c3ea85f718a90136131800a8087002c01d8ade803f00b454998b515d5004e005801f0646004c02180aa803f002c96d85f7003d010e045801e8057014c994401f8e06007c01580890086431407a402b80164b6401587030d0a18b408280d70de6004c26884e5003e16742058059009a10340998359282e01dc003922f0a7d01de21f91b0809b0dbc4ba402b80164b64342862d00561c0c6a1809c8057002c06b87030026487c9ca86070812) (q (ReplayFast.packedGroup 6 0x6bc00880370c424d94a8440078002012c001800f005e1bac0038009000a015c071803f0232128401693fd003606bc08582b10c4240440908b88800700040038009000a015c071803f023212840058041005a042c00186210c4a010c5cf40098096000400280a7002a038c003800f001237ac0108a49002e4aa40d7881280130014016804b0002038c01f8009001a006c576400d8002012c0718b0280130004025800f01c600fc08c84a1014e0104008803a800b00340048005007e00b45778013160a006e0258519000e017c0074013806a0104161801c801b004c000400580120004003801b002a0034002801f1bde004e0688012803f0054013850d01822ebc31281f11b0633b200dc04b002a37da006c00100120034250811900262bbc58284a30055004e0008119009e3eec2b14011835e14642ae87e310620a7484c86d2801b004c02580010036034400382330012005401f802d0022007c0068039005600840d780570062341a00fc04b007e01d408581af00062c0c582862100ae2c1a00dc04b001d004e01280018096001c0078013003e005402a805709420004014801b007e00b408580030046014415f832f2b264274aca952f021d006e00980550016006c2b340298026002c19280c1013600f406940018052007c093801300ca001c01680c1008e042c1ac80010a1d00a600f801300aa128402b8007005201e40f8812729a607e422c8af0805300bc009801f00ca003c003802d14aa042c93e87b90fbe4d9495b401f805e0084007801300ae001c019801f22de0114b11802880270024015802d0026049c003800901f6042c0248121009a0afc93e84850f7a1efc37f87910f5a1204339912f0b4101360048aaa8093001c08580fb00124aac555401380122c32000c0010025011600095fa80870004648404180022b7201fc001011900f6000811a807700046bd403980022b6201bc0011afd00d600080b880670004571402b80022b82014c00114b5009e0008da68043000456f401f80022a8a00ec0011975006e9ca80f6801f030c003801b0016005402b8011015202fc0448571057e003c083803f1e6e0242007c0010172003c168401b8012027a00bc0151b8500260178009000e1ad40138017009600b4085801b0e22224c3dc927d1551006e02580c3065e2aa200bc001008600260008017004e1ad400480b9000e2a8c8b795fb2801005e0048001002a2b9a007c04900c61eda004c001000e00b401080190216005c00786ff011a03fc04a81272646210c3d680090cee120200bc4a101b203ea007c007005a042c01080150022003c06c84a10006019c01680d90942005400880270d6a15bc0bf8156801f009c35a856f012a049c07d92d3101e1e6c2db4009824e12040158484800f0004003801714ea03ec4c64007800200dc01780070066005c53a8a6f00ca00e453f81270d6a009caf981a90ad6023400d800114ea00bc37580070bae0114528400780020054025801714ea29f4008812714ee055435b800f00124b4440490990cb6189c0038710801f000453a8a77002a004435b801702aa00dc0258a7d024e294431294b5001e035c53f80570075006e0008a75002e29ec9d6801500223b04090401780960004799803714fa0054008801714fe009c00d80d101fe29b412b80528037000400a801114ee29d453d88990059005e0008037002a00443758a7701c6015c02a808d14f62a04250802d0a320bd2007c56f012a009c2cc878b0b6d00260008a750a160482003c05d0021000e210866f0ce2468a000c01500060004003803d00d218040308070800f00040038033003e0572003c019019203f406780730069000600c80c90002002c00380fd001d001e000800b00660162000c03d09ca001c00c80c915d603ac000800900660dd424780170d2e016407785c50176049403f4001807a00640038aeb01d61394064921f000200cc2ce80590b764a7c1c585c5016e02ec092806b02024d8cb5480cc80030064003803d0192033c06d800101d62baa000d21f14f61a8c55382bf09ca2c2c2ce8aeb0942117435b86ef019238ec8ae80010936111c2ea96d5102d0026004801b21150026004801ba6e6025a004d08302264dcc7e3400780b600742a3804109ca00cc3008007091a02740148008800f180400c805b008200cc026958507a60f3c05d8125000e01acbb6801a80d74a5c07080ed05965d8a020c0410a8e01a4030c4450c022dca02dc05b016a00b202dc0190192013403080bb06ea0044016805b0a56033c2a384e50a2e3f0c81380590b7604e40808ffe80c30dd42a3805b09ca004428b8fc3210e4a7c089902280b701a4041848e809b151c005800e806b00cc01a815f02c6058408f8662807b023c2b54027804e3ad401e80330099009e75a804f00b6009c2d88d7280b70474013ceb5009e009c3148a811d6a00cc2eb85b10dd601ac01680612246012c0ff8b0f14ce343402d8f9f028640da035c62915020184054878515590186314986b0151009e75a8629004e0c9c54080330e12013c054802d00962c3c0788aad00de1e1454081ff1a1a3e44b50405f835e12ec02f92e880571bfc239847107060b42000c02b000100f606580008067024c000402785d60002012c0d90043032400c401fa436007c20486070149007e0b5842a8017) (ReplayFast.packedGroup 1 0x190002000c064804f01b21004331865b01be4c3408a4003805a000402580070006003c01786eb00121a7c00280a700ae038c01f81190942)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41073 : (runProg 6 (evenMask 217) (s41073,get4 s41073 0) p41073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h76 h78 h84 h90 h93 h99 h102 h104 h107 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s41073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R Z7322 u28 28),(R u1 Z3 1)⟩,⟨(R Z913 u84 84),(R Z4837 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1859,(R Z5376 u90 90),Z1859,Z1859⟩,⟨Z2729,Z5898,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3873,Z7813,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2160,Z5488,Z2160,Z2160⟩,⟨(R u121 Z2952 121),Z6164,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4260 u90 90) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R (R Z5171 u20 20) u84 84),Z1392,Z1392⟩,⟨(R Z2344 u110 110),Z5597,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6404,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4691,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u128 128),Z5276,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2547 121),(R Z5759 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3470,Z6690,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R Z7449 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4866 u76 76),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1923,(R Z5401 u90 90),Z1923,Z1923⟩,⟨(R u62 Z2777 62),Z5984,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1196,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1196,Z1196⟩,⟨Z2242,(R Z5519 u93 93),Z2242,Z2242⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6220,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z515,Z4331,Z515,Z515⟩,⟨(R u126 Z1541 126),(R (R Z5194 u90 90) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,Z5631,Z2415,Z2415⟩,⟨(R Z3260 u128 128),Z6464,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1726,Z5296,Z1726,Z1726⟩,⟨Z2585,Z5778,Z2585,Z2585⟩,⟨Z3525,Z6802,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R Z7589 u28 28),(R u1 Z45 1)⟩,⟨(R Z1075 u93 93),(R Z4887 u76 76),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2018 71),Z5431,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2857 120),Z6024,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z334,(R (R (R Z4128 u20 20) u84 84) u90 90),Z334,Z334⟩,⟨(R u57 Z1245 57),(R (R Z5123 u20 20) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2258,(R Z5550 u93 93),Z2258,Z2258⟩,⟨(R u121 Z3045 121),Z6288,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z559,(R Z4415 u93 93),Z559,Z559⟩,⟨Z1577,Z5221,Z1577,Z1577⟩,⟨Z2451,Z5667,Z2451,Z2451⟩,⟨Z3353,(R Z6536 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4787 u76 76) u90 90),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u102 Z1755 102),(R Z5321 u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2646,(R Z5805 u107 107),Z2646,Z2646⟩,⟨Z3570,(R Z6876 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z163,Z3833,(R Z7738 u28 28),Z163⟩,⟨Z1108,(R (R Z5066 u20 20) u84 84),Z1108,Z1108⟩,⟨(R u57 Z2099 57),(R Z5464 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6090,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4184 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R (R Z5152 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2297,(R Z5570 u93 93),Z2297,Z2297⟩,⟨(R Z3119 u128 128),Z6342,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4591 u107 107),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1606,Z5246,Z1606,Z1606⟩,⟨Z2487,Z5687,Z2487,Z2487⟩,⟨Z3413,(R Z6584 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z853 65),(R Z4812 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,(R Z5344 u90 90),Z1832,Z1832⟩,⟨(R (R Z2689 u20 20) u56 56),Z5834,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3616,(R Z6997 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3707,(R Z7372 u104 104),(R u1 Z7 1)⟩,⟨Z932,(R Z4842 u76 76),Z932,Z932⟩,⟨Z1871,(R (R Z5382 u90 90) u107 107),Z1871,Z1871⟩,⟨Z2740,Z5930,Z2740,Z2740⟩⟩,⟨⟨(R Z270 u38 38),Z3877,(R Z7844 u104 104),(R Z270 u38 38)⟩,⟨(R u71 Z1158 71),(R (R Z5089 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,Z5495,Z2166,Z2166⟩,⟨(R u121 Z2956 121),Z6178,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z450,(R Z4275 u90 90),Z450,Z450⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5176 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2351 62),Z5611,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3211,Z6416,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z719 7),Z4731,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1669 1),(R Z5281 u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2560,Z5763,Z2560,Z2560⟩,⟨Z3475,Z6704,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3742,(R Z7491 u28 28),(R u65 Z33 65)⟩,⟨Z1032,(R (R Z4870 u76 76) u107 107),Z1032,Z1032⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5410 u90 90),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨Z2836,(R Z5992 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),(R Z4012 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2246,(R Z5524 u93 93),Z2246,Z2246⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6236,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4347,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1554,(R (R Z5199 u90 90) u107 107),Z1554,Z1554⟩,⟨Z2423,Z5636,Z2423,Z2423⟩,⟨Z3320,Z6486,Z3320,Z3320⟩⟩,⟨⟨Z758,(R (R Z4768 u76 76) u90 90),Z758,Z758⟩,⟨(R u102 Z1739 102),Z5301,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2607 u118 118),Z5784,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3531,(R Z6840 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R Z7594 u28 28),(R u65 Z65 65)⟩,⟨Z1080,(R Z4893 u76 76),Z1080,Z1080⟩,⟨(R u71 Z2023 71),Z5438,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2862,Z6040,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4149 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2262,(R (R Z5555 u93 93) u107 107),Z2262,Z2262⟩,⟨(R u121 Z3057 121),Z6300,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z599,(R Z4435 u107 107),Z599,Z599⟩,⟨Z1585,(R (R Z5226 u93 93) u107 107),Z1585,Z1585⟩,⟨Z2455,(R Z5673 u107 107),Z2455,Z2455⟩,⟨Z3372,(R (R Z6550 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z811,(R (R Z4793 u76 76) u90 90),Z811,Z811⟩,⟨Z1762,(R (R Z5330 u90 90) u93 93),Z1762,Z1762⟩,⟨Z2652,(R Z5812 u107 107),Z2652,Z2652⟩,⟨Z3589,Z6920,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3840,(R Z7755 u28 28),(R (R Z189 u67 67) u76 76)⟩,⟨Z1119,(R (R Z5071 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u121 Z2119 121),Z5471,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2940 57),Z6104,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4199 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1372,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1372,Z1372⟩,⟨Z2308,(R Z5576 u93 93),Z2308,Z2308⟩,⟨Z3124,Z6356,Z3124,Z3124⟩⟩,⟨⟨(R u78 Z686 78),Z4627,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5251,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2505 u104 104) u128 128),Z5693,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3424,Z6596,Z3424,Z3424⟩⟩,⟨⟨Z864,(R (R Z4818 u76 76) u93 93),Z864,Z864⟩,⟨Z1836,(R Z5350 u90 90),Z1836,Z1836⟩,⟨Z2695,Z5841,Z2695,Z2695⟩,⟨Z3633,(R Z7097 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R Z7406 u104 104),(R u1 Z16 1)⟩,⟨(R Z941 u20 20),(R Z4847 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1894 u38 38),(R (R Z5389 u90 90) u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2757,Z5960,Z2757,Z2757⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3881,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u71 Z1167 71),(R (R Z5094 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2185 u110 110),Z5505,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2960 121),(R Z6194 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4284 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5181 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2401,Z5616,Z2401,Z2401⟩,⟨(R Z3233 u64 64),Z6440,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5286,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2572,Z5768,Z2572,Z2572⟩,⟨Z3501,Z6750,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R (R Z7526 u28 28) u104 104),(R u1 Z37 1)⟩,⟨Z1046,(R (R Z4875 u76 76) u107 107),Z1046,Z1046⟩,⟨Z1977,(R Z5419 u93 93),Z1977,Z1977⟩,⟨Z2843,Z6000,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z322 71),(R Z4024 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R (R (R Z5114 u20 20) u84 84) u93 93),Z1222,Z1222⟩,⟨Z2250,(R Z5531 u93 93),Z2250,Z2250⟩,⟨(R u57 Z3021 57),Z6252,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z4387 u93 93) u107 107),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1558,(R Z5207 u90 90),Z1558,Z1558⟩,⟨Z2431,Z5642,Z2431,Z2431⟩,⟨Z3324,Z6510,Z3324,Z3324⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4775 u76 76) u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u102 Z1744 102),Z5308,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2613,(R Z5790 u107 107),Z2613,Z2613⟩,⟨Z3547,(R Z6858 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R Z7643 u28 28),(R u65 Z69 65)⟩,⟨Z1089,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1089,Z1089⟩,⟨(R (R Z2054 u38 38) u56 56),Z5444,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨Z2866,Z6052,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4160 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5133 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2285,(R Z5560 u93 93),Z2285,Z2285⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6312 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z621 u14 14),Z4492,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1597,(R Z5231 u93 93),Z1597,Z1597⟩,⟨Z2461,(R Z5678 u107 107),Z2461,Z2461⟩,⟨Z3378,(R Z6558 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z823 1),(R Z4801 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5334 u90 90) u93 93),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2658 99),Z5819,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3596,Z6931,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z194,Z3859,(R Z7763 u28 28),Z194⟩,⟨(R Z1128 u118 118),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2141,(R Z5477 u107 107),Z2141,Z2141⟩,⟨(R u57 Z2944 57),Z6120,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4224,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1379,(R (R (R Z5161 u20 20) u84 84) u107 107),Z1379,Z1379⟩,⟨Z2318,(R Z5583 u93 93),Z2318,Z2318⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6368,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u78 Z695 78),Z4644,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1640,Z5256,Z1640,Z1640⟩,⟨(R u57 Z2512 57),Z5703,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3433,(R Z6656 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z882,(R (R Z4824 u76 76) u93 93),Z882,Z882⟩,⟨(R Z1842 u35 35),(R Z5356 u90 90),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u120 Z2703 120),Z5848,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3656,(R Z7192 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R Z7424 u28 28),(R u65 Z21 65)⟩,⟨Z958,(R Z4861 u76 76),Z958,Z958⟩,⟨(R u102 Z1900 102),(R Z5395 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2766 u118 118),Z5972,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u102 Z292 102),Z3885,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1174 71),(R (R Z5098 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,(R Z5513 u93 93),Z2196,Z2196⟩,⟨(R u121 Z2964 121),Z6212,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z496,(R Z4311 u90 90),Z496,Z496⟩,⟨(R Z1469 u30 30),(R (R Z5186 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2407,(R Z5623 u107 107),Z2407,Z2407⟩,⟨Z3256,Z6452,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5291,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2581,Z5773,Z2581,Z2581⟩,⟨Z3517,Z6777,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R Z7558 u104 104),(R u1 Z41 1)⟩,⟨(R Z1070 u93 93),(R Z4882 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1992 7),(R Z5426 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2853 120),Z6014,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4044 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),(R (R Z5119 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,(R Z5545 u93 93),Z2254,Z2254⟩,⟨(R u57 Z3031 57),Z6272,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z551,(R Z4397 u93 93),Z551,Z551⟩,⟨Z1568,Z5214,Z1568,Z1568⟩,⟨Z2443,(R Z5663 u107 107),Z2443,Z2443⟩,⟨Z3339,Z6518,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z787 78),(R Z4779 u76 76),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u102 Z1751 102),(R Z5315 u90 90),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2637 u35 35),(R Z5798 u107 107),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3564,(R Z6869 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R (R Z7692 u28 28) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),(R (R Z5061 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2086 57),Z5448,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2911 120),Z6068,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4168 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1352,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1352,Z1352⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5565 u93 93),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3106,(R Z6332 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u78 Z629 78),(R Z4555 u107 107),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1602 u93 93),Z5239,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2472,Z5682,Z2472,Z2472⟩,⟨Z3385,(R Z6566 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),(R Z4806 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R (R Z5339 u90 90) u93 93),Z1818,Z1818⟩,⟨Z2668,Z5824,Z2668,Z2668⟩,⟨Z3611,Z6978,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,(R Z7808 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,Z5482,Z2151,Z2151⟩,⟨(R u57 Z2948 57),Z6136,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4248,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R (R Z5166 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2334,Z5590,Z2334,Z2334⟩,⟨(R u62 Z3181 62),Z6386,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4665,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1654 u128 128),Z5270,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2538 121),(R Z5754 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3446,Z6672,Z3446,Z3446⟩⟩,⟨⟨Z897,(R (R Z4829 u76 76) u107 107),Z897,Z897⟩,⟨(R u99 Z1852 99),(R Z5362 u90 90),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R Z2716 u84 84),Z5858,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3666,(R (R Z7252 u28 28) u104 104),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,Z7337,(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4839 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1860,(R Z5377 u90 90),Z1860,Z1860⟩,⟨Z2732,Z5910,Z2732,Z2732⟩⟩,⟨⟨Z247,Z3874,Z7815,Z247⟩,⟨(R u7 Z1146 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2161,Z5492,Z2161,Z2161⟩,⟨(R u121 Z2953 121),Z6168,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4263 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R (R Z5172 u20 20) u84 84),Z1393,Z1393⟩,⟨(R Z2345 u110 110),(R Z5608 u107 107),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u126 Z3199 126),Z6408,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4715,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5277 u107 107),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z5760 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3471,Z6692,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,Z7464,(R u65 Z30 65)⟩,⟨(R Z969 u67 67),(R Z4867 u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u102 Z1957 102),(R Z5402 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u62 Z2781 62),Z5986,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z311 7),(R Z3983 u76 76),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5105 u20 20) u84 84) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2243,(R Z5520 u93 93),Z2243,Z2243⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6224,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z518,(R Z4335 u107 107),Z518,Z518⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5195 u90 90),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2417,Z5632,Z2417,Z2417⟩,⟨(R Z3261 u128 128),Z6472,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4764 u20 20) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,Z5297,Z1732,Z1732⟩,⟨Z2586,Z5779,Z2586,Z2586⟩,⟨Z3527,(R Z6808 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,(R Z7591 u28 28),(R u65 Z62 65)⟩,⟨Z1076,(R Z4888 u76 76),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5435,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2858 120),Z6028,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4135 u20 20) u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R (R Z5125 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R (R Z5551 u93 93) u107 107),Z2259,Z2259⟩,⟨(R u121 Z3046 121),Z6292,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z561,(R Z4416 u93 93),Z561,Z561⟩,⟨Z1578,(R Z5222 u93 93),Z1578,Z1578⟩,⟨(R Z2452 u107 107),Z5670,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3355,(R Z6538 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z800 78),(R (R Z4789 u76 76) u90 90),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u102 Z1756 102),(R Z5326 u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u99 Z2647 99),(R Z5806 u107 107),(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3572,Z6878,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3835,(R Z7739 u28 28),(R Z164 u20 20)⟩,⟨Z1113,(R (R Z5067 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u57 Z2100 57),Z5465,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6092,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4185 u20 20) u84 84),Z387,Z387⟩,⟨(R Z1365 u28 28),(R (R Z5153 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2299,(R Z5571 u93 93),Z2299,Z2299⟩,⟨(R Z3120 u128 128),Z6344,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4616 u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1614,Z5248,Z1614,Z1614⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z5689,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3415,Z6586,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4813 u76 76) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,(R Z5345 u90 90),Z1833,Z1833⟩,⟨(R (R Z2691 u20 20) u56 56),Z5837,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3618,(R Z7043 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3708,Z7375,(R u1 Z9 1)⟩,⟨Z935,(R Z4843 u76 76),Z935,Z935⟩,⟨Z1885,(R (R Z5383 u90 90) u107 107),Z1885,Z1885⟩,⟨Z2741,Z5942,Z2741,Z2741⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3878,(R Z7846 u104 104),(R (R Z271 u14 14) u38 38)⟩,⟨(R u71 Z1161 71),(R (R Z5090 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,Z5497,Z2171,Z2171⟩,⟨(R u121 Z2957 121),Z6184,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z456,(R (R Z4279 u90 90) u107 107),Z456,Z456⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5177 u20 20) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2354 62),Z5612,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3230,Z6428,Z3230,Z3230⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5283 u107 107),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2564,Z5764,Z2564,Z2564⟩,⟨Z3488,Z6708,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3752,Z7508,(R (R u65 Z34 65) u67 67)⟩,⟨Z1038,(R (R Z4871 u76 76) u107 107),Z1038,Z1038⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z5411 u90 90),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨Z2837,Z5994,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4015 u76 76) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1210,Z1210⟩,⟨Z2247,(R Z5525 u93 93),Z2247,Z2247⟩,⟨Z3018,Z6240,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z4371 u93 93),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1555,(R Z5200 u90 90),Z1555,Z1555⟩,⟨Z2425,Z5637,Z2425,Z2425⟩,⟨Z3321,Z6488,Z3321,Z3321⟩⟩,⟨⟨Z768,(R (R Z4770 u76 76) u93 93),Z768,Z768⟩,⟨Z1740,Z5302,Z1740,Z1740⟩,⟨(R Z2608 u118 118),Z5785,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3534,(R (R Z6843 u28 28) u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,(R Z7595 u28 28),(R u65 Z66 65)⟩,⟨Z1082,(R Z4896 u76 76),Z1082,Z1082⟩,⟨Z2048,Z5439,Z2048,Z2048⟩,⟨Z2863,Z6042,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4151 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R (R Z5130 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2279,(R (R Z5557 u93 93) u107 107),Z2279,Z2279⟩,⟨(R u121 Z3059 121),Z6304,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z615,Z4464,Z615,Z615⟩,⟨Z1586,(R Z5227 u93 93),Z1586,Z1586⟩,⟨Z2456,(R Z5674 u107 107),Z2456,Z2456⟩,⟨Z3373,(R (R Z6552 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4797 u76 76) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1794 99),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2655 99),(R Z5816 u107 107),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3591,Z6923,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3841,(R Z7758 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1124 u118 118),(R (R Z5072 u20 20) u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2126 121),(R Z5473 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2941 57),Z6112,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4200 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1373,Z1373⟩,⟨Z2310,(R Z5579 u93 93),Z2310,Z2310⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6360,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u78 Z689 78),Z4635,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1634,Z5252,Z1634,Z1634⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z5694,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3425,Z6600,Z3425,Z3425⟩⟩,⟨⟨Z869,(R (R Z4819 u76 76) u93 93),Z869,Z869⟩,⟨Z1837,(R Z5353 u90 90),Z1837,Z1837⟩,⟨(R u120 Z2697 120),Z5842,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3635,(R Z7128 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,Z7408,(R u1 Z17 1)⟩,⟨(R Z942 u20 20),(R Z4848 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1895 u38 38),(R Z5390 u90 90),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2758,Z5964,Z2758,Z2758⟩⟩,⟨⟨(R u102 Z289 102),Z3882,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1169 71),(R (R Z5095 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2186,Z5508,Z2186,Z2186⟩,⟨(R u121 Z2961 121),(R Z6196 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4291 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1458,(R (R Z5182 u20 20) u84 84),Z1458,Z1458⟩,⟨Z2402,(R Z5617 u107 107),Z2402,Z2402⟩,⟨(R Z3234 u64 64),Z6442,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5287,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2573,Z5769,Z2573,Z2573⟩,⟨Z3503,(R Z6754 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R Z7527 u28 28),(R u1 Z38 1)⟩,⟨Z1049,(R Z4876 u76 76),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R (R Z5422 u93 93) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2848 u56 56),Z6008,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4025 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),(R (R Z5115 u20 20) u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2251,(R (R Z5542 u93 93) u107 107),Z2251,Z2251⟩,⟨(R u57 Z3022 57),(R Z6254 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z547,(R Z4391 u93 93),Z547,Z547⟩,⟨Z1560,(R Z5208 u93 93),Z1560,Z1560⟩,⟨Z2435,Z5646,Z2435,Z2435⟩,⟨Z3326,Z6512,Z3326,Z3326⟩⟩,⟨⟨(R Z780 u14 14),(R Z4776 u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1746,Z5309,Z1746,Z1746⟩,⟨Z2626,(R Z5794 u107 107),Z2626,Z2626⟩,⟨Z3548,Z6859,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R Z7648 u28 28),(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R (R Z5058 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2055 u56 56),(R Z5445 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2868,Z6056,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4161 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1312 u28 28),(R (R Z5134 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2289 u107 107),(R Z5561 u93 93),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6316,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z623 u14 14),Z4505,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1598,(R Z5233 u93 93),Z1598,Z1598⟩,⟨Z2463,(R Z5679 u107 107),Z2463,Z2463⟩,⟨Z3380,(R Z6560 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z828 1),(R Z4803 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R Z5335 u90 90) u93 93),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨(R u99 Z2659 99),Z5821,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3608,Z6955,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R Z7765 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1129,Z1129⟩,⟨Z2143,(R Z5479 u107 107),Z2143,Z2143⟩,⟨(R u57 Z2945 57),Z6124,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4237,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1381,Z1381⟩,⟨Z2319,(R Z5586 u93 93),Z2319,Z2319⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6370,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4647,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1643,Z5257,Z1643,Z1643⟩,⟨(R u57 Z2518 57),Z5704,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3441,Z6658,Z3441,Z3441⟩⟩,⟨⟨Z883,(R (R Z4825 u76 76) u93 93),Z883,Z883⟩,⟨(R u99 Z1846 99),(R Z5357 u90 90),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u120 Z2704 120),Z5849,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3661,Z7211,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R Z7434 u28 28),(R u65 Z22 65)⟩,⟨Z961,(R Z4862 u76 76),Z961,Z961⟩,⟨(R u102 Z1902 102),(R Z5396 u90 90),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2767 u118 118),Z5974,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3886,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1175 71),(R (R Z5100 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u35 35),(R Z5515 u93 93),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2965,(R Z6214 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z500,(R Z4312 u90 90),Z500,Z500⟩,⟨(R Z1470 u30 30),(R (R Z5188 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2409,Z5625,Z2409,Z2409⟩,⟨Z3257,(R Z6454 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,Z5774,Z2582,Z2582⟩,⟨Z3519,(R Z6783 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R Z7568 u28 28),(R u1 Z42 1)⟩,⟨Z1072,(R Z4883 u76 76),Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z5427 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2854 120),Z6016,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4121 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R (R Z5120 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2255,(R Z5546 u93 93),Z2255,Z2255⟩,⟨(R u57 Z3032 57),(R Z6276 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z553,(R Z4399 u93 93),Z553,Z553⟩,⟨Z1571,Z5215,Z1571,Z1571⟩,⟨(R Z2448 u107 107),Z5664,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3341,Z6524,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z788 78),(R Z4780 u76 76),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1752,(R (R Z5318 u90 90) u107 107),Z1752,Z1752⟩,⟨(R u99 Z2642 99),(R Z5800 u107 107),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3566,Z6872,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R Z7733 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R Z5063 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u57 Z2089 57),Z5449,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6080,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4171 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R (R Z5149 u20 20) u84 84),Z1358,Z1358⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5566 u93 93),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3107,Z6334,Z3107,Z3107⟩⟩,⟨⟨(R u78 Z632 78),Z4559,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1603 u93 93),Z5241,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2475 u64 64),Z5683,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3386,(R Z6568 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z847 65),(R Z4807 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,(R Z5340 u90 90),Z1829,Z1829⟩,⟨Z2669,Z5826,Z2669,Z2669⟩,⟨Z3613,Z6988,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,(R Z7809 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2154,Z5483,Z2154,Z2154⟩,⟨(R u121 Z2949 121),Z6148,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4251,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R (R Z5167 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2336,Z5591,Z2336,Z2336⟩,⟨(R u62 Z3182 62),Z6392,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4668,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1655 u128 128),Z5271,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2541 121),(R Z5755 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3447,(R Z6674 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z909,(R Z4830 u76 76),Z909,Z909⟩,⟨(R u99 Z1853 99),(R (R Z5373 u90 90) u107 107),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2719,Z5859,Z2719,Z2719⟩,⟨Z3670,(R Z7253 u28 28),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R (R Z7357 u28 28) u104 104),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4840 u76 76) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1864,(R Z5380 u90 90),Z1864,Z1864⟩,⟨Z2735,Z5918,Z2735,Z2735⟩⟩,⟨⟨(R Z268 u14 14),Z3875,(R Z7835 u104 104),(R Z268 u14 14)⟩,⟨(R u7 Z1148 7),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2162,Z5493,Z2162,Z2162⟩,⟨(R u121 Z2954 121),Z6172,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z436,(R Z4264 u90 90),Z436,Z436⟩,⟨Z1427,(R (R Z5173 u20 20) u84 84),Z1427,Z1427⟩,⟨(R Z2346 u110 110),Z5609,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u126 Z3206 126),(R Z6410 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4719,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R Z5278 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),Z5761,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3472,Z6694,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,Z7465,(R u65 Z31 65)⟩,⟨Z1023,(R (R Z4868 u76 76) u107 107),Z1023,Z1023⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z5406 u90 90),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u62 Z2790 62),Z5988,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3988 u76 76) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5107 u20 20) u84 84) u93 93),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2244,(R Z5522 u93 93),Z2244,Z2244⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6226,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z519,Z4340,Z519,Z519⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5196 u90 90),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2418,Z5633,Z2418,Z2418⟩,⟨Z3318,(R Z6476 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1734 u38 38),Z5298,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2589,Z5781,Z2589,Z2589⟩,⟨Z3528,Z6818,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,(R (R Z7592 u28 28) u104 104),(R u65 Z63 65)⟩,⟨Z1077,(R Z4890 u76 76),Z1077,Z1077⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5436,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u120 Z2859 120),Z6032,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4137 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1253 57),(R (R Z5126 u20 20) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2260,(R (R Z5552 u93 93) u107 107),Z2260,Z2260⟩,⟨(R u121 Z3048 121),Z6294,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z564,(R Z4419 u93 93),Z564,Z564⟩,⟨Z1579,(R Z5223 u93 93),Z1579,Z1579⟩,⟨(R Z2453 u107 107),Z5671,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3357,(R Z6546 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z804,(R (R (R Z4790 u76 76) u90 90) u107 107),Z804,Z804⟩,⟨(R u102 Z1757 102),(R (R Z5327 u90 90) u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u99 Z2649 99),(R Z5809 u107 107),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3575,Z6879,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3837,(R Z7744 u28 28),(R Z166 u20 20)⟩,⟨Z1114,(R (R Z5068 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u121 Z2115 121),Z5466,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2938 57),Z6100,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4187 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,(R (R Z5155 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2304,(R Z5572 u93 93),Z2304,Z2304⟩,⟨Z3121,Z6348,Z3121,Z3121⟩⟩,⟨⟨(R u78 Z683 78),(R Z4619 u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5249 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5691,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3417,Z6592,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4814 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,(R Z5346 u90 90),Z1834,Z1834⟩,⟨(R u120 Z2693 120),Z5838,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3619,(R Z7072 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R Z7390 u104 104),(R u1 Z11 1)⟩,⟨(R Z938 u20 20),(R Z4844 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,(R (R Z5384 u90 90) u107 107),Z1888,Z1888⟩,⟨Z2744,Z5950,Z2744,Z2744⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),Z3879,(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨(R u71 Z1163 71),(R (R Z5092 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z5498,Z2177,Z2177⟩,⟨(R u121 Z2958 121),Z6188,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z460,(R (R Z4280 u90 90) u107 107),Z460,Z460⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5178 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2360 62),Z5613,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3231,(R Z6430 u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R Z5284 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2567,Z5766,Z2567,Z2567⟩,⟨Z3491,Z6712,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3754,Z7518,Z35⟩,⟨Z1041,(R (R Z4872 u76 76) u107 107),Z1041,Z1041⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5417 u90 90),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z2839,Z5996,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4016 u76 76) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2248,(R Z5526 u93 93),Z2248,Z2248⟩,⟨(R u57 Z3019 57),Z6244,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4375 u93 93),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1556,(R Z5202 u90 90),Z1556,Z1556⟩,⟨Z2429,Z5638,Z2429,Z2429⟩,⟨Z3322,Z6492,Z3322,Z3322⟩⟩,⟨⟨Z776,(R Z4772 u76 76),Z776,Z776⟩,⟨Z1741,Z5303,Z1741,Z1741⟩,⟨(R Z2611 u118 118),Z5788,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3545,(R Z6844 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R Z7596 u28 28),(R u65 Z67 65)⟩,⟨Z1083,(R Z4899 u76 76),Z1083,Z1083⟩,⟨(R Z2052 u38 38),Z5441,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2864,Z6044,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5131 u20 20) u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2280,(R (R Z5558 u93 93) u107 107),Z2280,Z2280⟩,⟨Z3071,Z6308,Z3071,Z3071⟩⟩,⟨⟨Z618,Z4467,Z618,Z618⟩,⟨Z1588,(R Z5229 u93 93),Z1588,Z1588⟩,⟨Z2458,(R Z5675 u107 107),Z2458,Z2458⟩,⟨Z3375,(R Z6554 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4799 u76 76) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1797 99),(R (R Z5332 u90 90) u93 93),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2656 99),Z5817,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3593,Z6926,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3854,(R (R Z7759 u28 28) u104 104),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1126 u118 118),(R (R (R Z5073 u20 20) u84 84) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2128 121),(R Z5474 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2942 57),Z6114,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4213,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1375,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1375,Z1375⟩,⟨Z2313,(R Z5580 u93 93),Z2313,Z2313⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6362 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u78 Z690 78),Z4636,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1637,Z5253,Z1637,Z1637⟩,⟨Z2507,Z5696,Z2507,Z2507⟩,⟨Z3427,Z6608,Z3427,Z3427⟩⟩,⟨⟨Z873,(R (R Z4820 u76 76) u93 93),Z873,Z873⟩,⟨Z1838,(R (R Z5354 u90 90) u107 107),Z1838,Z1838⟩,⟨(R u120 Z2698 120),Z5843,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3637,(R (R Z7132 u28 28) u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R Z7413 u28 28),(R u1 Z18 1)⟩,⟨Z943,(R (R Z4859 u76 76) u107 107),Z943,Z943⟩,⟨Z1897,(R Z5391 u90 90),Z1897,Z1897⟩,⟨Z2761,Z5968,Z2761,Z2761⟩⟩,⟨⟨(R u78 Z290 78),Z3883,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1171 71),(R (R Z5096 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2187 u110 110),(R Z5509 u93 93),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2962 121),Z6200,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4307 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1461,(R (R Z5183 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2403,(R Z5618 u107 107),Z2403,Z2403⟩,⟨(R Z3235 u64 64),Z6444,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5288,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2576,Z5770,Z2576,Z2576⟩,⟨Z3505,Z6771,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R Z7528 u28 28),(R u1 Z39 1)⟩,⟨Z1053,(R Z4877 u76 76),Z1053,Z1053⟩,⟨(R u7 Z1986 7),(R Z5423 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2850 u56 56),(R Z6010 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4027 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R (R Z5117 u20 20) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2252,(R Z5543 u93 93),Z2252,Z2252⟩,⟨(R u57 Z3029 57),(R Z6256 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z548,(R Z4392 u93 93),Z548,Z548⟩,⟨Z1564,Z5209,Z1564,Z1564⟩,⟨Z2437,Z5649,Z2437,Z2437⟩,⟨Z3333,(R Z6514 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R Z782 u14 14),(R Z4777 u76 76),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u102 Z1749 102),Z5312,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2631,(R Z5796 u107 107),Z2631,Z2631⟩,⟨Z3550,Z6860,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,Z7676,(R u65 Z71 65)⟩,⟨(R Z1100 u30 30),(R (R (R Z5059 u20 20) u84 84) u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2056 u38 38) u56 56),Z5446,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z2869,Z6060,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4163 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5136 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5562 u93 93),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6328,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z625,Z4507,Z625,Z625⟩,⟨(R Z1600 u93 93),(R Z5234 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2467,Z5680,Z2467,Z2467⟩,⟨Z3382,(R Z6562 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4804 u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R Z5336 u90 90) u93 93),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨Z2661,Z5822,Z2661,Z2661⟩,⟨Z3609,(R Z6961 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R Z7803 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2147,(R Z5480 u107 107),Z2147,Z2147⟩,⟨(R u57 Z2946 57),(R Z6130 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4245,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1384,Z1384⟩,⟨Z2320,Z5588,Z2320,Z2320⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6380,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4648,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1646,(R Z5268 u107 107),Z1646,Z1646⟩,⟨(R u57 Z2521 57),Z5707,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3443,Z6664,Z3443,Z3443⟩⟩,⟨⟨Z884,(R Z4826 u76 76),Z884,Z884⟩,⟨(R u99 Z1847 99),(R Z5358 u90 90),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2706,Z5852,Z2706,Z2706⟩,⟨Z3663,(R Z7217 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R Z7444 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4863 u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u102 Z1903 102),(R Z5397 u90 90),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2769 u118 118),Z5976,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z3977 u20 20) u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R (R Z5101 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2212,(R Z5516 u93 93),Z2212,Z2212⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6216 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z503,(R Z4315 u93 93),Z503,Z503⟩,⟨(R Z1471 u30 30),(R (R Z5189 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2412,Z5626,Z2412,Z2412⟩,⟨(R Z3258 u128 128),(R Z6456 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z5293,Z1712,Z1712⟩,⟨Z2583,Z5775,Z2583,Z2583⟩,⟨Z3521,(R Z6796 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R Z7578 u28 28),(R u1 Z43 1)⟩,⟨(R Z1073 u93 93),(R Z4884 u76 76),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1997 7),(R Z5429 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2855 120),Z6020,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4123 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R (R Z5121 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,(R Z5547 u93 93),Z2256,Z2256⟩,⟨(R u57 Z3033 57),Z6284,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z555,(R Z4405 u93 93),Z555,Z555⟩,⟨Z1572,Z5216,Z1572,Z1572⟩,⟨(R Z2449 u107 107),Z5665,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3351,Z6532,Z3351,Z3351⟩⟩,⟨⟨Z794,(R Z4782 u76 76),Z794,Z794⟩,⟨Z1753,(R Z5319 u90 90),Z1753,Z1753⟩,⟨Z2643,(R Z5801 u107 107),Z2643,Z2643⟩,⟨Z3568,(R Z6874 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z141,Z3825,(R (R Z7736 u28 28) u104 104),Z141⟩,⟨Z1104,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1104,Z1104⟩,⟨(R u57 Z2095 57),Z5452,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6082 u104 104),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4176 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1359,(R (R Z5150 u20 20) u84 84),Z1359,Z1359⟩,⟨(R Z2294 u76 76),(R Z5567 u93 93),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3117,Z6336,Z3117,Z3117⟩⟩,⟨⟨(R Z651 u93 93),Z4565,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1604,Z5243,Z1604,Z1604⟩,⟨(R Z2477 u64 64),Z5685,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3388,Z6572,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z849 65),(R Z4809 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,(R Z5342 u90 90),Z1830,Z1830⟩,⟨Z2674,Z5827,Z2674,Z2674⟩,⟨Z3614,(R Z6992 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R Z7810 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2157,Z5486,Z2157,Z2157⟩,⟨(R u121 Z2950 121),Z6160,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4255 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R (R Z5168 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2339,Z5592,Z2339,Z2339⟩,⟨(R u62 Z3189 62),Z6394,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z705,Z4671,Z705,Z705⟩,⟨(R Z1656 u128 128),Z5273,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2542 121),(R Z5756 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3449,(R Z6680 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4832 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u99 Z1854 99),(R Z5374 u90 90),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2722,Z5874,Z2722,Z2722⟩,⟨Z3689,(R Z7255 u28 28),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R Z7358 u28 28),(R u1 Z6 1)⟩,⟨Z917,(R Z4841 u76 76),Z917,Z917⟩,⟨(R Z1870 u104 104),(R Z5381 u90 90),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2738,Z5922,Z2738,Z2738⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3876,(R Z7843 u104 104),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1149 7),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,Z5494,Z2164,Z2164⟩,⟨(R u121 Z2955 121),Z6176,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,(R Z4267 u90 90),Z440,Z440⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5174 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2347,Z5610,Z2347,Z2347⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R Z6412 u28 28),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4729,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1668 1),(R Z5279 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2551 121),Z5762,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3473,Z6700,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,Z7483,(R u65 Z32 65)⟩,⟨Z1027,(R (R Z4869 u76 76) u107 107),Z1027,Z1027⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5407 u90 90),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2825,(R Z5990 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3995 u76 76) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5108 u20 20) u84 84) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2245,(R (R Z5523 u93 93) u107 107),Z2245,Z2245⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6232,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z531,Z4345,Z531,Z531⟩,⟨Z1553,(R Z5198 u90 90),Z1553,Z1553⟩,⟨Z2420,Z5634,Z2420,Z2420⟩,⟨Z3319,Z6484,Z3319,Z3319⟩⟩,⟨⟨Z754,(R (R (R Z4767 u20 20) u76 76) u84 84),Z754,Z754⟩,⟨(R Z1738 u38 38),Z5299,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2602,Z5782,Z2602,Z2602⟩,⟨Z3530,(R Z6839 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R Z7593 u28 28),(R u65 Z64 65)⟩,⟨Z1079,(R Z4892 u76 76),Z1079,Z1079⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5437,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u120 Z2860 120),Z6036,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4139 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1254 57),(R (R Z5128 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2261,(R (R Z5553 u93 93) u107 107),Z2261,Z2261⟩,⟨(R u121 Z3055 121),Z6296,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4420 u93 93),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1584,(R Z5225 u93 93),Z1584,Z1584⟩,⟨Z2454,(R Z5672 u107 107),Z2454,Z2454⟩,⟨Z3359,(R Z6548 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4792 u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1758,(R (R Z5328 u90 90) u93 93),Z1758,Z1758⟩,⟨(R u99 Z2651 99),(R Z5810 u107 107),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3579,Z6881,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3839,(R (R Z7754 u28 28) u104 104),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1116,(R (R Z5069 u20 20) u84 84),Z1116,Z1116⟩,⟨(R u121 Z2117 121),Z5467,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),Z6102,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4197 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R (R Z5156 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2306,(R Z5573 u93 93),Z2306,Z2306⟩,⟨(R Z3123 u128 128),Z6354,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u78 Z684 78),Z4624,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5250,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z5692,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3422,Z6594,Z3422,Z3422⟩⟩,⟨⟨Z859,(R (R (R Z4817 u76 76) u93 93) u107 107),Z859,Z859⟩,⟨Z1835,(R Z5347 u90 90),Z1835,Z1835⟩,⟨Z2694,Z5839,Z2694,Z2694⟩,⟨Z3620,(R Z7085 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R Z7401 u28 28),(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R Z4845 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1893 u38 38),(R (R Z5388 u90 90) u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2745,Z5956,Z2745,Z2745⟩⟩,⟨⟨(R u78 Z287 78),Z3880,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1165 71),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2183 u110 110),Z5502,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2959 121),Z6192,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4283 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5179 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2370 u14 14) u38 38),Z5615,(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,⟨(R Z3232 u64 64),(R Z6432 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5285,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,Z5767,Z2570,Z2570⟩,⟨Z3498,(R Z6738 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7522 u28 28),(R u1 Z36 1)⟩,⟨Z1044,(R (R Z4874 u76 76) u107 107),Z1044,Z1044⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z5418 u93 93),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨Z2842,Z5998,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z321 71),(R Z4019 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2249,(R Z5530 u93 93),Z2249,Z2249⟩,⟨(R u57 Z3020 57),Z6248,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z4383 u93 93),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1557,(R Z5206 u90 90),Z1557,Z1557⟩,⟨Z2430,Z5639,Z2430,Z2430⟩,⟨Z3323,Z6500,Z3323,Z3323⟩⟩,⟨⟨Z777,(R Z4774 u76 76),Z777,Z777⟩,⟨(R u102 Z1743 102),Z5306,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2612 u118 118),(R Z5789 u107 107),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3546,Z6857,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,Z7639,(R u65 Z68 65)⟩,⟨Z1088,(R Z4903 u76 76),Z1088,Z1088⟩,⟨(R (R Z2053 u38 38) u56 56),Z5442,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z2865,Z6048,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4159 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5132 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2282,(R Z5559 u93 93),Z2282,Z2282⟩,⟨(R Z3092 u64 64),(R Z6310 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4480 u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1589,(R Z5230 u93 93),Z1589,Z1589⟩,⟨Z2459,(R Z5676 u107 107),Z2459,Z2459⟩,⟨Z3376,(R Z6556 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z821 1),(R Z4800 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R Z5333 u90 90) u93 93),(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨Z2657,Z5818,Z2657,Z2657⟩,⟨Z3594,Z6929,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3858,(R (R Z7760 u28 28) u104 104),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1127 u118 118),(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2136,(R Z5475 u107 107),Z2136,Z2136⟩,⟨(R u57 Z2943 57),Z6116,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4221,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1378,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1378,Z1378⟩,⟨Z2316,(R Z5582 u93 93),Z2316,Z2316⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6364 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u78 Z692 78),Z4643,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1638,Z5254,Z1638,Z1638⟩,⟨(R u57 Z2509 57),Z5697,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3428,(R Z6610 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z881,(R (R Z4822 u76 76) u93 93),Z881,Z881⟩,⟨(R Z1839 u35 35),(R Z5355 u90 90),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2700,Z5846,Z2700,Z2700⟩,⟨Z3641,(R Z7133 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R Z7418 u104 104),(R u65 Z20 65)⟩,⟨Z954,(R Z4860 u76 76),Z954,Z954⟩,⟨(R u102 Z1899 102),(R Z5392 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2764,Z5970,Z2764,Z2764⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3884,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1172 71),(R (R Z5097 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2188 u110 110),(R (R Z5512 u93 93) u107 107),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2963 121),Z6210,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,(R Z4308 u90 90),Z493,Z493⟩,⟨Z1464,(R (R Z5185 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2404,(R Z5619 u107 107),Z2404,Z2404⟩,⟨Z3254,Z6448,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5290,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2579,Z5772,Z2579,Z2579⟩,⟨Z3506,(R Z6774 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,Z7535,(R u1 Z40 1)⟩,⟨Z1056,(R Z4881 u76 76),Z1056,Z1056⟩,⟨(R u7 Z1987 7),(R Z5425 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2852 120),(R Z6012 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4043 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2253,(R Z5544 u93 93),Z2253,Z2253⟩,⟨(R u57 Z3030 57),Z6260,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z550,(R Z4396 u93 93),Z550,Z550⟩,⟨Z1566,Z5210,Z1566,Z1566⟩,⟨Z2441,Z5652,Z2441,Z2441⟩,⟨Z3337,(R Z6516 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z783,(R Z4778 u76 76),Z783,Z783⟩,⟨(R u102 Z1750 102),(R Z5314 u90 90),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2634 u35 35),(R Z5797 u107 107),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3563,Z6861,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3806,(R Z7688 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5060 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2083,Z5447,Z2083,Z2083⟩,⟨Z2877,(R Z6062 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4167 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R (R Z5137 u20 20) u84 84),Z1341,Z1341⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5564 u93 93),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3105,(R Z6330 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z626 78),Z4508,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1601 u93 93),Z5235,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2469,Z5681,Z2469,Z2469⟩,⟨Z3384,(R Z6564 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),(R Z4805 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R Z5338 u90 90) u93 93),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨Z2666,Z5823,Z2666,Z2666⟩,⟨Z3610,Z6976,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,Z7806,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2149,Z5481,Z2149,Z2149⟩,⟨(R u57 Z2947 57),(R Z6132 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4247,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,(R (R Z5165 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2332,(R Z5589 u107 107),Z2332,Z2332⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6382 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4649,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1649,Z5269,Z1649,Z1649⟩,⟨(R u121 Z2535 121),(R Z5753 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3445,Z6668,Z3445,Z3445⟩⟩,⟨⟨(R Z887 u20 20),(R Z4828 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1848 99),(R Z5361 u90 90),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u120 Z2709 120),Z5856,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3665,(R Z7248 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R (R Z7448 u28 28) u104 104),(R u65 Z28 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4864 u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u102 Z1905 102),(R Z5398 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2770 u118 118),Z5980,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1184,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1184,Z1184⟩,⟨(R Z2213 u35 35),(R Z5517 u93 93),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6218,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z514,Z4319,Z514,Z514⟩,⟨(R Z1472 u30 30),(R (R Z5192 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2413,Z5630,Z2413,Z2413⟩,⟨(R Z3259 u128 128),Z6460,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,Z5294,Z1720,Z1720⟩,⟨Z2584,Z5777,Z2584,Z2584⟩,⟨Z3524,Z6797,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R Z7588 u28 28),(R u1 Z44 1)⟩,⟨(R Z1074 u93 93),(R Z4885 u76 76),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5430 u93 93),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u120 Z2856 120),Z6022,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4124 u20 20) u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5122 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2257,(R Z5549 u93 93),Z2257,Z2257⟩,⟨(R u57 Z3034 57),Z6286,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z557,(R Z4407 u93 93),Z557,Z557⟩,⟨Z1574,Z5218,Z1574,Z1574⟩,⟨(R Z2450 u107 107),Z5666,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3352,(R Z6534 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z798 78),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1754,(R Z5320 u90 90),Z1754,Z1754⟩,⟨(R u99 Z2645 99),(R Z5802 u107 107),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3569,(R Z6875 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3830,(R Z7737 u28 28),(R Z162 u20 20)⟩,⟨Z1105,(R (R Z5065 u20 20) u84 84),Z1105,Z1105⟩,⟨(R u57 Z2097 57),Z5453,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z6084 u104 104),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4183 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),(R (R Z5151 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,(R Z5568 u93 93),Z2295,Z2295⟩,⟨(R Z3118 u128 128),Z6340,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u78 Z679 78),Z4583,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1605 u93 93),Z5245,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2478 u64 64),Z5686,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3390,Z6580,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z851 65),(R Z4811 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R (R Z5343 u90 90) u107 107),Z1831,Z1831⟩,⟨Z2680,Z5833,Z2680,Z2680⟩,⟨Z3615,(R (R Z6996 u28 28) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,Z7812,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2159,Z5487,Z2159,Z2159⟩,⟨(R u121 Z2951 121),Z6162,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4259 u90 90) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R (R Z5170 u20 20) u84 84),Z1391,Z1391⟩,⟨(R Z2342 u110 110),Z5596,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u62 Z3191 62),Z6400,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4687,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u128 128),Z5275,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2544 121),(R Z5757 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3469,(R Z6688 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4836 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1858,(R Z5375 u90 90),Z1858,Z1858⟩,⟨Z2723,Z5890,Z2723,Z2723⟩,⟨Z3690,Z7287,Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41073 ok41073)
